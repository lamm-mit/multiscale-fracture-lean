// Optional browser regression: install Playwright and Chromium separately.
// Run node test-browser.cjs /path/to/generated.html /path/to/dendrite-noctilux.json
// CHROMIUM_EXECUTABLE_PATH may point to a local Chromium binary. For a headless
// Linux environment with @sparticuz/chromium installed, that binary is optional.
const {chromium}=require('playwright');
const path=require('node:path');
const fs=require('node:fs');
const {pathToFileURL}=require('node:url');

(async()=>{
 const [html,graph]=process.argv.slice(2);
 if(!html||!graph)throw Error('Usage: node test-browser.cjs HTML JSON');
 const expected=JSON.parse(fs.readFileSync(graph,'utf8'));
 let executablePath=process.env.CHROMIUM_EXECUTABLE_PATH;
 if(!executablePath){
  try{executablePath=await require('@sparticuz/chromium').default.executablePath();}catch{}
 }
 const browser=await chromium.launch({...(executablePath?{executablePath}:{}),headless:true,
   args:['--use-gl=angle','--use-angle=swiftshader','--enable-unsafe-swiftshader']});
 let errors=[];
 const start=async opts=>{
  const page=await browser.newPage(opts);
  page.on('pageerror',e=>errors.push(e.message));
  page.on('console',e=>{if(e.type()==='error')errors.push(e.text());});
  await page.goto(pathToFileURL(path.resolve(html)).href);
  await page.waitForFunction(()=>window.__ATLAS_QA__?.getData()&&document.querySelector('#loading').hidden,null,{timeout:60000});
  return page;
 };
 try{
  const page=await start({viewport:{width:1440,height:900},deviceScaleFactor:1});
  await page.waitForTimeout(300);
  const summary=await page.evaluate(()=>{
   const q=window.__ATLAS_QA__,d=q.getData(),b=document.querySelector('#viewport').getBoundingClientRect();
   const texts=[...document.querySelectorAll('#labelsLayer text')].filter(e=>e.parentNode.style.display!=='none').map(e=>({text:e.textContent,r:e.getBoundingClientRect().toJSON()}));
   const overlapping=[];
   for(let i=0;i<texts.length;i++){
    const a=texts[i].r;
    if(a.x<b.right&&a.right>b.x&&a.y<b.bottom&&a.bottom>b.y)overlapping.push(texts[i].text+': viewport');
    for(let j=i+1;j<texts.length;j++){
     const c=texts[j].r;
     if(a.left<c.right&&a.right>c.left&&a.top<c.bottom&&a.bottom>c.top)overlapping.push(texts[i].text+' / '+texts[j].text);
    }
   }
   return {counts:[d.modules.length,d.imports.length,d.memberships.length,d.max_stage],reveal:q.getReveal(),
    labels:q.getLabelVisibility(),overlapping,draw:q.getRenderInfo().calls,triangles:q.getRenderInfo().triangles,camera:q.getCamera()};
  });
  if(JSON.stringify(summary.counts)!==JSON.stringify([expected.modules.length,expected.imports.length,expected.memberships.length,expected.max_stage])||summary.overlapping.length||!summary.draw)
    throw Error('Unexpected graph inventory, drawing or label overlap: '+JSON.stringify(summary));
  const view=await page.locator('#viewport').boundingBox();
  await page.mouse.move(view.x+view.width*.52,view.y+view.height*.42);await page.mouse.down();
  await page.mouse.move(view.x+view.width*.78,view.y+view.height*.45,{steps:8});await page.mouse.up();await page.waitForTimeout(400);
  const cam=await page.evaluate(()=>window.__ATLAS_QA__.getCamera());
  if(cam.every((x,i)=>Math.abs(x-summary.camera[i])<.01))throw Error('Orbit did not move');
  await page.locator('#resetView').click();
  const stage=Math.min(12,expected.max_stage/3);
  await page.locator('#stageSlider').evaluate((e,x)=>{e.value=String(x);e.dispatchEvent(new Event('input',{bubbles:true}));},stage);
  const actual=await page.evaluate(()=>window.__ATLAS_QA__.getReveal());
  if(Math.abs(actual-stage)>.025)throw Error('Stage control failed');
  await page.locator('#playBtn').click();await page.waitForTimeout(600);await page.locator('#playBtn').click();
  if(await page.evaluate(()=>window.__ATLAS_QA__.getReveal())<=actual)throw Error('Playback failed');
  await page.locator('#completeBtn').click();
  const node=expected.modules.find(n=>n.label==='Macroscopic scale')||expected.modules[0];
  const membership=expected.memberships.find(m=>m.module===node.id);
  if(membership){
   await page.locator('#searchInput').fill(membership.name);
   await page.locator('#searchResults button').filter({hasText:node.id}).first().click();
  }else{
   await page.locator('#searchInput').fill(node.id);
   await page.locator('#searchResults button').filter({hasText:node.id}).first().click();
  }
  if(await page.evaluate(()=>window.__ATLAS_QA__.getSelected())!==node.id)throw Error('Search selection failed');
  await page.locator('#closePanel').click();
  const alternatives=await page.locator('#layout option').evaluateAll(xs=>xs.map(x=>x.value));
  if(alternatives.length>1){
   await page.locator('#layout').selectOption(alternatives[1]);
   await page.waitForFunction(k=>window.__ATLAS_QA__.getData().layout===k&&document.querySelector('#loading').hidden,alternatives[1]);
  }
  await page.locator('#palette').selectOption('prism');
  await page.waitForFunction(()=>document.documentElement.classList.contains('prism')&&document.querySelector('#loading').hidden);
  const mobile=await start({viewport:{width:390,height:844},deviceScaleFactor:1,isMobile:true,hasTouch:true});
  const overflow=await mobile.evaluate(()=>({client:document.documentElement.clientWidth,scroll:document.documentElement.scrollWidth}));
  if(overflow.scroll>overflow.client+1)throw Error('Mobile overflow: '+JSON.stringify(overflow));
  if(errors.length)throw Error(errors.join('\n'));
  console.log(JSON.stringify({summary,checks:['orbit','stage scrub','playback','source search','module inspector','layout switch','palette switch','responsive mobile'],errors,overflow},null,2));
 }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exit(1)});
