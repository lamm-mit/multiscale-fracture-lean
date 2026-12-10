#!/usr/bin/env python3
"""Progressive construction of a source-derived Lean import DAG using aligned Astra SVG.
Dependencies always activate before dependents. Named declaration branches grow
only after their owning module activates. The final frame is the exact artwork.
"""
import argparse, collections, functools, json, math, re, subprocess, tempfile, concurrent.futures, copy, bisect
from pathlib import Path
import xml.etree.ElementTree as ET
import numpy as np
from PIL import Image, ImageDraw, ImageFilter
NS='http://www.w3.org/2000/svg'; ET.register_namespace('',NS)
def tag(s):return '{'+NS+'}'+s
def title(e):
 t=e.find(tag('title'));return '' if t is None else t.text or ''
def xy(s):return np.array([(float(x),float(y)) for x,y in re.findall(r'([-+]?\d+(?:\.\d+)?),([-+]?\d+(?:\.\d+)?)',s)],float)
def rgb(s):return tuple(bytes.fromhex(s.lstrip('#')))
def resample(a,n=96):
 d=np.r_[0.,np.cumsum(np.linalg.norm(np.diff(a,axis=0),axis=1))]
 if d[-1]<1e-6:return np.repeat(a[:1],n,0)
 return np.column_stack([np.interp(np.linspace(0,d[-1],n),d,a[:,i]) for i in range(2)])
def bez(p,n=28):
 a,b,c,d=p;t=np.linspace(0,1,n)[:,None];return (1-t)**3*a+3*t*(1-t)**2*b+3*t*t*(1-t)*c+t**3*d
def ease(x):x=max(0.,min(1.,x));return x*x*(3-2*x)
def mix(c,w,t):return tuple(round(a*(1-t)+b*t) for a,b in zip(c,w))
def render(job):
 svg,png,w,h=job
 subprocess.run(['inkscape',str(svg),'--export-filename='+str(png),'--export-width='+str(w),'--export-height='+str(h)],check=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--svg',type=Path,required=True);p.add_argument('--imports',type=Path,required=True)
 p.add_argument('--target',default='LatticeFracture.Range.Interval');p.add_argument('--potential',default='LatticeFracture.Atomistic.Potential')
 p.add_argument('--out',type=Path,required=True);p.add_argument('--duration',type=float,default=30);p.add_argument('--fps',type=int,default=24);p.add_argument('--width',type=int,default=1080);p.add_argument('--validate-only',action='store_true')
 a=p.parse_args();D=json.loads(a.imports.read_text());S=set()
 def visit(n):
  if n in S:return
  S.add(n)
  for v in D[n]:
   if v in D:visit(v)
 visit(a.target)
 expected={(n,v) for n in S for v in D[n] if v in S}
 @functools.lru_cache(None)
 def depth(n):return 1+max((depth(v) for v in D[n] if v in S),default=-1)
 @functools.lru_cache(None)
 def path(n):
  if n==a.potential:return [n]
  paths=[path(v) for v in D[n] if v in S];paths=[v for v in paths if v]
  return [n]+max(paths,key=len) if paths else []
 spine=path(a.target);assert spine, 'Potential must be in target closure'
 trace=set(zip(spine,spine[1:]));L=depth(a.target)+1
 art=ET.parse(a.svg).getroot();view=list(map(float,art.attrib['viewBox'].split()));W=a.width//2*2;H=round(W*view[3]/view[2]/2)*2
 scale=np.array([W/view[2],H/view[3]])
 g=next(e for e in art if e.attrib.get('id')=='fixed-graph-geometry');els=list(g)
 shift=np.array(list(map(float,re.findall(r'[-+]?\d+(?:\.\d+)?',g.attrib['transform']))))
 def screen(v):return (v+shift)*scale
 nodes={title(e):e for e in els if e.tag==tag('circle') and title(e) in S}
 pos={n:screen(np.array([float(e.attrib['cx']),float(e.attrib['cy'])])) for n,e in nodes.items()}
 assert set(nodes)==S, 'SVG node set differs from live imports'
 ns=collections.defaultdict(list);es=collections.defaultdict(list);ds=collections.defaultdict(list);st=collections.defaultdict(list);calls=collections.defaultdict(list)
 for n in S:ns[depth(n)].append(n)
 ne=len(expected);i=ne;seen=set();centers={}
 # Aligned Astra layouts all begin with one untitled glow stroke per real import.
 for e in els[:ne]:assert e.tag==tag('path') and not title(e)
 while i<len(els):
  e=els[i];ti=title(e)
  if ' imports ' not in ti:break
  n,v=ti.split(' imports ');assert (n,v) in expected and (n,v) not in seen
  seen.add((n,v));q=screen(xy(e.attrib['d']));assert len(q)%2==0;k=len(q)//2;center=(q[:k]+q[k:][::-1])*.5
  rad=np.linalg.norm(q[:k]-q[k:][::-1],axis=1)*.5
  if np.linalg.norm(center[0]-pos[n])>np.linalg.norm(center[-1]-pos[n]):center=center[::-1]
  assert np.linalg.norm(center[0]-pos[n])<2.6 and np.linalg.norm(center[-1]-pos[v])<2.6,(n,v)
  centers[(n,v)]=center
  es[depth(n)].append((n,v,[tuple(x) for x in resample(center[::-1])],rgb(e.attrib['fill']),(n,v) in trace,max(1,round(np.mean(rad)*2))))
  st[depth(n)].append((i,e));i+=1
  while i<len(els) and not title(els[i]):
   # Secondary edge ridges are paths; declarations use titled paths and nodes have titled circles.
   if els[i].tag!=tag('path'):break
   st[depth(n)].append((i,els[i]));i+=1
 assert seen==expected, 'SVG edge set differs from live imports'
 # Map glows by their exact sampled centerline, not merely by positional proximity.
 lookup=collections.defaultdict(list)
 for k,q in centers.items():lookup[len(q)].append((k,q))
 for j,e in enumerate(els[:ne]):
  q=screen(xy(e.attrib['d']));k,v=min(lookup[len(q)],key=lambda row:np.max(np.abs(row[1]-q)))
  assert np.max(np.abs(v-q))<.20, ('glow does not match import centerline',j,k)
  st[depth(k[0])].append((j,e))
 nd=0
 while i<len(els) and ' contains ' in title(els[i]):
  e=els[i];m,_=title(e).split(' contains ',1);assert m in S
  q=screen(xy(e.attrib['d']));assert len(q)==4 and np.linalg.norm(q[0]-pos[m])<.2
  ds[depth(m)].append((m,[tuple(x) for x in bez(q)],rgb(e.attrib['stroke']),max(1,round(float(e.attrib['stroke-width'])*scale[0]))))
  st[depth(m)].append((i,e));i+=1;assert els[i].tag==tag('circle') and not title(els[i]);st[depth(m)].append((i,els[i]));i+=1;nd+=1
 seen_nodes=set()
 while i+2<len(els) and title(els[i+1]) in S:
  n=title(els[i+1]);assert all(e.tag==tag('circle') for e in els[i:i+3])
  for j in range(i,i+3):st[depth(n)].append((j,els[j]))
  seen_nodes.add(n);i+=3
 assert seen_nodes==S
 while i<len(els):
  e=els[i];assert e.tag==tag('circle')
  q=screen(np.array([float(e.attrib['cx']),float(e.attrib['cy'])]));n=min((a.target,a.potential),key=lambda v:np.linalg.norm(q-pos[v]));assert np.linalg.norm(q-pos[n])<.3
  st[depth(n)].append((i,e));i+=1
 assert sum(map(len,st.values()))==len(els)
 leaders=next(e for e in art if e.attrib.get('id')=='callout-leaders');labels=next(e for e in art if e.attrib.get('id')=='concept-labels');assert len(leaders)==2*len(labels)
 for j,lab in enumerate(labels):
  l0,l1=leaders[2*j:2*j+2];q=xy(l0.attrib['d'])[0]*scale;n=min(S,key=lambda v:np.linalg.norm(pos[v]-q));assert np.linalg.norm(pos[n]-q)<.3
  calls[depth(n)].append((l0,l1,lab))
 te=next(e for e in art if e.attrib.get('id')=='artwork-title')
 assert all(depth(v)<depth(n) for n,v in expected)
 print(f'Verified {len(S)} module nodes, {len(seen)} actual imports, {nd} actual named declarations, {L} dependency stages, {len(spine)}-module spine.',flush=True)
 if a.validate_only:return
 def empty():return ET.Element(tag('svg'),art.attrib)
 with tempfile.TemporaryDirectory() as tmp:
  tmp=Path(tmp);jobs=[]
  for z in range(L):
   r=empty();gg=ET.SubElement(r,tag('g'),g.attrib)
   for _,e in sorted(st[z]):gg.append(copy.deepcopy(e))
   ll=ET.SubElement(r,tag('g'),leaders.attrib);tt=ET.SubElement(r,tag('g'),labels.attrib)
   for u,v,w in calls[z]:ll.extend([copy.deepcopy(u),copy.deepcopy(v)]);tt.append(copy.deepcopy(w))
   f=tmp/f'{z:02d}.svg';ET.ElementTree(r).write(f,encoding='utf-8',xml_declaration=True);jobs.append((f,f.with_suffix('.png'),W,H))
  r=empty();r.append(copy.deepcopy(te));f=tmp/'title.svg';ET.ElementTree(r).write(f,encoding='utf-8',xml_declaration=True);jobs.append((f,f.with_suffix('.png'),W,H));jobs.append((a.svg,tmp/'full.png',W,H))
  with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
   for j,_ in enumerate(pool.map(render,jobs)):
    if j%10==0:print(f'Rasterized exact activation layer {j+1}/{len(jobs)}',flush=True)
  layers=[Image.open(tmp/f'{z:02d}.png').convert('RGBA') for z in range(L)]
  ti=Image.open(tmp/'title.png').convert('RGBA');full=Image.open(tmp/'full.png').convert('RGB')
 # Stages are weighted by graph complexity. All edges complete before their owner appears.
 weight=np.array([.60+.13*math.sqrt(len(es[z]))+.07*math.sqrt(len(ds[z])) for z in range(L)])
 onset=.55;dur=weight/weight.sum()*(a.duration-3.-onset);bounds=np.r_[onset,onset+np.cumsum(dur)]
 bg=rgb(next(e for e in art if e.tag==tag('rect')).attrib['fill']);white=(255,247,231)
 base=Image.new('RGBA',(W,H),(*bg,255));base.alpha_composite(ti);current=-1;future=None
 a.out.parent.mkdir(parents=True,exist_ok=True)
 ff=['ffmpeg','-hide_banner','-loglevel','error','-y','-f','rawvideo','-pix_fmt','rgb24','-s',f'{W}x{H}','-r',str(a.fps),'-i','-','-an','-c:v','libx264','-preset','fast','-crf','18','-pix_fmt','yuv420p','-movflags','+faststart',str(a.out)]
 proc=subprocess.Popen(ff,stdin=subprocess.PIPE)
 for i in range(round(a.duration*a.fps)):
  t=i/a.fps
  if t<onset:out=base.convert('RGB')
  elif t>=bounds[-1]:
   while current<L-1:
    if current>=0:base.alpha_composite(layers[current])
    current+=1
   if future is None or current==L-1:future=Image.alpha_composite(base,layers[L-1])
   out=Image.blend(future.convert('RGB'),full,ease((t-bounds[-1])/.6))
  else:
   z=max(0,min(L-1,bisect.bisect_right(bounds,t)-1))
   if z!=current:
    while current<z:
     if current>=0:base.alpha_composite(layers[current])
     current+=1
    future=Image.alpha_composite(base,layers[z])
   u=(t-bounds[z])/dur[z];q=ease((u-.80)/.20);out=Image.blend(base.convert('RGB'),future.convert('RGB'),q)
   # Draw only real paths that have a certified existing dependency.
   ink=Image.new('RGB',(W,H));d=ImageDraw.Draw(ink);glow=Image.new('RGB',(W,H));gd=ImageDraw.Draw(glow)
   ef=ease(u/.60)
   for n,v,ps,c,hi,w in es[z]:
    j=round(ef*(len(ps)-1))
    if j==0:continue
    co=mix(c,white,.18 if not hi else .85);d.line(ps[:j+1],fill=tuple(round(x*(1-q)*.92) for x in co),width=w,joint='curve')
    if hi:d.line(ps[:j+1],fill=tuple(round(x*(1-q)) for x in white),width=2,joint='curve')
    if .025<u<.62:
     x,y=ps[j];rr=5. if hi else 2.6;d.ellipse((x-rr,y-rr,x+rr,y+rr),fill=co);r=rr*2.4;gd.ellipse((x-r,y-r,x+r,y+r),fill=co)
   # Module activation followed by its actual declaration stems.
   if u>=.60 or not es[z]:
    df=ease((u-(.60 if es[z] else 0))/.29)
    for n in ns[z]:
     x,y=pos[n];r=float(nodes[n].attrib['r'])*scale[0];co=mix(rgb(nodes[n].attrib['fill']),white,.15)
     d.ellipse((x-r,y-r,x+r,y+r),fill=tuple(round(v*(1-q)) for v in co))
     if n in spine and q<.8:gd.ellipse((x-r*2,y-r*2,x+r*2,y+r*2),fill=tuple(round(v*(1-q)) for v in co))
    for m,ps,c,w in ds[z]:
     j=round(df*(len(ps)-1))
     if j:
      co=tuple(round(v*(1-q)) for v in c);d.line(ps[:j+1],fill=co,width=w,joint='curve');x,y=ps[j];r=1.3;d.ellipse((x-r,y-r,x+r,y+r),fill=co)
   # Additive transient illumination on black. On white, darken the dynamic
   # ink against the already-rendered background (static final exact either way).
   if sum(bg)<128:
    ar=np.asarray(out,dtype=np.uint16)+np.asarray(ink,dtype=np.uint16)+np.asarray(glow.filter(ImageFilter.GaussianBlur(5)),dtype=np.uint16);out=Image.fromarray(np.minimum(ar,255).astype(np.uint8))
   else:
    ii=np.asarray(ink);mask=(ii.max(2)>0).astype(np.uint8)*255;out.paste(ink,mask=Image.fromarray(mask))
  proc.stdin.write(np.asarray(out,dtype=np.uint8).tobytes())
  if i%a.fps==0:print(f'{t:.0f}/{a.duration:g}s, stage {current}',flush=True)
 proc.stdin.close()
 if proc.wait():raise RuntimeError('ffmpeg failed')
 print(a.out,flush=True)
if __name__=='__main__':main()
