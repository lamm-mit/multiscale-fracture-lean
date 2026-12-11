#!/usr/bin/env python3
"""A two-scale camera for dependency-ordered Lean atlas films.
Uses source-titled SVG geometry and live imports, no hand-authored proof edges.
"""
from __future__ import annotations
import argparse,collections,functools,json,math,os,shutil,subprocess,sys,tempfile,hashlib
from pathlib import Path
import xml.etree.ElementTree as ET
import numpy as np
from PIL import Image,ImageDraw,ImageFont,ImageChops
from build_proof import tag,title,xy,rgb,ease,bez,NS
ET.register_namespace('',NS)
BASE=Path(__file__).resolve().parent
# These are editorial preferences, never claims about absent source. Every
# selected heading, example declaration and each geometric focus is checked.
PREFERRED=[('a priori bound closure',[]),('half-line transforms',[]),('wiener–hopf equation',[]),('liouville theorem',[]),('cohesive resistance',[]),('atomistic scale',['biharmonicForce_monotone','biharmonicEnergy_hasDerivAt']),
 ('contraction theory',['Rnorm_pow_le','RN_sound']),('operator exponential',['norm_exp_sub_partial_le']),('fixed-point theory',['isUnit_one_sub_of_pow','apost_bound']),
 ('nonlinear dynamics',['crack_of_signs','profile_newton']),('resolvent theory',['resolvent_of_chain']),
 ('interval certificates',['resolvent']),('macroscopic scale',['supersonic_crack_exists_interval'])]
def font(size,mono=False,bold=False):
 family='Liberation '+('Mono' if mono else 'Sans');sty='Bold' if bold else 'Regular'
 try:return ImageFont.truetype(subprocess.check_output(['fc-match','-f','%{file}',family+':style='+sty]).decode(),size)
 except (FileNotFoundError,OSError):return ImageFont.truetype(('DejaVuSansMono' if mono else 'DejaVuSans')+('-Bold' if bold else '')+'.ttf',size)
def digest(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def clamp(t):return max(0.,min(1.,t))
def graph(svg,imports,target,pot):
 art=ET.parse(svg);root=art.getroot();D=json.loads(Path(imports).read_text())
 g=next(e for e in root if e.get('id')=='fixed-graph-geometry');vs=list(map(float,root.get('viewBox').split()))
 import re
 shift=np.array(list(map(float,re.findall(r'[-+]?\d+(?:\.\d+)?',g.get('transform')))))
 S=set()
 def visit(n):
  if n not in S:
   S.add(n)
   for c in D[n]:
    if c in D:visit(c)
 visit(target)
 nodes={title(e):np.array([float(e.get('cx')),float(e.get('cy'))])+shift for e in g if e.tag==tag('circle') and title(e) in S}
 assert set(nodes)==S and pot in S
 es=set();decl=collections.defaultdict(dict);cloud=list(nodes.values())
 for e in g:
  ti=title(e)
  if ' imports ' in ti:es.add(tuple(ti.split(' imports ',1)))
  if ' contains ' in ti:
   n,d=ti.split(' contains ',1);assert n in nodes
   pts=xy(e.get('d'))+shift; assert len(pts)==4
   decl[n][d]=bez(pts);cloud.extend(pts)
 assert es=={(n,p) for n in S for p in D[n] if p in S}
 @functools.cache
 def level(n):return 1+max((level(d) for d in D[n] if d in S),default=-1)
 dep={n:level(n) for n in S};ns=max(dep.values())+1;edges=np.zeros(ns);branches=np.zeros(ns)
 for n in S:edges[dep[n]]+=sum(d in S for d in D[n]);branches[dep[n]]+=len(decl[n])
 @functools.cache
 def route(n):
  if n==pot:return [n]
  ps=[route(c) for c in D[n] if c in S];return [n]+max(ps,key=len) if any(ps) else []
 spine=route(target);assert spine
 labels=next(e for e in root if e.get('id')=='concept-labels');leads=next(e for e in root if e.get('id')=='callout-leaders')
 assert 2*len(labels)==len(leads)
 table={}
 for i,lab in enumerate(labels):
  q=xy(leads[2*i].get('d'))[0];n=min(nodes,key=lambda k:np.linalg.norm(nodes[k]-q))
  assert np.linalg.norm(nodes[n]-q)<.36
  table[(lab.text or '').casefold()]=(n,lab.text,lab.get('fill'))
 cues=[]
 def cue(n,s,c,pref):
  opts=decl[n]
  d=next((d for d in pref if d in opts),None)
  if d is None and opts:
   # Prefer distinctive word-level identifiers over numerical certificates.
   d=max(opts,key=lambda k:(not any(ch.isdigit() for ch in k), min(2,k.count('_')),min(len(k),32),k))
  return dict(module=n,concept=s,declaration=d,color=rgb(c),level=dep[n])
 for k,options in PREFERRED:
  if k in table:
   n,s,c=table[k];cues.append(cue(n,'Atomistic potential' if n==pot and pot.endswith('Atomistic.Potential') else s,c,options))
 if not any(z['module']==pot for z in cues):cues.append(cue(pot,'Atomistic scale','#ece8e2',[]))
 if not any(z['module']==target for z in cues) and not (target=='LatticeFracture' and 'macroscopic scale' in table):
  heading=next(((s,c) for n,s,c in table.values() if n==target),('Complete development' if target=='LatticeFracture' else 'Macroscopic scale','#eeeae2'));cues.append(cue(target,*heading,[]))
 if len(cues)<4:
  for n,s,c in table.values():
   if not any(z['module']==n for z in cues):cues.append(cue(n,s,c,[]))
 # If labels coincide in dependency depth, retain one focal stop for clarity.
 cues=[z for z in cues if z['level']>=dep[pot]]
 cues.sort(key=lambda z:(z['level'],z['module']!=pot,z['module']!=target,z['module']));sel=[]
 for z in cues:
  if target=='LatticeFracture':
   if not any(v['module']==z['module'] for v in sel):sel.append(z)
  elif not sel or z['level']!=sel[-1]['level']:sel.append(z)
  elif z['module'] in (target,pot):sel[-1]=z
 cloud=np.array(cloud);lo=cloud.min(0)-14;hi=cloud.max(0)+14
 return art,vs,nodes,dep,decl,spine,sel,(lo,hi),(.60+.13*np.sqrt(edges)+.07*np.sqrt(branches)),es
def bbox(cx,cy,width,ratio):return (cx-width/2,cy-width/ratio/2,cx+width/2,cy+width/ratio/2)
def crop(im,b,w,h,sc):
 return im.transform((w,h),Image.Transform.EXTENT,tuple(float(x)*sc for x in b),Image.Resampling.BICUBIC)
def cmdline():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--svg',type=Path,required=True);p.add_argument('--imports',type=Path,required=True);p.add_argument('--target',default='LatticeFracture.Range.Interval');p.add_argument('--potential',default='LatticeFracture.Atomistic.Potential')
 p.add_argument('--out',required=True,type=Path);p.add_argument('--width',type=int,default=1600);p.add_argument('--fps',type=int,default=24);p.add_argument('--duration',type=float,default=36)
 p.add_argument('--master-width',type=int,default=None,help='Override the native master pixel width.');p.add_argument('--validate-only',action='store_true');p.add_argument('--zoom-only',action='store_true',help='Use a single large cinematic field, without an overview panel.')
 return p.parse_args()
def main():
 a=cmdline();art,vs,nodes,dep,decl,spine,shots,(lo,hi),wt,edges=graph(a.svg,a.imports,a.target,a.potential)
 master_duration=24.;master_fps=24;master_width=a.master_width or (1920 if a.zoom_only else 1280)
 mdims=(master_width,round(master_width*vs[3]/vs[2]/2)*2)
 bounds=np.r_[.55,.55+np.cumsum(wt/wt.sum()*(master_duration-3.-.55))]
 # Focal headings cannot appear before their modules and member declarations.
 for s in shots:s['source_time']=min(master_duration-.25,float(bounds[s['level']+1])+.12)
 # Time spent travelling scales with the actual graph; distinct scenes get readable dwell.
 holds=np.array([1.55]*len(shots));holds[-1]=3.4;holds*=a.duration/36.
 raw_d=np.diff([0]+[s['source_time'] for s in shots]);tw=.6+raw_d**.87
 travel=(a.duration-sum(holds))*tw/tw.sum();last=0
 for s,h,t in zip(shots,holds,travel):s['start']=last;s['arrive']=last+t;s['leave']=last+t+h;last=s['leave']
 manifest={'layout':'zoom-only' if a.zoom_only else 'overview-and-detail','svg_sha256':digest(a.svg),'imports_sha256':digest(a.imports),'target':a.target,'potential':a.potential,'module_count':len(nodes),'local_import_count':len(edges),'named_memberships':sum(map(len,decl.values())),'stages':len(wt),'spine_potential_to_target':list(reversed(spine)),'cues':shots,'interpretation':'Each connection is an actual local module import. Fine branches are named theorem/lemma memberships, not proof-term dependency edges. Depth is a valid dependency order, not a chronological account of proof discovery.'}
 a.out.parent.mkdir(parents=True,exist_ok=True);a.out.with_suffix('.json').write_text(json.dumps(manifest,indent=2,ensure_ascii=False,default=float))
 print(json.dumps({k:manifest[k] for k in ('module_count','local_import_count','named_memberships','stages')})+'; '+str(len(shots))+' verified camera stops',flush=True)
 if a.validate_only:return
 # The geometry master is always regenerated from the supplied SVG and imports.
 with tempfile.TemporaryDirectory() as td:
  td=Path(td);master=td/'master.mp4'
  for x in art.getroot():
   if x.get('id') in ('artwork-title','callout-leaders','concept-labels'):x.set('opacity','0')
  no_text=td/'geometry.svg';art.write(no_text,encoding='utf-8',xml_declaration=True)
  # Private regression cache: content-addressed master, never accepted by mere path.
  cache=os.environ.get('ASTRA_MOVIE_CACHE');key=hashlib.sha256(no_text.read_bytes()+a.imports.read_bytes()+(BASE/'build_proof.py').read_bytes()+str((master_duration,master_width,master_fps,a.potential,a.target)).encode()).hexdigest()
  cached=Path(cache)/(key+'.mp4') if cache else None
  if cached and cached.exists():shutil.copy(cached,master)
  else:
   subprocess.run([sys.executable,str(BASE/'build_proof.py'),'--svg',str(no_text),'--imports',str(a.imports),'--target',a.target,'--potential',a.potential,'--out',str(master),'--width',str(master_width),'--duration',str(master_duration),'--fps',str(master_fps)],check=True)
   if cached:cached.parent.mkdir(parents=True,exist_ok=True);shutil.copy(master,cached)
  compose(a,master,mdims,vs,nodes,dep,decl,spine,shots,lo,hi,bounds)
def compose(a,master,mdims,vs,nodes,dep,decl,spine,shots,lo,hi,bounds):
 W=a.width//2*2;H=round(W*9/16/2)*2;u=W/1600.
 def px(x):return round(x*u)
 def pt(q):return tuple(px(float(v)) for v in q)
 white=(249,247,242);black=(0,0,0)
 ftitle=font(px(52),bold=True);fhead=font(px(42),bold=True);fcode=font(px(24),mono=True)
 # Two borderless optical fields, separated from the text by fixed margins.
 left=(px(54),px(130),px(628),px(713));right=(px(715),px(142),px(832),px(484))
 if a.zoom_only:right=(px(24),px(120),px(1552),px(660))
 ow,oh=left[2:];rw,rh=right[2:];aspect=rw/rh
 bmid=(lo+hi)/2;extent=hi-lo;ow0=max(extent[0],extent[1]*ow/oh)*1.075
 o_box=bbox(*bmid,ow0,ow/oh);gscale=mdims[0]/vs[2]
 ys,xs=np.mgrid[:rh,:rw];ef=np.minimum(np.minimum(xs,rw-1-xs)/max(1,px(48)),np.minimum(ys,rh-1-ys)/max(1,px(47))).clip(0,1);ef=ef**2*(3-2*ef);feather=Image.fromarray(np.uint8(255*ef),'L')
 src=subprocess.Popen(['ffmpeg','-v','error','-threads','2','-i',str(master),'-f','rawvideo','-pix_fmt','rgb24','-threads','2','-'],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
 out=subprocess.Popen(['ffmpeg','-v','error','-y','-f','rawvideo','-pix_fmt','rgb24','-s',f'{W}x{H}','-r',str(a.fps),'-i','-','-an','-c:v','libx264','-threads','4','-preset','fast','-crf','18','-pix_fmt','yuv420p','-movflags','+faststart',str(a.out)],stdin=subprocess.PIPE)
 current=-1;pic=None;size=mdims[0]*mdims[1]*3
 def plane(q,b,w,h):return np.array([(q[0]-b[0])*w/(b[2]-b[0]),(q[1]-b[1])*h/(b[3]-b[1])])
 def painttext(draw,origin,txt,ft,col,maxwidth=None,mono=False,bold=False):
  if maxwidth is not None:
   while draw.textlength(txt,font=ft)>maxwidth and ft.size>px(14):ft=font(ft.size-1,mono,bold)
  draw.text(origin,txt,font=ft,fill=tuple(map(int,col)),anchor='lt')
 # Camera rails only use actual positions of reached spine modules. Other
 # callouts may lie on a true side branch and the camera pans to that node.
 spine_depth=np.array([dep[n] for n in reversed(spine)]);spine_pos=np.array([nodes[n] for n in reversed(spine)])
 for i in range(round(a.duration*a.fps)):
  t=i/a.fps;j=next((k for k,s in enumerate(shots) if t<s['leave']),len(shots)-1);s=shots[j];prev=shots[max(0,j-1)];p0=prev['source_time'] if j else 0.
  move=clamp((t-s['start'])/(s['arrive']-s['start']));arrived=t>=s['arrive'];sm=ease(move)
  # Nearly linear reveal with gentle camera acceleration at the shot boundaries.
  src_t=p0+(s['source_time']-p0)*(.55*move+.45*sm)
  if j==len(shots)-1 and arrived:src_t+=min(.80,t-s['arrive'])
  want=min(round(24*24)-1,round(src_t*24))
  while current<want:
   b=src.stdout.read(size)
   if len(b)!=size:raise RuntimeError('Geometry master ended early')
   current+=1
   if current==want:pic=Image.frombytes('RGB',mdims,b)
  sc=clamp((t-s['arrive'])/(s['leave']-s['arrive']))
  start=nodes[prev['module']] if j else nodes[s['module']]
  end=nodes[s['module']]
  if arrived:center=end
  else:
   z=np.interp(src_t,bounds,np.arange(len(bounds)))-.2
   rail=np.array([np.interp(z,spine_depth,spine_pos[:,k]) for k in (0,1)])
   center=(1-sm)*start+sm*end;pull=math.sin(sm*math.pi)**2*.60;center=center*(1-pull)+rail*pull
  width0=(min(640,max(330,extent[0]*.68)) if a.zoom_only else min(520,max(240,extent[0]*.53)));width=width0*(1+.18*math.sin(move*math.pi)**2-.10*ease(sc))
  # Exit smoothly from the previous stop's closer framing.
  if not arrived and j:width-=width0*.10*(1-ease(min(move*2.5,1)))
  if a.zoom_only:
   center=center.copy();half=width/aspect*.23
   if hi[1]-lo[1]>2*half:center[1]=np.clip(center[1],lo[1]+half,hi[1]-half)
  b_box=bbox(*center,width,aspect);detail=crop(pic,b_box,rw,rh,gscale)
  im=Image.new("RGB",(W,H));d=ImageDraw.Draw(im)
  if not a.zoom_only:
   ov=crop(pic,o_box,ow,oh,gscale);im.paste(ov,left[:2]);d=ImageDraw.Draw(im)
   # Indicate the optical field with four extremely quiet corner brackets; no
   # synthetic edges or inset leader line ever enters the proof network.
   c=s['color'] if arrived or not j else prev['color'];cx,cy=plane(center,o_box,ow,oh)+left[:2];winw=(b_box[2]-b_box[0])/(o_box[2]-o_box[0])*ow;winh=winw/aspect
   corner=px(9);bc=tuple(int(c0*.38) for c0 in c)
   x0,y0,x1,y1=cx-winw/2,cy-winh/2,cx+winw/2,cy+winh/2
   for x,xx in ((x0,1),(x1,-1)):
    for y,yy in ((y0,1),(y1,-1)):
     if left[0]+1<x<left[0]+ow-1 and left[1]+1<y<left[1]+oh-1:d.line([(x+xx*corner,y),(x,y),(x,y+yy*corner)],fill=bc,width=max(1,px(1.2)))
  # In the detail field, briefly trace only the selected real declaration's
  # own membership stem, after the corresponding dependency stage finishes.
  if arrived and s['declaration']:
   k=clamp((t-s['arrive'])/.45);q=decl[s['module']][s['declaration']];pts=[tuple(plane(p,b_box,rw,rh)) for p in q];idx=int(ease(k)*(len(pts)-1));dd=ImageDraw.Draw(detail)
   if idx:
    col=tuple(int(.35*v+.65*255) for v in s['color']);dd.line(pts[:idx+1],fill=col,width=max(2,px(3)),joint='curve')
    if k==1:
     x,y=pts[-1];r=px(4);dd.ellipse((x-r,y-r,x+r,y+r),fill=col);rr=r+px(3);dd.ellipse((x-rr,y-rr,x+rr,y+rr),outline=col,width=max(1,px(1)))
  im.paste(detail,right[:2],feather)
  d=ImageDraw.Draw(im)
  # Editorial typography lives below the detail field, never over graph ink.
  shown=s if arrived else prev
  alpha=ease((t-s['arrive'])/.30) if arrived else (1-ease(move/.46) if j else 0.)
  if alpha>0:
   xx=px(62) if a.zoom_only else right[0]+px(16);yy=px(817 if a.zoom_only else 692);cc=shown['color']
   painttext(d,(xx,yy),shown['concept'],fhead,np.array(white)*alpha,rw-px(45),bold=True)
  out.stdin.write(im.tobytes())
  if i%(a.fps*5)==0:print(f'Cinematic {t:.1f}/{a.duration:.1f}s',flush=True)
 out.stdin.close();rc=out.wait()
 # The source decoder is intentionally stopped when the final camera frame is consumed.
 src.terminate();src.stdout.close();src.wait()
 if rc:raise RuntimeError('Movie encoder failed')
if __name__=='__main__':main()
