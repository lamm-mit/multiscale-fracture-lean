"""Astra's two original atlas layouts. Run python design.py; then render using Inkscape."""
import json, math, re, hashlib, collections, functools, sys, random
from pathlib import Path
from xml.sax.saxutils import escape
import numpy as np
from scipy.interpolate import CubicSpline
HERE=Path(__file__).parent
D=json.loads((HERE/'modules_full.json').read_text()); DECL=json.loads((HERE/'declarations.json').read_text())
P='LatticeFracture.'; root=P+'Range.Interval'; pot=P+'Atomistic.Potential'; S=set()
def visit(a):
 if a in S:return
 S.add(a)
 for b in D[a]:
  if b in D:visit(b)
visit(root)
edges=[(a,b) for a in sorted(S) for b in D[a] if b in S]
@functools.lru_cache(None)
def depth(a):return 1+max((depth(b) for b in D[a] if b in S),default=-1)
@functools.lru_cache(None)
def path(a):
 if a==pot:return [a]
 paths=[path(b) for b in D[a] if b in S];paths=[t for t in paths if t];return ([a]+max(paths,key=len)) if paths else []
chain=path(root); trace=set(zip(chain,chain[1:]))
def noise(tag):return int.from_bytes(hashlib.sha256(str(tag).encode()).digest()[:5],'big')/2**40
def vec(x,y):return np.array([x,y],float)
def unit(p):return p/max(np.linalg.norm(p),1.e-10)
def norm(t):return vec(-t[1],t[0])
def fam(n):
 s=n.split('.');return s[2] if len(s)==4 and s[1]=='Range' else None
families=[fam(n) for n in D[root]]; fidx={f:i for i,f in enumerate(families)}; ctags=[a.split('.')[-1] for a in chain if fam(a)]
def rgb(h):return np.array([int(h[i:i+2],16) for i in (0,2,4)])
def col(a,b,t):return '#'+''.join('%02x'%int(x) for x in np.clip(rgb(a.lstrip('#'))*(1-t)+rgb(b.lstrip('#'))*t,0,255))
def xy(p):return '%.2f,%.2f'%tuple(p)
def smooth(points):return CubicSpline(np.linspace(0,1,len(points)),np.array(points),bc_type='natural',axis=0)
def cubic(a,b,c,d,t):
 t=np.asarray(t)[:,None];return (1-t)**3*a+3*t*(1-t)**2*b+3*t*t*(1-t)*c+t**3*d
def ck(a,b,c,d):return 'M%s C%s %s %s'%(xy(a),xy(b),xy(c),xy(d))
def line(points):return 'M'+' L'.join(xy(z) for z in points)
def side_points(xs,rs):
 tan=np.gradient(xs,axis=0);perp=np.stack([-tan[:,1],tan[:,0]],axis=1);perp/=np.maximum(.00001,np.linalg.norm(perp,axis=1)[:,None]);offs=perp*rs[:,None];return line(np.concatenate([xs+offs,(xs-offs)[::-1]]))+' Z'
def design(name):
 fern=(name=='axon'); W,H=1440,1030
 if fern:
  bg='#07161e';fg='#ecf4e9'; dim='#a1b9b7'; center='#ffdf91'; core='#fff3c3'
  colors='e27861 f29d49 edc659 b8d075 67d3a8 30bbaf 48bbd0 76b0e8 9398dc b18ed3 d77fa5 e78794'.split()
  stem='48a6a0'; middle='8aadd9'; bottom='db957a'
  rpos=vec(700,162)
  backbone=smooth([(354,921),(335,864),(435,818),(410,740),(494,677),(556,653),(602,579)])
 else:
  bg='#f7f1e5'; fg='#1f312e';dim='#435751';center='#814325';core='#b16531'
  colors='3c4c77 3a6881 418188 6f9288 86945f aa9142 ba833c be6a4e ac5e66 895a70 5a6284 47547b'.split()
  stem='3d796b';middle='526287';bottom='9d573b';rpos=vec(819,361)
  backbone=smooth([(274,814),(367,830),(420,759),(425,686),(480,628),(522,594),(590,537)])
 svg=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}"><title>Supersonic Fracture</title><rect width="{W}" height="{H}" fill="{bg}"/>']
 def pathsvg(d,fill='none',stroke='none',w=1,opacity=1,ti=''):
  return f'<path d="{d}" fill="{fill}" stroke="{stroke}" stroke-width="{w:.2f}" opacity="{opacity:.2f}" stroke-linecap="round" stroke-linejoin="round">'+(f'<title>{escape(ti)}</title>' if ti else '')+'</path>'
 def circ(p,r,color,op=1,ti=''):
  return f'<circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="{color}" opacity="{op:.2f}">'+(f'<title>{escape(ti)}</title>' if ti else '')+'</circle>'
 def txt(x,y,content,size,color,weight=400,spacing=0):
  return f'<text x="{x:.1f}" y="{y:.1f}" font-family="Helvetica,Arial,Liberation Sans,sans-serif" font-size="{size}" font-weight="{weight}" letter-spacing="{spacing}" fill="{color}">{escape(content)}</text>'
 N={};T={};palette={};guides={}
 for g,i in fidx.items():
  u=(i-5.5)/5.5;sgn= -1 if u<0 else 1;m=abs(u); h=noise(g)
  if fern:
   # A cascade of distinct, swept-back axons with a narrow collecting tip.
   points=[rpos, (694+u*117,186+22*m),(656+u*252,218+34*m+16*math.sin(i*1.5)),(621+u*389,288+34*m+20*math.sin(i*1.8)),(616+u*390,368+49*m+26*math.sin(i*.9)),(619+u*310,453+49*m+16*math.sin(i*.97)),(614+u*173,528+39*m),(599+u*91,576+11*m)]
  else:
   # Parallel certificates become folded protein-like loops, not a re-coloring of the axon map.
   a=2*math.pi*(i+.32)/12
   elbow=vec(611+304*math.cos(a),455+217*math.sin(a)); cap=vec(610+421*math.cos(a+.59),447+277*math.sin(a+.59))
   pivot=vec(612+252*math.cos(a+1.18),497+170*math.sin(a+1.18))
   points=[rpos,rpos*.50+elbow*.50+vec(12,-28),elbow,cap,pivot,(pivot*.54+vec(568,530)*.46),vec(574+52*math.cos(a+1.49),530+40*math.sin(a+1.49))]
  sp=smooth(points);guides[g]=sp
  for tagind,tag in enumerate(ctags):
   n=P+'Range.'+g+'.'+tag; tt=.060+.94*tagind/(len(ctags)-1);N[n]=sp(tt);T[n]=unit(sp(tt,1));palette[n]='#'+colors[i]
  data=[z for z in sorted(S) if fam(z)==g and z.split('.')[-1] not in ctags]; base=N[P+'Range.'+g+'.Defs']
  for j,n in enumerate(data):
   if fern:
    angle=math.pi*(.18+1.9*j/(len(data)+.7))+.4*u
    # Return branches fan out into the certificate crown instead of stacking in one ganglion.
    q=.30+.44*j/(len(data)-1)+.045*(noise(n)-.5)
    centerline=sp(q); far=vec(centerline[0]+35*math.sin(angle)+23*u,centerline[1]+17*math.cos(angle))
    N[n]=far*.82+base*.18
   else:
    angle=a+1.12+.18*j
    q=.26+.47*j/(len(data)-1);other=sp(q)
    N[n]=other*.68+base*.32+vec(26*math.cos(angle),18*math.sin(angle)); 
   T[n]=unit(norm(N[n]-base))*(-1 if fern and u<0 else 1);palette[n]=col(colors[i],stem,.23)
 N[root]=rpos;T[root]=vec(-.25,1);palette[root]=core
 for n in sorted(S):
  if n in N:continue
  t=(depth(n)-1)/30; t=max(0,min(t,1)); a=backbone(t);tan=unit(backbone(t,1));nrm=norm(tan)
  family=n.split('.')[1];sign=1 if family=='Period' else -1;spread=(19+86*math.sin(math.pi*(t*.83+.12)))*(1 if fern else .88)
  if n in chain:off=0
  else:off=sign*(.3+noise(n)*.8)*spread
  palette[n]=col((middle if family=='Period' else stem),(bottom if t<.5 else stem),.3+abs(math.sin(math.pi*t))*.2)
  N[n]=a+nrm*off+tan*(noise(n+'s')-.5)*20;T[n]=tan
 N[pot]=backbone(0); palette[pot]=core
 # Assign continuous curves to module imports, then draw median ridges inside their ribbons.
 records=[]
 for a,b in edges:
  start,end=N[a],N[b];g=fam(a);f=fam(b);ch=a.split('.')[-1];dest=b.split('.')[-1];l=np.linalg.norm(end-start);s=noise(a+b)
  if (g==f and g and ch in ctags and dest in ctags) or (a==root and f):
   if a==root:t0,t1=0,.060
   else:t0=.060+.94*ctags.index(ch)/(len(ctags)-1);t1=.060+.94*ctags.index(dest)/(len(ctags)-1)
   pts=guides[g or f](np.linspace(t0,t1,22)); cc=palette[b]; w=2.2+1.25*math.sin(t1*math.pi)+.55*s
  else:
   if g and f:
    tc1=start+unit(end-start+.85*norm(end-start))*.40*l;tc2=end-T[b]*.29*l
   elif g and not f:
    if fern:
     tc1=start+vec(.20*(end[0]-start[0])+40*(s-.5),.55*abs(end[1]-start[1])+32);tc2=end-vec(.22*(end[0]-start[0])+30*(s-.5),.22*abs(end[1]-start[1])+9)
    else:
     dv=end-start;tc1=start+.33*dv+(.34+.16*s)*norm(dv);tc2=end-.30*dv+(.04+.15*s)*norm(dv)
    if ch not in ctags:tc1=start+T[a]*.31*l
   else:
    dv=end-start; sway=(.24+.29*s)*(-1 if noise(b)>.58 else 1);tc1=start+.25*dv+sway*norm(dv);tc2=end-.33*dv+sway*.58*norm(dv)
   pts=cubic(start,tc1,tc2,end,np.linspace(0,1,max(16,min(58,round(l/7)))));cc=palette[a];w=(1.05+1.05*s) if g else (1.9+.85*s)
  hi=(a,b) in trace
  if hi:w+=1.75
  records.append((a,b,pts,cc,w,hi,s))
 # subdued halos follow existing edges; they are not extra adjacencies.
 for a,b,pts,cc,w,hi,s in records:
  svg.append(pathsvg(line(pts),stroke=cc,w=w*(5 if fern else 2.2),opacity=(.045 if fern else .04)))
 for a,b,pts,cc,w,hi,s in sorted(records,key=lambda r:(r[5],len(r[2]))):
  tt=np.linspace(0,1,len(pts)); rad=w*(.49+.24*np.cos(tt*math.pi*2)+.17*(np.sin(tt*math.pi*3+s*2)**2))
  if hi:cc=col(cc,center,.74)
  svg.append(pathsvg(side_points(pts,rad),fill=cc,opacity=.86 if hi or fam(a)==fam(b) else (.65 if fern else .66),ti=a+' imports '+b))
  if hi or w>2.8:
   svg.append(pathsvg(line(pts),stroke=(core if hi else col(cc,('#ffeadc' if fern else '#f6e6c9'),.62)),w=(.8 if hi else .44),opacity=.82))
 # Each tuft terminal is an actual parsed declaration of its parent module.
 for n in sorted(S):
  a=N[n];g=fam(n); tan=(T[n] if g else -T[n]);nn=norm(tan);decl=DECL.get(n,[])
  for j,d in enumerate(decl):
   h=noise(n+d);k=noise(d+n);sign=(-1 if j%2 else 1)
   if not g:sign=1 if j%3 else -1
   len_=11+23*h+(min(12,len(decl))*.55)+(7 if not g else 0);direction=unit(nn*(sign*(.48+.58*h))+tan*(.47+.5*k))
   end=a+len_*direction; c1=a+tan*len_*.52+nn*sign*len_*.03;c2=end-direction*len_*.28
   cc=col(palette[n],(core if j%6==0 else ('#d9eeee' if fern else '#e6cfa8')),.15+.37*h)
   svg.append(pathsvg(ck(a,c1,c2,end),stroke=cc,w=.6+.52*k,opacity=.85,ti=n+' contains '+d));svg.append(circ(end,.74+.67*k,cc,.95))
 for n in sorted(S,key=lambda x:x in chain):
  a=N[n];cc=palette[n];r=1.75+.33*min(7,math.sqrt(len(DECL.get(n,[]))))+(.45 if n in chain else 0)
  if n in [root,pot]:r=5.3
  svg.append(circ(a,r+.70,bg,.88));svg.append(circ(a,r,col(cc,core,.12),.96,n));svg.append(circ(a-vec(.24,.37)*r,r*.32,core,.72))
 for n in (root,pot):
  a=N[n];svg.append(f'<circle cx="{a[0]:.1f}" cy="{a[1]:.1f}" r="10" fill="none" stroke="{center}" stroke-width="1.1"/>')
 # Project labels occupy a separate gutter and cannot collide with one another.
 options=[('Range.Interval','Supersonic crack'),('Range.Bp5.Box','Interval certificates'),('Range.Resolvent','Resolvent theory'),('Period.SignWindow','Admissibility'),('Period.FixedPt','Fixed-point theory'),('Atomistic.Potential','Interatomic potential')]
 # Spread callouts to expose the separate foundations, not just the repeated box strands.
 if fern: specs=[('Range.Interval','Supersonic crack',169),('Range.Bp5.Box','Interval certificates',295),('Range.Resolvent','Resolvent theory',568),('Period.SignWindow','Admissibility',664),('Period.FixedPt','Fixed-point theory',807),('Atomistic.Potential','Interatomic potential',930)]
 else:specs=[('Range.Interval','Supersonic crack',332),('Range.Bp5.Box','Interval certificates',253),('Range.Resolvent','Resolvent theory',532),('Period.SignWindow','Admissibility',636),('Period.FixedPt','Fixed-point theory',741),('Atomistic.Potential','Interatomic potential',838)]
 for n,label,y in specs:
  n=P+n;a=N[n];xlab=1133;end=vec(xlab-18,y-6); c1=a+vec((end[0]-a[0])*.48+10,0);c2=end-vec((end[0]-a[0])*.32,0);cc=palette[n];svg.append(pathsvg(ck(a,c1,c2,end),stroke=(cc if fern else col(cc,bg,.20)),w=.86,opacity=.59));svg.append(circ(end,1.8,cc));svg.append(txt(xlab,y,label,22,fg,500))
  if n in (root,pot):
   # Scale is a primary concept heading at the corresponding endpoint, not a subtitle under the title.
   svg.append(txt(xlab,y-24,('MACROSCOPIC SCALE' if n==root else 'ATOMISTIC SCALE'),12,dim,600,1.7))
 svg.append(txt(76,82,'SUPERSONIC FRACTURE',51,fg,600,1.8));svg.append('</svg>')
 (HERE/(name+'.svg')).write_text(''.join(svg))
for name in ('axon','fold'):design(name)
meta={'target':root,'potential':pot,'modules':len(S),'imports':len(edges),'parsed_declarations':sum(len(DECL.get(n,[])) for n in S),'highlighted_import_path':chain}
(HERE/'provenance.json').write_text(json.dumps(meta,indent=2));print({k:v for k,v in meta.items() if k!='highlighted_import_path'})
