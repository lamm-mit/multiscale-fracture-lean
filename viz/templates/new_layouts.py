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
def portrait(geometry, theme):
 name=geometry+'-'+theme; nervous=geometry=='arbor'; W,H=(1580,1030) if nervous else (1320,1330)
 palettes={
 'volcanic':('#080808','#f9f6ee','#fff3a6','ff603d ff8d31 ffb745 fadc62 9dd94e 36d28f 24d7cf 39b8ed 6a88ff ab75ef ee6fc1 ff7999','#35b9d4','#a46bdc'),
 'ultraviolet':('#090415','#f6ecff','#c8ff86','8d74ff bd7aff ef62df ff579e ff8769 ffc36b f9e969 b7ee5e 55f4ba 26dbe9 48aafa 6579ee','#cb6ce7','#32def2'),
 'prism':('#ffffff','#181b30','#5d1462','cd2438 e15f14 af8100 809300 17835b 008f89 007db4 2655b6 6438b5 a621a2 c52370 d44786','#1b6f8e','#823ca5'),
 'noctilux':('#000000','#fafaff','#fff7eb','0ed8e7 35a8ff 5979f3 8b63fa d058f6 f65a9f ff6b59 ffad47 ffe36e bbef59 59f6a6 00e6c2','#50d6fa','#ae70ef')
 }
 bg,fg,white,colorstr,stem,secondary=palettes[theme]; colors=colorstr.split();light=theme=='prism'
 N={};T={};C={};guides={};phase={}
 polar=lambda theta,r:np.array([r*np.cos(theta),r*np.sin(theta)])
 if geometry=='arbor':
  rpos=vec(1320,516); ppos=vec(230,610)
  def low(t):return vec(230+600*t,610-146*t+83*math.sin(t*8.2))
 elif geometry=='corolla':
  origin=vec(660,730);rpos=origin+vec(0,-478);ppos=origin
  def low(t):return origin+polar(-.22-3.8*t,203*t)
 else:
  rpos=vec(1030,275); ppos=vec(577,730)
  # Wide nautilus spiral from nucleus, one real import chain across the ribbon.
  def low(t):return ppos+polar(-.2+4.45*t,227*t)
 N[root]=rpos;T[root]=unit(rpos-ppos);C[root]=white
 for g,i in fidx.items():
  xi=[5,0,9,1,10,2,11,3,8,4,7,6][i];u=(xi-5.5)/5.5;a=noise(g)*2*math.pi
  def fiber(t):
   t=np.asarray(t);fade=np.sin(np.pi*t)**.75
   if geometry=='arbor':
    # Unequal fan leaves sweep into the macro prediction at the right.
    x=rpos[0]-490*t+45*fade*np.sin(t*10+a)-40*u*fade
    y=rpos[1]+(u*339+37*np.sin(a))*np.sin(np.pi*t*.76)+48*np.sin(t*13+a)*fade-18*t
    return np.stack([x,y],axis=-1)
   if geometry=='corolla':
    theta=-np.pi/2+((i+.5)/12*2*np.pi-np.pi)*(.30*t+.70*np.sin(t*np.pi/2))+.15*fade*np.sin(t*16+a)
    radi=478-275*t+42*fade*np.sin(t*13+a)
    return origin+np.stack([np.cos(theta)*radi,np.sin(theta)*radi],axis=-1)
   # Twist twelve individual certificates around a broad curved ribbon.
   center=np.column_stack([CubicSpline([0,.22,.46,.69,1],[1030,1063,855,514,465])(t),CubicSpline([0,.22,.46,.69,1],[275,564,915,982,795])(t)])
   tan=np.column_stack([CubicSpline([0,.22,.46,.69,1],[1030,1063,855,514,465])(t,1),CubicSpline([0,.22,.46,.69,1],[275,564,915,982,795])(t,1)])
   perp=np.column_stack([-tan[:,1],tan[:,0]]);perp/=np.maximum(.01,np.linalg.norm(perp,axis=1)[:,None])
   return center+perp*(u*(142*fade+42*t)+33*np.sin(15*t+a)*fade+9*np.sin(34*t+a)*fade)[:,None]
  tp=np.linspace(0,1,255);guides[g]=CubicSpline(tp,fiber(tp),axis=0)
  for j,tag in enumerate(ctags):
   n=P+'Range.'+g+'.'+tag;t=.055+.945*j/(len(ctags)-1);N[n]=guides[g](t);T[n]=unit(guides[g](t,1));C[n]='#'+colors[xi];phase[n]=t
  data=[z for z in sorted(S) if fam(z)==g and z.split('.')[-1] not in ctags];base=N[P+'Range.'+g+'.Defs']
  for j,n in enumerate(data):
   t=.48+.48*j/(len(data)-1);b=guides[g](t);d=unit(guides[g](t,1));shift=(noise(n)-.5)*76
   if geometry=='corolla':N[n]=.7*b+.3*base+norm(d)*shift+unit(origin-b)*(48+37*noise(n+'c'))
   elif geometry=='arbor':N[n]=.49*b+.51*base+norm(d)*shift+vec(-24-45*noise(n),12*(j%3-1))
   else:N[n]=.6*b+.4*base+norm(d)*shift+unit(ppos-b)*(24+66*noise(n+'b'))
   T[n]=d;C[n]=col(colors[xi],stem,.13)
 levels=collections.defaultdict(list)
 for n in sorted(S):
  if n not in N:levels[depth(n)].append(n)
 for dep,nodes in levels.items():
  t=max(0,min(1,(dep-1)/29));b=low(t);remain=[n for n in nodes if n not in chain]
  tan=unit(low(min(1,t+.018))-low(max(0,t-.018)))
  for n in nodes:
   family=n.split('.')[1];h=noise(n);k=noise(n+'?')
   if n in chain:N[n]=b+vec(0,(h-.5)*5)
   elif geometry=='arbor':
    idx=remain.index(n);sgn=(-1 if idx%2 else 1);spread=(70+128*np.sin(np.pi*(.16+t*.86))**2);N[n]=b+norm(tan)*sgn*spread*(.55+.45*h)+tan*(k-.5)*36
   elif geometry=='corolla':
    idx=remain.index(n);angle=(idx/len(remain)*2*np.pi+t*7.2+.8*h);N[n]=origin+polar(angle,(92+160*t)*(.72+.28*k))
   else:
    idx=remain.index(n);sgn=(-1 if idx%2 else 1);N[n]=b+norm(tan)*sgn*(26+83*np.sin(np.pi*(t*.8+.2)))*(.4+.6*h)+tan*(k-.5)*38
   C[n]=white if n in chain else col(stem,secondary,.20+.70*h)
   T[n]=tan
 N[pot]=ppos;C[pot]=white
 def svgpath(d,fill,stroke,w,opacity,ti=''):
  return f'<path d="{d}" fill="{fill}" stroke="{stroke}" stroke-width="{w:.2f}" opacity="{opacity:.3f}" stroke-linecap="round" stroke-linejoin="round">'+(f'<title>{escape(ti)}</title>' if ti else '')+'</path>'
 def circ(p,r,c,op=1,ti=''):
  return f'<circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="{c}" opacity="{op:.2f}">'+(f'<title>{escape(ti)}</title>' if ti else '')+'</circle>'
 svg=[f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}"><title>Supersonic Fracture</title><rect width="{W}" height="{H}" fill="{bg}"/>']
 # Edge curves get deliberately distinct bundling controls, with no added connections.
 records=[]
 for a,b in edges:
  p,q=N[a],N[b];dv=q-p;l=np.linalg.norm(dv);ga,gb=fam(a),fam(b);s=noise(a+b);hi=(a,b) in trace
  if a==root and gb or (ga==gb and ga and a in phase and b in phase):
   t1,t2=phase.get(a,0),phase[b];ps=guides[ga or gb](np.linspace(t1,t2,40));color=C[b];w=3.4+2.1*s
  else:
   if ga and gb and ga==gb:
    direction=unit(dv);turn=(-1 if s>.5 else 1)
    c=p+.27*dv+turn*.30*norm(dv)
    d=q-.25*dv+turn*.22*norm(dv)
   elif hi:
    turn=.20*math.sin(s*11);v=norm(dv)
    c=p+.31*dv+turn*v;d=q-.28*dv+.72*turn*v
   elif ga and not gb:
    v=norm(dv);turn=(-1 if s>.5 else 1)
    c=p+.37*dv+turn*.22*v;d=q-.31*dv+turn*.24*v
   else:
    turn=(-1 if s>.53 else 1);v=norm(dv)
    c=p+.25*dv+v*turn*(.32+.17*s)
    d=q-.27*dv+v*turn*(.20+.24*s)
   ps=cubic(p,c,d,q,np.linspace(0,1,max(28,min(64,int(l/4)))));color=C[a];w=(1.65+1.95*s) if ga else (1.6+2*s)
  if hi:color=white;w+=6.1
  records.append((a,b,ps,color,w,hi,s))
 # Dim glows accumulate around exact edge paths and variable thickness renders organic fibers.
 for a,b,ps,color,w,hi,s in records:
  svg.append(svgpath(line(ps),'none',color,w*((4.0 if nervous else 4.2) if not hi else 2.4),(.028 if light else .04) if not hi else (.035 if light else .065)))
 for a,b,ps,color,w,hi,s in sorted(records,key=lambda x:(x[5],len(x[2]))):
  t=np.linspace(0,1,len(ps));rad=w*(.39+.18*np.cos(t*2*math.pi+s*2)+.25*np.sin(t*math.pi)**2);cc=col(color,bg,.14) if light else col(color,'#ffffff',.16 if nervous else .10)
  svg.append(svgpath(side_points(ps,rad),color,'none',0,.79 if not hi else .96,a+' imports '+b))
  if hi:
   svg.append(svgpath(line(ps),'none',col(color,bg,.23),w*.39,.28 if light else .9))
   svg.append(svgpath(line(ps),'none',col(color,bg,.06) if light else '#fffbe6',w*.16,.86))
  elif w>2.3:svg.append(svgpath(line(ps),'none',cc,w*.25,.51))
 # One declaration branch per source declaration, smoothly curved and independently identifiable.
 for n in sorted(S):
  p=N[n];tan=unit(T[n]);norm_=norm(tan);dec=DECL.get(n,[])
  for j,th in enumerate(dec):
   s=noise(n+th);h=noise(th+n);sign=(-1 if j%2==0 else 1)
   le=(16+31*s+min(12,len(dec))*.85)
   theta=unit(sign*norm_*(.65+.5*s)+tan*(.2+.85*h));q=p+le*theta
   d=q-.34*le*theta+.04*le*norm_;c=p+.45*le*tan+.07*le*norm_*sign
   color=col(C[n],fg,.10+.16*h) if light else col(C[n],'#f4ecd6',.14+.38*h);svg.append(svgpath(ck(p,c,d,q),'none',color,1.15+1.75*h,.96,n+' contains '+th));svg.append(circ(q,1.25+h*1.10,color,.97))
 # Nodes including endpoint circles, each grounded in a module.
 for n in sorted(S,key=lambda x:x in chain):
  p=N[n];r=2.5+.32*min(5,math.sqrt(len(DECL.get(n,[]))))+(.4 if n in chain else 0)
  if n in (root,pot):r=6
  svg.append(circ(p,r+.7,bg,.9));svg.append(circ(p,r,C[n],.98,n));svg.append(circ(p-vec(.2,.31)*r,r*.34,white,.72))
 # Use color for concise labels and keep gutters quiet. No secondary headings or subtitle.
 title='SUPERSONIC FRACTURE';svg.append(f'<text x="{W/2}" y="93" text-anchor="middle" fill="{fg}" font-family="Helvetica,Arial,Liberation Sans,sans-serif" font-size="44" font-weight="600" letter-spacing="1.4">{title}</text>')
 if geometry=='arbor':
  specs=[('Atomistic.Potential','Atomistic scale',825,True),('Range.Interval','Macroscopic scale',176,False),('Range.Bp4.Box','Interval certificates',893,False),('Range.Resolvent','Resolvent theory',350,True),('Period.SignWindow','Admissibility',940,True),('Period.FixedPt','Fixed-point theory',485,True),('Range.Contract','Contraction theory',210,True)]
 elif geometry=='corolla':
  specs=[('Range.Interval','Macroscopic scale',163,False),('Atomistic.Potential','Atomistic scale',734,True),('Range.Bp4.Box','Interval certificates',340,False),('Range.Resolvent','Resolvent theory',890,True),('Period.SignWindow','Admissibility',967,False),('Period.FixedPt','Fixed-point theory',1070,True),('Range.Contract','Contraction theory',1220,False)]
 else:
  specs=[('Range.Interval','Macroscopic scale',180,False),('Atomistic.Potential','Atomistic scale',685,True),('Range.Bp4.Box','Interval certificates',460,True),('Range.Resolvent','Resolvent theory',927,True),('Period.SignWindow','Admissibility',860,False),('Period.FixedPt','Fixed-point theory',1100,True),('Range.Contract','Contraction theory',1188,False)]
 for n,label,y,left in specs:
  n=P+n;a=N[n];x=68 if left else W-68;edge=vec((220 if left else W-220),y+9);c1=a+vec((edge[0]-a[0])*.51,0);c2=edge-vec((edge[0]-a[0])*.23,0);color=white if n in (root,pot) else col(C[n],fg,.18)
  svg.append(svgpath(ck(a,c1,c2,edge),'none',color,.95,.66));svg.append(circ(edge,1.8,color,.81))
  svg.append(f'<text x="{x}" y="{y}" text-anchor="{"start" if left else "end"}" fill="{color}" font-family="Helvetica,Arial,Liberation Sans,sans-serif" font-size="18" font-weight="500">{label}</text>')
 for n in (root,pot):
  a=N[n];svg.append(f'<circle cx="{a[0]:.1f}" cy="{a[1]:.1f}" r="11" fill="none" stroke="{white}" stroke-width="1.2"/>')
 svg.append('</svg>');(HERE/(name+'.svg')).write_text(''.join(svg))
for n in ('arbor','corolla','nautilus'):
 for theme in ('noctilux','prism'):portrait(n,theme)
