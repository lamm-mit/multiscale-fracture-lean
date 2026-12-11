#!/usr/bin/env python3
"""Render actual 3D graph curves with camera orbit/perspective, depth order,
directional lighting and dependency-before-dependent construction. No fake paths.
"""
import argparse,collections,math,json,bisect,subprocess,time
from pathlib import Path
import numpy as np
from PIL import Image,ImageDraw,ImageFont,ImageFilter,ImageChops
def rgb(s):return np.array(tuple(bytes.fromhex(s.lstrip("#"))),dtype=float)
def ease(x):x=max(0.,min(1.,x));return x*x*(3-2*x)
def font(sz,bold=False):
 try:return ImageFont.truetype("/usr/share/fonts/truetype/liberation/LiberationSans-"+("Bold" if bold else "Regular")+".ttf",sz)
 except OSError:return ImageFont.truetype("DejaVuSans.ttf",sz)
def mix(a,b,t):return a*(1-t)+b*t
class Atlas:
 def __init__(self,d,w,h,ss=1.18,labels=True):
  self.d=d;self.w=w;self.h=h;self.W=int(w*ss)//2*2;self.H=int(h*ss)//2*2;self.ss=self.W/w;self.labels=labels
  self.mods=d["modules"];self.nid={m["id"]:i for i,m in enumerate(self.mods)}
  self.pos=np.array([m["pos"] for m in self.mods]);self.mstage=np.array([m["stage"] for m in self.mods]);self.mrad=np.array([m.get("radius",.025) for m in self.mods]);self.mc=np.array([rgb(m["color"]) for m in self.mods])
  self.paths=d["imports"]+d["memberships"];self.isimport=np.array([True]*len(d["imports"])+[False]*len(d["memberships"]));self.sp=np.array([p.get("spine",False) for p in self.paths]);self.adm=np.array([p.get("administrative",False) for p in self.paths]);self.stage=np.array([p["stage"] for p in self.paths]);self.c=np.array([rgb(p["color"]) for p in self.paths]);self.width=np.array([p["width"] for p in self.paths]);self.op=np.array([p.get("opacity",1) for p in self.paths])
  self.k=max(len(p["points"]) for p in self.paths);self.lens=np.array([len(p["points"]) for p in self.paths])
  self.P=np.array([p["points"]+[p["points"][-1]]*(self.k-len(p["points"])) for p in self.paths],dtype=float)
  self.avg=np.array([np.mean(p["points"],axis=0) for p in self.paths]);self.ends=np.array([p["points"][-1] for p in self.paths])
  self.L=d["max_stage"]+1;self.weights=np.array([.42+.105*np.sqrt(np.sum((self.stage==i)&self.isimport))+.063*np.sqrt(np.sum((self.stage==i)&~self.isimport)) for i in range(self.L)])
  self.bg=tuple(map(int,rgb(d["background"])));self.white=np.array([255,249,232],float)
  self.Font=font(round((19 if w>=h else 15.5)*self.ss*w/(1600 if w>=h else 1080)));self.FontLarge=font(round(21*self.ss*w/1600))
  # Use a fixed global framing: labels remain in the margins at all angles.
  q=self.P.reshape(-1,3);ry=np.max(abs(q[:,1]));rx=np.max(np.linalg.norm(q[:,[0,2]],axis=1))
  self.camdist=max(24,4.8*rx);vh=self.H*.86/(2*ry+.9)
  # Label-safe central width. Exact camera perspective handled below.
  vw=self.W*((.60 if w>=h else .70) if labels else .92)/(2*rx+.55)
  self.scale=min(vh,vw)
 def camera(self,theta,tilt):
  c,s=math.cos(theta),math.sin(theta);ct,st=math.cos(tilt),math.sin(tilt)
  return np.array([[c,0,-s],[-st*s,ct,-st*c],[ct*s,st,ct*c]])
 def project(self,p,R):
  q=p@R.T;pers=self.camdist/(self.camdist-q[...,2]);out=q[...,:2]*pers[...,None]*self.scale
  out[...,0]+=self.W*.5;out[...,1]=self.H*.50-out[...,1]
  return out,q[...,2],pers
 def image(self,t,dur,force_stage=None):
  elapsed=max(0,t);hold=6.;onset=.3;bounds=np.r_[onset,onset+np.cumsum(self.weights/self.weights.sum()*(dur-hold-onset))]
  if force_stage is not None:z=force_stage;u=1.
  elif t>=bounds[-1]:z=self.L;u=1.
  elif t<onset:z=0;u=0.
  else:z=max(0,min(self.L-1,bisect.bisect_right(bounds,t)-1));u=(t-bounds[z])/(bounds[z+1]-bounds[z])
  edgep=ease(u/.65);branchp=ease((u-.65)/.33)
  has_import=np.any((self.stage==z)&self.isimport);node_active=(self.mstage<z)|((self.mstage==z)&(u>=.65 or not has_import))
  if not has_import and z<self.L:branchp=ease(u/.96)
  active=np.where((self.stage<z)|((self.stage==z)&((self.isimport&(edgep>0))|(~self.isimport&(branchp>0)))))[0]
  # Progressively orbit through a complete revolution; the final view keeps
  # turning after the umbrella has assembled. This is a true 3D camera.
  theta=-.22+2*math.pi*(t/dur);tilt=.13+.11*math.sin(theta+.8);R=self.camera(theta,tilt)
  qp,dep,pers=self.project(self.P[active],R);ap,az,asc=self.project(self.avg[active],R);npix,nz,nps=self.project(self.pos,R)
  qp=np.round(qp).astype(np.int32);npix=np.round(npix).astype(np.int32)
  # Depth attenuation, opacity and width modulation emulate round luminous
  # filaments. Far curves are painted before near ones with actual depth.
  dc=az/max(1,np.max(np.abs(az))) if len(az) else az
  bright=np.clip(.86+.20*dc,.54,1.0)
  path_op=np.where(self.adm[active],np.minimum(self.op[active],.32),np.maximum(self.op[active],.87))
  colors=np.clip(self.c[active]*bright[:,None]*path_op[:,None],0,255).astype(np.uint8)
  width=np.maximum(np.where(self.adm[active],1,2),np.round(self.width[active]*self.scale*asc*1.42)).astype(int)
  im=Image.new("RGB",(self.W,self.H),self.bg);g=ImageDraw.Draw(im)
  # Quiet optical halos around the real spine and current construction tips.
  halo=Image.new("RGB",(self.W,self.H));gd=ImageDraw.Draw(halo)
  tips=[]
  for j in np.argsort(az):
   k=active[j];ln=self.lens[k];f=1. if self.stage[k]<z else (edgep if self.isimport[k] else branchp)
   if f<.003:continue
   m=min(ln,max(2,1+int(f*(ln-1))));ps=qp[j,:m].reshape(-1).tolist()
   col=tuple(map(int,colors[j]));w=int(width[j]);sp=self.sp[k]
   if sp:
    # Soft sheath and a central bright ridge follow the same true geometry.
    gd.line(ps,fill=tuple(map(int,self.c[k]*.20)),width=max(4,3*w),joint="curve")
    g.line(ps,fill=tuple(map(int,mix(colors[j],self.white,.40))),width=w+1,joint="curve")
    g.line(ps,fill=tuple(map(int,mix(colors[j],self.white,.83))),width=max(1,round(w*.34)),joint="curve")
   elif self.adm[k]:
    g.line(ps,fill=col,width=w,joint="curve")
   else:
    # Tapered distal ends enhance the branching anatomy without adding edges.
    if w>=3 and m>=7:
     cut=max(3,int(.69*m));g.line(ps[:cut*2],fill=col,width=w,joint="curve");g.line(ps[(cut-1)*2:],fill=tuple(map(int,mix(colors[j],self.white,.09))),width=max(1,w-1),joint="curve")
    else:g.line(ps,fill=col,width=w,joint="curve")
   if self.stage[k]==z and f<.99 and f>.05 and not self.adm[k]:
    tips.append((qp[j,m-1],col,sp))
   elif not self.isimport[k] and f>=.98:
    x,y=qp[j,ln-1]; rr=max(1,round(.016*self.scale*asc[j]))
    g.ellipse((x-rr,y-rr,x+rr,y+rr),fill=col)
  # True module sites are drawn by depth, not decorative synthetic particles.
  for i in sorted(np.flatnonzero(node_active),key=lambda i:nz[i]):
   x,y=npix[i];r=max(1.7,self.mrad[i]*self.scale*nps[i]);col=tuple(map(int,self.mc[i]*np.clip(.83+.035*nz[i],.50,1)))
   if self.mods[i]["spine"]:
    gd.ellipse((x-2.4*r,y-2.4*r,x+2.4*r,y+2.4*r),fill=tuple(map(int,self.mc[i]*.24)))
    g.ellipse((x-r*1.13,y-r*1.13,x+r*1.13,y+r*1.13),fill=self.bg,outline=col,width=max(1,round(r*.38)))
    g.ellipse((x-r*.65,y-r*.65,x+r*.65,y+r*.65),fill=tuple(map(int,mix(self.mc[i],self.white,.4))))
   else:
    g.ellipse((x-r,y-r,x+r,y+r),fill=col)
  for (x,y),col,sp in tips:
   r=(3.0 if sp else 1.6)*self.ss;g.ellipse((x-r,y-r,x+r,y+r),fill=tuple(map(int,mix(np.array(col),self.white,.58))))
   rr=r*3;gd.ellipse((x-rr,y-rr,x+rr,y+rr),fill=tuple(map(int,np.array(col)*.64)))
  im=ImageChops.add(im,halo.filter(ImageFilter.GaussianBlur(max(2,round(4*self.ss)))))
  if self.labels:
   gd=ImageDraw.Draw(im);left=[];right=[]
   for lab in self.d["labels"]:
    i=self.nid[lab["module"]]
    if not node_active[i]:continue
    row=(float(npix[i,1]),float(npix[i,0]),lab)
    (left if lab.get("side")=="left" else right).append(row)
   edge=self.W*(.199 if self.w>=self.h else .198);pad=self.W*.025;step=max(24,self.Font.size*1.65);top=self.H*.055;bottom=self.H*.945
   for l,sign in ((left,1),(right,-1)):
    l.sort(key=lambda q:-self.pos[self.nid[q[2]["module"]],1]);yys=[]
    for yy,xx,lab in l:yys.append(max(top if not yys else yys[-1]+step,yy))
    if yys and yys[-1]>bottom:
     shift=yys[-1]-bottom;yys=[y-shift for y in yys]
     if yys[0]<top:yys=list(np.linspace(top,bottom,len(yys)))
    for (yy,xx,lab),y in zip(l,yys):
     col=rgb(lab["color"]);c=tuple(map(int,mix(col,self.white,.22)));lead=tuple(map(int,col*.37))
     a=edge if sign==1 else self.W-edge;endpoint=(a,y);x0=pad if sign==1 else self.W-pad
     # Leader path is a callout, not a proof edge. Text stays strictly outside
     # the graph field and never intersects a line from any label.
     gd.line([(xx,yy),(a+(20*self.ss if sign==1 else -20*self.ss),y),endpoint],fill=lead,width=max(1,round(self.ss)))
     r=max(1,1.6*self.ss);gd.ellipse((a-r,y-r,a+r,y+r),fill=c)
     ff=self.Font
     if gd.textlength(lab["text"],font=ff)>edge-pad-8*self.ss:ff=font(max(10,round(ff.size*.83)))
     gd.text((x0,y),lab["text"],font=ff,fill=c,anchor="lm" if sign==1 else "rm")
  return im.resize((self.w,self.h),Image.Resampling.LANCZOS)
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument("--data",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--width",type=int,default=1600);p.add_argument("--height",type=int,default=900);p.add_argument("--duration",type=float,default=36);p.add_argument("--fps",type=int,default=24);p.add_argument("--supersample",type=float,default=1.18);p.add_argument("--no-labels",action="store_true");p.add_argument("--stills",action="store_true");a=p.parse_args();assert a.duration>7
 d=json.loads(a.data.read_text());g=Atlas(d,a.width,a.height,a.supersample,not a.no_labels);a.out.parent.mkdir(parents=True,exist_ok=True)
 if a.stills:
  for i,theta in enumerate((.05,.25,.50,.75,.97)):g.image(a.duration*theta,a.duration,g.L).save(a.out.with_name(a.out.stem+"-"+str(i)+".png"))
  return
 ff=["ffmpeg","-v","error","-y","-f","rawvideo","-pix_fmt","rgb24","-s",f"{a.width}x{a.height}","-r",str(a.fps),"-i","-","-an","-c:v","libx264","-threads","3","-preset","fast","-crf","17","-pix_fmt","yuv420p","-movflags","+faststart",str(a.out)]
 proc=subprocess.Popen(ff,stdin=subprocess.PIPE);tic=time.monotonic()
 try:
  for i in range(round(a.duration*a.fps)):
   im=g.image(i/a.fps,a.duration);proc.stdin.write(im.tobytes())
   if i%(a.fps*4)==0:print(f"{i/a.fps:.0f}/{a.duration:g}s, {time.monotonic()-tic:.1f}s elapsed",flush=True)
 finally:proc.stdin.close()
 if proc.wait():raise RuntimeError("ffmpeg failed")
 print(a.out,flush=True)
if __name__=="__main__":main()
