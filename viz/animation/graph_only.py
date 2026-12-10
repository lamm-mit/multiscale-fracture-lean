#!/usr/bin/env python3
"""Render a clean, full-atlas progressive animation with no inset or caption panel."""
import argparse, subprocess, tempfile, sys
from pathlib import Path
import xml.etree.ElementTree as ET
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--svg",type=Path,required=True);p.add_argument("--imports",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True);p.add_argument("--target",default="LatticeFracture.Range.Interval")
    p.add_argument("--potential",default="LatticeFracture.Atomistic.Potential")
    p.add_argument("--format",choices=["portrait","landscape","native"],default="portrait")
    p.add_argument("--width",type=int,default=1080);p.add_argument("--duration",type=float,default=30);p.add_argument("--fps",type=int,default=24)
    p.add_argument("--validate-only",action="store_true");a=p.parse_args()
    vw,vh=map(float,ET.parse(a.svg).getroot().get("viewBox").split()[2:]);W=a.width//2*2
    H=round(W*({"portrait":1.25,"landscape":9/16,"native":vh/vw}[a.format])/2)*2
    w=min(W,int(H*vw/vh)//2*2)
    pth=Path(__file__).with_name("build_proof.py")
    with tempfile.TemporaryDirectory() as t:
        master=Path(t)/"graph-master.mp4"
        art=ET.parse(a.svg); ET.register_namespace("","http://www.w3.org/2000/svg")
        for e in art.getroot():
            if e.get("id")=="artwork-title":e.set("opacity","0")
        clean=Path(t)/"titleless.svg";art.write(clean,encoding="utf-8",xml_declaration=True)
        cmd=[sys.executable,str(pth),"--svg",str(clean),"--imports",str(a.imports),"--target",a.target,"--potential",a.potential,"--out",str(master),"--width",str(w),"--duration",str(a.duration),"--fps",str(a.fps)]
        if a.validate_only:
            subprocess.run(cmd+["--validate-only"],check=True);return
        subprocess.run(cmd,check=True)
        a.out.parent.mkdir(parents=True,exist_ok=True)
        subprocess.run(["ffmpeg","-v","error","-y","-i",str(master),"-vf",f"scale={W}:{H}:force_original_aspect_ratio=decrease:force_divisible_by=2,pad={W}:{H}:(ow-iw)/2:(oh-ih)/2:black,setsar=1","-an","-c:v","libx264","-pix_fmt","yuv420p","-preset","fast","-crf","18","-movflags","+faststart",str(a.out)],check=True)
if __name__=="__main__":main()
