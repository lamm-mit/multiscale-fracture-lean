"""Box of the bound system from the PROVED numbers of a piece end.
usage: provedbox.py tag End out.json   (End = Above | Below; needs coef, rest, conv, end json files)"""
import json, sys
from fractions import Fraction as Fr
tag, End, out = sys.argv[1:4]
P = json.load(open(f"piece{tag}.json"))["exact"]; C = json.load(open(f"coef{tag}{End}.json"))
R = json.load(open(f"rest{tag}.json")); V = json.load(open(f"conv{tag}.json")); T = json.load(open(f"end{tag}{End}.json"))
f = lambda s: float(Fr(s))
iv = lambda e: [e[0]-e[1], e[0]+e[1]]
bl, bu = f(P["bl"]), f(P["bu"])
hu = (1-bl)*(f(P["beu"])/(3+f(P["beu"])))/(1-0.158)/2.592
Au = C["eA"][0]+C["eA"][1]; ou = f(P["oB"]); ms = (1-f(P["oc"][0]))/f(P["oA"])
aM = C["eal"][0]+C["eal"][1]
B = dict(Ah=iv(C["eAh"]), Ch=iv(C["eCh"]), Gm=iv(C["eGm"]), Ev=iv(C["eEv"]), Mv=iv(C["eMv"]),
         sm=R["sm"], smu=R["smu"], am=R["am"], amu=R["amu"],
         rx=hu*T["Wu"]*(1+Au/6+ou*ms), rv=hu*(aM+1)/6*T["Wu"],
         emn=T["emn"], emx=T["emx"], e1=T["e1"], rq=0.0, w1=1.0302, cc=[f(P["cc"]), f(P["cc"])],
         mF=T["mF"], mC=2*bu+2+0.05, H0p=[f(P["tl"]), f(P["tu"])], tF=T["tF"],
         cF1=0.75/3.5*0.1718, cF2=0.75*0.0302/3.5*0.1718, cC1=V["c1"]*T["tF"], cC2=V["c2"]*T["tF"], b=[bl, bu])
json.dump(B, open(out, "w"), indent=1)
