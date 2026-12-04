import sys,json,os
from urllib.request import *
E=os.getenv("MAKEFUN_ENV_URL")
def ask(u,d):
 q=Request(E+u,json.dumps(d).encode(),{"content-type":"application/json"})
 try:return json.load(urlopen(q))
 except Exception:sys.exit(u)
SQ=["abcdefgh"[i%4*2+i//4%2]+str(i//4+1)for i in range(32)]
AD=[];JP=[];MP=[];KP=[]
DR=[[(0,1),(2,3)],[(0,1,2,3)]*2]
A1=[0,0,2,4,7,11,16,0]
B1=[0,0,8,0,4,0,8,0]
for s in range(0,32):
 r=s//4;c=s%4*2+r%2;a=[];j=[]
 for dr,dc in((1,-1),(1,1),(-1,-1),(-1,1)):
  x=r+dr;y=c+dc
  if 0<=x<8 and 0<=y<8 and y%2==x%2:m=x*4+y//2
  else:m=-1
  a.append(m)
  if m>=0:
   x+=dr;y+=dc
   if 0<=x<8 and 0<=y<8 and y%2==x%2:j.append((m,x*4+y//2))
   else:j.append((m,-1))
  else:j.append((-1,)*2)
 AD+=[tuple(a)];JP+=[tuple(j)]
 MP+=[A1[r]+3*(1<r<6 and 1<c<6)-(c%7==0)+B1[c]*(r==0)]
 KP+=[3*min(c,7-c)+3*min(r,7-r)-6]
MW=[-v for v in MP[::-1]]
KW=[-v for v in KP]
def val(B,W,K):
 p=m=0
 for x,v,Tb in((B&~K,100,MP),(W&~K,-100,MW),(B&K,130,KP),(W&K,-130,KW)):
  while x!=0:
   s=(x&-x).bit_length()-1;x&=x-1;m+=v;p+=Tb[s]
 return m+p+m*(24-(B|W).bit_count())//96
def jmp(B,W,K,sd,s,pa,cp,o):
 kg=K>>s&1
 ds=DR[kg][sd]
 oc=B|W;tm=(W,B)[sd];ex=False
 for d in ds[:]:
  m,t=JP[s][d]
  if-1<m and-1<t and(tm>>m)&1 and not(oc>>t)&1:
   ex=1;bt=1<<s;tb=1<<t;mb=1<<m
   nb,nw=((B^bt)|tb,W^mb)if sd==0 else(B^mb,(W^bt)|tb)
   cr=kg==0 and t//4==7-7*sd
   nk=(K^bt)|tb if kg else K|tb if cr else K
   if cr:o.append((pa+(t,),mb|cp))
   else:jmp(nb,nw,nk,sd,t,pa+(t,),cp|mb,o)
 if len(pa)>1 and not ex:o.append((pa,cp))
def gen(B,W,K,sd):
 us=(B,W)[sd];o=[];p=us
 while p!=0:
  s=(p&-p).bit_length()-1;p&=p-1
  jmp(B,W,K,sd,s,(s,),0,o)
 if len(o):return o
 oc=B|W;p=us
 while p!=0:
  s=(p&-p).bit_length()-1;p&=p-1
  ds=DR[K>>s&1][sd]
  for d in ds[:]:
   t=AD[s][d]
   if t>=0 and not(oc>>t)&1:o.append(((s,t),0))
 return list(o)
def apply(B,W,K,sd,mo):
 pa,cp=mo;s,e=pa[0],pa[-1];bt=1<<s;eb=1<<e
 nb,nw=((B&~bt)|eb,W&~cp)if sd==0 else(B&~cp,(W&~bt)|eb)
 nk=K&~bt
 if K>>s&1 or e//4==7-7*sd:nk|=eb
 return (nb,nw,nk)
H={};N=[0];LIM=60000;KIL=[0]*64
class Z(Exception):pass
def order(m,B,W,K,sd,pl):
 pa,cp=m;s,e=pa[0],pa[-1];v=0
 if cp!=0:
  c=cp;v+=1000
  while c!=0:
   q=(c&-c).bit_length()-1;c&=c-1;v+=130 if K>>q&1 else 100
 if not K>>s&1 and e//4==7-7*sd:v+=100
 Tb=KP if K>>s&1 else MP
 v+=Tb[e]-Tb[s]if sd==0 else Tb[31-e]-Tb[31-s]
 if KIL[pl]==pa:v+=200
 return 0-v
def search(B,W,K,sd,dp,al,be,pl,qu):
 N[0]+=1
 if N[0]>LIM:raise Z
 if qu>39:return 0
 ky=(B,W,K,sd);e=H.get(ky)
 if e is not None and e[0]>=dp:
  if e[2]<1:return e[1]
  if e[2]==1 and be<=e[1]:return e[1]
  if e[2]>1 and e[1]<=al:return e[1]
 mv=gen(B,W,K,sd)
 if len(mv)==0:return -20000+pl
 if dp<1 and mv[0][1]==0:
  return val(B,W,K)if sd==0 else -val(B,W,K)
 mv.sort(key=lambda m:order(m,B,W,K,sd,pl))
 if e is not None and e[3] in mv:
  mv.insert(0,mv.pop(mv.index(e[3])))
 bv=-10**9;bm=None;fl=2
 for m in mv[:]:
  nb,nw,nk=apply(B,W,K,sd,m)
  v=-search(nb,nw,nk,1-sd,dp-1,-be,-al,pl+1,qu+1 if not m[1]else 0)
  if v>bv:bm=m;bv=v
  if bv>al:fl=0;al=bv
  if al>=be:KIL[pl]=m[0]if not m[1]else 0;fl=1;break
 H[ky]=(dp,bv,fl,bm)
 if len(H)>150000:H.clear()
 return bv
def root(B,W,K,sd,qu):
 mv=gen(B,W,K,sd)
 if len(mv)<2:return mv[0]
 mv.sort(key=lambda m:order(m,B,W,K,sd,0))
 bv=mv[0];N[0]=0
 for d in range(2,9+1):
  try :
   om=list(mv);cu=None;al=-10**9
   if bv in om:om.remove(bv);om.insert(0,bv)
   for m in om[:]:
    nb,nw,nk=apply(B,W,K,sd,m)
    v=-search(nb,nw,nk,1-sd,d-1,-10**9,-al,1,qu+1 if not m[1]else 0)
    if v>al:cu=m;al=v
   if cu:bv=cu
  except Z:break
 return bv
def parse(po):
 q=po.split();f=q[0];B=W=K=0
 for i,ch in enumerate(f[:]):
  if ch in"bB":B|=1<<i
  if ch in"wW":W|=1<<i
  if ch in"BW":K|=1<<i
 return B,W,K,q[1]=="w",int(q[2])
while 1:
 g=ask("/game",{})
 if"done"==g["status"]:break
 while"your_move"==g["status"]:
  B,W,K,sd,qu=parse(g["position"])
  m=root(B,W,K,sd,qu)
  mv="".join(SQ[s] for s in m[0])
  if not mv in g["legal_moves"]:mv=g["legal_moves"][0]
  g=ask("/move",{"game":g["game"],"move":mv})
 print(g["game"], g["outcome"])
print('done')
