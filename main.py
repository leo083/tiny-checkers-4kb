import json,os,sys
from urllib.request import*
U=os.getenv("MAKEFUN_ENV_URL")
def P(p,b):
 r=Request(U+p,json.dumps(b).encode(),{"content-type":"application/json"})
 try:return json.load(urlopen(r))
 except Exception:sys.exit(p)
SN=["abcdefgh"[(i%4)*2+(i//4)%2]+str(i//4+1) for i in range(32)]
NB=[];JM=[];PM=[];PK=[]
DS=(((0,1),(2,3)),((0,1,2,3),(0,1,2,3)))
AV=[0,0,2,4,7,11,16,0]
BR=[0,0,8,0,4,0,8,0]
for s in range(32):
 r=s//4;f=(s%4)*2+r%2;n=[];j=[]
 for dr,df in((1,-1),(1,1),(-1,-1),(-1,1)):
  a=r+dr;c=f+df
  if 0<=a<8 and 0<=c<8 and c%2==a%2:t=a*4+(c-a%2)//2
  else:t=-1
  n.append(t)
  if t>=0:
   a+=dr;c+=df
   if 0<=a<8 and 0<=c<8 and c%2==a%2:j.append((t,a*4+(c-a%2)//2))
   else:j.append((t,-1))
  else:j.append((-1,-1))
 NB.append(tuple(n));JM.append(tuple(j))
 PM.append(AV[r]+3*(2<=r<=5 and 2<=f<=5)-(f in(0,7))+BR[f]*(r==0))
 PK.append(3*(min(f,7-f)+min(r,7-r))-6)
PW=[-PM[31-s]for s in range(32)];PKW=[-x for x in PK]
def ev(b,w,k):
 m=p=0
 for x,v,T in((b&~k,100,PM),(w&~k,-100,PW),(b&k,130,PK),(w&k,-130,PKW)):
  while x:
   l=x&-x;s=l.bit_length()-1;x^=l;m+=v;p+=T[s]
 return m+p+m*(24-(b|w).bit_count())//96
def jm(b,w,k,sd,s,pa,cp,o):
 kg=(k>>s)&1
 ds=DS[kg][sd]
 oc=b|w;tm=(w,b)[sd];ex=False
 for d in ds:
  m,t=JM[s][d]
  if m>=0 and (tm>>m)&1 and t>=0 and not (oc>>t)&1:
   ex=True;bt=1<<s;tb=1<<t;mb=1<<m
   if sd==0:nb=(b^bt)|tb;nw=w^mb
   else:nw=(w^bt)|tb;nb=b^mb
   cr=(not kg) and t//4==7-7*sd
   nk=(k^bt)|tb if kg else (k|tb if cr else k)
   if cr:o.append((pa+(t,),cp|mb))
   else:jm(nb,nw,nk,sd,t,pa+(t,),cp|mb,o)
 if not ex and len(pa)>1:o.append((pa,cp))
def gn(b,w,k,sd):
 us=(b,w)[sd];o=[];p=us
 while p:
  l=p&-p;s=l.bit_length()-1;p^=l
  jm(b,w,k,sd,s,(s,),0,o)
 if o:return o
 oc=b|w;p=us
 while p:
  l=p&-p;s=l.bit_length()-1;p^=l
  ds=DS[(k>>s)&1][sd]
  for d in ds:
   t=NB[s][d]
   if t>=0 and not (oc>>t)&1:o.append(((s,t),0))
 return o
def ap(b,w,k,sd,mo):
 pa,cp=mo;s=pa[0];e=pa[-1];bt=1<<s;eb=1<<e
 if sd==0:nb=(b&~bt)|eb;nw=w&~cp
 else:nw=(w&~bt)|eb;nb=b&~cp
 nk=k&~bt
 if (k>>s)&1 or e//4==7-7*sd:nk|=eb
 return nb,nw,nk
TT={};ND=[0];BG=60000;KL=[0]*64
class A(Exception):pass
def sc(m,b,w,k,sd,pl):
 pa,cp=m;s=pa[0];e=pa[-1];v=0
 if cp:
  v+=1000;c=cp
  while c:
   l=c&-c;q=l.bit_length()-1;c^=l;v+=130 if (k>>q)&1 else 100
 if not (k>>s)&1 and e//4==7-7*sd:v+=100
 T=PK if(k>>s)&1 else PM
 v+=T[e]-T[s]if sd==0 else T[31-e]-T[31-s]
 if KL[pl]==pa:v+=200
 return -v
def sr(b,w,k,sd,dp,al,be,pl,qu):
 ND[0]+=1
 if ND[0]>BG:raise A
 if qu>=40:return 0
 ky=(b,w,k,sd);e=TT.get(ky)
 if e and e[0]>=dp:
  if e[2]==0:return e[1]
  if e[2]==1 and e[1]>=be:return e[1]
  if e[2]==2 and e[1]<=al:return e[1]
 mv=gn(b,w,k,sd)
 if not mv:return -20000+pl
 if dp<=0 and not mv[0][1]:
  return ev(b,w,k) if sd==0 else -ev(b,w,k)
 mv.sort(key=lambda m:sc(m,b,w,k,sd,pl))
 if e and e[3] in mv:
  mv.remove(e[3]);mv.insert(0,e[3])
 bs=-10**9;bm=None;fl=2
 for m in mv:
  nb,nw,nk=ap(b,w,k,sd,m)
  v=-sr(nb,nw,nk,1-sd,dp-1,-be,-al,pl+1,qu+1 if not m[1]else 0)
  if v>bs:bs=v;bm=m
  if bs>al:al=bs;fl=0
  if al>=be:KL[pl]=m[0]if not m[1]else 0;fl=1;break
 TT[ky]=(dp,bs,fl,bm)
 if len(TT)>150000:TT.clear()
 return bs
def rt(b,w,k,sd,qu):
 mv=gn(b,w,k,sd)
 if len(mv)==1:return mv[0]
 mv.sort(key=lambda m:sc(m,b,w,k,sd,0))
 bs=mv[0];ND[0]=0
 for d in range(2,10):
  try:
   al=-10**9;cu=None;om=list(mv)
   if bs in om:om.remove(bs);om.insert(0,bs)
   for m in om:
    nb,nw,nk=ap(b,w,k,sd,m)
    v=-sr(nb,nw,nk,1-sd,d-1,-10**9,-al,1,qu+1 if not m[1]else 0)
    if v>al:al=v;cu=m
   if cu is not None:bs=cu
  except A:break
 return bs
def ps(po):
 q=po.split();f=q[0];b=w=k=0
 for i,ch in enumerate(f):
  if ch in"bB":b|=1<<i
  if ch in"wW":w|=1<<i
  if ch in"BW":k|=1<<i
 return b,w,k,q[1]=="w",int(q[2])
while True:
 g=P("/game",{})
 if g["status"]=="done":break
 while g["status"]=="your_move":
  b,w,k,sd,qu=ps(g["position"])
  m=rt(b,w,k,sd,qu)
  mv="".join(SN[s] for s in m[0])
  if mv not in g["legal_moves"]:mv=g["legal_moves"][0]
  g=P("/move",{"game":g["game"],"move":mv})
 print(g["game"],g["outcome"])
print("done")
