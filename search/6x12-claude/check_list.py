"""Control: are the ends of the given closed tours in the list?   Usage: python3 check_list.py ends.bin tours.txt"""
import sys
T=[l.split() for l in open(sys.argv[2]) if l.strip()]
T=[[list(map(int,r)) for r in T[i:i+6]] for i in range(0,len(T),6)]
def block(t,right):
    c=[t[r][x] for x in range(12) for r in range(6)]
    if right:c=c[::-1]
    p={k:i for i,k in enumerate(c)};b=[0]*30
    for v in range(18):
        for k in(c[v],c[v]%72+1,(c[v]-2)%72+1): b[p[k]]=k
    return bytes(b)
def explained(b):   # would columns 4,5 make 219 impossible (rule in list_ends.cpp)?
    for c in(3,4):
        s=sum(b[c*6:c*6+6]);h=b[c*6:c*6+6].count(0);r=219-s
        if (h==0 and r) or (h and not h*(h+1)//2<=r<=h*(145-h)//2): return True
    return False
want={block(t,z):(i,z) for i,t in enumerate(T) for z in(0,1)}
d=open(sys.argv[1],'rb').read();S=set()
if len(d)!=30*16937582 or not T:sys.exit('the list of ends or the file of tours is not complete')
for i in range(0,len(d),30):
    x=d[i:i+30]
    if x in want:S.add(x)
print('blocks',len(want),'found',len(S))
m=[b for b in want if b not in S];good=all(map(explained,m)) and not any(map(explained,S))
print('missing',len(m),'exactly those excluded by columns 4/5:',good)
sys.exit(0 if good else 1)
