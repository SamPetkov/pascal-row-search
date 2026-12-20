"""Exact depth-limited feasibility on translated five-dimensional downsets."""
from functools import lru_cache
import json
from pathlib import Path
N=3125
def ordinals(x):
    while x:
        v=x&-x
        yield v.bit_length()-1
        x^=v
m=[(1<<N)-1]
for r in [1,5,25,125,625]:
    prev=m
    m=[]
    for i in range(5):
        allowed=sum(1<<x for x in range(N) if x//r%5>=i)
        m.extend(v&allowed for v in prev)

@lru_cache(350000)
def solve(S,d):
    s=S.bit_count()
    if s==1:return -1
    if s>1<<d:return None
    if d==0:return None
    C=1<<(d-1)
    choices=[]
    for t in ordinals(S^1):
        a=S&m[t]
        z=a.bit_count()
        if s-C<=z<=C:choices.append((abs(s-2*z),t,z))
    for _,t,z in sorted(choices):
        a=S&m[t]
        l,r=(a>>t,S^a) if 2*z>=s else (S^a,a>>t)
        if solve(l,d-1)!=None and solve(r,d-1)!=None:return t
    return None

def build(S,d,offset):
    t=solve(S,d)
    assert t is not None
    if t<0:return offset
    a=S&m[t]
    return [offset+t,build(a>>t,d-1,offset+t),build(S^a,d-1,offset)]
S=(1<<N)-1
tree=build(S,12,0)
assert json.loads(Path("tree-3125.json").read_text())==tree
print("Reconstructed the five-digit tree.")
