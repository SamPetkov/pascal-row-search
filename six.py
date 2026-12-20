from itertools import product,combinations_with_replacement
from math import prod
from collections import Counter

def volume(H):
    # Each tuple is one coordinate's history of thresholds.
    j=len(H[0])
    return sum((-1)**mask.bit_count()*prod(5-max([0]+[col[i] for i in range(j) if mask>>i&1]) for col in H) for mask in range(1<<j))

def children(H):
    v=volume(H)
    cap=2**(13-len(H[0]))
    options=[]
    for col,n in sorted(Counter(H).items()):
        options.append([tuple(col+(a,) for a in c) for c in combinations_with_replacement(range(5),n)])
    for parts in product(*options):
        K=sum(parts,())
        w=volume(K)
        if max(w,v-w)<=cap:
            yield K

def show(H):
    return '/'.join(''.join(map(str,row)) for row in zip(*H)) or '-'

def main():
    level=[((),)*6]
    for j in range(4):
        nxt=[]
        for H in level:
            kids=list(children(H))
            print(j,show(H),volume(H),len(kids),*[show(K).split('/')[-1] for K in kids])
            nxt.extend(kids)
        level=nxt
    assert not level

if __name__=="__main__":
    main()
