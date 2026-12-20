"""Exact adaptive binary search of Pascal rows modulo p. Tiny grids only."""
from itertools import product
from functools import lru_cache
from math import comb
from json import dumps
from pathlib import Path

def run(p,d):
    n=p**d
    pool=range(n)
    full=(1<<n)-1
    digits=[tuple(x//p**j%p for j in range(d)) for x in pool]
    masks=[sum(1<<x for x in pool if all(i<=j for i,j in zip(digits[t],digits[x]))) for t in pool]
    assert all(masks[t] == sum(1<<x for x in pool if comb(x,t)%p) for t in pool)
    @lru_cache(None)
    def plan(S,k):
        size=S.bit_count()
        if size==1:
            return S.bit_length()-1
        if size>2**k:
            return None
        cand={}
        for i,m in enumerate(masks[1:],1):
            yes=m&S
            no=S^yes
            if not (yes and no):continue
            large=max(yes.bit_count(),no.bit_count())
            if large<=2**(k-1):
                cand.setdefault(min(yes,no),(large,i,yes,no))
        for _,i,yes,no in sorted(cand.values()):
            y=plan(yes,k-1)
            if y is None:continue
            z=plan(no,k-1)
            if z is not None:return [i,y,z]
        return None
    budget=d*(p-1).bit_length()
    for k in range((n-1).bit_length(),budget+1):
        tree=plan(full,k)
        if tree is not None:
            for x in pool:
                node=tree
                while isinstance(node,list):
                    i,y,z=node
                    node=y if comb(x,i)%p else z
                assert node==x
            print(f"p={p} digits={d} rows={n} lower={(n-1).bit_length()} optimum={k} separate={budget}",flush=True)
            return tree
    raise AssertionError
if __name__=="__main__":
    for p,d in [(3,k) for k in range(1,6)]+[(5,2),(5,3),(7,2),(11,2)]:
        tree=run(p,d)
        if p in [5,11] and d==2:
            file=Path(f"tree-{p}.json")
            data=dumps(tree,separators=(',',':'))+"\n"
            if file.exists():
                assert file.read_text(encoding="utf-8")==data
            else:
                file.write_bytes(data.encode("utf-8"))
