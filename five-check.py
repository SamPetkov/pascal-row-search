"""Replay each leaf on its Pascal row without a digit reduction."""
from pathlib import Path
from math import comb
from collections import Counter
import json

tree=json.loads(Path("tree-3125.json").read_text())
hist=Counter()
for n in range(3125):
    node=tree
    depth=0
    while isinstance(node,list):
        k,yes,no=node
        assert type(k)==int and 0<=k<3125
        node=yes if comb(n,k)%5 else no
        depth+=1
    assert node==n
    hist[depth]+=1
print("Depth histogram:",sorted(hist.items()))
assert max(hist)==12
