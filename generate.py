from pathlib import Path
import json

intro="""import Mathlib

/-! Explicit product-order decision trees. The point has digits (x,y).
    Lucas's theorem, and the general lower bounds, are external. -/
namespace PascalRows

inductive Plan where
  | leaf (x y : ℕ)
  | ask (i j : ℕ) (yes no : Plan)

open Plan

def run (x y : ℕ) : Plan → ℕ × ℕ
  | leaf u v => (u,v)
  | ask i j l r => if i ≤ x ∧ j ≤ y then run x y l else run x y r

def depth : Plan → ℕ
  | leaf _ _ => 0
  | ask _ _ l r => 1 + max (depth l) (depth r)

theorem scale (x y i j m : ℕ) (hm : 0 < m) :
    (i ≤ x / m ∧ j ≤ y / m) ↔ (i*m ≤ x ∧ j*m ≤ y) := by
  rw [Nat.le_div_iff_mul_le hm, Nat.le_div_iff_mul_le hm]

"""
def emit(p,node,indent):
    if isinstance(node,int):
        return f"(leaf {node%p} {node//p})"
    n,left,right=node
    pad="\n"+" "*indent
    return f"(ask {n%p} {n//p}"+pad+emit(p,left,indent+2)+pad+emit(p,right,indent+2)+")"

def module():
    code=intro
    for p,h in [(5,5),(11,7)]:
        tree=json.loads(Path(f"tree-{p}.json").read_text())
        code+=f"def tree{p} : Plan :=\n  "+emit(p,tree,4)+"\n\n"
        code+=f"""theorem verify{p} : depth tree{p} = {h} ∧
    ∀ x y : Fin {p}, run x.val y.val tree{p} = (x.val, y.val) := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 1600000 in
      decide +kernel

#print axioms verify{p}

"""
    return code+"#print axioms scale\nend PascalRows\n"
if __name__=="__main__":
    text=module()
    path=Path("PascalRows.lean")
    if path.exists():
        assert path.read_text(encoding="utf-8")==text
    else:
        path.write_bytes(text.encode("utf-8"))
