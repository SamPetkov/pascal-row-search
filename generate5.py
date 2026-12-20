from pathlib import Path
import json

intro="""import Mathlib

/-! A five-coordinate dominance tree on [0,5)^5. -/
namespace FiveDigits
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
inductive Plan where
  | leaf (n : Nat)
  | ask (k : Nat) (y n : Plan)

open Plan

def run (x : Nat) : Plan → Nat
  | leaf z => z
  | ask k y n =>
    if (k%5 ≤ x%5 ∧ k/5%5 ≤ x/5%5 ∧ k/25%5 ≤ x/25%5 ∧
        k/125%5 ≤ x/125%5 ∧ k/625 ≤ x/625) then run x y else run x n

def depth : Plan → Nat
  | leaf _ => 0
  | ask _ y n => 1 + max (depth y) (depth n)

"""

def module():
    lines=[intro]
    def emit(t,left):
        if type(t)==int:
            return f"(leaf {t})"
        k,y,n=t
        assert left>0 and 0<=k<3125
        a,b=emit(y,left-1),emit(n,left-1)
        s=f"(ask {k} {a} {b})"
        if left%4:return s
        node=f"p{len(lines)}"
        lines.append(f"def {node} : Plan := {s}\n")
        return node
    tree=emit(json.loads(Path("tree-3125.json").read_text()),12)
    lines.append(f"""
def tree : Plan := {tree}

theorem depth_ok : depth tree = 12 := by decide +kernel

def check (x : Nat) : Bool := run x tree == x

def row (x : Nat) : Bool := (List.range 125).all fun i => check (125*x+i)
""")
    for i in range(25):
        lines.append(f"theorem ok{i} : row {i} = true := by decide +kernel\n")
    lines.append("""
theorem all_rows (x : Nat) (hx : x < 3125) : run x tree = x := by
  have hh : ∀ i : Nat, i < 25 → row i = true := by
    intro i hi
    interval_cases i
""")
    for i in range(25):
        lines.append(f"    · exact ok{i}\n")
    lines.append("""  have h := hh (x / 125) (by omega)
  rw [row, List.all_eq_true] at h
  have ht := h (x % 125) (by simp only [List.mem_range]; omega)
  rw [Nat.div_add_mod] at ht
  exact of_decide_eq_true (by simpa [check] using ht)

#print axioms depth_ok
#print axioms all_rows
end FiveDigits
""")
    return "".join(lines).replace('exact of_decide_eq_true (by simpa [check] using ht)','simpa [check] using ht')

if __name__=="__main__":
    path=Path("FiveDigits.lean")
    if path.exists():assert path.read_text(encoding="utf-8")==module()
    else:path.write_bytes(module().encode("utf-8"))
