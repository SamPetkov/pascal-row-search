import Mathlib
import PascalRows
import FiveDigits

/-!
# Ancillary Statistics of the Supplied Decision Trees

Independent Lean kernel checks of the ancillary facts reported in the manuscript
for the supplied certificates `FiveDigits.tree`, `PascalRows.tree5`, and
`PascalRows.tree11`:

1. Exact leaf depth histogram of `FiveDigits.tree`:
   1 leaf at depth 10, 968 at depth 11, 2156 at depth 12, 0 at every other
   depth, and 3125 leaves in total.
2. Root and branch test thresholds of `FiveDigits.tree` (reading base-5
   thresholds low digit first):
   - root column `k = 31`, thresholds `(1, 1, 1, 0, 0)` (first three digits
     positive), with 1600 leaves and depth 11 on the yes branch and 1525 leaves
     on the no branch;
   - no-branch second question `k = 126`, thresholds `(1, 0, 0, 1, 0)` (first
     and fourth digits positive), matching the manuscript;
   - subsequent thresholds along the yes/no branches (`33`, `128`, `750`,
     `1000`, `10`, `1250`).
3. Root threshold and branch split of `PascalRows.tree11` (`(5, 1)`, column
   `5 + 11 * 1 = 16`, 60 leaves on the yes branch, 61 on the no branch, 121
   leaves total) and `PascalRows.tree5` (`(2, 1)`, column `7`, no branch
   `(0, 2)`, no-no branch `(2, 0)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TreeStatistics

/-! ## Structurally recursive counting and inspection helpers for `FiveDigits.Plan` -/

/-- Pointwise addition of depth histograms (padded with zeros). -/
def addHist : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: ys => Nat.add x y :: addHist xs ys

/-- Leaf depth histogram of a `FiveDigits.Plan`: entry `d` counts leaves at depth `d`. -/
def depthHist : FiveDigits.Plan → List Nat
  | .leaf _ => [1]
  | .ask _ y n => 0 :: addHist (depthHist y) (depthHist n)

/-- Entry `d` of a histogram list, defaulting to `0` past the end. -/
def histGet : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, d =>
    match d with
    | 0 => x
    | d + 1 => histGet xs d

/-- Sum of entries of a histogram list. -/
def histSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + histSum xs

/-- Total number of leaves in a `FiveDigits.Plan`. -/
def leaves : FiveDigits.Plan → Nat
  | .leaf _ => 1
  | .ask _ y n => leaves y + leaves n

/-- Number of leaves at exact depth `d` in a `FiveDigits.Plan`. -/
def leavesAtDepth : FiveDigits.Plan → Nat → Nat
  | .leaf _, d =>
    match d with
    | 0 => 1
    | _ + 1 => 0
  | .ask _ y n, d =>
    match d with
    | 0 => 0
    | d + 1 => leavesAtDepth y d + leavesAtDepth n d

/-- Base-5 threshold digits of a column index `k`, low digit first `(a₀, a₁, a₂, a₃, a₄)`. -/
def digits5 (k : Nat) : Nat × Nat × Nat × Nat × Nat :=
  (k % 5, k / 5 % 5, k / 25 % 5, k / 125 % 5, k / 625)

/-- Column index queried at the root of a `FiveDigits.Plan`. -/
def rootQuery : FiveDigits.Plan → Option Nat
  | .leaf _ => none
  | .ask k _ _ => some k

/-- Follow a path of answers (`true` = yes, `false` = no) from the root. -/
def follow : List Bool → FiveDigits.Plan → FiveDigits.Plan
  | [], t => t
  | b :: bs, t =>
    match t with
    | .leaf z => .leaf z
    | .ask _ y n =>
      match b with
      | true => follow bs y
      | false => follow bs n

/-- Column index queried after following `path`. -/
def queryAt (path : List Bool) (t : FiveDigits.Plan) : Option Nat :=
  rootQuery (follow path t)

/-- Base-5 threshold tuple (low digit first) queried after following `path`. -/
def thresholdAt (path : List Bool) (t : FiveDigits.Plan) :
    Option (Nat × Nat × Nat × Nat × Nat) :=
  (queryAt path t).map digits5

/-- Dominance test predicate used by `FiveDigits.run` for column `k` and row `x`. -/
def passes5 (k x : Nat) : Prop :=
  k % 5 ≤ x % 5 ∧ k / 5 % 5 ≤ x / 5 % 5 ∧ k / 25 % 5 ≤ x / 25 % 5 ∧
  k / 125 % 5 ≤ x / 125 % 5 ∧ k / 625 ≤ x / 625

/-! ## General structural lemmas relating `depthHist`, `leavesAtDepth`, and `leaves` -/

theorem histGet_addHist (xs ys : List Nat) (d : Nat) :
    histGet (addHist xs ys) d = histGet xs d + histGet ys d := by
  induction xs generalizing ys d with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (Nat.add_zero _).symm
    | cons y ys =>
      cases d with
      | zero => rfl
      | succ d => exact ih ys d

#print axioms histGet_addHist

theorem histGet_depthHist (t : FiveDigits.Plan) (d : Nat) :
    histGet (depthHist t) d = leavesAtDepth t d := by
  induction t generalizing d with
  | leaf _ =>
    cases d with
    | zero => rfl
    | succ _ => rfl
  | ask _ y n ihy ihn =>
    cases d with
    | zero => rfl
    | succ d =>
      change histGet (addHist (depthHist y) (depthHist n)) d =
        leavesAtDepth y d + leavesAtDepth n d
      rw [histGet_addHist, ihy, ihn]

#print axioms histGet_depthHist

theorem histSum_addHist (xs ys : List Nat) :
    histSum (addHist xs ys) = histSum xs + histSum ys := by
  induction xs generalizing ys with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (Nat.add_zero _).symm
    | cons y ys =>
      change (x + y) + histSum (addHist xs ys) = (x + histSum xs) + (y + histSum ys)
      rw [ih ys]
      omega

#print axioms histSum_addHist

theorem histSum_depthHist (t : FiveDigits.Plan) :
    histSum (depthHist t) = leaves t := by
  induction t with
  | leaf _ => rfl
  | ask _ y n ihy ihn =>
    change 0 + histSum (addHist (depthHist y) (depthHist n)) = leaves y + leaves n
    rw [Nat.zero_add, histSum_addHist, ihy, ihn]

#print axioms histSum_depthHist

theorem histGet_eq_zero_of_length_le (xs : List Nat) (d : Nat) (hd : xs.length ≤ d) :
    histGet xs d = 0 := by
  induction xs generalizing d with
  | nil => rfl
  | cons _ xs ih =>
    cases d with
    | zero =>
      simp only [List.length_cons] at hd
      omega
    | succ d =>
      simp only [List.length_cons] at hd
      exact ih d (by omega)

#print axioms histGet_eq_zero_of_length_le

theorem leaves_eq_yes_add_no (t : FiveDigits.Plan) (k : Nat)
    (hk : rootQuery t = some k) :
    leaves t = leaves (follow [true] t) + leaves (follow [false] t) := by
  cases t with
  | leaf _ => cases hk
  | ask _ _ _ => rfl

#print axioms leaves_eq_yes_add_no

/-! ## Exact leaf depth histogram of `FiveDigits.tree` -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
theorem fiveDigits_depthHist :
    depthHist FiveDigits.tree = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 968, 2156] := by
  decide +kernel

#print axioms fiveDigits_depthHist

theorem fiveDigits_total_leaves : leaves FiveDigits.tree = 3125 := by
  rw [← histSum_depthHist, fiveDigits_depthHist]
  rfl

#print axioms fiveDigits_total_leaves

theorem fiveDigits_leavesAtDepth (d : Nat) :
    leavesAtDepth FiveDigits.tree d =
      if d = 10 then 1 else if d = 11 then 968 else if d = 12 then 2156 else 0 := by
  rw [← histGet_depthHist, fiveDigits_depthHist]
  rcases Nat.lt_or_ge d 13 with hd | hd
  · interval_cases d <;> decide
  · have h0 : histGet [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 968, 2156] d = 0 :=
      histGet_eq_zero_of_length_le _ d (by simp only [List.length_cons, List.length_nil]; omega)
    have h10 : d ≠ 10 := by omega
    have h11 : d ≠ 11 := by omega
    have h12 : d ≠ 12 := by omega
    rw [h0, if_neg h10, if_neg h11, if_neg h12]

#print axioms fiveDigits_leavesAtDepth

theorem fiveDigits_histogram :
    leavesAtDepth FiveDigits.tree 10 = 1 ∧
    leavesAtDepth FiveDigits.tree 11 = 968 ∧
    leavesAtDepth FiveDigits.tree 12 = 2156 ∧
    (∀ d : Nat, d ≠ 10 → d ≠ 11 → d ≠ 12 → leavesAtDepth FiveDigits.tree d = 0) ∧
    leaves FiveDigits.tree = 3125 := by
  refine ⟨?_, ?_, ?_, ?_, fiveDigits_total_leaves⟩
  · have h := fiveDigits_leavesAtDepth 10
    rw [if_pos rfl] at h
    exact h
  · have h := fiveDigits_leavesAtDepth 11
    rw [if_neg (by decide : (11 : Nat) ≠ 10), if_pos rfl] at h
    exact h
  · have h := fiveDigits_leavesAtDepth 12
    rw [if_neg (by decide : (12 : Nat) ≠ 10), if_neg (by decide : (12 : Nat) ≠ 11),
      if_pos rfl] at h
    exact h
  · intro d h10 h11 h12
    have h := fiveDigits_leavesAtDepth d
    rw [if_neg h10, if_neg h11, if_neg h12] at h
    exact h

#print axioms fiveDigits_histogram

/-! ## Root and no-branch thresholds of `FiveDigits.tree` -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem fiveDigits_root_threshold :
    queryAt [] FiveDigits.tree = some 31 ∧
    thresholdAt [] FiveDigits.tree = some (1, 1, 1, 0, 0) := by
  decide +kernel

#print axioms fiveDigits_root_threshold

theorem passes5_root (x : Nat) :
    passes5 31 x ↔ 1 ≤ x % 5 ∧ 1 ≤ x / 5 % 5 ∧ 1 ≤ x / 25 % 5 :=
  ⟨fun ⟨h1, h2, h3, _, _⟩ => ⟨h1, h2, h3⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, Nat.zero_le _, Nat.zero_le _⟩⟩

#print axioms passes5_root

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem fiveDigits_yes_branch :
    leaves (follow [true] FiveDigits.tree) = 1600 ∧
    FiveDigits.depth (follow [true] FiveDigits.tree) = 11 := by
  decide +kernel

#print axioms fiveDigits_yes_branch

theorem fiveDigits_no_branch_leaves :
    leaves (follow [false] FiveDigits.tree) = 1525 := by
  have hsplit := leaves_eq_yes_add_no FiveDigits.tree 31 fiveDigits_root_threshold.1
  have htot := fiveDigits_total_leaves
  have hyes := fiveDigits_yes_branch.1
  omega

#print axioms fiveDigits_no_branch_leaves

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem fiveDigits_no_threshold :
    queryAt [false] FiveDigits.tree = some 126 ∧
    thresholdAt [false] FiveDigits.tree = some (1, 0, 0, 1, 0) := by
  decide +kernel

#print axioms fiveDigits_no_threshold

theorem passes5_no (x : Nat) :
    passes5 126 x ↔ 1 ≤ x % 5 ∧ 1 ≤ x / 125 % 5 :=
  ⟨fun ⟨h1, _, _, h4, _⟩ => ⟨h1, h4⟩,
   fun ⟨h1, h4⟩ => ⟨h1, Nat.zero_le _, Nat.zero_le _, h4, Nat.zero_le _⟩⟩

#print axioms passes5_no

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem fiveDigits_subsequent_thresholds :
    queryAt [true] FiveDigits.tree = some 33 ∧
    thresholdAt [true] FiveDigits.tree = some (3, 1, 1, 0, 0) ∧
    queryAt [false, true] FiveDigits.tree = some 128 ∧
    thresholdAt [false, true] FiveDigits.tree = some (3, 0, 0, 1, 0) ∧
    queryAt [false, false] FiveDigits.tree = some 750 ∧
    thresholdAt [false, false] FiveDigits.tree = some (0, 0, 0, 1, 1) ∧
    queryAt [false, false, true] FiveDigits.tree = some 1000 ∧
    thresholdAt [false, false, true] FiveDigits.tree = some (0, 0, 0, 3, 1) ∧
    queryAt [false, false, false] FiveDigits.tree = some 10 ∧
    thresholdAt [false, false, false] FiveDigits.tree = some (0, 2, 0, 0, 0) ∧
    queryAt [false, false, false, false] FiveDigits.tree = some 1250 ∧
    thresholdAt [false, false, false, false] FiveDigits.tree = some (0, 0, 0, 0, 2) := by
  repeat
    first | apply And.intro | decide +kernel

#print axioms fiveDigits_subsequent_thresholds

theorem passes5_no_no (x : Nat) :
    passes5 750 x ↔ 1 ≤ x / 125 % 5 ∧ 1 ≤ x / 625 :=
  ⟨fun ⟨_, _, _, h4, h5⟩ => ⟨h4, h5⟩,
   fun ⟨h4, h5⟩ => ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h4, h5⟩⟩

#print axioms passes5_no_no

/-! ## Structurally recursive helpers and checks for `PascalRows.tree11` and `PascalRows.tree5` -/

/-- Total number of leaves in a `PascalRows.Plan`. -/
def leaves2 : PascalRows.Plan → Nat
  | .leaf _ _ => 1
  | .ask _ _ l r => leaves2 l + leaves2 r

/-- Threshold pair `(i, j)` queried at the root of a `PascalRows.Plan`. -/
def rootQuery2 : PascalRows.Plan → Option (Nat × Nat)
  | .leaf _ _ => none
  | .ask i j _ _ => some (i, j)

/-- Follow a path of answers (`true` = yes, `false` = no) from the root of a `PascalRows.Plan`. -/
def follow2 : List Bool → PascalRows.Plan → PascalRows.Plan
  | [], t => t
  | b :: bs, t =>
    match t with
    | .leaf x y => .leaf x y
    | .ask _ _ l r =>
      match b with
      | true => follow2 bs l
      | false => follow2 bs r

/-- Threshold pair `(i, j)` queried after following `path` in a `PascalRows.Plan`. -/
def queryAt2 (path : List Bool) (t : PascalRows.Plan) : Option (Nat × Nat) :=
  rootQuery2 (follow2 path t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem tree11_root :
    queryAt2 [] PascalRows.tree11 = some (5, 1) ∧
    5 + 11 * 1 = 16 ∧
    leaves2 (follow2 [true] PascalRows.tree11) = 60 ∧
    leaves2 (follow2 [false] PascalRows.tree11) = 61 ∧
    leaves2 PascalRows.tree11 = 121 := by
  decide +kernel

#print axioms tree11_root

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem tree5_thresholds_and_splits :
    queryAt2 [] PascalRows.tree5 = some (2, 1) ∧
    2 + 5 * 1 = 7 ∧
    queryAt2 [false] PascalRows.tree5 = some (0, 2) ∧
    queryAt2 [false, false] PascalRows.tree5 = some (2, 0) ∧
    leaves2 PascalRows.tree5 = 25 ∧
    leaves2 (follow2 [true] PascalRows.tree5) = 12 ∧
    PascalRows.depth (follow2 [true] PascalRows.tree5) = 4 ∧
    leaves2 (follow2 [false, true] PascalRows.tree5) = 6 ∧
    PascalRows.depth (follow2 [false, true] PascalRows.tree5) = 3 ∧
    leaves2 (follow2 [false, false, true] PascalRows.tree5) = 3 ∧
    PascalRows.depth (follow2 [false, false, true] PascalRows.tree5) = 2 ∧
    leaves2 (follow2 [false, false, false] PascalRows.tree5) = 4 ∧
    PascalRows.depth (follow2 [false, false, false] PascalRows.tree5) = 2 := by
  decide +kernel

#print axioms tree5_thresholds_and_splits

end TreeStatistics
