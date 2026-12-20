import Mathlib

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

def tree5 : Plan :=
  (ask 2 1
    (ask 3 2
      (ask 4 0
        (ask 0 3
          (ask 0 4
            (leaf 4 4)
            (leaf 4 3))
          (leaf 4 2))
        (ask 0 3
          (ask 0 4
            (leaf 3 4)
            (leaf 3 3))
          (leaf 3 2)))
      (ask 0 2
        (ask 0 3
          (ask 0 4
            (leaf 2 4)
            (leaf 2 3))
          (leaf 2 2))
        (ask 3 0
          (ask 4 0
            (leaf 4 1)
            (leaf 3 1))
          (leaf 2 1))))
    (ask 0 2
      (ask 1 0
        (ask 0 3
          (ask 0 4
            (leaf 1 4)
            (leaf 1 3))
          (leaf 1 2))
        (ask 0 3
          (ask 0 4
            (leaf 0 4)
            (leaf 0 3))
          (leaf 0 2)))
      (ask 2 0
        (ask 3 0
          (ask 4 0
            (leaf 4 0)
            (leaf 3 0))
          (leaf 2 0))
        (ask 1 0
          (ask 0 1
            (leaf 1 1)
            (leaf 1 0))
          (ask 0 1
            (leaf 0 1)
            (leaf 0 0))))))

theorem verify5 : depth tree5 = 5 ∧
    ∀ x y : Fin 5, run x.val y.val tree5 = (x.val, y.val) := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 1600000 in
      decide +kernel

#print axioms verify5

def tree11 : Plan :=
  (ask 5 1
    (ask 8 0
      (ask 0 6
        (ask 9 7
          (ask 10 0
            (ask 0 9
              (ask 0 10
                (leaf 10 10)
                (leaf 10 9))
              (ask 0 8
                (leaf 10 8)
                (leaf 10 7)))
            (ask 0 9
              (ask 0 10
                (leaf 9 10)
                (leaf 9 9))
              (ask 0 8
                (leaf 9 8)
                (leaf 9 7))))
          (ask 0 7
            (ask 0 9
              (ask 0 10
                (leaf 8 10)
                (leaf 8 9))
              (ask 0 8
                (leaf 8 8)
                (leaf 8 7)))
            (ask 9 0
              (ask 10 0
                (leaf 10 6)
                (leaf 9 6))
              (leaf 8 6))))
        (ask 9 2
          (ask 10 0
            (ask 0 4
              (ask 0 5
                (leaf 10 5)
                (leaf 10 4))
              (ask 0 3
                (leaf 10 3)
                (leaf 10 2)))
            (ask 0 4
              (ask 0 5
                (leaf 9 5)
                (leaf 9 4))
              (ask 0 3
                (leaf 9 3)
                (leaf 9 2))))
          (ask 0 2
            (ask 0 4
              (ask 0 5
                (leaf 8 5)
                (leaf 8 4))
              (ask 0 3
                (leaf 8 3)
                (leaf 8 2)))
            (ask 9 0
              (ask 10 0
                (leaf 10 1)
                (leaf 9 1))
              (leaf 8 1)))))
      (ask 0 6
        (ask 6 7
          (ask 7 0
            (ask 0 9
              (ask 0 10
                (leaf 7 10)
                (leaf 7 9))
              (ask 0 8
                (leaf 7 8)
                (leaf 7 7)))
            (ask 0 9
              (ask 0 10
                (leaf 6 10)
                (leaf 6 9))
              (ask 0 8
                (leaf 6 8)
                (leaf 6 7))))
          (ask 0 7
            (ask 0 9
              (ask 0 10
                (leaf 5 10)
                (leaf 5 9))
              (ask 0 8
                (leaf 5 8)
                (leaf 5 7)))
            (ask 6 0
              (ask 7 0
                (leaf 7 6)
                (leaf 6 6))
              (leaf 5 6))))
        (ask 6 2
          (ask 7 0
            (ask 0 4
              (ask 0 5
                (leaf 7 5)
                (leaf 7 4))
              (ask 0 3
                (leaf 7 3)
                (leaf 7 2)))
            (ask 0 4
              (ask 0 5
                (leaf 6 5)
                (leaf 6 4))
              (ask 0 3
                (leaf 6 3)
                (leaf 6 2))))
          (ask 0 2
            (ask 0 4
              (ask 0 5
                (leaf 5 5)
                (leaf 5 4))
              (ask 0 3
                (leaf 5 3)
                (leaf 5 2)))
            (ask 6 0
              (ask 7 0
                (leaf 7 1)
                (leaf 6 1))
              (leaf 5 1))))))
    (ask 2 1
      (ask 0 6
        (ask 3 7
          (ask 4 0
            (ask 0 9
              (ask 0 10
                (leaf 4 10)
                (leaf 4 9))
              (ask 0 8
                (leaf 4 8)
                (leaf 4 7)))
            (ask 0 9
              (ask 0 10
                (leaf 3 10)
                (leaf 3 9))
              (ask 0 8
                (leaf 3 8)
                (leaf 3 7))))
          (ask 0 7
            (ask 0 9
              (ask 0 10
                (leaf 2 10)
                (leaf 2 9))
              (ask 0 8
                (leaf 2 8)
                (leaf 2 7)))
            (ask 3 0
              (ask 4 0
                (leaf 4 6)
                (leaf 3 6))
              (leaf 2 6))))
        (ask 3 2
          (ask 4 0
            (ask 0 4
              (ask 0 5
                (leaf 4 5)
                (leaf 4 4))
              (ask 0 3
                (leaf 4 3)
                (leaf 4 2)))
            (ask 0 4
              (ask 0 5
                (leaf 3 5)
                (leaf 3 4))
              (ask 0 3
                (leaf 3 3)
                (leaf 3 2))))
          (ask 0 2
            (ask 0 4
              (ask 0 5
                (leaf 2 5)
                (leaf 2 4))
              (ask 0 3
                (leaf 2 3)
                (leaf 2 2)))
            (ask 3 0
              (ask 4 0
                (leaf 4 1)
                (leaf 3 1))
              (leaf 2 1)))))
      (ask 0 3
        (ask 1 0
          (ask 0 7
            (ask 0 9
              (ask 0 10
                (leaf 1 10)
                (leaf 1 9))
              (ask 0 8
                (leaf 1 8)
                (leaf 1 7)))
            (ask 0 5
              (ask 0 6
                (leaf 1 6)
                (leaf 1 5))
              (ask 0 4
                (leaf 1 4)
                (leaf 1 3))))
          (ask 0 7
            (ask 0 9
              (ask 0 10
                (leaf 0 10)
                (leaf 0 9))
              (ask 0 8
                (leaf 0 8)
                (leaf 0 7)))
            (ask 0 5
              (ask 0 6
                (leaf 0 6)
                (leaf 0 5))
              (ask 0 4
                (leaf 0 4)
                (leaf 0 3)))))
        (ask 3 0
          (ask 7 0
            (ask 9 0
              (ask 10 0
                (leaf 10 0)
                (leaf 9 0))
              (ask 8 0
                (leaf 8 0)
                (leaf 7 0)))
            (ask 5 0
              (ask 6 0
                (leaf 6 0)
                (leaf 5 0))
              (ask 4 0
                (leaf 4 0)
                (leaf 3 0))))
          (ask 1 0
            (ask 0 1
              (ask 0 2
                (leaf 1 2)
                (leaf 1 1))
              (ask 2 0
                (leaf 2 0)
                (leaf 1 0)))
            (ask 0 1
              (ask 0 2
                (leaf 0 2)
                (leaf 0 1))
              (leaf 0 0)))))))

theorem verify11 : depth tree11 = 7 ∧
    ∀ x y : Fin 11, run x.val y.val tree11 = (x.val, y.val) := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 1600000 in
      decide +kernel

#print axioms verify11

#print axioms scale
end PascalRows
