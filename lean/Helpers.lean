-- Copyright (c) 2026 dIHlHIb. MIT.
import Std

namespace Helpers

-- §3, three demand triangles in a group. Ranks are thresholds for
-- challenges, not a restriction on the order of other partners.
-- 7 successor, 6 and 5 other z's, 4 u, 3 w, 2 d, 1 predecessor.
structure Held where
  z : Nat
  p : Nat
  x : Nat

def Split (a : Held) := a.z < 7 ∧ a.p < 7 ∧ a.x < 7
def Shape (a : Held) :=
  Split a ∨ (a.z=7 ∧ a.p=1 ∧ a.x<7) ∨
  (a.p=7 ∧ a.x=1 ∧ a.z<7) ∨ (a.x=7 ∧ a.z=1 ∧ a.p<7)

-- Give one voter h and match the other two on their internal edge.
-- In each disjunct the second comparison is the tail gaining a successor.
def Use (a : Held) (h : Nat) :=
  (a.z<h ∧ a.p<7) ∨ (a.p<h ∧ a.x<7) ∨ (a.x<h ∧ a.z<7)

-- Cost against the scarce outside options. Other z's and successors
-- consume no supply. Only p and x are needed for the bound on u.
def block (v h top : Nat) : Nat := if h ≤ v ∧ v < top then 1 else 0
def high (a : Held) := block a.p 4 7 + block a.x 4 7
def mid (a : Held) := block a.z 3 5 + block a.p 3 7 + block a.x 3 7

theorem unsplit (a : Held) (s : Shape a) (n : ¬Split a) (h : Nat) (he : 2 ≤ h) :
    Use a h := by
  unfold Shape Split at s
  unfold Split at n
  unfold Use
  omega

theorem useU (a : Held) (s : Shape a) (u : high a ≤ 1) : Use a 4 := by
  by_cases e : Split a
  · unfold Split at e
    unfold high block at u
    unfold Use
    split at u <;> split at u <;> omega
  exact unsplit a s e 4 (by decide)

theorem cannotW (a : Held) (s : Shape a) (nw : ¬ Use a 3) :
    Split a ∧ 2 ≤ mid a ∧ (mid a ≤ 2 → 5 ≤ a.z) := by
  have sp : Split a := Classical.byContradiction fun e => nw (unsplit a s e 3 (by decide))
  refine ⟨sp,?_⟩
  unfold Split at sp
  unfold Use at nw
  have p : 3 ≤ a.p ∧ a.p<7 := by omega
  have x : 3 ≤ a.x ∧ a.x<7 := by omega
  unfold mid block
  rw [if_pos p,if_pos x]
  split <;> omega

theorem clearW (a : Held) (s : Shape a) (e : mid a = 0) :
    (a.p<7 → a.p<3) ∧ (a.x<7 → a.x<3) := by
  unfold mid block at e
  have bound : a.p ≤ 7 ∧ a.x ≤ 7 := by unfold Shape Split at s; omega
  split at e <;> split at e <;> split at e <;> omega

abbrev Idx := Fin 3
abbrev Group := Idx → Held
def Diff (i j k : Idx) := i ≠ j ∧ j ≠ k ∧ i ≠ k
def zRank (i j : Idx) := if (i.val+1)%3=j.val then 6 else 5

theorem ranks : ∀ i j k : Idx, Diff i j k →
    (zRank i j=6 ∧ zRank j i=5 ∧ zRank i k=5 ∧ zRank j k=6) ∨
    (zRank i j=5 ∧ zRank j i=6 ∧ zRank i k=6 ∧ zRank j k=5) := by
  unfold Diff zRank
  decide

-- Either no two z's are paired or exactly one pair is present.
-- These alternatives are stated for each ordering of the triangles.
def Ordinary (a : Held) := a.z < 5 ∨ a.z = 7
def ZPairs (g : Group) (i j k : Idx) :=
  (Ordinary (g i) ∧ Ordinary (g j) ∧ Ordinary (g k)) ∨
  ((g i).z=zRank i j ∧ (g j).z=zRank j i ∧ Ordinary (g k)) ∨
  ((g i).z=zRank i k ∧ (g k).z=zRank k i ∧ Ordinary (g j)) ∨
  ((g j).z=zRank j k ∧ (g k).z=zRank k j ∧ Ordinary (g i))

structure Profile (g : Group) : Prop where
  shape : ∀ i, Shape (g i)
  u : ∀ i, high (g i) ≤ 1
  capacity : ∀ i j k, Diff i j k → mid (g i) + mid (g j) + mid (g k) ≤ 4
  pairs : ∀ i j k, Diff i j k → ZPairs g i j k

-- With z_k paired to z_i, score two more votes on triangle k.
-- Either z_k gains and p_k gets x_k or x_k takes w, or x_k takes w and p_k takes d.
def Finish (a : Held) (z : Nat) (extra : Bool) :=
  (a.z < z ∧ (a.p < 7 ∨ a.x < 3)) ∨ (extra = true ∧ a.x < 3 ∧ a.p < 2)

-- Each constructor describes disjoint edges. In cross, pair z_i z_k
-- and p_i x_i, and use u on j. In parallel use u,w on i,j and one
-- internal successor on k, or a d-assisted pair of gains there.
inductive Play (g : Group) (extra : Bool) : Nat → Prop where
  | parallel (i j k : Idx) (disjoint : Diff i j k)
      (first : Use (g i) 4) (second : Use (g j) 3)
      (third : if extra then Use (g k) 2 else
        (g k).z < 7 ∨ (g k).p < 7 ∨ (g k).x < 7) :
      Play g extra (if extra then 6 else 5)
  | cross (i j k : Idx) (disjoint : Diff i j k)
      (first : (g i).z < zRank i k ∧ (g i).p < 7)
      (second : Use (g j) 4) (third : Finish (g k) (zRank k i) extra) :
      Play g extra 6

#print axioms unsplit
#print axioms useU
#print axioms cannotW
#print axioms clearW
#print axioms ranks
end Helpers
