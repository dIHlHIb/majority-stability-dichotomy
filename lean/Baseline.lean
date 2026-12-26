-- Copyright (c) 2026 dIHlHIb. MIT.
import Switches

namespace Switches

-- A path starts at the head of an incumbent cycle edge (predecessor)
-- and ends at the tail of the next edge (successor). Interior voters
-- either have active links or rank both cycle neighbors above their mate.
inductive State where
  | predecessor
  | successor
  | active
  | low
  deriving DecidableEq

open State

def Protected (a : State) := a = successor ∨ a = active

-- A tiling is a matching by consecutive edges. On each edge the first
-- gets its successor and the second gets its predecessor. The only
-- possible leftover is protected.
inductive Tiling : List State → Prop where
  | empty : Tiling []
  | last {a} : Protected a → Tiling [a]
  | edge {a b xs} : (¬ Protected a → a ≠ successor) →
      (¬ Protected b → b = low) → Tiling xs → Tiling (a::b::xs)

theorem baseline (a : State) (middle : List State)
    (ok : ∀ b ∈ middle, b = low ∨ b = active) :
    Tiling (a :: middle ++ [successor]) := by
  cases h : middle with
  | nil =>
    exact .edge (fun h e => h (.inl e)) (fun h => False.elim (h (.inl rfl))) .empty
  | cons b bs =>
    rw [h] at ok
    have second : ¬ Protected b → b = low :=
      fun h => (ok b (by simp)).resolve_right (fun e => h (.inr e))
    apply Tiling.edge (fun h e => h (.inl e)) second
    cases q : bs with
    | nil => exact .last (.inl rfl)
    | cons c cs =>
      -- The first pair has consumed two vertices.
      rw [q] at ok
      exact baseline c cs (fun x hx => ok x (by simp [hx]))
termination_by middle.length
decreasing_by simp [h,q]; omega

-- At an exceptional-free Q source only positions 0 and 3 can be
-- outside. e_i indicates edge i to i+1. Balance forces both exits.
theorem sourceQ (e0 e1 e2 e3 e4 e5 a b : Nat)
    (v0 : e5+e0+a=1) (v1 : e0+e1=1) (v2 : e1+e2=1)
    (v3 : e2+e3+b=1) (v4 : e3+e4=1) (v5 : e4+e5=1) (dirty : 0 < a+b) :
    a=1 ∧ b=1 ∧ e1=1 ∧ e4=1 ∧ e0+e2+e3+e5=0 := by omega

-- A dirty P with no incoming links, no exceptional vertices and no
-- terminal partners would have all its off-cycle positions on the left.
theorem noSourceP (pairs internal leftOut : Nat)
    (left : internal+leftOut=pairs) (right : internal=pairs) : leftOut=0 := by omega

-- On that Q the baseline can leave 4 free for a terminal.
theorem sourcePlay :
    Tiling [predecessor,active,successor] ∧ Tiling [predecessor,active,successor] ∧
    4 ∉ ([2,3,5,0] : List Nat) := by
  have h := baseline predecessor [active] (by simp)
  exact ⟨h,h,by decide⟩

-- Reachability counted with repetitions, so no disjointness of the
-- descendant sets is needed. Fourteen colors allow thirteen arcs.
def treeSize : Nat → Nat
  | 0 => 1
  | n+1 => 1 + 5*treeSize n

variable {V : Type}
def reach (out : V → List V) : Nat → V → List V
  | 0, v => [v]
  | n+1, v => v :: (out v).flatMap (reach out n)

private theorem flatBound {A B : Type} (f : A → List B) (s : List A) (bound : Nat)
    (h : ∀ x, (f x).length ≤ bound) : (s.flatMap f).length ≤ s.length*bound := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h x
    omega

theorem branch (out : V → List V) (cap : ∀ v, (out v).length ≤ 5)
    (n : Nat) (v : V) : (reach out n v).length ≤ treeSize n := by
  induction n generalizing v with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := flatBound _ (out v) _ ih
    have b := Nat.mul_le_mul_right (treeSize n) (cap v)
    rw [reach,treeSize,List.length_cons]
    omega

-- With too few baseline and source gains, fewer than 3ℓ sources
-- remain. Bound all touched clauses by five per reached cycle.
theorem amplify (out : V → List V) (cap : ∀ v, (out v).length ≤ 5)
    (sources : List V) (ell h z cleanSources failures : Nat)
    (few : h+z<ell) (miss : cleanSources+h<ell)
    (count : sources.length ≤ 2*z+2*h+cleanSources)
    (gap : 16*ell*treeSize 13 ≤ failures) :
    5*(sources.flatMap (reach out 13)).length + ell ≤ failures := by
  have r := flatBound _ sources _ (branch out cap 13)
  have t := Nat.mul_le_mul_right (treeSize 13) (show sources.length ≤ 3*ell by omega)
  have pos : 1 ≤ treeSize 13 := by rw [treeSize]; omega
  have p := Nat.mul_le_mul_left ell pos
  rw [Nat.mul_one] at p
  rw [Nat.mul_assoc] at t gap
  omega

example := sourceQ 0 1 0 0 1 0 1 1 rfl rfl rfl rfl rfl rfl (by decide)
example := amplify (fun _ : Unit => []) (by simp) [()] 2 0 0 1 (32*treeSize 13)
  (by decide) (by decide) (by decide) (Nat.le_refl _)

#print axioms baseline
#print axioms sourceQ
#print axioms noSourceP
#print axioms sourcePlay
#print axioms branch
#print axioms amplify
end Switches
