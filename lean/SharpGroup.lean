-- Copyright (c) 2026 dIHlHIb. MIT.
import Realize
import Chain

namespace Helpers
open Seat
open Aid

-- On the profile (7,1,2), z cannot gain. Every internal improvement
-- uses an x voter, and every external one uses a helper.
def covers : Seat → Bool
  | x _ | aux _ => true
  | _ => false

def price (v : Seat) := if covers v then 1 else 0

theorem edgeCap (a b : Seat) :
    vote base a b + vote base b a ≤ price a + price b := by
  cases a <;> cases b <;>
    simp only [vote,old,base,offer,price,covers,zRank,Bool.false_eq_true,↓reduceIte] <;>
    repeat' first | omega | split

private theorem countCap (l : Edges) :
    votes base l ≤ ((used l).filter covers).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    have h := edgeCap a b
    rw [used,votes,List.filter_cons,List.filter_cons]
    unfold price at h
    cases c : covers a <;> cases d : covers b <;>
      simp [c,d] at h ⊢ <;> omega

theorem groupUpper {e : Bool} {n : Nat} (win : Wins base (area e) n) :
    n ≤ if e then 6 else 5 := by
  obtain ⟨l,nd,ok,size⟩ := win
  let supply := [x 0,x 1,x 2,aux u,aux w] ++ (if e then [aux d] else [])
  have mem (a : Seat) (ha : a ∈ (used l).filter covers) : a ∈ supply := by
    obtain ⟨h,c⟩ := List.mem_filter.mp ha
    have allowed := ok a h
    cases a with
    | z i | p i => contradiction
    | x i =>
      have three : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
      rcases three i with rfl|rfl|rfl <;> simp [supply]
    | aux t =>
      cases t <;> simp [supply,area] at allowed ⊢
      simp [allowed]
  have bound := Switches.charge ((used l).filter covers) supply id mem (nd.filter _)
  have z := Nat.le_trans size (Nat.le_trans (countCap l) bound)
  cases e <;> exact z

theorem sharpGroup : Wins base (area false) 5 ∧ ¬ Wins base (area false) 6 ∧
    Wins base (area true) 6 ∧ ¬ Wins base (area true) 7 := by
  have w := groupMatch groupExample
  exact ⟨w.1,fun h => (by have := groupUpper h; simp at this),
    w.2,fun h => (by have := groupUpper h; simp at this)⟩

#print axioms edgeCap
#print axioms groupUpper
#print axioms sharpGroup
end Helpers
