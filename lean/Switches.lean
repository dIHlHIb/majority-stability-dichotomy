-- Copyright (c) 2026 dIHlHIb. MIT.
import Packing

namespace Switches

open Packing

variable {C X : Type}

-- P is the old truth assignment. Q is private to a negative occurrence.
def test (F : Formula C X) (P : X → Bool) (Q : Occ C → Bool) (v : Occ C) :=
  if F.sign v then P (F.var v) else Q v

def violation (F : Formula C X) (P : X → Bool) (Q : Occ C → Bool) (v : Occ C) : Nat :=
  if !F.sign v && P (F.var v) && Q v then 1 else 0

def cost (F : Formula C X) (P : X → Bool) (Q : Occ C → Bool) (c : C) : Nat :=
  (if test F P Q (c,0) || test F P Q (c,1) || test F P Q (c,2) then 0 else 1)
  + violation F P Q (c,0) + violation F P Q (c,1) + violation F P Q (c,2)

def losses (F : Formula C X) (P : X → Bool) (Q : Occ C → Bool) (cs : List C) :=
  (cs.map (cost F P Q)).sum

private theorem positions : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide

private theorem clause (F : Formula C X) (P : X → Bool) (Q : Occ C → Bool) (c : C)
    (h : ¬satisfied F P c) : 1 ≤ cost F P Q c := by
  have step (i : Fin 3) (t : test F P Q (c,i) = true) : violation F P Q (c,i) = 1 := by
    have bad : P (F.var (c,i)) ≠ F.sign (c,i) := fun e => h ⟨i,e⟩
    unfold test at t
    unfold violation
    cases e : F.sign (c,i) <;> cases f : P (F.var (c,i)) <;> simp_all
  unfold cost
  split
  next ht =>
    simp only [Bool.or_eq_true] at ht
    rcases ht with (u|u)|u <;> have := step _ u <;> omega
  next => omega

theorem preserve (F : Formula C X) (cs : List C) (P : X → Bool) (Q : Occ C → Bool) :
    tally (fun c => ¬satisfied F P c) cs ≤ losses F P Q cs := by
  classical
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [tally,losses,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    split
    · exact clause F P Q c (by assumption)
    · exact Nat.zero_le _

theorem extend (F : Formula C X) (cs : List C) (P : X → Bool) :
    losses F P (fun v => !(P (F.var v))) cs = tally (fun c => ¬satisfied F P c) cs := by
  classical
  let Q : Occ C → Bool := fun v => !(P (F.var v))
  have t (v : Occ C) : test F P Q v = true ↔ P (F.var v) = F.sign v := by
    unfold test Q
    cases F.sign v <;> cases P (F.var v) <;> decide
  have u (v : Occ C) : violation F P Q v = 0 := by
    unfold violation Q
    cases F.sign v <;> cases P (F.var v) <;> decide
  have eq (c : C) :
      (P (F.var (c,0)) = F.sign (c,0) ∨ P (F.var (c,1)) = F.sign (c,1)) ∨
        P (F.var (c,2)) = F.sign (c,2) ↔ satisfied F P c := by
    constructor
    · rintro ((e|e)|e)
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
    · rintro ⟨i,h⟩
      rcases positions i with rfl|rfl|rfl <;> simp [h]
  change losses F P Q cs = _
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [tally,losses,List.map_cons,List.sum_cons,← ih]
    simp only [cost,u,Nat.add_zero,Bool.or_eq_true,t,eq]
    by_cases h : satisfied F P c <;> simp [h,losses]

-- Opposite tests may share a segment. The right entry is paired
-- backwards along the complementary matching J.
def entry (positive : Bool) : Nat := if positive then 1 else 3
def exitPort (positive : Bool) : Nat := if positive then 0 else 4
def back (truth : Bool) (right : Nat) : Nat := if truth then right+1 else right-1

theorem switch : ∀ truth positive : Bool,
    (back truth (entry positive) = exitPort positive ↔ truth ≠ positive) ∧
    (truth = positive → back truth (entry positive) = 2) ∧
    back truth (entry positive) ≠ exitPort (!positive) := by decide

def openPath : List (Bool × Bool) → Prop
  | [] => True
  | (truth,positive)::xs =>
      back truth (entry positive) = exitPort positive ∧ openPath xs

theorem path (xs : List (Bool × Bool)) :
    openPath xs ↔ ∀ t ∈ xs, t.1 ≠ t.2 := by
  induction xs with
  | nil => simp [openPath]
  | cons t xs ih =>
    obtain ⟨b,s⟩ := t
    simp [openPath,(switch b s).1,ih]

def negativeUnit : Formula Unit Unit := ⟨fun _ => (),fun _ => false⟩
theorem exampleSwitch :
    losses negativeUnit (fun _ => true) (fun _ => false) [()] = 1 ∧
    losses negativeUnit (fun _ => false) (fun _ => true) [()] = 0 := by decide

#print axioms preserve
#print axioms extend
#print axioms switch
#print axioms path
#print axioms exampleSwitch
end Switches
