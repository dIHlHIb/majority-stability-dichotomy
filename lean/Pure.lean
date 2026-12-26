-- Copyright (c) 2026 dIHlHIb. MIT.
import Batch

namespace Switches
open Packing

variable {C X : Type} (F : Formula C X) (P : X → Bool) (Q : Occ C → Bool)

def guardClause (v : Occ C) : Batch :=
  if F.sign v then [] else [[(P (F.var v),false),(Q v,false)]]

def bundle (c : C) : Batch :=
  [(test F P Q (c,0),true),(test F P Q (c,1),true),(test F P Q (c,2),true)] ::
    (guardClause F P Q (c,0) ++ guardClause F P Q (c,1) ++ guardClause F P Q (c,2))

theorem guardCost (v : Occ C) :
    (guardClause F P Q v).countP fails = violation F P Q v := by
  unfold guardClause violation
  cases F.sign v <;> cases P (F.var v) <;> cases Q v <;> decide

theorem bundleCost (c : C) : (bundle F P Q c).countP fails = cost F P Q c := by
  rw [bundle,List.countP_cons,List.countP_append,List.countP_append,
    guardCost,guardCost,guardCost,cost]
  cases test F P Q (c,0) <;> cases test F P Q (c,1) <;> cases test F P Q (c,2) <;>
    simp [fails] <;> omega

def transformed (cs : List C) := cs.flatMap (bundle F P Q)

theorem countLoss (cs : List C) :
    (transformed F P Q cs).countP fails = losses F P Q cs := by
  unfold transformed losses
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons,List.countP_append,bundleCost,
      List.map_cons,List.sum_cons,ih]

-- Exact worst surplus over the diagonal in the contracted model.
-- The outer choice of Q handles the private variables of negative tests.
def SurplusAtMost (cs : List C) (ell b : Nat) :=
  ∃ Q, let paths := transformed F P Q cs
       ∀ score, Total paths ell score → score ≤ baseCount paths + b

theorem pureBound (cs : List C) (ell b : Nat) :
    SurplusAtMost F P cs ell b ↔
      min ell (tally (fun c => ¬satisfied F P c) cs) ≤ b := by
  constructor
  · rintro ⟨q,h⟩
    have u := (simultaneous (transformed F P q cs) ell _).mp h
    rw [countLoss] at u
    have := preserve F cs P q
    omega
  · intro h
    let q : Occ C → Bool := fun v => !(P (F.var v))
    refine ⟨q,(simultaneous _ _ _).mpr ?_⟩
    rw [countLoss,show losses F P q cs = _ from extend F cs P]
    omega

theorem pureExample :
    SurplusAtMost negativeUnit (fun _ => false) [()] 1 0 ∧
    ¬ SurplusAtMost negativeUnit (fun _ => true) [()] 1 0 := by
  classical
  rw [pureBound,pureBound]
  simp [tally,satisfied,negativeUnit]

#print axioms guardCost
#print axioms bundleCost
#print axioms countLoss
#print axioms pureBound
#print axioms pureExample
end Switches
