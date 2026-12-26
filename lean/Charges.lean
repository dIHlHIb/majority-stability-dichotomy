-- Copyright (c) 2026 dIHlHIb. MIT.
import Chain

namespace Triangles

-- The first voter holds its successor. The middle voter b holds its
-- predecessor. The third c holds an inserted outsider above b.
-- Only the listed supplies and the successor beat b's predecessor.
inductive Partner where
  | successor
  | supply (v : Nat)
  | other
  deriving DecidableEq

structure Demand where
  partnerB : Partner
  gainC : Bool

def gain (a : Demand) :=
  (match a.partnerB with
   | .other => 0
   | _ => 1) + (if a.gainC then 1 else 0 : Nat)

-- An edge from b to c cannot also improve c.
def Consistent (a : Demand) := a.partnerB = .successor → a.gainC = false

def billed (a : Demand) : Option Nat :=
  match a.partnerB with
  | .supply v => some v
  | _ => none

theorem bill (ds : List Demand) (legal : ∀ a ∈ ds, Consistent a) :
    (ds.map gain).sum ≤ ds.length + (ds.filterMap billed).length := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha := legal a (by simp)
    have h := ih (by intro b hb; exact legal b (by simp [hb]))
    obtain ⟨b,c⟩ := a
    cases b <;> cases c <;>
      simp [gain,billed,Consistent] at ha ⊢ <;> omega

-- Label eligible supply voters injectively. There are two potential
-- winners per supply triangle, plus one protected voter per D,P,Q.
-- If a supply wins in the challenge it cannot also be billed.
def Feasible (m v groups : Nat) (ds : List Demand) (wins : List Nat) : Prop :=
  let s := m+2*v+3*groups
  let pool := wins ++ ds.filterMap billed
  ds.length = m+3*groups ∧ (∀ a ∈ ds, Consistent a) ∧
  pool.Nodup ∧ ∀ i ∈ pool, i < 2*s+m+2*groups

theorem charging (m v groups : Nat) (ds : List Demand) (wins : List Nat)
    (h : Feasible m v groups ds wins) :
    let t := 2*m+2*v+6*groups
    wins.length + (ds.map gain).sum + groups ≤ 2*t := by
  obtain ⟨count,ok,once,range⟩ := h
  have q := Switches.charge (wins ++ ds.filterMap billed)
    (List.range (2*(m+2*v+3*groups)+m+2*groups)) id
    (fun i hi => List.mem_range.mpr (range i hi)) once
  rw [List.length_append,List.length_range] at q
  have := bill ds ok
  dsimp only
  omega

-- V picks 0 for false and 2 for true. The L list of a true literal
-- avoids that protected voter. A false literal instead contains the
-- helper read from any of the three indices.
def L (positive : Bool) : List Nat := if positive then [1,0] else [2]
def protectedV (truth : Bool) := if truth then 2 else 0
def readV (j : Nat) := decide (j=2)

theorem trueExcludes (truth positive : Bool) (h : truth=positive) :
    protectedV truth ∉ L positive := by subst positive; cases truth <;> decide

theorem falseIncludes (j : Nat) (positive : Bool) (hj : j < 3)
    (h : readV j ≠ positive) : j ∈ L positive := by
  cases positive <;> simp [readV,L] at h ⊢ <;> omega

-- On an unsplit V, only the predecessor of helper j can be external.
-- At split clause position 2, that predecessor cannot outrank j in L.
def predV (j : Nat) := (j+2)%3
def rankL (positive : Bool) (j : Nat) : Nat :=
  if positive then (if j=1 then 2 else if j=0 then 1 else 0)
  else if j=2 then 1 else 0

theorem beatsExternal (j : Nat) (positive : Bool) (hj : j < 3)
    (h : readV j ≠ positive) : rankL positive (predV j) < rankL positive j := by
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with rfl|rfl|rfl <;> cases positive <;> first | decide | contradiction

-- One group, no clauses. Six possible supply wins and two free bills.
def witness : List Demand :=
  [⟨.supply 6,true⟩,⟨.supply 7,true⟩,⟨.successor,false⟩]

theorem tightCharge :
    Feasible 0 0 1 witness [0,1,2,3,4,5] ∧
      [0,1,2,3,4,5].length + (witness.map gain).sum = 11 := by
  simp [Feasible,witness,billed,Consistent,gain,List.nodup_cons]

#print axioms bill
#print axioms charging
#print axioms trueExcludes
#print axioms falseIncludes
#print axioms beatsExternal
#print axioms tightCharge
end Triangles
