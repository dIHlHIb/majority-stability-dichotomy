-- Copyright (c) 2026 dIHlHIb. MIT.
import Packing

namespace Fallback

-- Here assignments are indexed by voter. Use a disjoint copy of
-- the voters as new objects, one private fallback per person.
variable {V H : Type}
abbrev Assignment (V H : Type) := V → Option H

def value (r : V → H → Nat) (p : V) : Option H → Nat
  | none => 0
  | some a => r p a

def Valid (r : V → H → Nat) (M : Assignment V H) :=
  (∀ p a, M p = some a → 0 < r p a) ∧
  ∀ p q a, M p = some a → M q = some a → p=q

def Gain (r : V → H → Nat) (N M : Assignment V H) (p : V) :=
  value r p (M p) < value r p (N p)

def AtMost (voters : List V) (r : V → H → Nat) (b : Nat) :=
  ∃ M, Valid r M ∧ ∀ N, Valid r N → Packing.tally (Gain r N M) voters ≤ b

structure Completion (r : V → H → Nat) (f : V → H ⊕ V → Nat) : Prop where
  complete : ∀ p a, 0 < f p a
  strict : ∀ p a b, f p a = f p b → a=b
  preserve : ∀ p a b, 0 < r p a → 0 < r p b →
    (f p (.inl a) < f p (.inl b) ↔ r p a < r p b)
  before : ∀ p a, f p (.inr p) < f p (.inl a) ↔ 0 < r p a
  privateBest : ∀ p q, f p (.inr q) ≤ f p (.inr p)

def extend (M : Assignment V H) : Assignment V (H ⊕ V) :=
  fun p => some (match M p with | some a => .inl a | none => .inr p)

def project (r : V → H → Nat) (M : Assignment V (H ⊕ V)) : Assignment V H :=
  fun p => match M p with
    | some (.inl a) => if 0 < r p a then some a else none
    | _ => none

variable {r : V → H → Nat} {f : V → H ⊕ V → Nat}

theorem extendValid (c : Completion r f) {M : Assignment V H} (h : Valid r M) :
    Valid f (extend M) := by
  refine ⟨fun p a _ => c.complete p a,?_⟩
  intro p q a hp hq
  have eq := hp.trans hq.symm
  unfold extend at eq
  cases l : M p <;> cases t : M q <;> simp [l,t] at eq
  · exact eq
  · exact h.2 p q _ l (eq.symm ▸ t)

theorem projSome (r : V → H → Nat) (M : Assignment V (H ⊕ V)) (p : V) (a : H) :
    project r M p = some a ↔ M p = some (.inl a) ∧ 0 < r p a := by
  unfold project
  cases h : M p with
  | none => simp
  | some obj =>
    cases obj with
    | inr q => simp
    | inl b =>
      by_cases e : b=a
      · subst b; simp; omega
      · simp [e]

theorem projectValid {M : Assignment V (H ⊕ V)} (h : Valid f M) :
    Valid r (project r M) := by
  simp only [Valid,projSome]
  exact ⟨fun _ _ e => e.2,fun p q a e d => h.2 p q (.inl a) e.1 d.1⟩

theorem tailBound (c : Completion r f) (M : Assignment V (H ⊕ V)) (p : V)
    (h : project r M p = none) : value f p (M p) ≤ f p (.inr p) := by
  cases e : M p with
  | none => exact Nat.le_of_lt (c.complete p _)
  | some a =>
    cases a with
    | inr q => exact c.privateBest p q
    | inl a =>
      apply Nat.le_of_not_gt
      intro up
      have t := (projSome r M p a).mpr ⟨e,(c.before p a).mp up⟩
      rw [h] at t
      contradiction

-- Against an extended incumbent no tail assignment can gain.
theorem projectGain (c : Completion r f) {M : Assignment V H} (h : Valid r M)
    (N : Assignment V (H ⊕ V)) (p : V) (g : Gain f N (extend M) p) :
    Gain r (project r N) M p := by
  have floor : f p (.inr p) ≤ value f p (extend M p) := by
    unfold extend
    cases e : M p with
    | none => exact Nat.le_refl _
    | some a => exact Nat.le_of_lt ((c.before _ _).mpr (h.1 _ _ e))
  unfold Gain at g ⊢
  cases z : project r N p with
  | none => have := tailBound c N p z; omega
  | some b =>
    obtain ⟨e,v⟩ := (projSome _ _ _ _).mp z
    rw [e] at g
    unfold extend at g
    cases u : M p with
    | none => exact v
    | some a =>
      rw [u] at g
      exact (c.preserve _ _ _ (h.1 _ _ u) v).mp g

-- Against any completed incumbent an original gain survives.
theorem extendGain (c : Completion r f) {N : Assignment V H} (h : Valid r N)
    (M : Assignment V (H ⊕ V)) (p : V) (g : Gain r N (project r M) p) :
    Gain f (extend N) M p := by
  unfold Gain at g ⊢
  unfold extend
  cases e : N p with
  | none => rw [e,value] at g; omega
  | some b =>
    rw [e] at g
    have v := h.1 _ _ e
    cases u : project r M p with
    | none => exact Nat.lt_of_le_of_lt (tailBound c M p u) ((c.before _ _).mpr v)
    | some a =>
      obtain ⟨w,t⟩ := (projSome _ _ _ _).mp u
      rw [u] at g
      rw [w]
      exact (c.preserve _ _ _ t v).mpr g

theorem compare (vs : List V) (P Q : V → Prop) (h : ∀ p, P p → Q p) :
    Packing.tally P vs ≤ Packing.tally Q vs := by
  classical
  induction vs with
  | nil => exact Nat.le_refl _
  | cons a vs ih =>
    rw [Packing.tally,Packing.tally]
    by_cases p : P a
    · simp only [p,h a p,↓reduceIte]; omega
    · simp only [p,↓reduceIte]; omega

theorem fallback (vs : List V) (b : Nat) (c : Completion r f) :
    AtMost vs r b ↔ AtMost vs f b := by
  constructor
  · rintro ⟨M,h,low⟩
    refine ⟨extend M,extendValid c h,?_⟩
    intro N hn
    exact Nat.le_trans (compare vs _ _ (projectGain c h N)) (low _ (projectValid hn))
  · rintro ⟨M,h,low⟩
    refine ⟨project r M,projectValid h,?_⟩
    intro N hn
    exact Nat.le_trans (compare vs _ _ (extendGain c hn M)) (low _ (extendValid c hn))

def listed (_ : Unit) (a : Bool) := if a then 1 else 0
def full (_ : Unit) : Bool ⊕ Unit → Nat
  | .inl true => 3
  | .inl false => 1
  | .inr _ => 2

theorem exampleCompletion : Completion listed full := by
  constructor
  · intro p a; cases a with
    | inl b => cases b <;> exact Nat.succ_pos _
    | inr _ => exact Nat.succ_pos _
  · intro p a b
    cases p
    cases a with
    | inl a =>
      cases b with
      | inl b => cases a <;> cases b <;> decide
      | inr b => cases a <;> cases b <;> decide
    | inr a =>
      cases b with
      | inl b => cases a <;> cases b <;> decide
      | inr b => cases a <;> cases b <;> decide
  · intro p a b; cases p; cases a <;> cases b <;> decide
  · intro p a; cases p; cases a <;> decide
  · intro p q; cases p; cases q; decide

#print axioms extendValid
#print axioms projectValid
#print axioms projectGain
#print axioms extendGain
#print axioms fallback
#print axioms exampleCompletion
end Fallback
