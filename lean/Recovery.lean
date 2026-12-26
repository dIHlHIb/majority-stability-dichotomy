-- Copyright (c) 2026 dIHlHIb. MIT.
import Charges
import Group

namespace Triangles
open Packing

variable {C X : Type}

def touches (F : Formula C X) (c : C) (x : X) := ∃ i, F.var (c,i) = x
def vars (F : Formula C X) (c : C) :=
  [F.var (c,0),F.var (c,1),F.var (c,2)]
def Bounded (F : Formula C X) (cs : List C) :=
  ∀ x, tally (fun c => touches F c x) cs ≤ 5

theorem positions (F : Formula C X) (c : C) (x : X) :
    touches F c x ↔ x ∈ vars F c := by
  have three : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  simp only [vars,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,h⟩
    rcases three i with rfl|rfl|rfl <;> simp [h]
  · rintro (h|h|h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩
    · exact ⟨2,h.symm⟩

private theorem monoTally {l s : List C} (sub : l.Sublist s) (P : C → Prop) :
    tally P l ≤ tally P s := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [tally]; omega
  | cons₂ _ _ ih => rw [tally,tally]; omega

-- Remove clauses touching marked variables or any of the three
-- variables of a previously selected clause.
theorem prune (F : Formula C X) (cs : List C) (limit : Bounded F cs) (xs : List X) :
    ∃ ds : List C, ds.Sublist cs ∧ cs.length ≤ ds.length + 5*xs.length ∧
      ∀ c ∈ ds, ∀ x ∈ xs, ¬touches F c x := by
  classical
  induction xs with
  | nil => exact ⟨cs,List.Sublist.refl _,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨ds,sub,size,avoid⟩ := ih
    let drop := fun c => decide (¬touches F c x)
    have exactSize (l : List C) :
        l.length = (l.filter drop).length + tally (fun c => touches F c x) l := by
      induction l with
      | nil => rfl
      | cons c l ih =>
        by_cases h : touches F c x <;>
          simp [List.filter,drop,h,tally] at ih ⊢ <;> omega
    have loss := Nat.le_trans (monoTally sub _) (limit x)
    refine ⟨ds.filter drop,(List.filter_sublist).trans sub,?_,?_⟩
    · have := exactSize ds
      rw [List.length_cons]
      omega
    · intro c h y hy
      obtain ⟨hc,ok⟩ := List.mem_filter.mp h
      rcases List.mem_cons.mp hy with rfl|mem
      · exact of_decide_eq_true ok
      · exact avoid c hc _ mem

def Separate (F : Formula C X) (a b : C) : Prop :=
  ∀ x, touches F a x → ¬touches F b x

theorem greedy (F : Formula C X) (k : Nat) (cs : List C) (limit : Bounded F cs)
    (enough : 15*k ≤ cs.length) :
    ∃ ds : List C, ds.length=k ∧ (∀ c ∈ ds, c ∈ cs) ∧ ds.Pairwise (Separate F) := by
  induction k generalizing cs with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    cases cs with
    | nil => simp at enough; omega
    | cons c cs =>
      obtain ⟨es,sub,bound,clean⟩ := prune F (c::cs) limit (vars F c)
      have n : (vars F c).length=3 := rfl
      obtain ⟨ds,size,incl,apart⟩ := ih es
        (fun x => Nat.le_trans (monoTally sub _) (limit x)) (by omega)
      refine ⟨c::ds,by simp [size],?_,List.pairwise_cons.mpr ⟨?_,apart⟩⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · simp
        · exact sub.subset (incl _ h)
      · intro a ha x hx
        exact clean _ (incl _ ha) x ((positions _ _ _).mp hx)

-- The input list consists of false clauses for the read assignment.
-- Either use marked V helpers, or free a separate D for each group.
theorem recover (F : Formula C X) (read : X → Bool) (cs : List C) (marks : List X)
    (groups : Nat) (bad : ∀ c ∈ cs, ¬satisfied F read c) (limit : Bounded F cs)
    (many : 20*groups ≤ cs.length) :
    groups ≤ marks.length ∨
    ∃ ds : List C, ds.length=groups ∧ ds.Pairwise (Separate F) ∧
      ∀ c ∈ ds, c ∈ cs ∧ ∀ i,
        F.var (c,i) ∉ marks ∧ read (F.var (c,i)) ≠ F.sign (c,i) := by
  by_cases h : groups ≤ marks.length
  · exact .inl h
  obtain ⟨es,sub,size,clean⟩ := prune F cs limit marks
  obtain ⟨ds,n,inc,sep⟩ := greedy F groups es
    (fun x => Nat.le_trans (monoTally sub _) (limit x)) (by omega)
  refine .inr ⟨ds,n,sep,?_⟩
  intro c hc
  have e := inc _ hc
  have a := sub.subset e
  exact ⟨a,fun i => ⟨fun m => clean _ e _ m ⟨i,rfl⟩,fun u => bad _ a ⟨i,u⟩⟩⟩

-- Helper baseline, then either one marked gain or one extra group
-- vote per group. The construction of the global matching is separate.
theorem scores (m v groups : Nat) :
    let t := 2*m+2*v+6*groups
    let s := m+2*v+3*groups
    2*s+2*m+5*groups+groups = 2*t ∧ 2*s+2*m+6*groups = 2*t := by
  dsimp only
  omega

-- Twenty all-positive clauses on pairwise distinct variables.
def sample : Formula Nat (Nat × Fin 3) := ⟨id,fun _ => true⟩

theorem sampleBounded : Bounded sample (List.range 20) := by
  classical
  intro x
  let p := fun c => touches sample c x
  have eq (c) (h : p c) : c=x.1 := by
    obtain ⟨i,hi⟩ := h
    exact congrArg Prod.fst (show (c,i)=x from hi)
  have zero (s : List Nat) (h : x.1 ∉ s) : tally p s = 0 := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      simp only [List.mem_cons,not_or] at h
      rw [tally,if_neg (fun z => h.1 (eq _ z).symm),ih h.2]
  have once (s : List Nat) (d : s.Nodup) : tally p s ≤ 1 := by
    induction s with
    | nil => exact Nat.zero_le _
    | cons a s ih =>
      obtain ⟨no,tail⟩ := List.nodup_cons.mp d
      rw [tally]
      by_cases h : p a
      · rw [if_pos h,zero s (by rw [← eq a h]; exact no)]
        exact Nat.le_refl _
      · rw [if_neg h,Nat.zero_add]; exact ih tail
  exact Nat.le_trans (once _ List.nodup_range) (by decide)

theorem exampleRecovery :
    ∃ ds : List Nat, ds.length=1 ∧ ds.Pairwise (Separate sample) ∧
      ∀ c ∈ ds, c ∈ List.range 20 ∧ ∀ i,
        sample.var (c,i) ∉ [] ∧ false ≠ sample.sign (c,i) := by
  have h := recover sample (fun _ => false) (List.range 20) [] 1
    (by intro c _; simp [satisfied,sample]) sampleBounded (by simp)
  exact h.resolve_left (by decide)

#print axioms positions
#print axioms prune
#print axioms greedy
#print axioms recover
#print axioms scores
#print axioms sampleBounded
#print axioms exampleRecovery
end Triangles
