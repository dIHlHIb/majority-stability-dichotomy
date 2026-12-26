-- Copyright (c) 2026 dIHlHIb. MIT.
import Chain

namespace Switches

abbrev Clause := List (Bool × Bool)
abbrev Batch := List Clause
def fails (xs : Clause) : Bool := xs.all (fun t => t.1 != t.2)

def PortMatching (xs : Clause) (l : List Edge) :=
  let gs := gates xs
  Matching (gs.length-1) (fun j => gs[j]? = some true) l

def slots (xs : Clause) := (gates xs).length-1
def baseCount (cs : Batch) := (cs.map slots).sum

theorem opens (xs : Clause) :
    (∃ l, PortMatching xs l ∧ slots xs < l.length) ↔ fails xs = true := by
  rw [show (∃ l, PortMatching xs l ∧ slots xs < l.length) ↔
    ∀ t ∈ xs, t.1 ≠ t.2 from clauseMatching xs]
  simp [fails]

-- Each private chain can use at most one starting terminal and one
-- ending terminal. If the source is absent at most n edges score.
theorem perChain {xs : Clause} {l : List Edge} (h : PortMatching xs l) :
    l.length ≤ slots xs + 1 ∧
    (slots xs < l.length → (∃ e ∈ l, e.1 = 0) ∧ fails xs = true) := by
  have unique := h.1.imp (S := fun a b => a.1 ≠ b.1) (fun u => u.1)
  have hi (e) (he : e ∈ l) : e.1 ≤ slots xs := (h.2 e he).1
  have a := charge l (List.range (slots xs+1)) Prod.fst
    (fun e he => List.mem_range.mpr (Nat.lt_succ_of_le (hi e he))) unique
  rw [List.length_range] at a
  refine ⟨a,fun big => ⟨?_,(opens xs).mp ⟨l,h,big⟩⟩⟩
  apply Classical.byContradiction
  intro no
  have q := charge l (List.range (slots xs)) (fun e => e.1-1)
    (fun e he => List.mem_range.mpr (by
      have pos : e.1 ≠ 0 := fun z => no ⟨e,he,z⟩
      have := hi e he
      change e.1-1 < slots xs
      omega)) (by
        apply unique.imp_of_mem
        intro e f he hf ne
        have l₁ : e.1 ≠ 0 := fun z => no ⟨e,he,z⟩
        have l₂ : f.1 ≠ 0 := fun z => no ⟨f,hf,z⟩
        change e.1-1 ≠ f.1-1
        omega)
  rw [List.length_range] at q
  omega

-- Read a collection of private matchings from left to right. A chain
-- using either terminal is charged one pair. A chain using only one
-- end can be replaced by its diagonal without losing score.
def internalOnly (xs : Clause) (l : List Edge) :=
  ∀ e ∈ l, 0 < e.1 ∧ e.2 ≤ slots xs

inductive Total : Batch → Nat → Nat → Prop where
  | nil (ell) : Total [] ell 0
  | free {xs cs l ell n} : PortMatching xs l → internalOnly xs l → Total cs ell n →
      Total (xs::cs) ell (l.length+n)
  | paid {xs cs l ell n} : PortMatching xs l → Total cs ell n →
      Total (xs::cs) (ell+1) (l.length+n)

theorem restrict {cs : Batch} {ell n : Nat} (h : Total cs ell n) :
    n ≤ baseCount cs + min ell (cs.countP fails) := by
  induction h with
  | nil => simp [baseCount]
  | @free xs cs l ell n a b _ ih =>
    have le : l.length ≤ slots xs := by
      apply Nat.le_of_not_gt
      intro big
      obtain ⟨e,he,z⟩ := ((perChain a).2 big).1
      have := (b e he).1
      omega
    rw [baseCount,List.map_cons,List.sum_cons,List.countP_cons]
    unfold baseCount at ih
    split <;> omega
  | @paid xs cs l ell n a _ ih =>
    have q := perChain a
    rw [baseCount,List.map_cons,List.sum_cons,List.countP_cons]
    unfold baseCount at ih
    by_cases big : slots xs < l.length
    · have bound := q.1
      rw [if_pos (q.2 big).2]
      clear q
      omega
    · clear q
      split <;> omega

private theorem move {cs : Batch} {ell a b : Nat} (h : Total cs ell a) (e : a=b) :
    Total cs ell b := e ▸ h

theorem attainable (cs : Batch) (ell : Nat) :
    Total cs ell (baseCount cs + min ell (cs.countP fails)) := by
  induction cs generalizing ell with
  | nil => simpa [baseCount] using Total.nil ell
  | cons xs cs ih =>
    by_cases both : 0 < ell ∧ fails xs = true
    · obtain ⟨l,h,big⟩ := (opens xs).mpr both.2
      have len := (perChain h).1
      have t := Total.paid h (ih (ell-1))
      rw [Nat.sub_add_cancel both.1] at t
      rw [baseCount,List.map_cons,List.sum_cons,List.countP_cons,if_pos both.2]
      unfold baseCount at t
      apply move t
      omega
    · let l := (List.range (slots xs)).map (fun i => (i+1,i+1))
      have a : PortMatching xs l ∧ internalOnly xs l := by
        have p : ∀ e ∈ l, 0 < e.1 ∧ e.1=e.2 ∧ e.2 ≤ slots xs := by
          intro e he
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
          exact ⟨Nat.succ_pos _,rfl,List.mem_range.mp hi⟩
        refine ⟨⟨?_,?_⟩,fun e he => ⟨(p e he).1,(p e he).2.2⟩⟩
        · unfold l
          rw [List.pairwise_map]
          exact List.pairwise_lt_range.imp (by intro a b h; dsimp; omega)
        · intro e he
          obtain ⟨u,v,w⟩ := p e he
          change e.1 ≤ slots xs ∧ _ ∧ e.2 ≤ slots xs+1 ∧ _
          exact ⟨by omega,by omega,by omega,.inl v.symm⟩
      have t := Total.free a.1 a.2 (ih ell)
      rw [baseCount,List.map_cons,List.sum_cons,List.countP_cons]
      unfold baseCount at t
      rw [show l.length = slots xs by simp [l]] at t
      apply move t
      by_cases yes : fails xs = true
      · have z : ell=0 := Nat.eq_zero_of_not_pos (fun u => both ⟨u,yes⟩)
        simp [z,Nat.add_assoc]
      · simp [yes,Nat.add_assoc]

theorem simultaneous (cs : Batch) (ell B : Nat) :
    (∀ n, Total cs ell n → n ≤ B) ↔ baseCount cs + min ell (cs.countP fails) ≤ B :=
  ⟨fun h => h _ (attainable cs ell),fun h _ t => Nat.le_trans (restrict t) h⟩

theorem twoPaths :
    Total [[(false,true)],[(true,false)]] 2 4 ∧
    (∀ n, Total [[(false,true)],[(true,false)]] 1 n → n ≤ 3) := by
  exact ⟨attainable _ 2,(simultaneous _ _ _).mpr (by decide)⟩

#print axioms opens
#print axioms perChain
#print axioms restrict
#print axioms attainable
#print axioms simultaneous
#print axioms twoPaths
end Switches
