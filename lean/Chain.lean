-- Copyright (c) 2026 dIHlHIb. MIT.
import Switches

namespace Switches

-- Counting by assigning distinct objects from a finite pool.
theorem charge {α β : Type} [DecidableEq β] (items : List α) (pool : List β)
    (f : α → β) (ok : ∀ a ∈ items, f a ∈ pool)
    (once : items.Pairwise (fun a b => f a ≠ f b)) : items.length ≤ pool.length := by
  induction items generalizing pool with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨fresh,pairs⟩ := List.pairwise_cons.mp once
    have yes := ok a (by simp)
    have small := ih (pool.erase (f a)) (by
      intro b hb
      exact (List.mem_erase_of_ne (Ne.symm (fresh b hb))).mpr (ok b (by simp [hb]))) pairs
    rw [List.length_erase_of_mem yes] at small
    cases pool with
    | nil => simp at yes
    | cons b bs => simp at small ⊢; omega

-- One private chain after contracting J. Slots 1,...,n denote the
-- complementary cycle pairs. 0 and n+1 are the two terminal ports.
-- A true literal separates its entry pair from its exit pair. Keep
-- even inactive links as an upper bound. All links work on failure.
abbrev Edge := Nat × Nat

def Matching (n : Nat) (allowed : Nat → Prop) (l : List Edge) : Prop :=
  l.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) ∧
  ∀ e ∈ l, e.1 ≤ n ∧ 1 ≤ e.2 ∧ e.2 ≤ n+1 ∧
    (e.2=e.1 ∨ (e.2=e.1+1 ∧ allowed e.1))

-- A closed gap at j gives a cover of size n. Take right ports up
-- through j, then left ports strictly after j.
theorem closed {n j : Nat} {allowed : Nat → Prop} {l : List Edge}
    (legal : Matching n allowed l) (inside : j ≤ n) (gap : ¬allowed j) : l.length ≤ n := by
  let label : Edge → Nat := fun e => if e.1 ≤ j then e.2 else e.1
  have index (e) (h : e ∈ l) :
      1 ≤ label e ∧ label e ≤ n ∧ (label e ≤ j ↔ e.1 ≤ j) := by
    obtain ⟨u,v,_,a⟩ := legal.2 e h
    have z : e.2=e.1 ∨ (e.2=e.1+1 ∧ e.1 ≠ j) :=
      a.imp_right (fun u => ⟨u.1,fun e => gap (e ▸ u.2)⟩)
    unfold label
    split <;> omega
  have bound := charge l (List.range n) (fun e => label e-1) (by
    intro e he
    have := index e he
    rw [List.mem_range]
    change label e-1 < n
    omega) (by
      apply legal.1.imp_of_mem
      intro a b ha hb ne
      have x := index a ha
      have y := index b hb
      have diff : label a ≠ label b := by
        intro e
        have iff : a.1 ≤ j ↔ b.1 ≤ j := by rw [← x.2.2,← y.2.2,e]
        by_cases i : a.1 ≤ j
        · have t := iff.mp i
          exact ne.2 (by simpa only [label,if_pos i,if_pos t] using e)
        · have t : ¬b.1 ≤ j := fun f => i (iff.mpr f)
          exact ne.1 (by simpa only [label,if_neg i,if_neg t] using e)
      change label a-1 ≠ label b-1
      omega)
  simpa using bound

theorem diagonal (n : Nat) (allowed : Nat → Prop) :
    ∃ l, Matching n allowed l ∧ l.length=n := by
  refine ⟨(List.range n).map (fun i => (i+1,i+1)),⟨?_,?_⟩,by simp⟩
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (by intro a b h; dsimp; omega)
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hi
    exact ⟨hi,by omega,by omega,Or.inl rfl⟩

theorem augment (n : Nat) (allowed : Nat → Prop) :
    (∃ l, Matching n allowed l ∧ n < l.length) ↔ ∀ j, j ≤ n → allowed j := by
  constructor
  · rintro ⟨l,h,u⟩ j hj
    exact Classical.byContradiction fun bad => Nat.not_le_of_gt u (closed h hj bad)
  · intro all
    refine ⟨(List.range (n+1)).map (fun i => (i,i+1)),⟨?_,?_⟩,by simp⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (by intro a b h; dsimp; omega)
    · intro e he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      rw [List.mem_range] at hi
      have b : i ≤ n := by omega
      exact ⟨b,by omega,hi,Or.inr ⟨rfl,all _ b⟩⟩

def gates : List (Bool × Bool) → List Bool
  | [] => [true]
  | (b,s)::xs => if b=s then true::false::gates xs else true::gates xs

theorem clauseMatching (xs : List (Bool × Bool)) :
    let gs := gates xs
    (∃ l, Matching (gs.length-1) (fun j => gs[j]? = some true) l ∧ gs.length-1 < l.length)
      ↔ ∀ t ∈ xs, t.1 ≠ t.2 := by
  have len : 0 < (gates xs).length := by
    cases xs with
    | nil => decide
    | cons p l =>
      cases p
      rw [gates]
      split <;> simp
  have eq : (∀ b ∈ gates xs, b=true) ↔ ∀ t ∈ xs, t.1 ≠ t.2 := by
    induction xs with
    | nil => simp [gates]
    | cons p l ih =>
      obtain ⟨b,s⟩ := p
      have ne : 0 < (gates l).length := by
        cases l with
        | nil => decide
        | cons t l => cases t; rw [gates]; split <;> simp
      by_cases h : b=s
      · simp [gates,h]
      · simp only [gates,if_neg h,List.forall_mem_cons,ih ne]
        simp [h]
  dsimp only
  rw [augment,← eq]
  constructor
  · intro h b hb
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hb
    have q := h i (by omega)
    rw [List.getElem?_eq_getElem hi,he] at q
    exact Option.some.inj q
  · intro h j hj
    have lt : j < (gates xs).length := by omega
    rw [List.getElem?_eq_getElem lt,h _ (List.getElem_mem lt)]

theorem chainExample :
    Matching 2 (fun j => j ≠ 1) [(1,1),(2,2)] ∧
    Matching 2 (fun _ => True) [(0,1),(1,2),(2,3)] := by
  simp [Matching,List.pairwise_cons]

#print axioms charge
#print axioms closed
#print axioms diagonal
#print axioms augment
#print axioms clauseMatching
#print axioms chainExample
end Switches
