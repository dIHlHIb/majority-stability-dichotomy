-- Copyright (c) 2026 dIHlHIb. MIT.
import Helpers

namespace Helpers

private theorem perm {i j k : Idx} (h : Diff i j k) :
    Diff j i k ∧ Diff i k j ∧ Diff j k i ∧ Diff k i j ∧ Diff k j i :=
  ⟨⟨Ne.symm h.1,h.2.2,h.2.1⟩,⟨h.2.2,Ne.symm h.2.1,h.1⟩,
   ⟨h.2.1,Ne.symm h.2.2,Ne.symm h.1⟩,⟨Ne.symm h.2.2,h.1,Ne.symm h.2.1⟩,
   ⟨Ne.symm h.2.1,Ne.symm h.1,Ne.symm h.2.2⟩⟩

private theorem available {g : Group} (p : Profile g) (i : Idx) : Use (g i) 4 :=
  useU _ (p.shape i) (p.u i)

private theorem bothSplit {g : Group} (p : Profile g) (e : Bool)
    {i j k : Idx} (h : Diff i j k) (s : ∀ t, Split (g t))
    (lo : (g i).z < zRank i k) (hi : (g k).z < zRank k i) : Play g e 6 := by
  have a := s i
  have b := s k
  unfold Split at a b
  -- p_k x_k already gives one vote even when w is unavailable.
  exact Play.cross i j k h ⟨lo,a.2.1⟩ (available p j) (.inl ⟨hi,.inl b.2.1⟩)

private theorem splitPair {g : Group} (p : Profile g) (e : Bool)
    (s : ∀ t, Split (g t)) {i j k : Idx} (h : Diff i j k)
    (pair : (g i).z=zRank i j ∧ (g j).z=zRank j i ∧ Ordinary (g k)) :
    Play g e 6 := by
  obtain ⟨a,b,c⟩ := pair
  have hk := (s k).1
  unfold Ordinary at c
  rcases ranks i j k h with r|r
  · have := ranks j k i (perm h).2.2.1
    apply bothSplit p e (perm h).1 s <;> omega
  · have := ranks i k j (perm h).2.1
    apply bothSplit p e h s <;> omega

theorem allSplit {g : Group} (p : Profile g) (e : Bool) (s : ∀ t, Split (g t)) :
    Play g e 6 := by
  have h : Diff 0 1 2 := by unfold Diff; decide
  rcases p.pairs 0 1 2 h with a|b|c|d
  · have x := (s 0).1
    have y := (s 2).1
    unfold Ordinary at a
    apply bothSplit p e h s
    · change (g 0).z < 5; omega
    · change (g 2).z < 6; omega
  · exact splitPair p e s h b
  · exact splitPair p e s (perm h).2.1 c
  · exact splitPair p e s (perm h).2.2.1 d

private theorem finish (a : Held) (h : Shape a) (n : ¬Split a) (o : Ordinary a)
    (c : mid a = 0) (r : Nat) (hr : 5 ≤ r) : Finish a r true := by
  have := clearW a h c
  unfold Shape Split at h
  unfold Split at n
  unfold Ordinary at o
  unfold Finish
  simp only [true_and]
  omega

-- If both other triangles refuse w, the four qualifying partners
-- have all been used, and their two z's must be paired together.
theorem tight {g : Group} (p : Profile g) {i j k : Idx} (h : Diff i j k)
    (nk : ¬Split (g k)) (iW : ¬Use (g i) 3) (jW : ¬Use (g j) 3) :
    Play g true 6 := by
  obtain ⟨si,ci,zi⟩ := cannotW _ (p.shape i) iW
  obtain ⟨sj,cj,zj⟩ := cannotW _ (p.shape j) jW
  have cap := p.capacity i j k h
  have a := zi (by omega)
  have b := zj (by omega)
  have o : (g i).z=zRank i j ∧ (g j).z=zRank j i ∧ Ordinary (g k) := by
    rcases p.pairs i j k h with x|x|x|x
    · exact False.elim (x.1.elim (by omega) (by have := si.1; omega))
    · exact x
    · exact False.elim (x.2.2.elim (by omega) (by have := sj.1; omega))
    · exact False.elim (x.2.2.elim (by omega) (by have := si.1; omega))
  have endGame := finish _ (p.shape k) nk o.2.2 (by omega)
  rcases ranks i j k h with r|r
  · have := ranks j k i (perm h).2.2.1
    exact Play.cross j i k (perm h).1 ⟨by omega,sj.2.1⟩ (available p i) (endGame _ (by omega))
  · have := ranks i k j (perm h).2.1
    exact Play.cross i j k h ⟨by omega,si.2.1⟩ (available p j) (endGame _ (by omega))

private theorem others : ∀ k : Idx, ∃ i j, Diff i j k := by
  intro k
  have seq : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
  rcases seq k with rfl|rfl|rfl
  · exact ⟨1,2,by unfold Diff; decide⟩
  · exact ⟨0,2,by unfold Diff; decide⟩
  · exact ⟨0,1,by unfold Diff; decide⟩

theorem groupLemma {g : Group} (p : Profile g) :
    (∃ n, Play g false n ∧ 5 ≤ n) ∧ Play g true 6 := by
  by_cases all : ∀ i, Split (g i)
  · exact ⟨⟨6,allSplit p false all,by decide⟩,allSplit p true all⟩
  obtain ⟨k,nk⟩ := Classical.not_forall.mp all
  obtain ⟨i,j,h⟩ := others k
  have u := unsplit _ (p.shape k) nk
  constructor
  · refine ⟨5,Play.parallel i k j (perm h).2.1 (available p i) (u 3 (by decide)) ?_,
      Nat.le_refl _⟩
    have s := p.shape j
    unfold Shape Split at s
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  · by_cases w : Use (g j) 3
    · exact Play.parallel i j k h (available p i) w (u 2 (by decide))
    by_cases v : Use (g i) 3
    · exact Play.parallel j i k (perm h).1 (available p j) v (u 2 (by decide))
    exact tight p h nk v w

def base : Group := fun _ => ⟨7,1,2⟩

theorem groupExample : Profile base := by
  constructor
  · intro i
    exact .inr (.inl ⟨rfl,rfl,show 2 < 7 by decide⟩)
  · intro i; exact Nat.zero_le _
  · intro i j k _; exact Nat.zero_le _
  · intro i j k _
    exact .inl ⟨.inr rfl,.inr rfl,.inr rfl⟩

theorem sharpPlay : ¬ Play base false 6 := by
  intro h
  cases h with
  | cross i j k _ first _ _ =>
    have t := first.1
    change 7 < zRank i k at t
    unfold zRank at t
    split at t <;> omega

#print axioms sharpPlay
#print axioms allSplit
#print axioms tight
#print axioms groupLemma
#print axioms groupExample
end Helpers
