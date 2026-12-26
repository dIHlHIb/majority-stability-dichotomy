-- Copyright (c) 2026 dIHlHIb. MIT.
import Group

namespace Helpers

inductive Aid where
  | u | w | d
  deriving DecidableEq
inductive Seat where
  | z (i : Idx)
  | p (i : Idx)
  | x (i : Idx)
  | aux (h : Aid)
  deriving DecidableEq

open Seat
open Aid

def level : Aid → Nat
  | u => 4
  | w => 3
  | d => 2

def old (g : Group) : Seat → Nat
  | z i => (g i).z
  | p i => (g i).p
  | x i => (g i).x
  | aux _ => 0

-- Score only the nine demand voters. Other edges get zero credit,
-- so it suffices to display gains along these local choices.
def offer : Seat → Seat → Nat
  | aux _, _ => 0
  | _, aux h => level h
  | z i, p j | p i, x j | x i, z j => if i=j then 7 else 0
  | z i, z j => if i=j then 0 else zRank i j
  | z i, x j | p i, z j | x i, p j => if i=j then 1 else 0
  | _, _ => 0

abbrev Edges := List (Seat × Seat)

def used : Edges → List Seat
  | [] => []
  | (a,b)::l => a::b::used l

def vote (g : Group) (a b : Seat) := if old g a < offer a b then 1 else 0

def votes (g : Group) : Edges → Nat
  | [] => 0
  | (a,b)::l => vote g a b + vote g b a + votes g l

-- Regions describe which seats a local matching may occupy.
def Wins (g : Group) (A : Seat → Prop) (n : Nat) :=
  ∃ l : Edges, (used l).Nodup ∧ (∀ a ∈ used l, A a) ∧ n ≤ votes g l

variable {g : Group} {A B : Seat → Prop} {m n : Nat}

theorem single {a b : Seat} (ne : a ≠ b) (ha : A a) (hb : A b)
    (yes : old g a < offer a b) : Wins g A 1 := by
  refine ⟨[(a,b)],by simp [used,ne],by simp [used,ha,hb],?_⟩
  rw [votes,vote,if_pos yes]
  omega

theorem both {a b : Seat} (ne : a ≠ b) (ha : A a) (hb : A b)
    (yes : old g a < offer a b) (also : old g b < offer b a) : Wins g A 2 := by
  refine ⟨[(a,b)],by simp [used,ne],by simp [used,ha,hb],?_⟩
  simp [votes,vote,yes,also]

theorem weaken (a : Wins g A n) (sub : ∀ v, A v → B v) : Wins g B n := by
  obtain ⟨l,h,r,t⟩ := a
  exact ⟨l,h,fun v hv => sub v (r v hv),t⟩

theorem join (a : Wins g A m) (b : Wins g B n) (sep : ∀ v, A v → B v → False) :
    Wins g (fun v => A v ∨ B v) (m+n) := by
  obtain ⟨l,hl,rl,tl⟩ := a
  obtain ⟨s,hs,rs,ts⟩ := b
  have concat (q : Edges) : used (q++s) = used q ++ used s := by
    induction q with
    | nil => rfl
    | cons e l ih => cases e; simp [used,ih]
  have sum (q : Edges) : votes g (q++s) = votes g q + votes g s := by
    induction q with
    | nil => simp [votes]
    | cons e l ih => cases e; simp [votes,ih,Nat.add_assoc]
  refine ⟨l++s,?_,?_,?_⟩
  · rw [concat,List.Nodup,List.pairwise_append]
    refine ⟨hl,hs,?_⟩
    intro v hv y hy eq
    subst y
    exact sep v (rl _ hv) (rs _ hy)
  · rw [concat]
    intro v hv
    exact (List.mem_append.mp hv).imp (rl v) (rs v)
  · rw [sum]; exact Nat.add_le_add tl ts

def lane (i : Idx) (h : Aid) : Seat → Prop
  | z j | p j | x j => j=i
  | aux k => k=h

def area (extra : Bool) (v : Seat) := v ≠ aux d ∨ extra=true

def region (i : Idx) (h : Aid) (e : Bool) (v : Seat) := lane i h v ∧ area e v

theorem apart {i j : Idx} {h f : Aid} (neq : i≠j) (ne : h≠f) {e : Bool} :
    ∀ v, region i h e v → region j f e v → False := by
  intro v a b
  have l := a.1
  have r := b.1
  cases v <;> simp only [lane] at l r <;> first | exact neq (l.symm.trans r) | exact ne (l.symm.trans r)

-- Two disjoint edges each contribute their first endpoint's vote.
theorem twoVotes {a b c f : Seat}
    (nd : [a,b,c,f].Nodup) (ra : A a) (rb : A b) (rc : A c) (rf : A f)
    (first : old g a < offer a b) (second : old g c < offer c f) : Wins g A 2 := by
  refine ⟨[(a,b),(c,f)],nd,by simp [used,ra,rb,rc,rf],?_⟩
  simp only [votes,vote,if_pos first,if_pos second]
  omega

theorem assisted {i : Idx} {h : Aid} {e : Bool} (ok : h≠d ∨ e=true)
    (t : Use (g i) (level h)) : Wins g (region i h e) 2 := by
  rcases t with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · apply twoVotes (a := z i) (b := aux h) (c := p i) (f := x i)
    all_goals simp [List.nodup_cons,region,lane,area,ok,old,offer,a,b]
  · apply twoVotes (a := p i) (b := aux h) (c := x i) (f := z i)
    all_goals simp [List.nodup_cons,region,lane,area,ok,old,offer,a,b]
  · apply twoVotes (a := x i) (b := aux h) (c := z i) (f := p i)
    all_goals simp [List.nodup_cons,region,lane,area,ok,old,offer,a,b]

theorem internal {i : Idx} (t : (g i).z < 7 ∨ (g i).p < 7 ∨ (g i).x < 7) :
    Wins g (region i d false) 1 := by
  rcases t with a|a|a
  · apply single (a := z i) (b := p i)
    all_goals simp [region,lane,area,old,offer,a]
  · apply single (a := p i) (b := x i)
    all_goals simp [region,lane,area,old,offer,a]
  · apply single (a := x i) (b := z i)
    all_goals simp [region,lane,area,old,offer,a]

#print axioms join
#print axioms assisted
#print axioms internal
end Helpers
