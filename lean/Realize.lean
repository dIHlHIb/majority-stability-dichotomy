-- Copyright (c) 2026 dIHlHIb. MIT.
import Votes

namespace Helpers
open Seat
open Aid

-- Cross edge z_i z_k and p_i x_i. In the last case use w and d
-- separately since z_k may not prefer z_i to its own successor.
theorem crossing {g : Group} {i k : Idx} {e : Bool} (ne : i≠k)
    (first : (g i).z < zRank i k ∧ (g i).p < 7)
    (last : Finish (g k) (zRank k i) e) :
    Wins g (fun v => region i w e v ∨ region k d e v) 4 := by
  obtain ⟨zi,pi⟩ := first
  rcases last with ⟨zk,pk|xk⟩|⟨rfl,xk,pk⟩
  · refine ⟨[(z i,z k),(p i,x i),(p k,x k)],?_,?_,?_⟩
    · simp [used,List.nodup_cons,ne,Ne.symm ne]
    · simp [used,region,lane,area]
    · simp [votes,vote,offer,old,ne,Ne.symm ne,zi,pi,zk,pk]
      omega
  · refine ⟨[(z i,z k),(p i,x i),(x k,aux w)],?_,?_,?_⟩
    · simp [used,List.nodup_cons,ne,Ne.symm ne]
    · simp [used,region,lane,area]
    · simp [votes,vote,offer,old,level,ne,Ne.symm ne,zi,pi,zk,xk]
      omega
  · refine ⟨[(z i,z k),(p i,x i),(x k,aux w),(p k,aux d)],?_,?_,?_⟩
    · simp [used,List.nodup_cons,ne,Ne.symm ne]
    · simp [used,region,lane,area]
    · simp [votes,vote,offer,old,level,ne,Ne.symm ne,zi,pi,xk,pk]
      omega

theorem realize {g : Group} {e : Bool} {n : Nat} (play : Play g e n) :
    Wins g (area e) n := by
  cases play with
  | parallel i j k disj a b c =>
    have uWin : Wins g (region i u e) 2 := assisted (.inl (by decide)) a
    have wWin : Wins g (region j w e) 2 := assisted (.inl (by decide)) b
    have dWin : Wins g (region k d e) (if e then 2 else 1) := by
      cases e
      · exact internal c
      · exact assisted (.inr rfl) c
    have pair := join uWin wWin (apart disj.1 (by decide))
    have all := join pair dWin (by
      rintro v (x|x) y
      · exact apart disj.2.2 (by decide) v x y
      · exact apart disj.2.1 (by decide) v x y)
    have q := weaken all (B := area e) (by
      rintro _ ((x|x)|x) <;> exact x.2)
    cases e <;> exact q
  | cross i j k disj a b c =>
    have y := crossing disj.2.2 a c
    have uWin : Wins g (region j u e) 2 := assisted (.inl (by decide)) b
    have all := join y uWin (by
      rintro v (x|x) t
      · exact apart disj.1 (by decide) v x t
      · exact apart (Ne.symm disj.2.1) (by decide) v x t)
    exact weaken all (by rintro _ ((x|x)|x) <;> exact x.2)

-- Count actual strict improvements in two possibly different
-- matchings of the nine demand voters and available helpers.
theorem groupMatch {g : Group} (p : Profile g) :
    Wins g (area false) 5 ∧ Wins g (area true) 6 := by
  obtain ⟨⟨_,a,n⟩,b⟩ := groupLemma p
  obtain ⟨l,ok,h,v⟩ := realize a
  exact ⟨⟨l,ok,h,Nat.le_trans n v⟩,realize b⟩

example := groupMatch groupExample

#print axioms crossing
#print axioms realize
#print axioms groupMatch
end Helpers
