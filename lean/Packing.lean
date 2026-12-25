import Std

/- §4. Arbitrary finite incidence instances, with one edge name and
two ordered ends per edge. A partial matching is indexed by object. -/
namespace Packing

variable {V E : Type}

structure Graph (V E : Type) where
  vertices : List V
  edges : List E
  vertexOnce : vertices.Nodup
  edgeOnce : edges.Nodup
  vertexAll : ∀ v, v ∈ vertices
  edgeAll : ∀ e, e ∈ edges
  tip : E → Bool → V
  distinct : ∀ e, tip e false ≠ tip e true

inductive Object (V E : Type) where
  | vertex (v : V)
  | edge (e : E)
  deriving DecidableEq

inductive Voter (V E : Type) where
  | localV (v : V)
  | dedicated (e : E) (copy : Bool)
  | incidence (e : E) (side : Bool)
  deriving DecidableEq

open Object Voter
abbrev Assignment (V E : Type) := Object V E → Option (Voter V E)
variable [DecidableEq V] [DecidableEq E] (G : Graph V E)

/-- Zero means unacceptable. Both copies of a dedicated edge voter
have a single choice. Each incidence puts its edge above its vertex. -/
def rank : Voter V E → Object V E → Nat
  | localV v, vertex w => if v = w then 1 else 0
  | dedicated e _, edge f => if e = f then 1 else 0
  | incidence e _, edge f => if e = f then 2 else 0
  | incidence e s, vertex w => if G.tip e s = w then 1 else 0
  | _, _ => 0

def Legal (M : Assignment V E) :=
  (∀ h p, M h = some p → 0 < rank G p h) ∧
  ∀ h k p, M h = some p → M k = some p → h = k

/-- Every assigned voter counts once, at the object won. No single can
gain. A former single has no incumbent object to beat. -/
def Gains (N M : Assignment V E) (h : Object V E) : Prop :=
  ∃ p, N h = some p ∧ ∀ k, M k = some p → rank G p k < rank G p h

noncomputable def tally {α : Type} (P : α → Prop) : List α → Nat
  | [] => 0
  | v::vs => by
    classical
    exact (if P v then 1 else 0) + tally P vs

noncomputable def score (N M : Assignment V E) :=
  tally (fun v => Gains G N M (vertex v)) G.vertices +
  tally (fun e => Gains G N M (edge e)) G.edges

def Independent (S : V → Prop) := ∀ e, ¬(S (G.tip e false) ∧ S (G.tip e true))

def Safe (M : Assignment V E) (v : V) :=
  M (vertex v) = some (localV v) ∧
  ∀ e s, G.tip e s = v → M (edge e) = some (incidence e s)

omit [DecidableEq V] [DecidableEq E] in
theorem safeIndependent (M : Assignment V E) : Independent G (Safe G M) := by
  intro e h
  have h₁ := h.1.2 e false rfl
  have h₂ := h.2.2 e true rfl
  rw [h₁] at h₂
  cases h₂

theorem noGain (M N : Assignment V E) (hn : Legal G N) (v : V)
    (h : Safe G M v) : ¬ Gains G N M (vertex v) := by
  rintro ⟨p,hp,improve⟩
  have pos := hn.1 _ _ hp
  cases p with
  | localV w =>
    by_cases e : w = v
    · subst w
      exact Nat.lt_irrefl _ (improve _ h.1)
    · simp [rank,e] at pos
  | dedicated e s => simp [rank] at pos
  | incidence e s =>
    by_cases f : G.tip e s = v
    · have := improve _ (h.2 e s f)
      simp [rank,f] at this
    · simp [rank,f] at pos

def Wants (M : Assignment V E) (v : V) (p : Voter V E) :=
  0 < rank G p (vertex v) ∧ ∀ k, M k = some p → rank G p k < rank G p (vertex v)

theorem admirer (M : Assignment V E) (hm : Legal G M) (v : V)
    (h : ¬ Safe G M v) : ∃ p, Wants G M v p := by
  by_cases e : M (vertex v) = some (localV v)
  · have bad : ¬ ∀ f s, G.tip f s = v → M (edge f) = some (incidence f s) :=
      fun z => h ⟨e,z⟩
    obtain ⟨f,b⟩ := Classical.not_forall.mp bad
    obtain ⟨s,b'⟩ := Classical.not_forall.mp b
    have tip : G.tip f s = v := by
      apply Classical.byContradiction
      exact fun he => b' (fun ht => False.elim (he ht))
    refine ⟨incidence f s,by simp [rank,tip],?_⟩
    intro k hk
    have pos := hm.1 _ _ hk
    cases k with
    | vertex w =>
      by_cases t : v = w
      · subst w; rw [e] at hk; cases hk
      · simp [rank,tip,t] at pos
    | edge g =>
      by_cases t : f = g
      · subst g; exact False.elim (b' (fun _ => hk))
      · simp [rank,t] at pos
  · refine ⟨localV v,by simp [rank],?_⟩
    intro k hk
    have pos := hm.1 _ _ hk
    cases k with
    | vertex w =>
      by_cases t : v = w
      · subst w; contradiction
      · simp [rank,t] at pos
    | edge g => simp [rank] at pos

/-- Every vertex assignment has a unique vertex in that voter's list.
If an edge assignment uses only dedicated voters there is no conflict. -/
theorem simpleMatching (M : Assignment V E)
    (hv : ∀ v p, M (vertex v) = some p → 0 < rank G p (vertex v))
    (he : ∀ e, ∃ s, M (edge e) = some (dedicated e s)) : Legal G M := by
  have edgeOnly (e : E) (p) (hp : M (edge e) = some p) : ∃ s, p = dedicated e s := by
    obtain ⟨s,hs⟩ := he e
    rw [hs] at hp
    exact ⟨s,(Option.some.inj hp).symm⟩
  constructor
  · intro o p ho
    cases o with
    | vertex v => exact hv v p ho
    | edge e =>
      obtain ⟨s,rfl⟩ := edgeOnly e p ho
      simp [rank]
  · intro o k p h₁ h₂
    cases o <;> cases k
    case vertex.vertex v w =>
      have a := hv _ _ h₁
      have b := hv _ _ h₂
      cases p <;> simp [rank] at a b <;> split at a <;> split at b <;> simp_all
    case vertex.edge v e =>
      obtain ⟨s,rfl⟩ := edgeOnly e p h₂
      have := hv _ _ h₁
      simp [rank] at this
    case edge.vertex e v =>
      obtain ⟨s,rfl⟩ := edgeOnly e p h₁
      have := hv _ _ h₂
      simp [rank] at this
    case edge.edge e f =>
      obtain ⟨s,rfl⟩ := edgeOnly e p h₁
      obtain ⟨t,h⟩ := edgeOnly f _ h₂
      cases h; rfl

theorem challenge (M : Assignment V E) (hm : Legal G M) :
    ∃ N, Legal G N ∧ (∀ v, ¬ Safe G M v → Gains G N M (vertex v)) ∧
      ∀ e, Gains G N M (edge e) := by
  classical
  let pick (v) := if h : ¬ Safe G M v then some (Classical.choose (admirer G M hm v h)) else none
  let missing (e) := if M (edge e) = some (dedicated e false) then true else false
  let N : Assignment V E := fun o => match o with
    | vertex v => pick v
    | edge e => some (dedicated e (missing e))
  refine ⟨N,simpleMatching G N ?_ (fun e => ⟨missing e,rfl⟩),?_,?_⟩
  · intro v p hp
    change pick v = some p at hp
    unfold pick at hp
    split at hp
    · next h =>
      cases hp
      exact (Classical.choose_spec (admirer G M hm v h)).1
    · contradiction
  · intro v h
    refine ⟨_,?_,(Classical.choose_spec (admirer G M hm v h)).2⟩
    simp [N,pick,h]
  · intro e
    refine ⟨dedicated e (missing e),rfl,?_⟩
    intro k hk
    have pos := hm.1 _ _ hk
    cases k with
    | vertex v => simp [rank] at pos
    | edge f =>
      by_cases t : e = f
      · subst f
        unfold missing at hk
        split at hk <;> simp_all
      · simp [rank,t] at pos


noncomputable def protect (S : V → Prop) : Assignment V E := by
  classical
  exact fun h => match h with
    | vertex v => some (localV v)
    | edge e => if S (G.tip e false) then some (incidence e false)
      else if S (G.tip e true) then some (incidence e true) else some (dedicated e false)

theorem protectedLegal (S : V → Prop) : Legal G (protect G S) := by
  classical
  have vForm (v : V) (p) (h : protect G S (vertex v) = some p) : p = localV v :=
    (Option.some.inj h).symm
  have eForm (e : E) (p) (h : protect G S (edge e) = some p) :
      p = incidence e false ∨ p = incidence e true ∨ p = dedicated e false := by
    simp only [protect] at h
    split at h
    · cases h; simp
    · split at h <;> cases h <;> simp
  constructor
  · intro o p h
    cases o with
    | vertex v => simp [vForm v p h,rank]
    | edge e => rcases eForm e p h with rfl|rfl|rfl <;> simp [rank]
  · intro o k p h h'
    cases o <;> cases k
    case vertex.vertex v w =>
      have e := vForm v p h
      have f := vForm w p h'
      simp_all
    case vertex.edge v e =>
      have := vForm v p h
      rcases eForm e p h' with rfl|rfl|rfl <;> contradiction
    case edge.vertex e v =>
      have := vForm v p h'
      rcases eForm e p h with rfl|rfl|rfl <;> contradiction
    case edge.edge e f =>
      have := eForm f p h'
      rcases eForm e p h with rfl|rfl|rfl <;> simp_all

omit [DecidableEq V] [DecidableEq E] in
theorem protectedSafe (S : V → Prop) (hi : Independent G S) (v : V) (hv : S v) :
    Safe G (protect G S) v := by
  classical
  refine ⟨rfl,?_⟩
  intro e s ht
  subst v
  cases s
  · simp [protect,hv]
  · have hn : ¬ S (G.tip e false) := fun h => hi e ⟨h,hv⟩
    simp [protect,hn,hv]

theorem tallyUpper {α : Type} (P Q : α → Prop) (l : List α)
    (h : ∀ i, Q i → ¬ P i) : tally P l + tally Q l ≤ l.length := by
  classical
  induction l with
  | nil => simp [tally]
  | cons i l ih =>
    simp only [tally,List.length_cons]
    by_cases e : Q i
    · simp only [e,h i e,↓reduceIte]; omega
    · simp only [e,↓reduceIte]; split <;> omega

theorem tallyLower {α : Type} (P Q : α → Prop) (l : List α)
    (h : ∀ i, ¬ Q i → P i) : l.length ≤ tally P l + tally Q l := by
  classical
  induction l with
  | nil => simp [tally]
  | cons i l ih =>
    simp only [tally,List.length_cons]
    by_cases e : Q i
    · simp only [e,↓reduceIte]; split <;> omega
    · simp only [e,h i e,↓reduceIte]; omega

theorem none {α : Type} (l : List α) : tally (fun _ => False) l = 0 := by
  induction l <;> simp_all [tally]

def AtMost (bound : Nat) :=
  ∃ M, Legal G M ∧ ∀ N, Legal G N → score G N M ≤ bound

/-- b ≤ B iff some independent set has size at least v+e−B,
written without truncated subtraction. -/
theorem packing (B : Nat) :
    AtMost G B ↔ ∃ S, Independent G S ∧
      G.vertices.length + G.edges.length ≤ B + tally S G.vertices := by
  constructor
  · rintro ⟨M,hm,h⟩
    obtain ⟨N,hn,hv,he⟩ := challenge G M hm
    refine ⟨Safe G M,safeIndependent G M,?_⟩
    have x := tallyLower (fun v => Gains G N M (vertex v)) (Safe G M) G.vertices hv
    have y := tallyLower (fun e => Gains G N M (edge e)) (fun _ => False) G.edges
      (fun e _ => he e)
    rw [none] at y
    have z := h N hn
    unfold score at z
    omega
  · rintro ⟨S,hi,size⟩
    refine ⟨protect G S,protectedLegal G S,?_⟩
    intro N hn
    have x := tallyUpper (fun v => Gains G N (protect G S) (vertex v)) S G.vertices
      (fun v hv => noGain G _ _ hn v (protectedSafe G S hi v hv))
    have y := tallyUpper (fun e => Gains G N (protect G S) (edge e)) (fun _ => False) G.edges
      (fun _ f => False.elim f)
    rw [none] at y
    unfold score
    omega

def singleEdge : Graph Bool Unit :=
  ⟨[false,true],[()],by decide,by decide,by intro b; cases b <;> decide,
    by intro e; cases e; decide,fun _ b => b,by intro; exact Bool.false_ne_true⟩

theorem exampleEdge : AtMost singleEdge 2 ∧ ¬ AtMost singleEdge 1 := by
  classical
  rw [packing,packing]
  constructor
  · exact ⟨fun v => v = true,by simp [Independent,singleEdge],by simp [singleEdge,tally]⟩
  · rintro ⟨S,hi,h⟩
    have := hi ()
    simp only [singleEdge,tally,List.length_cons,List.length_nil] at h this
    split at h <;> split at h <;> simp_all

#print axioms challenge
#print axioms protectedSafe
#print axioms packing
#print axioms exampleEdge

section Clauses

/- Occurrence vertices of a three-literal formula. C labels clauses,
X labels variables. Distinct positions have distinct vertices. -/
variable {C X : Type}
abbrev Occ (C : Type) := C × Fin 3

structure Formula (C X : Type) where
  var : Occ C → X
  sign : Occ C → Bool

def conflict (F : Formula C X) (v w : Occ C) :=
  (v.1 = w.1 ∧ v.2 ≠ w.2) ∨ (F.var v = F.var w ∧ F.sign v ≠ F.sign w)

def satisfied (F : Formula C X) (x : X → Bool) (c : C) :=
  ∃ i, x (F.var (c,i)) = F.sign (c,i)

def triples : List C → List (Occ C)
  | [] => []
  | c::cs => (c,0)::(c,1)::(c,2)::triples cs

def Covers (S : Occ C → Prop) (c : C) := ∃ i, S (c,i)

def Fits (F : Formula C X) (S : Occ C → Prop) :=
  ∀ v w, S v → S w → ¬ conflict F v w

def Encodes (H : Graph (Occ C) E) (F : Formula C X) :=
  ∀ v w, conflict F v w ↔ ∃ e,
    (H.tip e false = v ∧ H.tip e true = w) ∨ (H.tip e false = w ∧ H.tip e true = v)

omit [DecidableEq E] in
theorem fits (H : Graph (Occ C) E) (F : Formula C X)
    (adj : Encodes H F) (S : Occ C → Prop) : Independent H S ↔ Fits F S := by
  constructor
  · intro ind v w hv hw h
    obtain ⟨e,he⟩ := (adj v w).mp h
    apply ind e
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  · intro f e h
    exact f _ _ h.1 h.2 ((adj _ _).mpr ⟨e,.inl ⟨rfl,rfl⟩⟩)

theorem rows (F : Formula C X) (S : Occ C → Prop) (h : Fits F S) (cs : List C) :
    tally S (triples cs) = tally (Covers S) cs := by
  classical
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have uniq (i j : Fin 3) (hi : S (c,i)) (hj : S (c,j)) : i = j := by
      apply Classical.byContradiction
      intro ne
      exact h _ _ hi hj (.inl ⟨rfl,ne⟩)
    simp only [triples,tally,ih]
    by_cases e : Covers S c
    · have ec := e
      obtain ⟨i,hi⟩ := ec
      have one (j : Fin 3) : S (c,j) ↔ i = j := ⟨uniq i j hi,fun f => f ▸ hi⟩
      have three : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
      rcases three i with rfl|rfl|rfl <;> simp [one,e]
    · have no (i) : ¬ S (c,i) := fun hi => e ⟨i,hi⟩
      simp [no,e]

theorem readAssignment (F : Formula C X) (S : Occ C → Prop) (h : Fits F S) :
    ∃ x, ∀ c, Covers S c → satisfied F x c := by
  classical
  let x := fun r => decide (∃ v, S v ∧ F.var v = r ∧ F.sign v = true)
  refine ⟨x,?_⟩
  rintro c ⟨i,hi⟩
  refine ⟨i,?_⟩
  cases e : F.sign (c,i)
  · have no : ¬ ∃ v, S v ∧ F.var v = F.var (c,i) ∧ F.sign v = true := by
      rintro ⟨v,hv,eq,sign⟩
      exact h _ _ hv hi (.inr ⟨eq,by simp [sign,e]⟩)
    exact decide_eq_false no
  · exact decide_eq_true (show ∃ v, S v ∧ F.var v = F.var (c,i) ∧ F.sign v = true from
      ⟨(c,i),hi,rfl,e⟩)

theorem selectLiteral (F : Formula C X) (x : X → Bool) :
    ∃ S, Fits F S ∧ Covers S = satisfied F x := by
  classical
  let pick (c : C) := if h : satisfied F x c then Classical.choose h else (0 : Fin 3)
  let S : Occ C → Prop := fun v => satisfied F x v.1 ∧ pick v.1 = v.2
  have ok (v) (h : S v) : x (F.var v) = F.sign v := by
    rcases v with ⟨c,i⟩
    change satisfied F x c ∧ pick c = i at h
    obtain ⟨e,rfl⟩ := h
    simp only [pick,dif_pos e]
    exact Classical.choose_spec e
  refine ⟨S,?_,?_⟩
  · intro v w hv hw bad
    rcases bad with ⟨c,ne⟩ | ⟨varEq,ne⟩
    · exact ne (hv.2.symm.trans ((congrArg pick c).trans hw.2))
    · exact ne ((ok v hv).symm.trans ((congrArg x varEq).trans (ok w hw)))
  · funext c
    apply propext
    exact ⟨fun ⟨_,h⟩ => h.1, fun h => ⟨pick c,h,rfl⟩⟩

theorem tallyMono {α : Type} (P Q : α → Prop) (h : ∀ a, P a → Q a) (l : List α) :
    tally P l ≤ tally Q l := by
  classical
  induction l with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [tally]
    by_cases e : P a
    · simp [e,h a e,ih]
    · simp only [e,↓reduceIte]; split <;> omega

variable [DecidableEq C]

/-- The whole reduction at an arbitrary integer score bound. A graph
is supplied by its lists and the exact occurrence adjacency predicate. -/
theorem reduction (H : Graph (Occ C) E) (F : Formula C X) (cs : List C)
    (adj : Encodes H F) (vs : H.vertices = triples cs) (B : Nat) :
    AtMost H B ↔ ∃ x, H.vertices.length + H.edges.length ≤
      B + tally (satisfied F x) cs := by
  rw [packing]
  constructor
  · rintro ⟨S,ind,lim⟩
    have good := (fits H F adj S).mp ind
    obtain ⟨x,hx⟩ := readAssignment F S good
    refine ⟨x, Nat.le_trans lim (Nat.add_le_add_left ?_ B)⟩
    rw [vs,rows F S good]
    exact tallyMono _ _ hx cs
  · rintro ⟨x,lim⟩
    obtain ⟨S,good,h⟩ := selectLiteral F x
    refine ⟨S,(fits H F adj S).mpr good,?_⟩
    have eq : tally S H.vertices = tally (satisfied F x) cs := by rw [vs,rows F S good,h]
    rw [eq]
    exact lim

end Clauses

#print axioms fits
#print axioms rows
#print axioms readAssignment
#print axioms selectLiteral
#print axioms reduction

/-- A single clause with three distinct positive variables. -/
def oneClause : Formula Unit (Fin 3) := ⟨Prod.snd,fun _ => true⟩

def triangle : Graph (Occ Unit) (Fin 3) where
  vertices := triples [()]
  edges := [0,1,2]
  vertexOnce := by decide
  edgeOnce := by decide
  vertexAll := by
    rintro ⟨⟨⟩,i⟩
    exact (show ∀ j : Fin 3, ((),j) ∈ triples [()] by decide) i
  edgeAll := by decide
  tip := fun e b => ((),if b then e+1 else e)
  distinct := by decide

theorem triangleEncodes : Encodes triangle oneClause := by
  rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩
  have test : ∀ i j : Fin 3, conflict oneClause ((),i) ((),j) ↔ ∃ e,
      (triangle.tip e false = ((),i) ∧ triangle.tip e true = ((),j)) ∨
      (triangle.tip e false = ((),j) ∧ triangle.tip e true = ((),i)) := by
    unfold conflict
    have enum (P : Fin 3 → Prop) : (∃ e, P e) ↔ P 0 ∨ P 1 ∨ P 2 := by
      rw [Fin.exists_fin_succ,Fin.exists_fin_two]
      rfl
    simp only [enum]
    decide
  exact test i j

theorem exampleReduction : AtMost triangle 5 := by
  classical
  rw [reduction triangle oneClause [()] triangleEncodes rfl]
  refine ⟨fun _ => true,?_⟩
  have s : satisfied oneClause (fun _ => true) () := ⟨0,rfl⟩
  rw [tally,if_pos s]
  exact Nat.le_refl 6

#print axioms triangleEncodes
#print axioms exampleReduction
end Packing
