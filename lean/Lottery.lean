import Std

/- §5, weighted scores. The type M encodes an arrangement. The game
supplies legality, a list of voter weights and ordinal utilities.
Larger ranks are better and equal ranks are ties. Rational voter
weights can be expressed in a common unit. -/
namespace Lottery
variable {M I : Type}

structure Game (M I : Type) where
  legal : M → Prop
  people : List (I × Nat)
  rank : M → I → Nat

def total {α : Type} (l : List α) (f : α → Nat) :=
  (l.map f).sum

theorem mono {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ a ∈ l, f a ≤ g a) : total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem add {α : Type} (l : List α) (f g : α → Nat) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change f x + g x + total l _ = f x + total l f + (g x + total l g)
    rw [ih]; omega

theorem constant {α : Type} (l : List α) (k : Nat) :
    total l (fun _ => k) = l.length*k := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    change k + total l _ = _
    rw [ih,List.length_cons,Nat.succ_mul]; omega

theorem swap (l r : List M) (f : M → M → Nat) :
    total l (fun a => total r (f a)) = total r (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil =>
    change 0 = total r (fun _ => 0)
    rw [constant,Nat.mul_zero]
  | cons x l ih =>
    change total r (f x) + total l _ =
      total r (fun b => f x b + total l (fun a => f a b))
    rw [ih,add]

variable (G : Game M I)
def g (N M' : M) := total G.people (fun iw =>
  if G.rank M' iw.1 < G.rank N iw.1 then iw.2 else 0)

theorem triangle (N X Y : M) : g G N Y ≤ g G N X + g G X Y := by
  unfold g
  rw [← add]
  apply mono
  intro a _
  split <;> split <;> split <;> omega

/-- A lottery is a nonempty list. Repetition represents rational mass.
The cap z is the numerator of the expected score over this list. -/
def Cap (X : List M) (z : Nat) :=
  ∀ N, G.legal N → total X (g G N) ≤ z

def incoming (X : List M) (Y : M) := total X (fun N => g G N Y)

theorem support (X : List M) (pos : 0 < X.length) (ok : ∀ a ∈ X, G.legal a)
    (z : Nat) (cap : Cap G X z) : ∃ Y ∈ X, incoming G X Y ≤ z := by
  have upper := mono X (fun a => total X (g G a)) (fun _ => z)
    (fun a h => cap a (ok a h))
  rw [swap,constant] at upper
  apply Classical.byContradiction
  intro hn
  have lower := mono X (fun _ => z+1) (incoming G X) (by
    intro a h
    change z+1 ≤ incoming G X a
    have bad : ¬ incoming G X a ≤ z := fun e => hn ⟨a,h,e⟩
    omega)
  rw [constant,Nat.mul_succ] at lower
  unfold incoming at lower
  omega

theorem roundAt (X : List M) (z : Nat) (cap : Cap G X z) (Y : M)
    (low : incoming G X Y ≤ z) (N : M) (hn : G.legal N) :
    X.length * g G N Y ≤ 2*z := by
  have h := mono X (fun _ => g G N Y) (fun a => g G N a + g G a Y)
    (fun a _ => triangle G N a Y)
  rw [constant,add] at h
  have := cap N hn
  unfold incoming at low
  omega

/-- Theorem 2, rounding for every feasible lottery, including cap zero. -/
theorem rounding (X : List M) (pos : 0 < X.length) (ok : ∀ a ∈ X, G.legal a)
    (z : Nat) (cap : Cap G X z) :
    ∃ Y, G.legal Y ∧ ∀ N, G.legal N → X.length * g G N Y ≤ 2*z := by
  obtain ⟨Y,hY,e⟩ := support G X pos ok z cap
  exact ⟨Y,ok Y hY,roundAt G X z cap Y e⟩

theorem minimizer (X : List M) (pos : 0 < X.length) (ok : ∀ a ∈ X, G.legal a)
    (z : Nat) (cap : Cap G X z) (Y : M)
    (best : ∀ a, G.legal a → incoming G X Y ≤ incoming G X a) :
    ∀ N, G.legal N → X.length * g G N Y ≤ 2*z := by
  obtain ⟨a,h,e⟩ := support G X pos ok z cap
  exact roundAt G X z cap Y (Nat.le_trans (best a (ok a h)) e)

theorem pure (Y : M) (b : Nat) (h : ∀ N, G.legal N → g G N Y ≤ b) :
    Cap G [Y] b := by
  intro N hn
  simpa [total] using h N hn

def Dominates (x y : M) := ∀ i, G.rank y i ≤ G.rank x i

theorem weaker (x y : M) (d : Dominates G x y) (z : M) :
    g G y z ≤ g G x z ∧ g G z x ≤ g G z y := by
  constructor <;> apply mono <;> intro iw _ <;> have := d iw.1 <;> split <;> split <;> omega

theorem self (x : M) : g G x x = 0 := by
  unfold g
  simp only [Nat.lt_irrefl,↓reduceIte]
  rw [constant,Nat.mul_zero]

/-- Pure value b, a two-point lottery of value b/2, and a matching
lower bound against every finite rational lottery. -/
def Tight (x y : M) (b : Nat) :=
  G.legal x ∧ G.legal y ∧
  (∀ N, G.legal N → g G N x ≤ b) ∧
  (∀ Y, G.legal Y → ∃ N, G.legal N ∧ b ≤ g G N Y) ∧ Cap G [x,y] b ∧
  ∀ X : List M, 0 < X.length → (∀ a ∈ X, G.legal a) →
    ∃ N, G.legal N ∧ X.length*b ≤ 2 * total X (g G N)

theorem tight (x y : M) (b : Nat) (hx : G.legal x) (hy : G.legal y)
    (xy : g G x y = b) (yx : g G y x = b)
    (cover : ∀ z, G.legal z → Dominates G x z ∨ Dominates G y z) :
    Tight G x y b := by
  have a (z) (hz : G.legal z) : g G z x + g G z y ≤ b := by
    rcases cover z hz with h|h
    · have := (weaker G x z h x).1
      have := (weaker G x z h y).1
      have := self G x
      omega
    · have := (weaker G y z h x).1
      have := (weaker G y z h y).1
      have := self G y
      omega
  have e (z) (hz : G.legal z) : b ≤ g G x z ∨ b ≤ g G y z := by
    rcases cover z hz with h|h
    · right; rw [← yx]; exact (weaker G x z h y).2
    · left; rw [← xy]; exact (weaker G y z h x).2
  refine ⟨hx,hy,fun z hz => by have := a z hz; omega,?_,?_,?_⟩
  · intro z hz
    rcases e z hz with h|h
    · exact ⟨x,hx,h⟩
    · exact ⟨y,hy,h⟩
  · intro z hz
    simpa [total] using a z hz
  · intro X _ ok
    have lower := mono X (fun _ => b) (fun z => g G x z + g G y z)
      (fun z h => by have := e z (ok z h); change b ≤ g G x z + g G y z; omega)
    rw [constant,add] at lower
    by_cases r : X.length*b ≤ 2*total X (g G x)
    · exact ⟨x,hx,r⟩
    · exact ⟨y,hy,by omega⟩


/- The sharp examples. Two houses, with zero for a single and two
for the favorite. The same ordering applies to both voters. -/
def houses : Game (Fin 3 × Fin 3) Bool where
  legal m := m.1 = 0 ∨ m.1 ≠ m.2
  people := [(false,1),(true,1)]
  rank m i := if i then m.2.val else m.1.val

theorem tightHouses : Tight houses (2,1) (1,2) 1 := by
  apply tight
  · change (2 : Fin 3) = 0 ∨ (2 : Fin 3) ≠ 1
    decide
  · change (1 : Fin 3) = 0 ∨ (1 : Fin 3) ≠ 2
    decide
  · rfl
  · rfl
  · have test : ∀ a b : Fin 3, houses.legal (a,b) →
        Dominates houses (2,1) (a,b) ∨ Dominates houses (1,2) (a,b) := by
      unfold Dominates houses
      simp only
      decide
    rintro ⟨a,b⟩
    exact test a b

/- Players 0,1 face 2,3. Both sides prefer the even opposite player.
A fixed point means single. Same-side partners rank last in roommates. -/
abbrev Four := Fin 4
def pairs (rooms : Bool) : Game (Four → Four) Four where
  legal m := ∀ i, m (m i) = i ∧ (rooms = true ∨ m i = i ∨ i.val/2 ≠ (m i).val/2)
  people := [(0,1),(1,1),(2,1),(3,1)]
  rank m i := if m i = i then 0 else if i.val/2 = (m i).val/2 then 1
    else if (m i).val%2 = 0 then 3 else 2

def arrangement (a b c d : Four) (i : Four) :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

def diagonal := arrangement 2 3 0 1
def crossed := arrangement 3 2 1 0

/-- Every involution is weakly improved by at least one of the two
perfect cross-side matchings. Includes the all-single assignment. -/
theorem coverFour (m : Four → Four) (h : ∀ i, m (m i) = i) :
    Dominates (pairs true) diagonal m ∨ Dominates (pairs true) crossed m := by
  have eq : arrangement (m 0) (m 1) (m 2) (m 3) = m := by
    funext i
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      have : ∀ j : Four, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      exact this i
    rcases e with rfl|rfl|rfl|rfl <;> rfl
  have test : ∀ a b c d : Four, (∀ i, arrangement a b c d (arrangement a b c d i) = i) →
      Dominates (pairs true) diagonal (arrangement a b c d) ∨
      Dominates (pairs true) crossed (arrangement a b c d) := by
    unfold Dominates pairs
    simp only
    decide +kernel
  have := test (m 0) (m 1) (m 2) (m 3)
  rw [eq] at this
  exact this h

theorem tightPairs (rooms : Bool) : Tight (pairs rooms) diagonal crossed 2 := by
  apply tight
  · cases rooms <;> unfold pairs <;> simp only <;> decide
  · cases rooms <;> unfold pairs <;> simp only <;> decide
  · rfl
  · rfl
  · intro m h
    exact coverFour m (fun i => (h i).1)

theorem exampleRound : ∃ Y, houses.legal Y ∧
    ∀ N, houses.legal N → 2*g houses N Y ≤ 2*1 := by
  obtain ⟨h,k,_,_,cap,_⟩ := tightHouses
  exact rounding houses [(2,1),(1,2)] (by decide) (by simp [h,k]) 1 cap

#print axioms triangle
#print axioms support
#print axioms rounding
#print axioms minimizer
#print axioms pure
#print axioms tight
#print axioms tightHouses
#print axioms coverFour
#print axioms tightPairs
#print axioms exampleRound
end Lottery
