import Std

namespace Quota

def passes (p q n b : Nat) := q*b < p*n
def ceiling (p q n : Nat) := (p*n+q-1)/q

theorem strict (p q n b : Nat) (hq : 0 < q) :
    passes p q n b ↔ b < ceiling p q n := by
  unfold passes ceiling
  change q*b < p*n ↔ b+1 ≤ _
  rw [Nat.le_div_iff_mul_le hq,Nat.succ_mul,Nat.mul_comm b q]
  omega

theorem oddMarriage (n b : Nat) (odd : n%2 = 1) (le : b ≤ n/2) :
    passes 1 2 n b := by unfold passes; omega

theorem offThirds (n b : Nat) (rem : n%3 ≠ 0) (le : b ≤ (2*n)/3) :
    passes 2 3 n b := by unfold passes; omega

/-- Two-sided padding. At either endpoint the hypothesis p*n₀ ≤ q*B
means the requested fraction is no larger than the endpoint. The
conclusion records the exact population and the preserved gap. -/
theorem copies (p q n₀ B L : Nat) (hp : 0 < p) (hq : 0 < q)
    (fit : p*n₀ ≤ q*B) (gap : 0 < L) (le : L ≤ B) :
    ∃ pairs n, n = 2*p*n₀ + 2*pairs ∧ n = 2*q*B ∧
      q*(2*p*B) = p*n ∧ ¬ passes p q n (2*p*B) ∧
      passes p q n (2*p*(B-L)) ∧ 2*p*(B-L)+2*p*L = 2*p*B := by
  have high : q*(2*p*B) = p*(2*q*B) := by ac_rfl
  have low := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left (show B-L < B by omega) (show 0 < 2*p by omega)) hq
  refine ⟨q*B-p*n₀,2*q*B,?_,rfl,high,?_,?_,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_assoc]; omega
  · unfold passes; omega
  · unfold passes; omega
  · rw [← Nat.mul_add,Nat.sub_add_cancel le]

/-- One explicit linear-size version of §4. Use p*n₀ uniform groups
of q+1, each costing q. Round the desired quota up to a multiple of p
and fill the unused places with private voter-object pairs. -/
theorem houses (p q n₀ B gap : Nat) (hp : 0 < p) (lt : p < q) (pos : 0 < gap) :
    ∃ x y n k, x = p*n₀ ∧ n = n₀ + (q+1)*x + y ∧ n = q*k ∧
      B + q*x + gap ≤ p*k ∧ p*k < B + q*x + gap + p ∧
      passes p q n (B + q*x) ∧ ¬ passes p q n (B + gap + p - 1 + q*x) := by
  let x := p*n₀
  let base := n₀ + (q+1)*x
  let cost := B + q*x
  let k := (cost+gap+p-1)/p
  have h : p*(q+1)+1 ≤ q*q := by
    have e := Nat.mul_le_mul_right (q+1) (show p+1 ≤ q by omega)
    rw [Nat.succ_mul,Nat.mul_succ q] at e
    omega
  have fit : p*base ≤ q*cost := by
    have t := Nat.mul_le_mul_right x h
    rw [Nat.succ_mul] at t
    unfold base cost
    rw [Nat.mul_add,Nat.mul_add q,← Nat.mul_assoc p (q+1),← Nat.mul_assoc q q]
    change x + p*(q+1)*x ≤ q*B + q*q*x
    omega
  have lower : cost+gap ≤ p*k := by
    have e : cost+gap+p-1 < (k+1)*p :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self k)
    rw [Nat.succ_mul,Nat.mul_comm k p] at e
    omega
  have upper : p*k < cost+gap+p := by
    have e : k*p ≤ cost+gap+p-1 := Nat.div_mul_le_self _ _
    rw [Nat.mul_comm] at e
    omega
  have room : base ≤ q*k := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_left_comm p q]
    exact Nat.le_trans fit (Nat.mul_le_mul_left _ (by omega))
  refine ⟨x,q*k-base,q*k,k,rfl,?_,rfl,lower,upper,?_,?_⟩
  · change q*k = base + (q*k-base)
    omega
  · unfold passes
    rw [Nat.mul_left_comm p q]
    apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    change cost < p*k
    omega
  · unfold passes
    rw [Nat.mul_left_comm p q]
    apply Nat.not_lt_of_ge
    apply Nat.mul_le_mul_left
    unfold cost at upper
    omega

/-- The arithmetic behind the uniqueness of the scarce-house endpoint.
Only the three rank upper bounds of §7 are assumed. -/
theorem scarce (n H r b : Nat) (rank : r ≤ n) (few : H < n)
    (cap : b ≤ H) (served : b ≤ n-r) (unmatched : b ≤ n-H+r) :
    3*b ≤ 2*n ∧ (2*n ≤ 3*b → n = 3*r ∧ H = 2*r ∧ b = 2*r) := by
  omega

/-- §7, a Hall-deficient subset of the s edge voters forces all s
edges on exactly k vertices. Counts are doubled to avoid division. -/
theorem clique (k h y s : Nat) (hk : 4 ≤ k) (hh : 2 ≤ h) (size : 2*s+k = k*k)
    (deficient : s+h ≤ y+k) (sub : y ≤ s) (simple : 2*y+h ≤ h*h) :
    h = k ∧ y = s := by
  have le : h ≤ k := by omega
  have eq : h = k := by
    by_cases e : h = k
    · exact e
    have growth := Nat.mul_lt_mul_of_pos_left (show 3 < k+h by omega) (show 0 < k-h by omega)
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm h k] at growth
    have mono := Nat.mul_le_mul_right 3 le
    have mono' := Nat.mul_le_mul_right (k+h) le
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm h k] at mono'
    omega
  omega

theorem exampleQuota :
    ¬ passes 1 2 4 2 ∧ 2 < 4/2 + 1 ∧ ¬ passes 2 3 6 4 := by
  unfold passes
  decide

#print axioms strict
#print axioms oddMarriage
#print axioms offThirds
#print axioms copies
#print axioms houses
#print axioms scarce
#print axioms clique
#print axioms exampleQuota
end Quota
