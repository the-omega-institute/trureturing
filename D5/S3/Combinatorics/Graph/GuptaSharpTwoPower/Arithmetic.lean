/- GID: D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GuptaSharpTwoPower/Arithmetic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Diagonal Fourier frequency fibers for cyclic graphs of power-of-two order. -/

module

public import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic of the active Fourier involution in Gupta et al., Question 12.1.
The involution can be extended by the identity on zero columns. -/

public section

namespace D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

/-- Reduce a full frequency modulo half the vertex count. -/
def halfReduction (r : ℕ) : ZMod (2 ^ (r + 1)) →+* ZMod (2 ^ r) :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) _

private theorem mul_unit_addOrder {N : ℕ} {u : ZMod N} (hu : IsUnit u) (p : ZMod N) :
    addOrderOf (u * p) = addOrderOf p :=
  addOrderOf_injective (AddMonoidHom.mulLeft u) hu.mul_right_injective p

private theorem same_order_unit {N : ℕ} [NeZero N] {p q : ZMod N}
    (h : addOrderOf p = addOrderOf q) :
    ∃ u : (ZMod N)ˣ, q = (u : ZMod N) * p := by
  obtain ⟨d, hd, u, hu, rfl⟩ := ZMod.eq_unit_mul_divisor p
  obtain ⟨e, he, v, hv, rfl⟩ := ZMod.eq_unit_mul_divisor q
  rw [mul_unit_addOrder hu, mul_unit_addOrder hv,
    ZMod.addOrderOf_coe _ (NeZero.ne N), ZMod.addOrderOf_coe _ (NeZero.ne N),
    Nat.gcd_eq_right hd, Nat.gcd_eq_right he] at h
  have hde : d = e := by
    have hd' := Nat.div_mul_cancel hd
    have he' := Nat.div_mul_cancel he
    rw [h] at hd'
    exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) he)
      (Nat.pos_of_ne_zero (fun hz ↦ NeZero.ne N (by simpa [hz] using he)))) (hd'.trans he'.symm)
  subst e
  refine ⟨hv.unit * hu.unit⁻¹, ?_⟩
  calc
    v * (d : ZMod N) = (hv.unit : ZMod N) * (d : ZMod N) := by rw [hv.unit_spec]
    _ = ↑(hv.unit * hu.unit⁻¹) * ((hu.unit : ZMod N) * d) := by
      rw [Units.val_mul, ← mul_assoc, mul_assoc (↑hv.unit : ZMod N),
        ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    _ = _ := by simp only [hu.unit_spec]

private theorem order_power {r : ℕ} (p : ZMod (2 ^ (r + 1))) :
    ∃ s ≤ r + 1, addOrderOf p = 2 ^ s :=
  (Nat.dvd_prime_pow Nat.prime_two).1
    (addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]))

private theorem unit_of_odd {r a : ℕ} (h : ¬ 2 ∣ a) :
    IsUnit (a : ZMod (2 ^ (r + 1))) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos r)).2 h

/-- The kernel of reduction consists of zero and the half-order residue. -/
theorem halfReduction_eq_zero_iff {r : ℕ} (p : ZMod (2 ^ (r + 1))) :
    halfReduction r p = 0 ↔ p = 0 ∨ p = (2 ^ r : ℕ) := by
  have hp : p.val < 2 ^ r * 2 := by simpa only [pow_succ] using p.val_lt
  rw [halfReduction, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hkt : k < 2 := by
      by_contra! hk'
      exact hp.not_ge (hk ▸ Nat.mul_le_mul_left (2 ^ r) hk')
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · exact Or.inl ((ZMod.val_eq_zero _).1 (by simpa using hk))
    · exact Or.inr (by rw [← p.natCast_zmod_val, hk, mul_one])
  · rintro (rfl | rfl)
    · simp
    · have hlt : 2 ^ r < 2 ^ (r + 1) := by
        have hp : 0 < 2 ^ r := by positivity
        rw [pow_succ]
        omega
      rw [ZMod.val_cast_of_lt hlt]

private theorem two_nsmul_eq_zero_iff {r : ℕ} (p : ZMod (2 ^ (r + 1))) :
    2 • p = 0 ↔ p = 0 ∨ p = (2 ^ r : ℕ) := by
  rw [two_nsmul, ← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_iff]
  refine or_congr_right ?_
  constructor
  · intro h
    have he : 2 ^ (r + 1) = 2 * 2 ^ r := by simp only [pow_succ, mul_comm]
    have hv : p.val = 2 ^ r := by omega
    rw [← p.natCast_zmod_val, hv]
  · rintro rfl
    have hlt : 2 ^ r < 2 ^ (r + 1) := by
      have hp : 0 < 2 ^ r := by positivity
      rw [pow_succ]
      omega
    rw [ZMod.val_cast_of_lt hlt, pow_succ, mul_comm (2 ^ r)]

section Involution

variable {r : ℕ} {τ : ZMod (2 ^ (r + 1)) → ZMod (2 ^ (r + 1))}
variable (hinv : Function.Involutive τ) (hzero : τ 0 = 0)
variable (hequiv : ∀ (u : (ZMod (2 ^ (r + 1)))ˣ) p,
  τ ((u : ZMod (2 ^ (r + 1))) * p) = (u : ZMod (2 ^ (r + 1))) * τ p)

include hzero hequiv in
private theorem order_apply_dvd (p : ZMod (2 ^ (r + 1))) :
    addOrderOf (τ p) ∣ addOrderOf p := by
  by_cases hp : p = 0
  · simp [hp, hzero]
  obtain ⟨s, _, hs⟩ := order_power p
  have hq : 2 ∣ addOrderOf p := by
    cases s with
    | zero => exact (hp (AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hs))).elim
    | succ s => rw [hs, pow_succ]; exact dvd_mul_left _ _
  have hunit := unit_of_odd (r := r) (a := addOrderOf p + 1) (by omega)
  have he (x : ZMod (2 ^ (r + 1))) :
      (hunit.unit : ZMod (2 ^ (r + 1))) * x = addOrderOf p • x + x := by
    rw [hunit.unit_spec, Nat.cast_add, Nat.cast_one, add_mul, one_mul, nsmul_eq_mul]
  have h := hequiv hunit.unit p
  rw [he, addOrderOf_nsmul_eq_zero, zero_add, he] at h
  exact addOrderOf_dvd_iff_nsmul_eq_zero.2 (add_eq_right.mp h.symm)

include hinv hzero hequiv in
private theorem order_apply (p : ZMod (2 ^ (r + 1))) :
    addOrderOf (τ p) = addOrderOf p :=
  Nat.dvd_antisymm (order_apply_dvd hzero hequiv p)
    (by simpa only [hinv p] using order_apply_dvd hzero hequiv (τ p))

include hequiv in
private theorem difference_mul (u : (ZMod (2 ^ (r + 1)))ˣ) (p : ZMod (2 ^ (r + 1))) :
    τ ((u : ZMod (2 ^ (r + 1))) * p) - (u : ZMod (2 ^ (r + 1))) * p =
      (u : ZMod (2 ^ (r + 1))) * (τ p - p) := by
  rw [hequiv, mul_sub]

include hinv hzero hequiv in
private theorem reflection_data (p : ZMod (2 ^ (r + 1))) (hp : 2 • (τ p - p) ≠ 0) :
    ∃ b : ZMod (2 ^ (r + 1)), IsUnit b ∧ τ p - p = b * (2 • p) ∧
      addOrderOf p = 2 * addOrderOf (τ p - p) ∧ halfReduction r (τ p) = -halfReduction r p := by
  obtain ⟨u, hu⟩ := same_order_unit (order_apply hinv hzero hequiv p).symm
  let a := (u : ZMod (2 ^ (r + 1))).val
  have ha : (a : ZMod (2 ^ (r + 1))) = u := ZMod.natCast_zmod_val _
  have hau : ¬ 2 ∣ a :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos r)).1 (ha ▸ u.isUnit)
  have hkill : (a + 1) • (τ p - p) = 0 := by
    have h := difference_mul hequiv u p
    rw [← hu, hinv p] at h
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ha, add_mul, one_mul, ← h]
    rw [sub_add_sub_cancel, sub_self]
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.2 hkill
  obtain ⟨s, _, hs⟩ := order_power (τ p - p)
  have hs' : 2 ≤ s := by
    by_contra! hh
    have ht : s = 0 ∨ s = 1 := by omega
    apply hp
    apply addOrderOf_dvd_iff_nsmul_eq_zero.1
    rcases ht with rfl | rfl <;> simp [hs]
  have hfour : 4 ∣ a + 1 := (show 2 ^ 2 ∣ addOrderOf (τ p - p) by
    rw [hs]; exact pow_dvd_pow _ hs').trans hd
  let b := a / 2
  have hb : a = 2 * b + 1 := by dsimp [b]; omega
  have hbOdd : ¬ 2 ∣ b := by omega
  have hbu := unit_of_odd (r := r) hbOdd
  have hdiff : τ p - p = (b : ZMod (2 ^ (r + 1))) * (2 • p) := by
    rw [hu, ← ha, hb, Nat.cast_add, Nat.cast_mul, two_nsmul]
    push_cast
    ring
  have hpOrder : addOrderOf p = 2 * addOrderOf (τ p - p) := by
    have hpos : 2 ∣ addOrderOf p := by
      obtain ⟨j, _, hj⟩ := order_power p
      cases j with
      | zero =>
        have hz : p = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hj)
        exact (hp (by simp [hz, hzero])).elim
      | succ j => rw [hj, pow_succ]; exact dvd_mul_left _ _
    rw [hdiff, mul_unit_addOrder hbu, addOrderOf_nsmul, Nat.gcd_eq_right hpos, mul_comm 2]
    exact (Nat.div_mul_cancel hpos).symm
  have hsum : 2 • (τ p + p) = 0 := by
    have hsum' : τ p + p = (a + 1) • p := by
      rw [add_nsmul, one_nsmul, nsmul_eq_mul, ha, ← hu]
    rw [hsum', ← mul_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, mul_comm (a + 1) 2, hpOrder]
    exact Nat.mul_dvd_mul_left 2 hd
  have hz := (halfReduction_eq_zero_iff (τ p + p)).2
    ((two_nsmul_eq_zero_iff (τ p + p)).1 hsum)
  rw [map_add, add_eq_zero_iff_eq_neg] at hz
  exact ⟨b, hbu, hdiff, hpOrder, hz⟩

include hinv hzero hequiv in
/-- Reduction by half the vertex count yields either the original frequency or its
negative. In the second case, the full diagonal frequency has exactly the two
indicated preimages, both active whenever the first is active. -/
theorem reduction_and_diagonal_fiber
    (S : Set (ZMod (2 ^ (r + 1))))
    (hstable : ∀ (u : (ZMod (2 ^ (r + 1)))ˣ) p, p ∈ S →
      (u : ZMod (2 ^ (r + 1))) * p ∈ S)
    {p : ZMod (2 ^ (r + 1))} (hp : p ∈ S) :
    halfReduction r (τ p) = halfReduction r p ∨
      (halfReduction r (τ p) = -halfReduction r p ∧
        p + (2 ^ r : ℕ) ∈ S ∧
        ∀ q, τ q - q = τ p - p ↔ q = p ∨ q = p + (2 ^ r : ℕ)) := by
  by_cases he : halfReduction r (τ p) = halfReduction r p
  · exact Or.inl he
  have hnon : 2 • (τ p - p) ≠ 0 := by
    intro hz
    have hh := (halfReduction_eq_zero_iff _).2 ((two_nsmul_eq_zero_iff _).1 hz)
    rw [map_sub, sub_eq_zero] at hh
    exact he hh
  obtain ⟨b, hb, hdiff, ho, hsign⟩ := reflection_data hinv hzero hequiv p hnon
  let d := addOrderOf (τ p - p)
  have hdOdd : ¬ 2 ∣ d + 1 := by
    obtain ⟨s, _, hs⟩ := order_power (τ p - p)
    have hv : 2 ∣ d := by
      change 2 ∣ addOrderOf (τ p - p)
      cases s with
      | zero => exact (hnon (addOrderOf_dvd_iff_nsmul_eq_zero.1 (by simp [hs]))).elim
      | succ s => rw [hs, pow_succ]; exact dvd_mul_left _ _
    omega
  have hdHalf : d • p = (2 ^ r : ℕ) := by
    have htwice : 2 • (d • p) = 0 := by
      rw [← mul_nsmul, mul_comm d 2, ← ho, addOrderOf_nsmul_eq_zero]
    refine ((two_nsmul_eq_zero_iff _).1 htwice).resolve_left ?_
    intro hz
    have heq : addOrderOf p ∣ d := addOrderOf_dvd_iff_nsmul_eq_zero.2 hz
    rw [ho] at heq
    have hpos : 0 < d := addOrderOf_pos _
    have hle := Nat.le_of_dvd hpos heq
    omega
  have hunit := unit_of_odd (r := r) hdOdd
  have hshift : (hunit.unit : ZMod (2 ^ (r + 1))) * p = p + (2 ^ r : ℕ) := by
    rw [hunit.unit_spec, ← nsmul_eq_mul, add_nsmul, one_nsmul, hdHalf]
    exact add_comm _ _
  refine Or.inr ⟨hsign, hshift ▸ hstable hunit.unit p hp, fun q ↦ ?_⟩
  constructor
  · intro hq
    obtain ⟨_, _, _, hqo, _⟩ := reflection_data hinv hzero hequiv q (by rwa [hq])
    rw [hq, ← ho] at hqo
    obtain ⟨u, rfl⟩ := same_order_unit hqo.symm
    rw [difference_mul hequiv, hdiff] at hq
    have htwice : 2 • ((u : ZMod (2 ^ (r + 1))) * p - p) = 0 := by
      apply hb.mul_right_injective
      change b * (2 • ((u : ZMod (2 ^ (r + 1))) * p - p)) = b * 0
      rw [two_nsmul] at hq ⊢
      rw [show b * ((↑u * p - p) + (↑u * p - p)) =
          ↑u * (b * (p + p)) - b * (p + p) by ring, hq, sub_self, mul_zero]
    rcases (two_nsmul_eq_zero_iff _).1 htwice with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_add_of_sub_eq' h)
  · rintro (rfl | rfl)
    · rfl
    · rw [← hshift, difference_mul hequiv, hunit.unit_spec, ← nsmul_eq_mul, add_nsmul,
        addOrderOf_nsmul_eq_zero, zero_add, one_nsmul]

end Involution
end D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
