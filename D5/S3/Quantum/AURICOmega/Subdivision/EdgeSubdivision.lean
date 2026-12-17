/- GID: D5/S3/Quantum/AURICOmega/Subdivision/EdgeSubdivision
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/EdgeSubdivision
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Among rational constants lam, the binary edge subdivision reaches every positive rational slope exactly when lam = 1. -/

import D5.S3.Observer.RationalRouting.Views
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Fix a constant `lam` in a field. The vertices of the edge subdivision are generated from the slope
`1` by the two maps `t ↦ lam * t / (1 + lam * t)` and `t ↦ 1 + t / lam`. For a positive constant in
a linearly ordered field every vertex lies above `(lam - 1) / lam`, the fixed point of the first map
other than `0` when `lam ≠ 1`. For `lam = 1` these are the two maps of the Calkin–Wilf tree, and the
vertices are exactly the positive rationals; the reachability half reuses the frozen routing
reconstruction. For every rational constant, each vertex `t` has reduced denominator coprime to
`lam.den`, `lam.den` divides `t.num - t.den`, and `t.num + t.den` is coprime to every odd divisor of
`2 * lam.num - lam.den`. Together these show that among rational constants only `lam = 1` reaches
every positive rational slope.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision

/-- The vertices of the edge subdivision with constant `lam`: the slope `1`, closed under
`t ↦ lam * t / (1 + lam * t)` and `t ↦ 1 + t / lam`. -/
inductive EdgeVertex {F : Type*} [Field F] (lam : F) : F → Prop
  | root : EdgeVertex lam 1
  | left {t : F} : EdgeVertex lam t → EdgeVertex lam (lam * t / (1 + lam * t))
  | right {t : F} : EdgeVertex lam t → EdgeVertex lam (1 + t / lam)

section Ordered

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- For a positive constant every vertex is positive. -/
theorem pos_of_edgeVertex {lam t : F} (hlam : 0 < lam) (h : EdgeVertex lam t) : 0 < t := by
  induction h with
  | root => exact one_pos
  | left _ ih => have := mul_pos hlam ih; positivity
  | right _ ih => have := div_pos ih hlam; linarith

/-- For a positive constant every vertex lies strictly above `(lam - 1) / lam`, the fixed point
of the map `t ↦ lam * t / (1 + lam * t)`. -/
theorem lt_of_edgeVertex {lam t : F} (hlam : 0 < lam) (h : EdgeVertex lam t) :
    (lam - 1) / lam < t := by
  have hc1 : (lam - 1) / lam < 1 := by rw [div_lt_one hlam]; linarith
  induction h with
  | root => exact hc1
  | @left s _ ih =>
    have hs : lam - 1 < lam * s := by
      rw [div_lt_iff₀ hlam] at ih; linarith
    have hd : 0 < 1 + lam * s := by linarith
    rw [div_lt_div_iff₀ hlam hd]
    nlinarith
  | @right s hs _ =>
    have := div_pos (pos_of_edgeVertex hlam hs) hlam
    linarith

end Ordered

open D5.S3.Observer.RationalRouting in
/-- For `lam = 1`, following a routing word of the rational observer modules preserves vertices. -/
private theorem edgeVertex_one_attain (w : List Bool) {s : ℚ} (hs : EdgeVertex (1 : ℚ) s) :
    EdgeVertex (1 : ℚ) (attain w s) := by
  induction w generalizing s with
  | nil => exact hs
  | cons b w ih =>
    apply ih
    cases b
    · simpa [step] using hs.left
    · simpa [step, add_comm] using hs.right

open D5.S3.Observer.RationalRouting in
/-- For `lam = 1` the vertices are exactly the positive rationals. -/
theorem edgeVertex_one_iff (t : ℚ) : EdgeVertex (1 : ℚ) t ↔ 0 < t := by
  refine ⟨pos_of_edgeVertex one_pos, fun ht => ?_⟩
  obtain ⟨-, -, h3, h4, -⟩ := original_views_reconstruct
  have := h3 View.T t ht
  simp only [originalView, recoverView] at this
  rw [← this, h4]
  exact edgeVertex_one_attain _ EdgeVertex.root

/-- Integer representation of a vertex modulo the reduced denominator of the constant. -/
private theorem edgeVertex_cong_den {lam : ℚ} (hden : lam.den ≠ 1) {t : ℚ}
    (h : EdgeVertex lam t) :
    ∃ x y : ℤ, t = (y : ℚ) / x ∧ IsCoprime x (lam.den : ℤ) ∧ (lam.den : ℤ) ∣ y - x := by
  set p : ℤ := lam.num
  set q : ℕ := lam.den
  have hlam : lam = (p : ℚ) / q := (Rat.num_div_den lam).symm
  have hpq : IsCoprime p (q : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast lam.reduced
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast lam.den_nz
  have hne : ∀ z : ℤ, IsCoprime z (q : ℤ) → (z : ℚ) ≠ 0 := by
    intro z hz h0
    have : z = 0 := by exact_mod_cast h0
    subst this
    rw [isCoprime_zero_left, Int.isUnit_iff] at hz
    rcases hz with h | h <;> omega
  induction h with
  | root => exact ⟨1, 1, by simp, isCoprime_one_left, by simp⟩
  | @left s _ ih =>
    obtain ⟨x, y, rfl, hx, k, hk⟩ := ih
    have hy : y = x + q * k := by linarith
    have hx' : IsCoprime ((q : ℤ) * x + p * y) q := by
      have : (q : ℤ) * x + p * y = p * x + q * (x + p * k) := by rw [hy]; ring
      rw [this]
      exact (hpq.mul_left hx).add_mul_left_left _
    have hx0 := hne x hx
    have hnx0 := hne _ hx'
    refine ⟨(q : ℤ) * x + p * y, p * y, ?_, hx', ⟨-x, by ring⟩⟩
    rw [hlam]; push_cast at hnx0 ⊢
    have hd : (1 : ℚ) + p / q * (y / x) = ((q : ℚ) * x + p * y) / (q * x) := by
      field_simp
    rw [hd]; field_simp
  | @right s _ ih =>
    obtain ⟨x, y, rfl, hx, k, hk⟩ := ih
    have hx0 := hne x hx
    have hp0 : (p : ℚ) ≠ 0 := by
      intro h0
      have : p = 0 := by exact_mod_cast h0
      rw [this, isCoprime_zero_left, Int.isUnit_iff] at hpq
      rcases hpq with h | h <;> omega
    refine ⟨p * x, p * x + q * y, ?_, hpq.mul_left hx, ⟨y, by ring⟩⟩
    rw [hlam]; push_cast; field_simp

/-- For a rational constant `lam`, every vertex `t` has reduced denominator coprime to `lam.den`,
and `lam.den` divides `t.num - t.den`. -/
theorem edgeVertex_num_den {lam t : ℚ} (h : EdgeVertex lam t) :
    Nat.Coprime t.den lam.den ∧ (lam.den : ℤ) ∣ t.num - t.den := by
  by_cases hden : lam.den = 1
  · rw [hden]; simp
  obtain ⟨x, y, hxy, hx, hyx⟩ := edgeVertex_cong_den hden h
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [isCoprime_zero_left, Int.isUnit_iff] at hx; omega
  have hkey : t.num * x = y * t.den := by
    have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx0
    have : (t.num : ℚ) / t.den = y / x := by rw [Rat.num_div_den]; exact hxy
    rw [div_eq_div_iff (by exact_mod_cast t.den_nz) hxq] at this
    exact_mod_cast this
  have hdx : (t.den : ℤ) ∣ x := by
    have : (t.den : ℤ) ∣ t.num * x := ⟨y, by rw [hkey]; ring⟩
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by
      rw [Int.gcd_comm]; exact_mod_cast t.reduced)).dvd_of_dvd_mul_left this
  obtain ⟨k, rfl⟩ := hdx
  have hyk : y = t.num * k := by
    have hd : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
    apply mul_left_cancel₀ hd; linarith [hkey]
  subst hyk
  have hk : IsCoprime k (lam.den : ℤ) := hx.of_mul_left_right
  refine ⟨?_, ?_⟩
  · have := hx.of_mul_left_left
    rw [Int.isCoprime_iff_gcd_eq_one] at this; exact_mod_cast this
  · have : (lam.den : ℤ) ∣ (t.num - t.den) * k := by convert hyx using 1; ring
    exact hk.symm.dvd_of_dvd_mul_right this

/-- Integer representation of a vertex modulo an odd divisor of `2 * lam.num - lam.den`. -/
private theorem edgeVertex_cong_half {lam : ℚ} {d : ℤ} (hd : Odd d)
    (hdvd : d ∣ 2 * lam.num - lam.den) {t : ℚ} (h : EdgeVertex lam t) :
    ∃ x y : ℤ, (x : ℚ) * t = y ∧ IsCoprime (x + y) d := by
  set a : ℤ := lam.num
  set b : ℕ := lam.den
  have hlam : lam = (a : ℚ) / b := (Rat.num_div_den lam).symm
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast lam.den_nz
  have hab : IsCoprime a (b : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast lam.reduced
  obtain ⟨c, hc⟩ := hdvd
  have h2d : IsCoprime (2 : ℤ) d := by
    obtain ⟨k, rfl⟩ := hd
    exact ⟨-k, 1, by ring⟩
  have hbd : IsCoprime (b : ℤ) d := by
    have hda : IsCoprime d a := by
      have h1 : IsCoprime (-(b : ℤ) + a * 2) a := hab.symm.neg_left.add_mul_left_left 2
      exact h1.of_isCoprime_of_dvd_left ⟨c, by rw [← hc]; ring⟩
    have h2 : IsCoprime d (2 * a + d * (-c)) := (h2d.symm.mul_right hda).add_mul_left_right (-c)
    have h3 : 2 * a + d * (-c) = b := by linarith
    rw [h3] at h2
    exact h2.symm
  induction h with
  | root => exact ⟨1, 1, by simp, by simpa using h2d⟩
  | @left s _ ih =>
    obtain ⟨x, y, hxy, hp⟩ := ih
    by_cases hz : (1 : ℚ) + lam * s = 0
    · exact ⟨1, 0, by rw [hz]; simp, by simpa using (isCoprime_one_left : IsCoprime (1 : ℤ) d)⟩
    · refine ⟨b * x + a * y, a * y, ?_, ?_⟩
      · have hz' : (b : ℚ) + a * s ≠ 0 := by
          intro h0
          apply hz
          rw [hlam]
          field_simp
          linarith
        push_cast
        rw [← hxy, hlam]
        field_simp
      · have h1 : IsCoprime ((b : ℤ) * (x + y) + d * (c * y)) d :=
          (hbd.mul_left hp).add_mul_left_left (c * y)
        have h2 : (b : ℤ) * (x + y) + d * (c * y) = b * x + a * y + a * y := by
          rw [← mul_assoc, ← hc]; ring
        rwa [h2] at h1
  | @right s _ ih =>
    obtain ⟨x, y, hxy, hp⟩ := ih
    by_cases ha : a = 0
    · refine ⟨1, 1, ?_, by simpa using h2d⟩
      have : lam = 0 := by rw [hlam, ha]; simp
      rw [this]; simp
    · refine ⟨a * x, a * x + b * y, ?_, ?_⟩
      · have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
        push_cast
        rw [← hxy, hlam]
        field_simp
      · have h1 : IsCoprime ((b : ℤ) * (x + y) + d * (c * x)) d :=
          (hbd.mul_left hp).add_mul_left_left (c * x)
        have h2 : (b : ℤ) * (x + y) + d * (c * x) = a * x + (a * x + b * y) := by
          rw [← mul_assoc, ← hc]; ring
        rwa [h2] at h1

/-- For a rational constant `lam`, every vertex `t` has `t.num + t.den` coprime to every odd
divisor of `2 * lam.num - lam.den`. -/
theorem edgeVertex_num_add_den {lam t : ℚ} (h : EdgeVertex lam t) {d : ℤ} (hd : Odd d)
    (hdvd : d ∣ 2 * lam.num - lam.den) : IsCoprime (t.num + t.den) d := by
  obtain ⟨x, y, hxy, hp⟩ := edgeVertex_cong_half hd hdvd h
  have hkey : x * t.num = y * t.den := by
    have hq : t * t.den = t.num := Rat.mul_den_eq_num t
    have : (x : ℚ) * t.num = y * t.den := by rw [← hxy, ← hq]; ring
    exact_mod_cast this
  have hcop : IsCoprime t.num (t.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast t.reduced
  have hdx : (t.den : ℤ) ∣ x := by
    have : (t.den : ℤ) ∣ x * t.num := ⟨y, by rw [hkey]; ring⟩
    exact hcop.symm.dvd_of_dvd_mul_right this
  obtain ⟨k, rfl⟩ := hdx
  have hd0 : (t.den : ℤ) ≠ 0 := by exact_mod_cast t.den_nz
  have hy : y = k * t.num := by
    apply mul_right_cancel₀ hd0
    rw [← hkey]; ring
  subst hy
  have h1 : (t.den : ℤ) * k + k * t.num = k * (t.num + t.den) := by ring
  rw [h1] at hp
  exact hp.of_mul_left_right

/-- For the constant `0`, the vertices are only `0` and `1`. -/
private theorem edgeVertex_zero {t : ℚ} (h : EdgeVertex (0 : ℚ) t) : t = 0 ∨ t = 1 := by
  induction h with
  | root => right; rfl
  | left _ _ => left; simp
  | right _ _ => right; simp

/-- Among rational constants, every positive rational slope is a vertex exactly when `lam = 1`. -/
theorem all_pos_edgeVertex_iff (lam : ℚ) :
    (∀ t : ℚ, 0 < t → EdgeVertex lam t) ↔ lam = 1 := by
  constructor
  · intro hall
    by_cases hd : lam.den = 1
    · have hint : (lam.num : ℚ) = lam := by rw [← Rat.num_div_den lam, hd]; simp
      rcases lt_trichotomy lam.num 1 with h | h | h
      · exfalso
        by_cases h0 : lam.num = 0
        · have hl : lam = 0 := by rw [← hint, h0]; simp
          have h2 : EdgeVertex (0 : ℚ) 2 := by rw [← hl]; exact hall 2 two_pos
          have := edgeVertex_zero h2
          norm_num at this
        · have hpos : (0 : ℚ) < ((-2 * lam.num : ℤ) : ℚ) := by
            have : (0 : ℤ) < -2 * lam.num := by omega
            exact_mod_cast this
          have hv : EdgeVertex ((lam.num : ℤ) : ℚ) ((-2 * lam.num : ℤ) : ℚ) := by
            rw [hint]; exact hall _ hpos
          have hodd : Odd (2 * lam.num - 1) := ⟨lam.num - 1, by ring⟩
          have hc := edgeVertex_num_add_den hv hodd (by simp)
          have h2 : (((-2 * lam.num : ℤ) : ℚ)).num + ((((-2 * lam.num : ℤ) : ℚ)).den : ℤ)
              = -(2 * lam.num - 1) := by
            simp only [Rat.num_intCast, Rat.den_intCast]; push_cast; ring
          rw [h2, IsCoprime.neg_left_iff, isCoprime_self, Int.isUnit_iff] at hc
          omega
      · rw [← hint, h]; simp
      · exfalso
        have hl : (1 : ℚ) < lam := by rw [← hint]; exact_mod_cast h
        have hc : 0 < (lam - 1) / lam := div_pos (by linarith) (by linarith)
        exact lt_irrefl _ (lt_of_edgeVertex (by linarith) (hall _ hc))
    · exfalso
      have := (edgeVertex_num_den (hall 2 two_pos)).2
      have h2 : ((2 : ℚ).num - (2 : ℚ).den) = 1 := by rfl
      rw [h2] at this
      have := Int.eq_one_of_dvd_one (by positivity) this
      exact hd (by exact_mod_cast this)
  · rintro rfl t ht
    exact (edgeVertex_one_iff t).mpr ht

end D5.S3.Quantum.AURICOmega.Subdivision.EdgeSubdivision
