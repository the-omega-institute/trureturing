/- GID: D5/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/FoldedPrimeHarmonicInverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A triangular shutter preserves integral cosine harmonics, and four positive-order readings identify every nonzero real gain, signed relative projection and squared nonzero radial scale at any offset. -/
import D5.S3.Observer.Conditioning.TriangleShutterRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
open D5.S3.Observer.Conditioning.TriangleShutterRigidity

/-- Folding the distance to the origin preserves every integral cosine harmonic. -/
private theorem folded_harmonic_identity (t a : ℝ) (n : ℤ) :
    Real.cos (Real.pi * (n : ℝ) * triangle (a : Phase) (t : Phase)) =
      Real.cos (2 * Real.pi * (n : ℝ) * (t - a)) := by
  have hnorm : ‖((t - a : ℝ) : Phase)‖ = |t - a - (round (t - a) : ℝ)| :=
    UnitAddCircle.norm_eq
  rw [triangle, dist_eq_norm, ← AddCircle.coe_sub, hnorm]
  let u : ℝ := t - a - (round (t - a) : ℝ)
  change Real.cos (Real.pi * (n : ℝ) * (2 * |u|)) = _
  have hfold : Real.cos (Real.pi * (n : ℝ) * (2 * |u|)) =
      Real.cos (2 * Real.pi * (n : ℝ) * u) := by
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      congr 1
      ring
    · rw [abs_of_neg hu, show Real.pi * (n:ℝ) * (2 * -u) =
          -(2 * Real.pi * (n:ℝ) * u) by ring, Real.cos_neg]
  rw [hfold]
  have harg : 2 * Real.pi * (n : ℝ) * u =
      2 * Real.pi * (n : ℝ) * (t - a) -
        (((n : ℤ) * round (t - a) : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp [u]
    push_cast
    ring
  rw [harg, Real.cos_sub_int_mul_two_pi]

/-- For the first two scaled harmonics, 2 * C₁² - C₂ = r². -/
private theorem normalized_cos_identity (r θ : ℝ) :
    2 * (r * Real.cos θ) ^ 2 - r ^ 2 * Real.cos (2 * θ) = r ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- The recurrence in the effective coordinates x and R. -/
def u (x R : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => 2 * x * u x R (n + 1) - R * u x R n

/-- The order-n readout. -/
def m (B x R : ℝ) (n : ℕ) : ℝ := B * u x R n

def Admissible (B x R : ℝ) : Prop :=
  0 < B ∧ 0 < R ∧ x ^ 2 ≤ R

private theorem u_one (x R : ℝ) : u x R 1 = x := rfl

private theorem u_two (x R : ℝ) : u x R 2 = 2 * x ^ 2 - R := by
  simp [u]
  ring

private theorem u_three (x R : ℝ) : u x R 3 = 4 * x ^ 3 - 3 * R * x := by
  simp [u]
  ring

private theorem m_one (B x R : ℝ) : m B x R 1 = B * x := rfl

private theorem m_two (B x R : ℝ) : m B x R 2 = B * (2 * x ^ 2 - R) := by
  rw [m, u_two]

private theorem m_three (B x R : ℝ) : m B x R 3 = B * (4 * x ^ 3 - 3 * R * x) := by
  rw [m, u_three]

private theorem m_recurrence (B x R : ℝ) (n : ℕ) :
    m B x R (n + 2) = 2 * x * m B x R (n + 1) - R * m B x R n := by
  simp only [m]
  rw [u]
  ring

/-- The determinant of the two equations for the recurrence coefficients. -/
def determinant (B x R : ℝ) : ℝ :=
  m B x R 1 * m B x R 3 - m B x R 2 ^ 2

private theorem u_determinant (x R : ℝ) :
    u x R 1 * u x R 3 - u x R 2 ^ 2 = R * (x ^ 2 - R) := by
  rw [u_one, u_two, u_three]
  ring

private theorem determinant_formula (B x R : ℝ) :
    determinant B x R = -(B ^ 2) * R * (R - x ^ 2) := by
  unfold determinant m
  calc
    B * u x R 1 * (B * u x R 3) - (B * u x R 2) ^ 2 =
        B ^ 2 * (u x R 1 * u x R 3 - u x R 2 ^ 2) := by ring
    _ = -(B ^ 2) * R * (R - x ^ 2) := by rw [u_determinant]; ring

private theorem determinant_eq_zero_iff {B x R : ℝ} (h : B ≠ 0 ∧ R ≠ 0) :
    determinant B x R = 0 ↔ x ^ 2 = R := by
  rw [determinant_formula]
  constructor
  · intro hd
    have hfactor : -(B ^ 2) * R ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h.1)) h.2
    have hz := (mul_eq_zero.mp hd).resolve_left hfactor
    exact (sub_eq_zero.mp hz).symm
  · intro hx
    rw [hx, sub_self, mul_zero]

/-- Cramer's rule identities for the recurrence coefficients 2*x and R. -/
private theorem cramer (B x R : ℝ) :
    (2 * x * determinant B x R = m B x R 1 * m B x R 4 - m B x R 2 * m B x R 3) ∧
    (R * determinant B x R = m B x R 2 * m B x R 4 - m B x R 3 ^ 2) := by
  have h3 := m_recurrence B x R 1
  have h4 := m_recurrence B x R 2
  change m B x R 3 = 2 * x * m B x R 2 - R * m B x R 1 at h3
  change m B x R 4 = 2 * x * m B x R 3 - R * m B x R 2 at h4
  unfold determinant
  constructor <;> rw [h4, h3] <;> ring

/-- On the axial boundary the recurrence is geometric. -/
private theorem u_axial (x : ℝ) : ∀ n : ℕ, u x (x ^ 2) n = x ^ n
  | 0 => by simp [u]
  | 1 => by simp [u]
  | n + 2 => by
    calc
      u x (x ^ 2) (n + 2) = 2 * x * x ^ (n + 1) - x ^ 2 * x ^ n := by
        rw [u, u_axial x (n + 1), u_axial x n]
      _ = x ^ (n + 2) := by simp only [pow_succ]; ring

private theorem m_axial (B x R : ℝ) (h : x ^ 2 = R) (n : ℕ) :
    m B x R n = B * x ^ n := by rw [← h, m, u_axial]

private theorem axial_ratio (B x R : ℝ) (h : x ^ 2 = R) :
    m B x R 2 = x * m B x R 1 := by
  rw [m_axial B x R h 2, m_one]
  ring

/-- The four readouts uniquely determine the effective coordinates and amplitude. -/
private theorem four_harmonic_reconstruction {B x R B' x' R' : ℝ}
    (h : B ≠ 0 ∧ R ≠ 0) (h' : B' ≠ 0 ∧ R' ≠ 0) :
    (m B x R 1 = m B' x' R' 1 ∧
      m B x R 2 = m B' x' R' 2 ∧
      m B x R 3 = m B' x' R' 3 ∧
      m B x R 4 = m B' x' R' 4) ↔
    (B = B' ∧ x = x' ∧ R = R') := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hd : determinant B x R = determinant B' x' R' := by
      unfold determinant
      rw [h1, h2, h3]
    have hcoords : x = x' ∧ R = R' := by
      by_cases hD : determinant B x R = 0
      · -- The common determinant vanishes, so both triples are axial.
        have hax := (determinant_eq_zero_iff h).mp hD
        have hax' := (determinant_eq_zero_iff h').mp (hd.symm.trans hD)
        have hx : x ≠ 0 := by
          intro hz
          apply h.2
          simpa [hz] using hax.symm
        have hm1 : m B x R 1 ≠ 0 := by
          rw [m_one]
          exact mul_ne_zero h.1 hx
        have heq : x * m B x R 1 = x' * m B x R 1 := by
          calc
            x * m B x R 1 = m B x R 2 := (axial_ratio B x R hax).symm
            _ = m B' x' R' 2 := h2
            _ = x' * m B' x' R' 1 := axial_ratio B' x' R' hax'
            _ = x' * m B x R 1 := by rw [h1]
        have hx' := mul_right_cancel₀ hm1 heq
        exact ⟨hx', by rw [← hax, ← hax', hx']⟩
      · -- The two linear equations uniquely determine 2*x and R.
        obtain ⟨hc1, hc2⟩ := cramer B x R
        obtain ⟨hc1', hc2'⟩ := cramer B' x' R'
        rw [← hd, ← h1, ← h2, ← h3, ← h4] at hc1'
        rw [← hd, ← h2, ← h3, ← h4] at hc2'
        have hx' := mul_right_cancel₀ hD (hc1.trans hc1'.symm)
        exact ⟨by linarith, mul_right_cancel₀ hD (hc2.trans hc2'.symm)⟩
    obtain ⟨hx, hR⟩ := hcoords
    subst x'
    subst R'
    -- Recover B from m1 when x is nonzero and from m2 when x is zero.
    have hB : B = B' := by
      by_cases hx : x = 0
      · have hu2 : 2 * x ^ 2 - R ≠ 0 := by
          rw [hx]
          simpa using h.2
        simp only [m_two] at h2
        exact mul_right_cancel₀ hu2 h2
      · simp only [m_one] at h1
        exact mul_right_cancel₀ hx h1
    exact ⟨hB, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- The recurrence agrees at every order with the trigonometric harmonics. -/
private theorem u_eq_harmonic (r θ : ℝ) :
    ∀ n : ℕ, u (r * Real.cos θ) (r ^ 2) n = r ^ n * Real.cos ((n : ℝ) * θ)
  | 0 => by simp [u]
  | 1 => by simp [u]
  | n + 2 => by
    have hadd : ((n : ℝ) + 1) * θ + θ = ((n : ℝ) + 2) * θ := by ring
    have hsub : ((n : ℝ) + 1) * θ - θ = (n : ℝ) * θ := by ring
    have hc : Real.cos (((n : ℝ) + 2) * θ) =
        2 * Real.cos θ * Real.cos (((n : ℝ) + 1) * θ) -
          Real.cos ((n : ℝ) * θ) := by
      rw [← hadd, ← hsub, Real.cos_add, Real.cos_sub]
      ring
    rw [u, u_eq_harmonic r θ (n + 1), u_eq_harmonic r θ n]
    push_cast
    rw [hc]
    simp only [pow_succ]
    ring

private theorem m_eq_harmonic (B r θ : ℝ) (n : ℕ) :
    m B (r * Real.cos θ) (r ^ 2) n = B * r ^ n * Real.cos ((n : ℝ) * θ) := by
  rw [m, u_eq_harmonic, mul_assoc]

/-- Four trigonometric harmonics reconstruct amplitude, projection and squared radius. -/
private theorem four_trigonometric_harmonics {B r θ B' r' θ' : ℝ}
    (hB : B ≠ 0) (hr : r ≠ 0) (hB' : B' ≠ 0) (hr' : r' ≠ 0) :
    (∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      B * r ^ n * Real.cos ((n : ℝ) * θ) =
        B' * r' ^ n * Real.cos ((n : ℝ) * θ')) ↔
    (B = B' ∧ r * Real.cos θ = r' * Real.cos θ' ∧ r ^ 2 = r' ^ 2) := by
  rw [← four_harmonic_reconstruction
      (x := r * Real.cos θ) (x' := r' * Real.cos θ')
      (R := r^2) (R' := r'^2) ⟨hB,pow_ne_zero 2 hr⟩ ⟨hB',pow_ne_zero 2 hr'⟩]
  simp only [m_eq_harmonic]
  constructor
  · intro h
    exact ⟨h 1 (by norm_num) (by norm_num), h 2 (by norm_num) (by norm_num),
      h 3 (by norm_num) (by norm_num), h 4 (by norm_num) (by norm_num)⟩
  · rintro ⟨h1, h2, h3, h4⟩ n hn hn'
    have hn'' : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hn'' with rfl | rfl | rfl | rfl <;> assumption

/-- The signed amplitude, radial scale and angle of one damped cosine signal. -/
structure Signal where
  gain : ℝ
  radius : ℝ
  angle : ℝ

/-- Harmonic order n at a calibrated angular offset in radians. -/
def harmonic (offset : ℝ) (s : Signal) (n : ℕ) : ℝ :=
  s.gain * s.radius^n * Real.cos ((n : ℝ) * (s.angle - offset))

/-- The reconstructed quantities use the phase relative to the calibrated offset. -/
def coordinates (offset : ℝ) (s : Signal) : ℝ × ℝ × ℝ :=
  (s.gain, s.radius * Real.cos (s.angle - offset), s.radius^2)

/-- Exact folding, gain-normalized inversion, four-order identifiability and a
three-order collision with both radii strictly inside the unit interval. -/
def harmonicLaw (offset : ℝ) (observe : Signal → ℕ → ℝ) : Prop :=
  (∀ (x : ℝ) (n : ℤ), Real.cos (Real.pi * (n : ℝ) *
    triangle ((offset/(2*Real.pi) : ℝ) : Phase) (x : Phase)) =
      Real.cos (2 * Real.pi * (n : ℝ) * (x - offset/(2*Real.pi)))) ∧
  (∀ r θ : ℝ, 2 * (r * Real.cos θ)^2 - r^2 * Real.cos (2*θ) = r^2) ∧
  (∀ s t : Signal, s.gain ≠ 0 → s.radius ≠ 0 → t.gain ≠ 0 → t.radius ≠ 0 →
    ((∀ n : ℕ, 1 ≤ n → n ≤ 4 → observe s n = observe t n) ↔
      coordinates offset s = coordinates offset t)) ∧
  ∃ B R B' R' : ℝ, Admissible B 0 R ∧ Admissible B' 0 R' ∧ R < 1 ∧ R' < 1 ∧
    (m B 0 R 1 = m B' 0 R' 1 ∧ m B 0 R 2 = m B' 0 R' 2 ∧ m B 0 R 3 = m B' 0 R' 3) ∧
    (B ≠ B' ∧ R ≠ R')

/-- For any installation offset, four harmonics determine gain, signed
projection and squared radius. The damped recurrence already has three-reading collisions. -/
theorem folded_prime_harmonic_inverse (offset : ℝ) : harmonicLaw offset (harmonic offset) := by
  refine ⟨fun x n => folded_harmonic_identity x (offset/(2*Real.pi)) n, normalized_cos_identity, ?_, ?_⟩
  · intro s t hs hr ht htr
    simpa only [harmonic,coordinates,Prod.mk.injEq] using
      (four_trigonometric_harmonics (θ := s.angle - offset) (θ' := t.angle - offset) hs hr ht htr)
  · refine ⟨1, 1/4, 2, 1/8, ?_⟩
    norm_num [Admissible,m_one,m_two,m_three]

end D5.S3.Observer.Conditioning.FoldedPrimeHarmonicInverse
