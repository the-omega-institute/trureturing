/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/TwoRowSupport
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/TwoRowSupport
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: The two-row Gram radical is a bound with an actual unit-vector attainer. -/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# The two-row support radical

The coefficients are arbitrary real data. The radical is evaluated directly;
it is not defined as an operator supremum. These estimates supply the real
support calculation for the complex cancellation-compatible fiber.
-/

@[expose] public section

noncomputable section

namespace D5.S3.Quantum.Matrix.QuadraticModulus.TwoRow

/-- The larger characteristic root of a real symmetric two-by-two matrix. -/
def largerRoot (a b c : ℝ) : ℝ :=
  (a + c + Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)) / 2

theorem largerRoot_properties (a b c : ℝ) :
    a ≤ largerRoot a b c ∧ c ≤ largerRoot a b c ∧
      (largerRoot a b c - a) * (largerRoot a b c - c) = b ^ 2 := by
  have hD : 0 ≤ (a - c) ^ 2 + 4 * b ^ 2 := by positivity
  have hsq := Real.sq_sqrt hD
  have hs := Real.sqrt_nonneg ((a - c) ^ 2 + 4 * b ^ 2)
  have habs : |a - c| ≤ Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2) := by
    apply (sq_le_sq₀ (abs_nonneg _) hs).mp
    rw [sq_abs]
    nlinarith [sq_nonneg b]
  rcases abs_le.mp habs with ⟨hm, hp⟩
  dsimp [largerRoot]
  constructor
  · linarith
  constructor
  · linarith
  · nlinarith

/-- The characteristic radical gives the full quadratic upper bound,
including a zero pivot and a repeated eigenvalue. -/
theorem quadratic_le_largerRoot (a b c s t : ℝ) :
    a * s ^ 2 + 2 * b * s * t + c * t ^ 2 ≤
      largerRoot a b c * (s ^ 2 + t ^ 2) := by
  obtain ⟨ha, hc, hdet⟩ := largerRoot_properties a b c
  let l := largerRoot a b c
  change a * s ^ 2 + 2 * b * s * t + c * t ^ 2 ≤ l * (s ^ 2 + t ^ 2)
  change a ≤ l at ha
  change c ≤ l at hc
  change (l - a) * (l - c) = b ^ 2 at hdet
  by_cases hzero : l - a = 0
  · have hb : b = 0 := by nlinarith [sq_nonneg b]
    have ht := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg t)
    rw [hb]
    nlinarith
  · have hd : 0 < l - a := lt_of_le_of_ne (sub_nonneg.mpr ha) (Ne.symm hzero)
    have hid : (l - a) *
        (l * (s ^ 2 + t ^ 2) - (a * s ^ 2 + 2 * b * s * t + c * t ^ 2)) =
        ((l - a) * s - b * t) ^ 2 := by
      calc
        _ = ((l - a) * s - b * t) ^ 2 +
            ((l - a) * (l - c) - b ^ 2) * t ^ 2 := by ring
        _ = _ := by rw [hdet]; ring
    have hprod : 0 ≤ (l - a) *
        (l * (s ^ 2 + t ^ 2) - (a * s ^ 2 + 2 * b * s * t + c * t ^ 2)) := by
      rw [hid]
      exact sq_nonneg _
    exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hd).mp hprod)

/-- An explicit unit top eigenvector exists for every real symmetric two-row
Gram. No distinct-eigenvalue or nonzero off-diagonal hypothesis is needed. -/
theorem exists_unit_top_vector (a b c : ℝ) :
    ∃ s t : ℝ, s ^ 2 + t ^ 2 = 1 ∧
      a * s + b * t = largerRoot a b c * s ∧
      b * s + c * t = largerRoot a b c * t := by
  obtain ⟨ha, hc, hdet⟩ := largerRoot_properties a b c
  let l := largerRoot a b c
  change (l - a) * (l - c) = b ^ 2 at hdet
  by_cases hb : b = 0
  · by_cases hac : c ≤ a
    · have hl : largerRoot a b c = a := by
        simp only [largerRoot, hb, zero_pow (by decide : 2 ≠ 0), mul_zero,
          add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hac)]
        ring
      exact ⟨1, 0, by norm_num, by simpa [hb] using hl.symm, by simp [hb]⟩
    · have hca : a ≤ c := le_of_lt (lt_of_not_ge hac)
      have hl : largerRoot a b c = c := by
        simp only [largerRoot, hb, zero_pow (by decide : 2 ≠ 0), mul_zero,
          add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hca)]
        ring
      exact ⟨0, 1, by norm_num, by simp [hb], by simpa [hb] using hl.symm⟩
  · let z := Real.sqrt (b ^ 2 + (l - a) ^ 2)
    have hz2 : z ^ 2 = b ^ 2 + (l - a) ^ 2 := Real.sq_sqrt (by positivity)
    have hz : 0 < z := Real.sqrt_pos.2 (by positivity)
    have hzne : z ≠ 0 := ne_of_gt hz
    refine ⟨b / z, (l - a) / z, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hz2, div_self (pow_ne_zero _ hzne)]
    · change a * (b / z) + b * ((l - a) / z) = l * (b / z)
      field_simp
      ring
    · change b * (b / z) + c * ((l - a) / z) = l * ((l - a) / z)
      field_simp [hzne]
      nlinarith [hdet]

section RealHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x "," y "⟫" => inner ℝ x y

private theorem norm_combination_sq (r t : E) (s u : ℝ) :
    ‖s • r + u • t‖ ^ 2 =
      ‖r‖ ^ 2 * s ^ 2 + 2 * ⟪r,t⟫ * s * u + ‖t‖ ^ 2 * u ^ 2 := by
  rw [norm_add_sq_real]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- The explicit support radius of two real linear observations. -/
def supportRadius (r t : E) : ℝ :=
  Real.sqrt (largerRoot (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2))

theorem supportRadius_nonneg (r t : E) : 0 ≤ supportRadius r t := Real.sqrt_nonneg _

/-- The bound is uniform over all unit vectors and arbitrary complex phases
after the two real coordinates are combined into their modulus. -/
theorem unit_pair_bound (r t x : E) (hx : ‖x‖ = 1) :
    Real.sqrt (⟪r,x⟫ ^ 2 + ⟪t,x⟫ ^ 2) ≤ supportRadius r t := by
  let a := ⟪r,x⟫
  let b := ⟪t,x⟫
  let v := a ^ 2 + b ^ 2
  let l := largerRoot (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hl : 0 ≤ l := le_trans (sq_nonneg _) (largerRoot_properties _ _ _).1
  have hinner : ⟪a • r + b • t,x⟫ = v := by
    simp only [inner_add_left, real_inner_smul_left]
    dsimp [a, b, v]
    ring
  have hCS := norm_inner_le_norm (𝕜 := ℝ) (a • r + b • t) x
  rw [hinner, Real.norm_eq_abs, abs_of_nonneg hv, hx, mul_one] at hCS
  have hs : v ^ 2 ≤ ‖a • r + b • t‖ ^ 2 := by
    nlinarith [norm_nonneg (a • r + b • t)]
  have henergy : ‖a • r + b • t‖ ^ 2 ≤ l * v := by
    rw [norm_combination_sq]
    exact quadratic_le_largerRoot _ _ _ a b
  have hvl : v ≤ l := by
    by_cases hv0 : v = 0
    · simpa [hv0] using hl
    · have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      exact (mul_le_mul_iff_of_pos_right hvp).mp (by nlinarith [hs, henergy])
  exact Real.sqrt_le_sqrt hvl

/-- A nonempty unit sphere supplies an actual attainer of the radical.
The zero value uses the given feasible point and never divides by zero. -/
theorem exists_unit_pair_attainer (r t x₀ : E) (hx₀ : ‖x₀‖ = 1) :
    ∃ x : E, ‖x‖ = 1 ∧
      Real.sqrt (⟪r,x⟫ ^ 2 + ⟪t,x⟫ ^ 2) = supportRadius r t := by
  let l := largerRoot (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2)
  let z := supportRadius r t
  have hl : 0 ≤ l := le_trans (sq_nonneg _) (largerRoot_properties _ _ _).1
  have hz2 : z ^ 2 = l := Real.sq_sqrt hl
  have hzn : 0 ≤ z := supportRadius_nonneg r t
  by_cases hz0 : z = 0
  · refine ⟨x₀, hx₀, le_antisymm (unit_pair_bound r t x₀ hx₀) ?_⟩
    change z ≤ _
    rw [hz0]
    exact Real.sqrt_nonneg _
  · have hz : 0 < z := lt_of_le_of_ne hzn (Ne.symm hz0)
    obtain ⟨s, v, hsv, he₁, he₂⟩ := exists_unit_top_vector (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2)
    change ‖r‖ ^ 2 * s + ⟪r,t⟫ * v = l * s at he₁
    change ⟪r,t⟫ * s + ‖t‖ ^ 2 * v = l * v at he₂
    let u := s • r + v • t
    have hu2 : ‖u‖ ^ 2 = l := by
      dsimp [u]
      rw [norm_combination_sq]
      nlinarith [congrArg (fun x : ℝ => x * s) he₁,
        congrArg (fun x : ℝ => x * v) he₂]
    have hu : ‖u‖ = z :=
      (sq_eq_sq₀ (norm_nonneg _) hzn).mp (hu2.trans hz2.symm)
    let x := z⁻¹ • u
    have hx : ‖x‖ = 1 := by
      dsimp [x]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hz, hu,
        inv_mul_cancel₀ hz0]
    have hru : ⟪r,u⟫ = l * s := by
      simpa only [u, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, mul_comm] using he₁
    have htu : ⟪t,u⟫ = l * v := by
      simpa only [u, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm t r, mul_comm] using he₂
    have hrx : ⟪r,x⟫ = z * s := by
      dsimp [x]
      rw [real_inner_smul_right, hru, ← hz2]
      field_simp
    have htx : ⟪t,x⟫ = z * v := by
      dsimp [x]
      rw [real_inner_smul_right, htu, ← hz2]
      field_simp
    refine ⟨x, hx, ?_⟩
    rw [hrx, htx]
    change Real.sqrt ((z * s) ^ 2 + (z * v) ^ 2) = z
    rw [mul_pow, mul_pow, ← mul_add, hsv, mul_one, Real.sqrt_sq_eq_abs,
      abs_of_pos hz]

/-- Equality in the evaluated bound is exactly the top-eigenspace
condition for the actual two-row operator. This includes a zero or
repeated top root and does not choose a particular eigenvector. -/
theorem unit_pair_eq_supportRadius_iff (r t x : E) (hx : ‖x‖ = 1) :
    Real.sqrt (⟪r,x⟫ ^ 2 + ⟪t,x⟫ ^ 2) = supportRadius r t ↔
      ⟪r,x⟫ • r + ⟪t,x⟫ • t =
        largerRoot (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2) • x := by
  let a := ⟪r,x⟫
  let b := ⟪t,x⟫
  let l := largerRoot (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2)
  let u := a • r + b • t
  have hl : 0 ≤ l := le_trans (sq_nonneg _) (largerRoot_properties _ _ _).1
  have hv : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  have hux : ⟪u,x⟫ = a ^ 2 + b ^ 2 := by
    dsimp [u, a, b]
    simp only [inner_add_left, real_inner_smul_left]
    ring
  have hnorm : ‖u‖ ^ 2 ≤ l * (a ^ 2 + b ^ 2) := by
    dsimp [u]
    rw [norm_combination_sq]
    exact quadratic_le_largerRoot _ _ _ _ _
  constructor
  · intro he
    have hvl : a ^ 2 + b ^ 2 = l := by
      have hs := congrArg (fun z : ℝ => z ^ 2) he
      change (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 = (Real.sqrt l) ^ 2 at hs
      simpa only [Real.sq_sqrt hv, Real.sq_sqrt hl] using hs
    have hnonpos : ‖u - l • x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, hx, one_pow, mul_one, real_inner_smul_right, hux, hvl]
      rw [hvl] at hnorm
      linarith
    have hz : ‖u - l • x‖ ^ 2 = 0 := le_antisymm hnonpos (sq_nonneg _)
    have heq : u = l • x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    exact heq
  · intro he
    have hvl : a ^ 2 + b ^ 2 = l := by
      change u = l • x at he
      have hi := congrArg (fun y => ⟪y,x⟫) he
      rw [hux, real_inner_smul_left, real_inner_self_eq_norm_sq, hx] at hi
      simpa using hi
    change Real.sqrt (a ^ 2 + b ^ 2) = Real.sqrt l
    rw [hvl]

/-- At positive support, the ENTIRE maximizing unit sphere is the image
of the unit top eigenspace of the real two-by-two Gram. Repeated top roots
are included; the zero support case is handled without this quotient. -/
theorem unit_pair_eq_iff_top_coefficients (r t x : E) (hx : ‖x‖ = 1)
    (hz : 0 < supportRadius r t) :
    Real.sqrt (⟪r,x⟫ ^ 2 + ⟪t,x⟫ ^ 2) = supportRadius r t ↔
      ∃ s u : ℝ, s ^ 2 + u ^ 2 = 1 ∧
        ‖r‖ ^ 2 * s + ⟪r,t⟫ * u =
          largerRoot (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2) * s ∧
        ⟪r,t⟫ * s + ‖t‖ ^ 2 * u =
          largerRoot (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2) * u ∧
        x = (supportRadius r t)⁻¹ • (s • r + u • t) := by
  let z := supportRadius r t
  let l := largerRoot (‖r‖ ^ 2) ⟪r,t⟫ (‖t‖ ^ 2)
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hz2 : z ^ 2 = l := Real.sq_sqrt
    (le_trans (sq_nonneg ‖r‖) (largerRoot_properties _ _ _).1)
  have htr : ⟪t,r⟫ = ⟪r,t⟫ := real_inner_comm _ _
  constructor
  · intro he
    have htop := (unit_pair_eq_supportRadius_iff r t x hx).mp he
    have hv : ⟪r,x⟫ ^ 2 + ⟪t,x⟫ ^ 2 = z ^ 2 := by
      change _ = (supportRadius r t) ^ 2
      rw [← he, Real.sq_sqrt (by positivity)]
    refine ⟨⟪r,x⟫ / z, ⟪t,x⟫ / z, ?_, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, hv, div_self (pow_ne_zero _ hz0)]
    · have hr := congrArg (fun v => ⟪r,v⟫) htop
      simp only [inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at hr
      change _ = l * _ at hr
      change _ = l * _
      field_simp
      nlinarith [hr]
    · have ht := congrArg (fun v => ⟪t,v⟫) htop
      simp only [inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, htr] at ht
      change _ = l * _ at ht
      change _ = l * _
      field_simp
      nlinarith [ht]
    · have hcombo : (⟪r,x⟫ / z) • r + (⟪t,x⟫ / z) • t =
          z⁻¹ • (⟪r,x⟫ • r + ⟪t,x⟫ • t) := by
        simp only [smul_add, smul_smul, div_eq_mul_inv, mul_comm]
      rw [hcombo, htop]
      simp only [smul_smul]
      change x = (z⁻¹ * (z⁻¹ * l)) • x
      have hn : z⁻¹ * (z⁻¹ * z ^ 2) = 1 := by field_simp
      rw [← hz2, hn, one_smul]
  · rintro ⟨s, u, hunit, hr, ht, he⟩
    apply (unit_pair_eq_supportRadius_iff r t x hx).mpr
    rw [he]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      htr]
    have hr' : s * ‖r‖ ^ 2 + u * ⟪r,t⟫ = l * s := by nlinarith [hr]
    have ht' : s * ⟪r,t⟫ + u * ‖t‖ ^ 2 = l * u := by nlinarith [ht]
    rw [hr', ht']
    dsimp only [l]
    module

end RealHilbert

end D5.S3.Quantum.Matrix.QuadraticModulus.TwoRow
