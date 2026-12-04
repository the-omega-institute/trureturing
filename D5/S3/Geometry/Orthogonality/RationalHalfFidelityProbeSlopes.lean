/- GID: D5/S3/Geometry/Orthogonality/RationalHalfFidelityProbeSlopes
   generality: G
   mirror-B: D5/B/S3/Geometry/Orthogonality/RationalHalfFidelityProbeSlopes
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Detect uniform rational half fidelity with axes and two slopes per plane. -/

import D5.S3.Geometry.Orthogonality.RationalHalfFidelity
import Mathlib.Tactic.NormNum.IsSquare

/-! Two slopes with distinct rational norm square classes recover the all-input law. -/

namespace D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes

open Matrix RationalHalfFidelity
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The variable two-slope test and its unconditional specialization at slopes 1 and 2. -/
def ProbeSlopeLaw (read : Matrix ι ι ℚ → (ι → ℚ) → ℚ × ℚ) : Prop :=
  (∀ (A : Matrix ι ι ℚ) (_origin : ι) (p q : ℚ),
    p ≠ 0 → q ≠ 0 → ¬ IsSquare ((1 + p ^ 2) * (1 + q ^ 2)) →
    ∀ (order : ι ≃ Fin (Fintype.card ι)),
    ((∀ i : ι, HalfAt (read A) (Pi.single i 1)) ∧
      (∀ i j : ι, order i < order j → ∀ t : ℚ, t = p ∨ t = q →
        HalfAt (read A) (Pi.single i 1 + Pi.single j t))) ↔
    ∀ x : ι → ℚ, HalfAt (read A) x) ∧
  (∀ (A : Matrix ι ι ℚ) (_origin : ι) (order : ι ≃ Fin (Fintype.card ι)),
    ((∀ i : ι, HalfAt (read A) (Pi.single i 1)) ∧
      (∀ i j : ι, order i < order j → ∀ t : ℚ, t = 1 ∨ t = 2 →
        HalfAt (read A) (Pi.single i 1 + Pi.single j t))) ↔
    ∀ x : ι → ℚ, HalfAt (read A) x)

-- After imposing both axis readings, the mixed defect is t times a quadratic.
private theorem slope_norm_classes (a b s u v w p q : ℚ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (hprod : p * q ≠ 1)
    (hnorm : ¬ IsSquare ((1 + p ^ 2) * (1 + q ^ 2)))
    (axisᵢ : 2 * a ^ 2 = u) (axisⱼ : 2 * b ^ 2 = w)
    (at_p : 2 * (a + 2 * s * p + b * p ^ 2) ^ 2 =
      (1 + p ^ 2) * (u + 2 * v * p + w * p ^ 2))
    (at_q : 2 * (a + 2 * s * q + b * q ^ 2) ^ 2 =
      (1 + q ^ 2) * (u + 2 * v * q + w * q ^ 2)) :
    a = b ∧ s = 0 ∧ v = 0 := by
  let c₁ := 8 * a * s - 2 * v
  let c₂ := 4 * a * b + 8 * s ^ 2 - u - w
  let c₃ := 8 * b * s - 2 * v
  have root_p : c₁ + c₂ * p + c₃ * p ^ 2 = 0 := by
    apply mul_left_cancel₀ hp
    dsimp [c₁, c₂, c₃]
    linear_combination at_p - axisᵢ - p ^ 4 * axisⱼ
  have root_q : c₁ + c₂ * q + c₃ * q ^ 2 = 0 := by
    apply mul_left_cancel₀ hq
    dsimp [c₁, c₂, c₃]
    linear_combination at_q - axisᵢ - q ^ 4 * axisⱼ
  have middle : c₂ + (p + q) * c₃ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hpq)
    linear_combination root_p - root_q
  have constant : c₁ = p * q * c₃ := by
    linear_combination root_p - p * middle
  have cross : 8 * (a - b) * s = (p * q - 1) * c₃ := by
    dsimp [c₁, c₃] at constant ⊢
    linear_combination constant
  have diagonal : 2 * (a - b) ^ 2 - 8 * s ^ 2 = (p + q) * c₃ := by
    dsimp [c₂] at middle
    linear_combination -middle + axisᵢ + axisⱼ
  have square : ((p * q - 1) * (a - b) - 2 * (p + q) * s) ^ 2 =
      4 * (1 + p ^ 2) * (1 + q ^ 2) * s ^ 2 := by
    linear_combination (p * q - 1) ^ 2 / 2 * diagonal - (p * q - 1) * (p + q) / 2 * cross
  -- A nonzero mixed coefficient would make the norm product a rational square.
  have hs : s = 0 := by
    by_contra hs
    apply hnorm
    refine ⟨((p * q - 1) * (a - b) - 2 * (p + q) * s) / (2 * s), ?_⟩
    field_simp
    linear_combination -square
  have hab : a = b := by
    rw [hs] at square
    have zero : ((p * q - 1) * (a - b)) ^ 2 = 0 := by simpa using square
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (sq_eq_zero_iff.mp zero)).resolve_left (sub_ne_zero.mpr hprod))
  rw [hs] at cross
  have hc₃ : c₃ = 0 :=
    (mul_eq_zero.mp (by simpa using cross.symm)).resolve_left (sub_ne_zero.mpr hprod)
  dsimp [c₃] at hc₃
  rw [hs] at hc₃
  exact ⟨hab, hs, by linarith only [hc₃]⟩

omit [DecidableEq ι] in
private theorem line_reading (A : Matrix ι ι ℚ) (x y : ι → ℚ) (t : ℚ) :
    quadraticProbe A (x + t • y) =
      (x ⬝ᵥ (A *ᵥ x) + (x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x)) * t + y ⬝ᵥ (A *ᵥ y) * t^2,
       (A *ᵥ x) ⬝ᵥ (A *ᵥ x) + 2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ y)) * t + (A *ᵥ y) ⬝ᵥ (A *ᵥ y) * t^2) := by
  unfold quadraticProbe
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (A *ᵥ y) (A *ᵥ x)]
  congr 1 <;> ring

private theorem complete_orthonormal_line (A : Matrix ι ι ℚ) (x y : ι → ℚ)
    (xx : x ⬝ᵥ x = 1) (yy : y ⬝ᵥ y = 1) (xy : x ⬝ᵥ y = 0) (p q : ℚ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (hprod : p*q ≠ 1)
    (hnorm : ¬IsSquare ((1+p^2)*(1+q^2)))
    (hx : HalfAt (quadraticProbe A) x) (hy : HalfAt (quadraticProbe A) y)
    (hxp : HalfAt (quadraticProbe A) (x+p • y)) (hxq : HalfAt (quadraticProbe A) (x+q • y)) :
    ∀ t : ℚ, HalfAt (quadraticProbe A) (x+t • y) := by
  let a := x ⬝ᵥ (A *ᵥ x)
  let b := y ⬝ᵥ (A *ᵥ y)
  let s := (x ⬝ᵥ (A *ᵥ y) + y ⬝ᵥ (A *ᵥ x))/2
  let u := (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
  let v := (A *ᵥ x) ⬝ᵥ (A *ᵥ y)
  let w := (A *ᵥ y) ⬝ᵥ (A *ᵥ y)
  have coeffs (t : ℚ) : HalfAt (quadraticProbe A) (x + t • y) ↔
      2*(a+2*s*t+b*t^2)^2 = (1+t^2)*(u+2*v*t+w*t^2) := by
    unfold HalfAt
    rw [line_reading]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm y x, xx, yy, xy]
    dsimp [a,b,s,u,v,w]
    ring_nf
  have h₀ : 2*a^2 = u := by simpa [HalfAt,quadraticProbe,a,u,xx] using hx
  have h₁ : 2*b^2 = w := by simpa [HalfAt,quadraticProbe,b,w,yy] using hy
  obtain ⟨hab,hs,hv⟩ := slope_norm_classes a b s u v w p q hp hq hpq hprod hnorm
    h₀ h₁ ((coeffs p).mp hxp) ((coeffs q).mp hxq)
  intro t
  apply (coeffs t).mpr
  rw [←h₀,←h₁,hab,hs,hv]
  ring

private theorem complete_plane (A : Matrix ι ι ℚ) (i j : ι) (hij : i ≠ j) (p q : ℚ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (hprod : p * q ≠ 1)
    (hnorm : ¬ IsSquare ((1 + p ^ 2) * (1 + q ^ 2)))
    (axes : ∀ k, HalfAt (quadraticProbe A) (Pi.single k 1))
    (at_p : HalfAt (quadraticProbe A) (Pi.single i 1 + Pi.single j p))
    (at_q : HalfAt (quadraticProbe A) (Pi.single i 1 + Pi.single j q)) :
    ∀ t : ℚ, HalfAt (quadraticProbe A) (Pi.single i 1 + Pi.single j t) := by
  let e (k : ι) : ι → ℚ := Pi.single k 1
  have scale (k : ι) (z : ℚ) : z • e k = Pi.single k z := by
    ext l
    by_cases h : l = k <;> simp [e,h]
  have norm (k : ι) : (e k) ⬝ᵥ (e k) = 1 := by simp [e]
  have orthog : (e i) ⬝ᵥ (e j) = 0 := by simp [e,hij.symm]
  have call := complete_orthonormal_line A (e i) (e j) (norm i) (norm j) orthog
    p q hp hq hpq hprod hnorm (axes i) (axes j)
  simp only [scale] at call
  exact call at_p at_q

private theorem finite_test_of_slopes (A : Matrix ι ι ℚ) (origin : ι) (p q : ℚ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (hprod : p * q ≠ 1)
    (hnorm : ¬ IsSquare ((1 + p ^ 2) * (1 + q ^ 2)))
    (order : ι ≃ Fin (Fintype.card ι)) :
    ((∀ i : ι, HalfAt (quadraticProbe A) (Pi.single i 1)) ∧
      (∀ i j : ι, order i < order j → ∀ t : ℚ, t = p ∨ t = q →
        HalfAt (quadraticProbe A) (Pi.single i 1 + Pi.single j t))) ↔
    ∀ x : ι → ℚ, HalfAt (quadraticProbe A) x := by
  constructor
  · rintro ⟨axes, mixed⟩
    have all_slopes (i j : ι) (hij : order i < order j) :
        ∀ t : ℚ, HalfAt (quadraticProbe A) (Pi.single i 1 + Pi.single j t) :=
      complete_plane A i j (fun h => (ne_of_lt hij) (congrArg order h)) p q
        hp hq hpq hprod hnorm axes (mixed i j hij p (Or.inl rfl))
        (mixed i j hij q (Or.inr rfl))
    -- Recover the three readings of the original finite characterization.
    have ⟨_, _, readout⟩ := (characterization.2.1 A origin order).mp
      ⟨axes, fun i j hij t _ => all_slopes i j hij t⟩
    intro x
    unfold HalfAt
    rw [readout x]
    dsimp
    ring
  · intro all
    exact ⟨fun _ => all _, fun _ _ _ _ _ => all _⟩

/-- The axes and two admissible slopes per coordinate plane determine half fidelity
on every input of any rational matrix. Slopes 1 and 2 are admissible. -/
theorem finite_test : ProbeSlopeLaw (quadraticProbe (ι := ι)) := by
  constructor
  · intro A origin p q hp hq hnorm order
    have hpq : p ≠ q := by
      rintro rfl
      exact hnorm ⟨1 + p ^ 2, rfl⟩
    have hprod : p * q ≠ 1 := by
      intro h
      apply hnorm
      refine ⟨p + q, ?_⟩
      linear_combination (p * q - 1) * h
    exact finite_test_of_slopes A origin p q hp hq hpq hprod hnorm order
  · intro A origin order
    exact finite_test_of_slopes A origin 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) order

end D5.S3.Geometry.Orthogonality.RationalHalfFidelityProbeSlopes
