/- GID: D5/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/FiniteMode/CompanionChargeReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cubic twist polarization, negative companion commutators and joint charge readout. -/

import D5.S3.VertexAlgebra.TwistedGround.FiniteMode.BoundedStressFilters

/-! Bounded operators on an arbitrary complete complex Hilbert space. The labels
and basis-permuting charge shifts are inputs. The twist has coefficient
`stdAddChar (m * e)`. No physical field, original attachment, or exterior-cap
identification is asserted. The finite Fourier formula is the standard character
orthogonality construction; the two readouts are derived from this single twist. -/

noncomputable section
open scoped lp InnerProductSpace NNReal ENNReal

namespace D5.S3.VertexAlgebra.TwistedGround.FiniteMode.CompanionChargeReadout

open D5.S3.Quantum.Analysis.DiagonalHeat
open BoundedStressFilters

abbrev Charge := ZMod 3 × ZMod 3

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A supplied isometric shift of the spectral labels, with arbitrary multiplicity. -/
structure LabelShift (b : HilbertBasis ι ℂ H) (label : ι → Charge) (delta : Charge) where
  op : H ≃ₗᵢ[ℂ] H
  index : ι ≃ ι
  coeff : ∀ x i, b.repr (op x) i = b.repr x (index.symm i)
  shift : ∀ i, label (index i) = label i + delta

/-- A unit-modulus diagonal character on the entire Hilbert space. -/
def phase (b : HilbertBasis ι ℂ H) (f : ι → ZMod 3) : H →L[ℂ] H :=
  complexMultiplier b (fun i => ZMod.stdAddChar (f i)) 1 (fun _ => by simp)

private theorem phase_coeff (b : HilbertBasis ι ℂ H) (f : ι → ZMod 3) (x : H) (i : ι) :
    b.repr (phase b f x) i = ZMod.stdAddChar (f i) * b.repr x i :=
  complex_multiplier_coeff b _ _ _ x i

private theorem phase_zero (b : HilbertBasis ι ℂ H) : phase b (fun _ => 0) = 1 := by
  ext x
  apply b.repr.injective
  ext i
  simp [phase_coeff]

private theorem phase_mul (b : HilbertBasis ι ℂ H) (f g : ι → ZMod 3) :
    phase b f * phase b g = phase b (fun i => f i + g i) := by
  ext x
  apply b.repr.injective
  ext i
  simp only [mul_apply_eq_comp, phase_coeff, AddChar.map_add_eq_mul, mul_assoc]

private theorem phase_star (b : HilbertBasis ι ℂ H) (f : ι → ZMod 3) :
    star (phase b f) = phase b (fun i => -f i) := by
  have hn (x : H) : ‖phase b f x‖ = ‖x‖ := by
    rw [← b.repr.norm_map (phase b f x), ← b.repr.norm_map x]
    apply le_antisymm <;> apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) <;>
      intro i <;> simp [phase_coeff]
  have hs : star (phase b f) * phase b f = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp hn
  have hi : phase b f * phase b (fun i => -f i) = 1 := by
    rw [phase_mul]
    simpa using phase_zero b
  calc
    star (phase b f) = star (phase b f) *
        (phase b f * phase b (fun i => -f i)) := by rw [hi, mul_one]
    _ = phase b (fun i => -f i) := by rw [← mul_assoc, hs, one_mul]

private theorem phase_pow_coeff (b : HilbertBasis ι ℂ H) (f : ι → ZMod 3)
    (n : ℕ) (x : H) (i : ι) :
    b.repr ((phase b f ^ n) x) i = ZMod.stdAddChar ((n : ZMod 3) * f i) * b.repr x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, phase_coeff, ih]
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, AddChar.map_add_eq_mul]
    ring

def twist (b : HilbertBasis ι ℂ H) (label : ι → Charge) : H →L[ℂ] H :=
  phase b (fun i => (label i).1 * (label i).2)

/-- `j` reads magnetic charge, `k` reads electric charge. -/
def character (b : HilbertBasis ι ℂ H) (label : ι → Charge) (j k : ZMod 3) : H →L[ℂ] H :=
  phase b (fun i => j * (label i).1 + k * (label i).2)

/-- The literal bounded word `Z* D* Z D`. -/
def rotationReadout (b : HilbertBasis ι ℂ H) (label : ι → Charge) {delta : Charge}
    (D : LabelShift b label delta) : H →L[ℂ] H :=
  star (twist b label) * star (D.op : H →L[ℂ] H) * twist b label * (D.op : H →L[ℂ] H)

omit [CompleteSpace H] in
private theorem inverse_coeff (b : HilbertBasis ι ℂ H) (label : ι → Charge)
    {delta : Charge} (D : LabelShift b label delta) (x : H) (i : ι) :
    b.repr (D.op.symm x) i = b.repr x (D.index i) := by
  simpa using (D.coeff (D.op.symm x) (D.index i)).symm

private theorem rotation_coeff (b : HilbertBasis ι ℂ H) (label : ι → Charge)
    {delta : Charge} (D : LabelShift b label delta) (x : H) (i : ι) :
    b.repr (rotationReadout b label D x) i =
      ZMod.stdAddChar (-(label i).1 * (label i).2 +
        (label i + delta).1 * (label i + delta).2) * b.repr x i := by
  have hc (y : H) (a : ι) :
      b.repr ((D.op : H →L[ℂ] H) y) a = b.repr y (D.index.symm a) := D.coeff y a
  have hi (y : H) (a : ι) :
      b.repr ((D.op.symm : H →L[ℂ] H) y) a = b.repr y (D.index a) :=
    inverse_coeff b label D y a
  simp only [rotationReadout, twist, phase_star, LinearIsometryEquiv.star_eq_symm,
    mul_apply_eq_comp]
  rw [phase_coeff, hi, phase_coeff, hc, Equiv.symm_apply_apply, D.shift]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- Both companion characters are polarized from one cubic twist. -/
theorem twist_readouts (b : HilbertBasis ι ℂ H) (label : ι → Charge)
    (De : LabelShift b label (0, 1)) (Dm : LabelShift b label (1, 0)) :
    twist b label ^ 3 = 1 ∧
    rotationReadout b label De = character b label 1 0 ∧
    rotationReadout b label Dm = character b label 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    apply b.repr.injective
    ext i
    change b.repr ((phase b (fun a => (label a).1 * (label a).2) ^ 3) x) i =
      b.repr x i
    rw [phase_pow_coeff]
    rw [show ((3 : ℕ) : ZMod 3) = 0 from by decide, zero_mul]
    simp
  · ext x
    apply b.repr.injective
    ext i
    rw [rotation_coeff, character, phase_coeff]
    congr 2
    simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_mul, one_mul]
    ring
  · ext x
    apply b.repr.injective
    ext i
    rw [rotation_coeff, character, phase_coeff]
    congr 2
    simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_mul, one_mul]
    ring

private theorem character_commutator (b : HilbertBasis ι ℂ H) (label : ι → Charge)
    (delta : Charge) (V : LabelShift b label (-delta)) (j k : ZMod 3) :
    character b label j k * (V.op : H →L[ℂ] H) * star (character b label j k) *
      star (V.op : H →L[ℂ] H) =
      ZMod.stdAddChar (-(j * delta.1 + k * delta.2)) • (1 : H →L[ℂ] H) := by
  have hl (i : ι) : label (V.index.symm i) = label i + delta := by
    have h := V.shift (V.index.symm i)
    simpa using congrArg (fun s => s + delta) h.symm
  have hc (y : H) (a : ι) :
      b.repr ((V.op : H →L[ℂ] H) y) a = b.repr y (V.index.symm a) := V.coeff y a
  have hi (y : H) (a : ι) :
      b.repr ((V.op.symm : H →L[ℂ] H) y) a = b.repr y (V.index a) :=
    inverse_coeff b label V y a
  ext x
  apply b.repr.injective
  ext i
  simp only [character, phase_star, LinearIsometryEquiv.star_eq_symm,
    mul_apply_eq_comp, smul_apply, one_apply_eq_self,
    map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  rw [phase_coeff, hc, phase_coeff, hi, Equiv.apply_symm_apply, hl]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- A negative companion transfer has the negative phase in each separate loop. -/
theorem companion_commutators (b : HilbertBasis ι ℂ H) (label : ι → Charge)
    (De : LabelShift b label (0, 1)) (Dm : LabelShift b label (1, 0))
    (delta : Charge) (V : LabelShift b label (-delta)) :
    rotationReadout b label De * (V.op : H →L[ℂ] H) * star (rotationReadout b label De) *
        star (V.op : H →L[ℂ] H) = ZMod.stdAddChar (-delta.1) • (1 : H →L[ℂ] H) ∧
    rotationReadout b label Dm * (V.op : H →L[ℂ] H) * star (rotationReadout b label Dm) *
        star (V.op : H →L[ℂ] H) = ZMod.stdAddChar (-delta.2) • (1 : H →L[ℂ] H) := by
  obtain ⟨_, he, hm⟩ := twist_readouts b label De Dm
  rw [he, hm]
  constructor
  · simpa using character_commutator b label delta V 1 0
  · simpa using character_commutator b label delta V 0 1

/-- The full joint sector projection, without energy or multiplicity cutoffs. -/
def sector (b : HilbertBasis ι ℂ H) (label : ι → Charge) (s : Charge) : H →L[ℂ] H :=
  multiplier b (fun i => if label i = s then 1 else 0) 1 (fun _ => by split_ifs <;> norm_num)

/-- The selecting sign is negative. Powers are represented by the residues `0,1,2`. -/
def jointFourier (b : HilbertBasis ι ℂ H) (label : ι → Charge) (s : Charge) : H →L[ℂ] H :=
  (1 / 9 : ℂ) • ∑ j : ZMod 3, ∑ k : ZMod 3,
    ZMod.stdAddChar (-(j * s.1 + k * s.2)) •
      (character b label 1 0 ^ j.val * character b label 0 1 ^ k.val)

private theorem character_sum (s t : ZMod 3) :
    ∑ j : ZMod 3, ZMod.stdAddChar (j * (t - s)) = if t = s then (3 : ℂ) else 0 := by
  classical
  by_cases h : t = s
  · simp [h]
  · simpa [h, mul_comm] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 (sub_ne_zero.mpr h))

/-- Exact nine-return formula, orthogonal projection, and uniform norm bound. -/
theorem joint_projector_certificate (b : HilbertBasis ι ℂ H) (label : ι → Charge) (s : Charge) :
    jointFourier b label s = sector b label s ∧
    IsStarProjection (jointFourier b label s) ∧ ‖jointFourier b label s‖ ≤ 1 := by
  classical
  have heq : jointFourier b label s = sector b label s := by
    ext x
    apply b.repr.injective
    ext i
    simp only [jointFourier, smul_apply, sum_apply,
      map_smul, map_sum, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply,
      smul_eq_mul, mul_apply_eq_comp, character, phase_pow_coeff,
      one_mul, zero_mul, add_zero, zero_add, ZMod.natCast_zmod_val, sector, multiplier_coeff]
    have ht (j k : ZMod 3) :
        ZMod.stdAddChar (-(j * s.1 + k * s.2)) *
          (ZMod.stdAddChar (j * (label i).1) *
            (ZMod.stdAddChar (k * (label i).2) * b.repr x i)) =
        (ZMod.stdAddChar (j * ((label i).1 - s.1)) *
          ZMod.stdAddChar (k * ((label i).2 - s.2))) * b.repr x i := by
      simp only [← AddChar.map_add_eq_mul, ← mul_assoc]
      congr 2
      ring
    simp_rw [ht]
    have hs : (∑ j : ZMod 3, ∑ k : ZMod 3,
        ZMod.stdAddChar (j * ((label i).1 - s.1)) *
          ZMod.stdAddChar (k * ((label i).2 - s.2)) * b.repr x i) =
        ∑ j : ZMod 3, (ZMod.stdAddChar (j * ((label i).1 - s.1)) *
          (∑ k : ZMod 3, ZMod.stdAddChar (k * ((label i).2 - s.2)))) * b.repr x i := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hs, ← Finset.sum_mul, ← Finset.sum_mul, character_sum, character_sum]
    by_cases hm : (label i).1 = s.1 <;> by_cases he : (label i).2 = s.2 <;>
      simp [hm, he, Prod.ext_iff]
    ring
  rw [heq]
  refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
  · ext x
    apply b.repr.injective
    ext i
    simp only [mul_apply_eq_comp, sector, multiplier_coeff]
    split_ifs <;> simp
  · exact (multiplier_positive b (fun i => if label i = s then 1 else 0) 1
      (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num)).isSelfAdjoint
  · exact coeff_norm_bound b _ (fun i => if label i = s then 1 else 0) 1
      (fun x i => by
        simp only [sector, multiplier_coeff]
        split_ifs <;> simp) (fun _ => by split_ifs <;> norm_num)

/-- Vacuum projection in either single coordinate. -/
def axisVacuum (b : HilbertBasis ι ℂ H) (label : ι → Charge) (magnetic : Bool) : H →L[ℂ] H :=
  multiplier b (fun i => if (if magnetic then (label i).1 else (label i).2) = 0 then 1 else 0)
    1 (fun _ => by split_ifs <;> norm_num)

/-- Preserving either other-coordinate vacuum excludes the nonzero diagonal target. -/
theorem one_axis_obstruction (b : HilbertBasis ι ℂ H) (label : ι → Charge)
    (sigma : ZMod 3) (hsigma : sigma ≠ 0) (magnetic : Bool) (A : H →L[ℂ] H)
    (hA : A * axisVacuum b label magnetic = axisVacuum b label magnetic * A) :
    jointFourier b label (-sigma, -sigma) * A * jointFourier b label (0, 0) = 0 := by
  classical
  rw [(joint_projector_certificate b label (-sigma, -sigma)).1,
    (joint_projector_certificate b label (0, 0)).1]
  have hzero : sector b label (-sigma, -sigma) * axisVacuum b label magnetic = 0 := by
    ext x
    apply b.repr.injective
    ext i
    simp only [mul_apply_eq_comp, sector, axisVacuum, multiplier_coeff,
      zero_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    by_cases h : label i = (-sigma, -sigma)
    · simp [h, hsigma]
    · simp [h]
  have hv : axisVacuum b label magnetic * sector b label (0, 0) = sector b label (0, 0) := by
    ext x
    apply b.repr.injective
    ext i
    simp only [mul_apply_eq_comp, axisVacuum, sector, multiplier_coeff]
    by_cases h : label i = (0, 0)
    · simp [h]
    · simp [h]
  calc
    _ = sector b label (-sigma, -sigma) * A *
        (axisVacuum b label magnetic * sector b label (0, 0)) := by rw [hv]
    _ = sector b label (-sigma, -sigma) * (A * axisVacuum b label magnetic) *
        sector b label (0, 0) := by simp only [mul_assoc]
    _ = 0 := by
      rw [hA, ← mul_assoc (sector b label (-sigma, -sigma)), hzero, zero_mul, zero_mul]

#print axioms twist_readouts
#print axioms companion_commutators
#print axioms joint_projector_certificate
#print axioms one_axis_obstruction

end D5.S3.VertexAlgebra.TwistedGround.FiniteMode.CompanionChargeReadout
