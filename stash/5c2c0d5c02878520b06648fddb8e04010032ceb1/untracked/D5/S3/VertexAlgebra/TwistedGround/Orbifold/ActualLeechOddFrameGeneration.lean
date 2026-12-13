/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechOddFrameGeneration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Highest vectors and negative-mode generation in the actual odd Leech grades. -/

import D5.S3.VertexAlgebra.Lattice.LeechFrame.ActualLeechIsingFrame
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.FixedSourceIsingEnergy
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.FixedSourceIsingHighestWeight
import D5.S3.VertexAlgebra.HalfFock.NormFourAxisAdjoint
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! The signed Leech frame acts on the same physical grades as the odd twisted tensor. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration

open scoped BigOperators VertexOperator InnerProductSpace
open ActualLeechHyperbolic (leechData leech_spec)
open ActualLeechIsingFrame (AxisIndex sign)
open ActualLeechNormFourFrame (charge charge_norm)
open HalfFock.LatticeHalfFockParityField (paritySpace fixedParitySlice)
open LatticeHalfFockTensorHermitian
  (tensorForm tensorForm_isSymm tensorForm_nonnegative tensorForm_positive)
open LatticeHalfFockGradedTrace (actualTensorL0 actualGrade actualAmbientBasis actualTensorL0_repr)
open HalfFock.NormFourFirstGradeSpectrum (normFourFixedSource)
open FixedSourceIsing (oddAxisMode odd_virasoro odd_stress_zero highest_weight_null_constraint)

local notation "D" => leechData
private theorem leech_unit : IsUnit leechData.G.det := leech_spec.2.1
local notation "hu" => leech_unit

abbrev Odd : Type := paritySpace D hu (-1)

local instance : AddCommGroup Odd := (paritySpace D hu (-1)).addCommGroup
local instance : Module ℂ Odd := (paritySpace D hu (-1)).module

/-- The original signed frame mode restricted to the negative twisted sector. -/
abbrev oddMode (p : AxisIndex) (n : ℤ) : Module.End ℂ Odd :=
  oddAxisMode D hu (charge p.1) (sign p.2) n

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

theorem oddMode_commute {p q : AxisIndex} (hpq : p ≠ q) (m n : ℤ)
    (x : Odd) :
    oddMode p m (oddMode q n x) = oddMode q n (oddMode p m x) := by
  have h := LinearMap.congr_fun (ActualLeechIsingFrame.axis_modes_commute hpq m n).eq
    ((0, x) : ActualLeechIsingFrame.Orbifold)
  simpa only [ActualLeechIsingFrame.axisMode, ActualLeechIsingFrame.axis, Module.End.mul_apply,
    OriginalOrbifoldField.Y_fixed_ncoeff_apply, oddMode, oddAxisMode] using congrArg Prod.snd h

/-- The sum of the actual odd frame zero modes is physical tensor energy. -/
theorem odd_zero_sum (x : Odd) :
    (∑ p : AxisIndex, oddMode p 0 x).val = actualTensorL0 D hu x.val := by
  let proj : ActualLeechIsingFrame.Orbifold →ₗ[ℂ] Odd := LinearMap.snd ℂ _ _
  have h := congrArg proj
    (LinearMap.congr_fun (ActualLeechIsingFrame.conformal_mode_sum 0) (0, x))
  simp only [LinearMap.sum_apply, map_sum, proj, LinearMap.snd_apply,
    ActualLeechIsingFrame.axisMode, ActualLeechIsingFrame.axis,
    ActualLeechIsingFrame.conformalMode, ActualLeechIsingFrame.conformalState,
    OriginalOrbifoldField.Y_fixed_ncoeff_apply] at h
  change (∑ p : AxisIndex, oddMode p 0 x) =
    ((fixedParitySlice D hu (-1) ActualLeechIsingFrame.conformalState.1)[[1]]) x at h
  rw [h]
  exact odd_stress_zero D hu _ rfl x

private theorem odd_self_commutator (p : AxisIndex) (n : ℤ) (x : Odd) :
    oddMode p 0 (oddMode p n x) - oddMode p n (oddMode p 0 x) =
      -(n : ℂ) • oddMode p n x := by
  have h := LinearMap.congr_fun (odd_virasoro D hu (charge p.1) (sign p.2)
    (charge_norm p.1) (sign_sq p.2) 0 n) x
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    oddMode, Int.cast_zero, zero_sub, zero_add, zero_pow (by decide : 3 ≠ 0),
    sub_self, zero_div, zero_smul, ite_self, LinearMap.zero_apply, add_zero] using h

private theorem odd_mode_eigen (p : AxisIndex) (n : ℤ) (x : Odd) (h : ℂ)
    (hx : actualTensorL0 D hu x.val = h • x.val) :
    actualTensorL0 D hu (oddMode p n x).val = (h - (n : ℂ)) • (oddMode p n x).val := by
  have comm : (∑ q : AxisIndex, oddMode q 0 (oddMode p n x)) -
      oddMode p n (∑ q : AxisIndex, oddMode q 0 x) = -(n : ℂ) • oddMode p n x := by
    classical
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single p]
    · exact odd_self_commutator p n x
    · intro q _ hq
      rw [oddMode_commute hq, sub_self]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hsum : (∑ q : AxisIndex, oddMode q 0 x) = h • x :=
    Subtype.ext ((odd_zero_sum x).trans hx)
  rw [hsum, map_smul, sub_eq_iff_eq_add, ← add_smul] at comm
  rw [← odd_zero_sum, comm, neg_add_eq_sub]
  rfl

/-- The physical grade of the actual Leech negative-parity carrier. -/
def oddGrade (N : ℕ) : Submodule ℂ Odd :=
  (actualGrade D hu N).comap (paritySpace D hu (-1)).subtype

theorem mem_oddGrade {N : ℕ} {x : Odd} :
    x ∈ oddGrade N ↔ actualTensorL0 D hu x.val = (3 / 2 + (N : ℂ) / 2) • x.val := by
  change x.val ∈ actualGrade D hu N ↔ _
  rw [actualGrade, LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
    leech_spec.1]
  norm_num

private theorem finite_comap {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (hf : Function.Injective f) (P : Submodule ℂ W)
    [Module.Finite ℂ P] : Module.Finite ℂ (P.comap f) := by
  let g : P.comap f →ₗ[ℂ] P :=
    (f.domRestrict (P.comap f)).codRestrict P (fun x => x.property)
  exact Module.Finite.of_injective g fun _ _ h =>
    Subtype.ext (hf (congrArg (fun y : P => y.val) h))

instance oddGrade_finite (N : ℕ) : Module.Finite ℂ (oddGrade N) :=
  finite_comap (paritySpace D hu (-1)).subtype
    (paritySpace D hu (-1)).injective_subtype (actualGrade D hu N)

private theorem oddMode_raise (p : AxisIndex) (n N : ℕ) (x : Odd)
    (hx : x ∈ oddGrade N) : oddMode p (-(n : ℤ)) x ∈ oddGrade (N + 2 * n) := by
  rw [mem_oddGrade, odd_mode_eigen p _ _ _ (mem_oddGrade.mp hx)]
  congr 1
  push_cast
  ring

theorem oddMode_lower (p : AxisIndex) (n N : ℕ) (x : Odd)
    (hx : x ∈ oddGrade N) (hn : 2 * n ≤ N) :
    oddMode p (n : ℤ) x ∈ oddGrade (N - 2 * n) := by
  rw [mem_oddGrade, odd_mode_eigen p _ _ _ (mem_oddGrade.mp hx)]
  congr 1
  push_cast [Nat.cast_sub hn]
  ring

theorem oddMode_lower_eq_zero (p : AxisIndex) (n N : ℕ) (x : Odd)
    (hx : x ∈ oddGrade N) (hn : N < 2 * n) : oddMode p (n : ℤ) x = 0 := by
  let y := oddMode p (n : ℤ) x
  have hy := odd_mode_eigen p (n : ℤ) x _ (mem_oddGrade.mp hx)
  change actualTensorL0 D hu y.val = _ at hy
  apply Subtype.ext
  apply (actualAmbientBasis D hu).repr.injective
  ext j
  have h := actualTensorL0_repr D hu y.val j
  rw [hy, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  have hne : (3 / 2 + (N : ℂ) / 2 - ((n : ℤ) : ℂ)) ≠
      ((leechData.rank : ℂ) / 16 + (LatticeHalfFockGradedTrace.oddWeight D j.1 : ℂ) / 2) := by
    intro heq
    have hre := congrArg Complex.re heq
    simp only [leech_spec.1, Int.cast_natCast, Complex.sub_re, Complex.add_re,
      Complex.div_ofNat_re, Complex.natCast_re] at hre
    norm_num at hre
    have hlt : (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) (LatticeHalfFockGradedTrace.oddWeight D j.1)]
  simpa using (mul_eq_mul_right_iff.mp h).resolve_left hne

/-- All negative frame modes with sources in strictly lower physical grades. -/
def descendantGrade (N : ℕ) : Submodule ℂ Odd :=
  ⨆ (p : AxisIndex) (n : ℕ) (_ : 0 < n ∧ 2 * n ≤ N),
    (oddGrade (N - 2 * n)).map (oddMode p (-(n : ℤ)))

/-- The subspace of the physical grade killed by every positive frame mode. -/
def highestGrade (N : ℕ) : Submodule ℂ Odd :=
  oddGrade N ⊓ ⨅ (p : AxisIndex) (n : ℤ) (_ : 0 < n), (oddMode p n).ker

theorem mem_highestGrade {N : ℕ} {x : Odd} :
    x ∈ highestGrade N ↔ x ∈ oddGrade N ∧
      ∀ (p : AxisIndex) (n : ℤ), 0 < n → oddMode p n x = 0 := by
  simp only [highestGrade, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

private theorem descendants_le_grade (N : ℕ) : descendantGrade N ≤ oddGrade N := by
  refine iSup_le fun p => iSup_le fun n => iSup_le fun hn => ?_
  rintro _ ⟨x, hx, rfl⟩
  simpa only [Nat.sub_add_cancel hn.2] using oddMode_raise p n (N - 2 * n) x hx

private theorem gram_positive : (LatticeOscillatorFockMetric.gramReal D).PosDef :=
  leech_spec.2.2.1

@[instance_reducible] def oddInnerCore : InnerProductSpace.Core ℂ Odd where
  inner x y := tensorForm D hu x.val y.val
  conj_inner_symm x y := (tensorForm_isSymm D hu).eq y.val x.val
  re_inner_nonneg x := tensorForm_nonnegative D hu gram_positive x.val
  add_left x y z := by
    change tensorForm D hu (x.val + y.val) z.val = _
    rw [map_add, LinearMap.add_apply]
  smul_left x y r := by
    change tensorForm D hu (r • x.val) y.val = _
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  definite x h := by
    by_contra hx
    have hp := tensorForm_positive D hu gram_positive x.val (fun hz => hx (Subtype.ext hz))
    rw [h, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)

local instance : NormedAddCommGroup Odd := oddInnerCore.toNormedAddCommGroup
local instance : InnerProductSpace ℂ Odd :=
  InnerProductSpace.ofCore oddInnerCore.toCore

theorem oddMode_adjoint (p : AxisIndex) (n : ℤ) (x y : Odd) :
    ⟪oddMode p n x, y⟫_ℂ = ⟪x, oddMode p (-n) y⟫_ℂ :=
  (HalfFock.NormFourAxisAdjoint.ising_mode_adjoint D hu gram_positive
    (charge p.1) (charge_norm p.1) (sign p.2) (sign_sq p.2) n).2 x y

private theorem highestGrade_eq_orthogonal (N : ℕ) :
    highestGrade N = oddGrade N ⊓ (descendantGrade N)ᗮ := by
  ext x
  rw [mem_highestGrade, Submodule.mem_inf]
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · intro h
    rw [Submodule.mem_orthogonal']
    let functional : Odd →ₗ[ℂ] ℂ :=
      (tensorForm D hu x.val).comp (paritySpace D hu (-1)).subtype
    have hker : descendantGrade N ≤ functional.ker := by
      refine iSup_le fun p => iSup_le fun n => iSup_le fun hn => ?_
      rintro _ ⟨y, _, rfl⟩
      change ⟪x, oddMode p (-(n : ℤ)) y⟫_ℂ = 0
      rw [← oddMode_adjoint, h p n (by exact_mod_cast hn.1), inner_zero_left]
    exact fun y hy => hker hy
  · intro h p n hn
    let k := n.toNat
    have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn.le
    rw [← hk]
    by_cases hle : 2 * k ≤ N
    · let y := oddMode p (k : ℤ) x
      have hy : y ∈ oddGrade (N - 2 * k) := oddMode_lower p k N x hx hle
      have hmem : oddMode p (-(k : ℤ)) y ∈ descendantGrade N := by
        have hpos : 0 < k := by omega
        apply Submodule.mem_iSup_of_mem p
        apply Submodule.mem_iSup_of_mem k
        apply Submodule.mem_iSup_of_mem (show 0 < k ∧ 2 * k ≤ N from ⟨hpos, hle⟩)
        exact Submodule.mem_map_of_mem hy
      have hnorm : ⟪y, y⟫_ℂ = 0 := by
        change ⟪oddMode p (k : ℤ) x, y⟫_ℂ = 0
        rw [oddMode_adjoint]
        exact Submodule.inner_left_of_mem_orthogonal hmem h
      exact inner_self_eq_zero.mp hnorm
    · exact oddMode_lower_eq_zero p k N x hx (Nat.lt_of_not_ge hle)

/-- Every odd physical grade is the direct sum of the lower-grade mode images
and the simultaneous positive-mode kernel. -/
theorem grade_split (N : ℕ) :
    descendantGrade N ⊔ highestGrade N = oddGrade N ∧
      Disjoint (descendantGrade N) (highestGrade N) := by
  have hle := descendants_le_grade N
  have : Module.Finite ℂ (descendantGrade N) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  rw [highestGrade_eq_orthogonal]
  refine ⟨le_antisymm (sup_le hle inf_le_left) ?_,
    (descendantGrade N).orthogonal_disjoint.mono_right inf_le_right⟩
  intro x hx
  obtain ⟨y, hy, z, hz, heq⟩ := (descendantGrade N).exists_add_mem_mem_orthogonal x
  have hzGrade : z ∈ oddGrade N := by
    have hz' : z = x - y := by rw [heq, add_sub_cancel_left]
    rw [hz']
    exact (oddGrade N).sub_mem hx (hle hy)
  exact Submodule.mem_sup.mpr ⟨y, hy, z, ⟨hzGrade, hz⟩, heq.symm⟩

private theorem zero_preserves_highest (N : ℕ) (p : AxisIndex) :
    ∀ x ∈ highestGrade N, oddMode p 0 x ∈ highestGrade N := by
  intro x hx
  obtain ⟨hgrade, hpos⟩ := mem_highestGrade.mp hx
  refine mem_highestGrade.mpr ⟨?_, ?_⟩
  · simpa using oddMode_lower p 0 N x hgrade (by simp)
  · intro q n hn
    by_cases hpq : p = q
    · subst q
      have h := odd_self_commutator p n x
      rw [hpos p n hn, map_zero, smul_zero, zero_sub, neg_eq_zero] at h
      exact h
    · rw [← oddMode_commute hpq, hpos q n hn, map_zero]

open Module.End (eigenspace mem_eigenspace_iff)

/-- The joint zero-mode eigenspace within the simultaneous positive-mode kernel. -/
def jointHighestGrade (N : ℕ) (h : AxisIndex → ℂ) : Submodule ℂ Odd :=
  highestGrade N ⊓ ⨅ p : AxisIndex, eigenspace (oddMode p 0) (h p)

/-- All highest vectors in each odd grade are spanned by joint highest eigenvectors. -/
theorem highestGrade_eq_iSup_joint (N : ℕ) :
    highestGrade N = ⨆ h : AxisIndex → ℂ, jointHighestGrade N h := by
  have : Module.Finite ℂ (highestGrade N) :=
    Module.Finite.of_injective
      (Submodule.inclusion (inf_le_left : highestGrade N ≤ oddGrade N))
      (Submodule.inclusion_injective _)
  let restricted (p : AxisIndex) : Module.End ℂ (highestGrade N) :=
    (oddMode p 0).restrict (zero_preserves_highest N p)
  have hsymm (p : AxisIndex) : (restricted p).IsSymmetric := by
    have h : (oddMode p 0).IsSymmetric := fun x y => by simpa using oddMode_adjoint p 0 x y
    exact h.restrict_invariant (zero_preserves_highest N p)
  have hcomm : Pairwise (fun p q => Commute (restricted p) (restricted q)) := by
    intro p q hpq
    change _ * _ = _ * _
    exact LinearMap.ext fun x => Subtype.ext (oddMode_commute hpq 0 0 x.val)
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hsymm hcomm
  have hmap (h : AxisIndex → ℂ) :
      (⨅ p : AxisIndex, eigenspace (restricted p) (h p)).map (highestGrade N).subtype =
        jointHighestGrade N h := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.property, (Submodule.mem_iInf _).mpr fun p => mem_eigenspace_iff.mpr ?_⟩
      exact congrArg Subtype.val (mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hy) p))
    · rintro ⟨hx, hjoint⟩
      exact ⟨⟨x, hx⟩, (Submodule.mem_iInf _).mpr fun p =>
        mem_eigenspace_iff.mpr (Subtype.ext (mem_eigenspace_iff.mp
          (((Submodule.mem_iInf _).mp hjoint) p))), rfl⟩
  simp_rw [← hmap, ← Submodule.map_iSup, htop, Submodule.map_top, Submodule.range_subtype]

theorem highest_weight {p : AxisIndex} {x : Odd} {h : ℂ}
    (hne : x ≠ 0) (hx : oddMode p 0 x = h • x)
    (hpos : ∀ n : ℤ, 0 < n → oddMode p n x = 0) :
    h = 0 ∨ h = 1 / 2 ∨ h = 1 / 16 := by
  have hnull := highest_weight_null_constraint x h (charge_norm p.1) (sign_sq p.2) hx hpos
  change (6 * (2*h-1) * (16*h-1)) • oddMode p (-1) x = 0 at hnull
  rcases smul_eq_zero.mp hnull with hpolynomial | hfirst
  · rcases mul_eq_zero.mp hpolynomial with hhalf | hsixteenth
    · rcases mul_eq_zero.mp hhalf with hsix | hhalf
      · norm_num at hsix
      · exact Or.inr (Or.inl (by linear_combination hhalf / 2))
    · exact Or.inr (Or.inr (by linear_combination hsixteenth / 16))
  · have hv := LinearMap.congr_fun (odd_virasoro D hu (charge p.1) (sign p.2)
      (charge_norm p.1) (sign_sq p.2) 1 (-1)) x
    change oddMode p 1 (oddMode p (-1) x) - oddMode p (-1) (oddMode p 1 x) =
      (((1 : ℤ) : ℂ) - (((-1 : ℤ)) : ℂ)) • oddMode p (1 + -1) x +
        (if (1 : ℤ) + -1 = 0 then (((((1 : ℤ) : ℂ)^3) - ((1 : ℤ) : ℂ)) / 24) • x else 0) at hv
    rw [hfirst, hpos 1 (by decide), map_zero, map_zero] at hv
    norm_num at hv
    rw [hx, smul_smul] at hv
    have hz := (smul_eq_zero.mp hv.symm).resolve_right hne
    exact Or.inl (by linear_combination hz / 2)

/-- Physical energy greater than 24 excludes nonzero joint highest weight vectors. -/
theorem jointHighestGrade_eq_bot {N : ℕ} (hN : 45 < N) (h : AxisIndex → ℂ) :
    jointHighestGrade N h = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  by_contra hne
  obtain ⟨hxhighest, hxeigen⟩ := hx
  obtain ⟨hxgrade, hxpos⟩ := mem_highestGrade.mp hxhighest
  have heigen (p : AxisIndex) : oddMode p 0 x = h p • x :=
    mem_eigenspace_iff.mp (((Submodule.mem_iInf _).mp hxeigen) p)
  have hweight (p : AxisIndex) : (h p).re ≤ 1 / 2 := by
    rcases highest_weight hne (heigen p) (hxpos p) with hp | hp | hp <;> rw [hp] <;> norm_num
  have hsum : (∑ p : AxisIndex, oddMode p 0 x) = (3 / 2 + (N : ℂ) / 2) • x :=
    Subtype.ext ((odd_zero_sum x).trans (mem_oddGrade.mp hxgrade))
  simp only [heigen, ← Finset.sum_smul] at hsum
  have heq : (∑ p, h p) = 3 / 2 + (N : ℂ) / 2 :=
    smul_left_injective ℂ hne hsum
  have hre := congrArg Complex.re heq
  simp only [Complex.re_sum, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re] at hre
  norm_num at hre
  have hub := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hweight p)
  change (∑ p : AxisIndex, (h p).re) ≤ (∑ _p : AxisIndex, (1 / 2 : ℝ)) at hub
  have hcard : Fintype.card AxisIndex = 48 := by decide
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hub
  have hlt : (45 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Every highest vector in an odd physical grade of energy greater than 24 is zero. -/
theorem highestGrade_eq_bot {N : ℕ} (hN : 45 < N) : highestGrade N = ⊥ := by
  simp [highestGrade_eq_iSup_joint, jointHighestGrade_eq_bot hN]

/-- In every odd physical grade above energy 24, lower-grade negative-axis images
generate the entire grade. -/
theorem grade_eq_descendantGrade {N : ℕ} (hN : 45 < N) :
    oddGrade N = descendantGrade N := by
  simpa [highestGrade_eq_bot hN] using (grade_split N).1.symm

#print axioms grade_split
#print axioms highestGrade_eq_iSup_joint
#print axioms grade_eq_descendantGrade

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechOddFrameGeneration
