/- GID: D5/S3/Quantum/Tomography/UnbiasedPurityEquality
   generality: G
   mirror-B: D5/B/S3/Quantum/Tomography/UnbiasedPurityEquality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two unbiased bases attain their joint purity bound only at basis projectors. -/
import D5.S3.Quantum.Tomography.RankOneContextCommutator
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Quantum.Tomography.UnbiasedPurityEquality

open Matrix
open scoped BigOperators ComplexOrder Matrix
open D5.S3.Quantum.Tomography.RankOneContextCommutator

variable {d : ℕ}

/-- The trace of a product of two Hermitian matrices is real. -/
private theorem trace_mul_ofReal {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = X) (hY : Yᴴ = Y) : trace (X * Y) = ((trace (X * Y)).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  change star (trace (X * Y)) = _
  rw [← trace_conjTranspose, conjTranspose_mul, hX, hY, trace_mul_comm]

/-- Distinct projectors of a complete rank-one context annihilate each other. -/
private theorem projector_mul_eq_zero (B : RankOneContext d) {i k : Fin d} (hik : k ≠ i) :
    B.projector k * B.projector i = 0 := by
  classical
  obtain ⟨hi, hii, hti, _⟩ := B.rankOne i
  have hform (j : Fin d) : trace (B.projector j * B.projector i) =
      trace ((B.projector j * B.projector i)ᴴ * (B.projector j * B.projector i)) := by
    obtain ⟨hj, hjj, _, _⟩ := B.rankOne j
    rw [conjTranspose_mul, hi, hj,
      show B.projector i * B.projector j * (B.projector j * B.projector i) =
        B.projector i * (B.projector j * B.projector j) * B.projector i by noncomm_ring,
      hjj, trace_mul_cycle, hii, trace_mul_comm]
  have hnn (j : Fin d) : 0 ≤ trace (B.projector j * B.projector i) := by
    rw [hform]
    exact (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hsum : ∑ j, trace (B.projector j * B.projector i) = 1 := by
    rw [← trace_sum, ← Finset.sum_mul, B.resolvesIdentity, one_mul, hti]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hii, hti] at hsum
  have hz : ∑ j ∈ Finset.univ.erase i, trace (B.projector j * B.projector i) = 0 := by
    linear_combination hsum
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp hz k
    (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ k⟩)
  rw [hform] at hk
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp hk

/-- A matrix entry of a positive semidefinite matrix between two rank-one directions is at most
the geometric mean of the diagonal entries, in squared projector form. -/
private theorem cross_trace_le {ρ P Q : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef)
    (hP : IsNormalizedRankOneProjection P) (hQ : IsNormalizedRankOneProjection Q)
    {a b m : ℝ} (ha : trace (P * ρ) = a) (hb : trace (Q * ρ) = b)
    (hm : trace (P * ρ * Q * ρ) = m) : m ≤ a * b := by
  obtain ⟨hPh, hPP, hPt, hPr⟩ := hP
  obtain ⟨hQh, hQQ, hQt, hQr⟩ := hQ
  have hρh : ρᴴ = ρ := hρ.isHermitian
  have ha0 : 0 ≤ a := by
    have h := (hρ.mul_mul_conjTranspose_same P).trace_nonneg
    rw [hPh, hPr, trace_smul, hPt, ha, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hb0 : 0 ≤ b := by
    have h := (hρ.mul_mul_conjTranspose_same Q).trace_nonneg
    rw [hQh, hQr, trace_smul, hQt, hb, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * a - 2 * t * m + b * m := by
    have h := (hρ.mul_mul_conjTranspose_same ((t : ℂ) • P - P * ρ * Q)).trace_nonneg
    have hZ : ((t : ℂ) • P - P * ρ * Q)ᴴ = (t : ℂ) • P - Q * ρ * P := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul,
        hPh, hQh, hρh, mul_assoc]
      simp
    have hexp : ((t : ℂ) • P - P * ρ * Q) * ρ * ((t : ℂ) • P - Q * ρ * P) =
        ((t : ℂ) ^ 2) • (P * ρ * P) - (t : ℂ) • (P * ρ * Q * ρ * P)
          - (t : ℂ) • (P * ρ * Q * ρ * P) + P * ρ * (Q * ρ * Q) * ρ * P := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, pow_two, mul_smul]
      module
    have hcyc : trace (P * ρ * Q * ρ * P) = m := by
      rw [trace_mul_comm, show P * (P * ρ * Q * ρ) = P * P * ρ * Q * ρ by noncomm_ring, hPP, hm]
    have hlast : trace (P * ρ * (Q * ρ * Q) * ρ * P) = b * m := by
      rw [hQr, hb, show P * ρ * ((b : ℂ) • Q) * ρ * P = (b : ℂ) • (P * ρ * Q * ρ * P) by
        simp only [smul_mul_assoc, mul_smul_comm], trace_smul, hcyc, smul_eq_mul]
    rw [hZ, hexp, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, hcyc, hlast, hPr,
      trace_smul, hPt, ha] at h
    simp only [smul_eq_mul, mul_one] at h
    have h' : (0 : ℂ) ≤ ((t ^ 2 * a - 2 * t * m + b * m : ℝ) : ℂ) := by
      push_cast
      convert h using 1
      ring
    exact_mod_cast h'
  by_contra! hlt
  have hm0 : 0 < m := lt_of_le_of_lt (mul_nonneg ha0 hb0) hlt
  rcases hb0.eq_or_lt with hb1 | hb1
  · rcases ha0.eq_or_lt with ha1 | ha1
    · have := hquad 1
      rw [← hb1, ← ha1] at this
      linarith
    · have := hquad (m / a)
      rw [← hb1, show (m / a) ^ 2 * a - 2 * (m / a) * m + 0 * m = -(m ^ 2 / a) by
        field_simp; ring] at this
      have : 0 < m ^ 2 / a := by positivity
      linarith
  · have := hquad b
    nlinarith

/-- If two families of mean one satisfy `n x y = (x + y - 1)²` for every pair of members, with
`n ≠ 2`, then one of them takes the value one. Otherwise the first family would take both roots
of the quadratic, whose sum `2 + (n - 2) y` would make the second family constant. -/
private theorem exists_eq_one_of_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] {n : ℝ} (hn : n ≠ 2) (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∑ i, (x i - 1) = 0) (hy : ∑ j, (y j - 1) = 0)
    (h : ∀ i j, n * x i * y j = (x i + y j - 1) ^ 2) :
    (∃ i, x i = 1) ∨ ∃ j, y j = 1 := by
  by_contra! hne
  obtain ⟨hx1, hy1⟩ := hne
  obtain ⟨u, -, hu⟩ : ∃ u ∈ Finset.univ, x u - 1 < 0 := by
    by_contra! hge
    have := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hx (Classical.arbitrary ι) (Finset.mem_univ _)
    exact hx1 _ (by linarith)
  obtain ⟨v, -, hv⟩ : ∃ v ∈ Finset.univ, 0 < x v - 1 := by
    by_contra! hge
    have := (Finset.sum_eq_zero_iff_of_nonpos hge).mp hx (Classical.arbitrary ι) (Finset.mem_univ _)
    exact hx1 _ (by linarith)
  have hroot (j : κ) : (n - 2) * y j = x u + x v - 2 := by
    have hprod : (x u - x v) * ((n - 2) * y j - (x u + x v - 2)) = 0 := by
      linear_combination h u j - h v j
    rcases mul_eq_zero.mp hprod with h0 | h0
    · linarith
    · linarith
  have hconst (j k : κ) : y j = y k :=
    mul_left_cancel₀ (sub_ne_zero.mpr hn) ((hroot j).trans (hroot k).symm)
  refine hy1 (Classical.arbitrary κ) ?_
  have hc : ∑ j, (y j - 1) = Fintype.card κ * (y (Classical.arbitrary κ) - 1) := by
    rw [Finset.sum_congr rfl fun j _ => by rw [hconst j (Classical.arbitrary κ)]]
    simp
    ring
  rw [hc] at hy
  rcases mul_eq_zero.mp hy with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · linarith

/-- Trace orthonormality of the projectors of one complete context. -/
private theorem trace_projector_mul (B : RankOneContext d) (i k : Fin d) :
    trace (B.projector i * B.projector k) = if i = k then 1 else 0 := by
  split_ifs with h
  · rw [h, (B.rankOne k).2.1, (B.rankOne k).2.2.1]
  · rw [projector_mul_eq_zero B h, trace_zero]

private theorem trace_unbiased {B C : RankOneContext d}
    (hBC : ∀ j k, overlap B C j k = (d : ℝ)⁻¹) (j k : Fin d) :
    trace (B.projector j * C.projector k) = (d : ℂ)⁻¹ := by
  rw [trace_mul_ofReal (B.rankOne j).1 (C.rankOne k).1]
  change ((overlap B C j k : ℝ) : ℂ) = _
  rw [hBC]
  push_cast
  rfl

private theorem sum_trace_projector (B : RankOneContext d) (X : Matrix (Fin d) (Fin d) ℂ) :
    ∑ j, trace (B.projector j * X) = trace X := by
  rw [← trace_sum, ← Finset.sum_mul, B.resolvesIdentity, one_mul]

/-- What is left of `ρ` after its diagonal parts in the two bases are removed and the common
scalar part is restored. -/
private noncomputable def residual (B C : RankOneContext d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ρ - ∑ i, trace (B.projector i * ρ) • B.projector i
    - ∑ j, trace (C.projector j * ρ) • C.projector j + (d : ℂ)⁻¹ • 1

private theorem residual_isHermitian (B C : RankOneContext d) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρᴴ = ρ) : (residual B C ρ)ᴴ = residual B C ρ := by
  have hpart (A : RankOneContext d) : (∑ i, trace (A.projector i * ρ) • A.projector i)ᴴ =
      ∑ i, trace (A.projector i * ρ) • A.projector i := by
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, (A.rankOne i).1, trace_mul_ofReal (A.rankOne i).1 hρ]
    simp
  rw [residual, conjTranspose_add, conjTranspose_sub, conjTranspose_sub, hpart, hpart, hρ,
    conjTranspose_smul, conjTranspose_one]
  simp

/-- The squared Hilbert--Schmidt norm of the residual is the gap in the purity inequality. -/
private theorem trace_residual_sq {B C : RankOneContext d}
    (hBC : ∀ j k, overlap B C j k = (d : ℝ)⁻¹) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (htr : trace ρ = 1) :
    trace (residual B C ρ * residual B C ρ) = trace (ρ * ρ) + (d : ℂ)⁻¹
      - ∑ i, trace (B.projector i * ρ) ^ 2 - ∑ j, trace (C.projector j * ρ) ^ 2 := by
  have hexp (X : Matrix (Fin d) (Fin d) ℂ) : trace (X * residual B C ρ) = trace (X * ρ)
      - ∑ i, trace (B.projector i * ρ) * trace (X * B.projector i)
      - ∑ j, trace (C.projector j * ρ) * trace (X * C.projector j) + (d : ℂ)⁻¹ * trace X := by
    simp only [residual, mul_add, mul_sub, Finset.mul_sum, mul_smul_comm, trace_add, trace_sub,
      trace_sum, trace_smul, smul_eq_mul, mul_one]
  have hB (k : Fin d) : trace (B.projector k * residual B C ρ) = 0 := by
    rw [hexp]
    simp only [trace_projector_mul, trace_unbiased hBC, ← Finset.sum_mul,
      sum_trace_projector, (B.rankOne k).2.2.1, htr]
    simp
  have hC (k : Fin d) : trace (C.projector k * residual B C ρ) = 0 := by
    rw [hexp]
    simp only [trace_projector_mul, trace_mul_comm (C.projector k) (B.projector _),
      trace_unbiased hBC, ← Finset.sum_mul, sum_trace_projector, (C.rankOne k).2.2.1, htr]
    simp
  have h1 : trace (residual B C ρ) = 0 := by
    rw [← sum_trace_projector B]
    exact Finset.sum_eq_zero fun k _ => hB k
  rw [hexp]
  simp only [trace_mul_comm (residual B C ρ), hB, hC, h1, mul_zero, Finset.sum_const_zero,
    sub_zero, add_zero]
  rw [hexp]
  simp only [trace_mul_comm ρ (B.projector _), trace_mul_comm ρ (C.projector _), htr, mul_one,
    pow_two]
  ring

/-- If the residual vanishes, every matrix entry of `ρ` between the two bases is an explicit
multiple of the corresponding overlap entry. -/
private theorem cross_entry {B C : RankOneContext d} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hR : residual B C ρ = 0) (i j : Fin d) :
    B.projector i * ρ * C.projector j =
      (trace (B.projector i * ρ) + trace (C.projector j * ρ) - (d : ℂ)⁻¹) •
        (B.projector i * C.projector j) := by
  have hdecomp : ρ = ∑ i, trace (B.projector i * ρ) • B.projector i
      + ∑ j, trace (C.projector j * ρ) • C.projector j - (d : ℂ)⁻¹ • 1 := by
    have : residual B C ρ + (∑ i, trace (B.projector i * ρ) • B.projector i
      + ∑ j, trace (C.projector j * ρ) • C.projector j - (d : ℂ)⁻¹ • 1) = ρ := by
      unfold residual
      abel
    rw [hR, zero_add] at this
    exact this.symm
  have hleft : B.projector i * ∑ k, trace (B.projector k * ρ) • B.projector k =
      trace (B.projector i * ρ) • B.projector i := by
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_smul_comm, (B.rankOne i).2.1]
    · intro k _ hk
      rw [mul_smul_comm, projector_mul_eq_zero B hk.symm, smul_zero]
    · simp
  have hright : (∑ k, trace (C.projector k * ρ) • C.projector k) * C.projector j =
      trace (C.projector j * ρ) • C.projector j := by
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · rw [smul_mul_assoc, (C.rankOne j).2.1]
    · intro k _ hk
      rw [smul_mul_assoc, projector_mul_eq_zero C hk, smul_zero]
    · simp
  conv_lhs => rw [hdecomp]
  rw [mul_sub, mul_add, hleft, sub_mul, add_mul, mul_assoc _ _ (C.projector j), hright]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, sub_smul, add_smul]

/-- A state of purity one giving probability one to a rank-one projector is that projector. -/
private theorem eq_projector_of_purity {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : ρᴴ = ρ)
    (hP : IsNormalizedRankOneProjection P) (hpure : trace (ρ * ρ) = 1)
    (hprob : trace (P * ρ) = 1) : ρ = P := by
  have h : trace ((ρ - P)ᴴ * (ρ - P)) = 0 := by
    rw [conjTranspose_sub, hρ, hP.1, sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub,
      hpure, trace_mul_comm ρ P, hprob, hP.2.1, hP.2.2.1]
    ring
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp h)

/-- The equality value is attained at a projector of the first basis. -/
private theorem projector_attains (hd : (d : ℝ) ≠ 0) {B C : RankOneContext d}
    (hBC : ∀ j k, overlap B C j k = (d : ℝ)⁻¹) (i : Fin d) :
    ∑ j, (trace (B.projector j * B.projector i)).re ^ 2
      + ∑ k, (trace (C.projector k * B.projector i)).re ^ 2 = 1 + (d : ℝ)⁻¹ := by
  have h2 (k : Fin d) : (trace (C.projector k * B.projector i)).re = (d : ℝ)⁻¹ := by
    rw [trace_mul_comm]
    exact hBC i k
  simp only [trace_projector_mul, h2, apply_ite Complex.re, Complex.one_re, Complex.zero_re,
    ite_pow, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp

/-- For two mutually unbiased orthonormal bases of `ℂ^d`, given by their rank-one projectors, and
a Hermitian matrix `ρ` of trace one, the squared numbers `Tr (P ρ)`, summed over the projectors
`P` of both bases, add up to at most `Tr ρ² + 1/d`. If `ρ` is positive semidefinite, hence a
density matrix, this is at most `1 + 1/d`, and in every dimension except two the value `1 + 1/d`
is attained exactly at the `2d` projectors of the two bases. -/
theorem unbiased_purity_sum_equality (B C : RankOneContext d)
    (hBC : ∀ j k, overlap B C j k = (d : ℝ)⁻¹)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρh : ρ.IsHermitian) (htr : trace ρ = 1) :
    ∑ j, (trace (B.projector j * ρ)).re ^ 2 + ∑ k, (trace (C.projector k * ρ)).re ^ 2 ≤
        (trace (ρ * ρ)).re + (d : ℝ)⁻¹ ∧
      (ρ.PosSemidef → (trace (ρ * ρ)).re + (d : ℝ)⁻¹ ≤ 1 + (d : ℝ)⁻¹ ∧
      (d ≠ 2 →
        (∑ j, (trace (B.projector j * ρ)).re ^ 2 + ∑ k, (trace (C.projector k * ρ)).re ^ 2 =
            1 + (d : ℝ)⁻¹ ↔
          (∃ j, ρ = B.projector j) ∨ ∃ k, ρ = C.projector k))) := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp [trace] at htr
  have : NeZero d := ⟨hd0⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hCB : ∀ j k, overlap C B j k = (d : ℝ)⁻¹ := fun j k => by
    rw [overlap, trace_mul_comm]
    exact hBC k j
  set a : Fin d → ℝ := fun j => (trace (B.projector j * ρ)).re with ha
  set b : Fin d → ℝ := fun k => (trace (C.projector k * ρ)).re with hb
  have haC (i : Fin d) : trace (B.projector i * ρ) = a i := trace_mul_ofReal (B.rankOne i).1 hρh
  have hbC (j : Fin d) : trace (C.projector j * ρ) = b j := trace_mul_ofReal (C.rankOne j).1 hρh
  have hasum : ∑ i, a i = 1 := by
    have h := sum_trace_projector B ρ
    simp only [haC, htr] at h
    exact_mod_cast h
  have hbsum : ∑ j, b j = 1 := by
    have h := sum_trace_projector C ρ
    simp only [hbC, htr] at h
    exact_mod_cast h
  have hTC : trace (ρ * ρ) = ((trace (ρ * ρ)).re : ℂ) := trace_mul_ofReal hρh hρh
  set T : ℝ := (trace (ρ * ρ)).re with hT
  -- the gap is a squared norm
  have hgapC : trace ((residual B C ρ)ᴴ * residual B C ρ) =
      ((T + (d : ℝ)⁻¹ - ∑ i, a i ^ 2 - ∑ j, b j ^ 2 : ℝ) : ℂ) := by
    rw [residual_isHermitian B C hρh, trace_residual_sq hBC htr, hTC]
    simp only [haC, hbC]
    push_cast
    rfl
  have hgap : 0 ≤ T + (d : ℝ)⁻¹ - ∑ i, a i ^ 2 - ∑ j, b j ^ 2 := by
    have h := (posSemidef_conjTranspose_mul_self (residual B C ρ)).trace_nonneg
    rw [hgapC] at h
    exact_mod_cast h
  refine ⟨by linarith, fun hρ => ?_⟩
  -- the purity is the sum of the cross terms
  set m : Fin d → Fin d → ℝ := fun i j => (trace (B.projector i * ρ * C.projector j * ρ)).re
    with hm
  have hmC (i j : Fin d) : trace (B.projector i * ρ * C.projector j * ρ) = m i j := by
    have h := trace_mul_ofReal (B.rankOne i).1
      (Y := ρ * C.projector j * ρ) (by
        rw [conjTranspose_mul, conjTranspose_mul, hρh, (C.rankOne j).1, mul_assoc])
    simpa only [hm, mul_assoc] using h
  have hmle (i j : Fin d) : m i j ≤ a i * b j :=
    cross_trace_le hρ (B.rankOne i) (C.rankOne j) (haC i) (hbC j) (hmC i j)
  have hmsum : ∑ i, ∑ j, m i j = T := by
    have h : ∑ i, ∑ j, trace (B.projector i * ρ * C.projector j * ρ) = trace (ρ * ρ) := by
      simp only [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, C.resolvesIdentity,
        B.resolvesIdentity, one_mul, mul_one]
    rw [hTC] at h
    simp only [hmC] at h
    exact_mod_cast h
  have habsum : ∑ i, ∑ j, a i * b j = 1 := by
    rw [← Finset.sum_mul_sum, hasum, hbsum, one_mul]
  have hTle : T ≤ 1 := by
    rw [← hmsum, ← habsum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hmle i j
  refine ⟨by linarith, fun hd2 => ⟨fun heq => ?_, ?_⟩⟩
  · have hT1 : T = 1 := by linarith
    have hpure : trace (ρ * ρ) = 1 := by rw [hTC, hT1, Complex.ofReal_one]
    have hR : residual B C ρ = 0 := by
      refine trace_conjTranspose_mul_self_eq_zero_iff.mp ?_
      rw [hgapC, show T + (d : ℝ)⁻¹ - ∑ i, a i ^ 2 - ∑ j, b j ^ 2 = 0 by linarith,
        Complex.ofReal_zero]
    have hmeq (i j : Fin d) : m i j = a i * b j := by
      have h1 := (Finset.sum_eq_sum_iff_of_le fun i _ =>
        Finset.sum_le_sum fun j _ => hmle i j).mp (hmsum.trans (hT1.trans habsum.symm)) i
          (Finset.mem_univ i)
      exact (Finset.sum_eq_sum_iff_of_le fun j _ => hmle i j).mp h1 j (Finset.mem_univ j)
    -- the cross entries evaluated from the vanishing residual
    have hmval (i j : Fin d) : m i j = (a i + b j - (d : ℝ)⁻¹) ^ 2 * (d : ℝ)⁻¹ := by
      have hc := cross_entry hR i j
      set c : ℝ := a i + b j - (d : ℝ)⁻¹ with hcdef
      have hcc : trace (B.projector i * ρ) + trace (C.projector j * ρ) - (d : ℂ)⁻¹ = (c : ℂ) := by
        rw [haC, hbC, hcdef]
        push_cast
        rfl
      rw [hcc] at hc
      have hc' : C.projector j * ρ * B.projector i =
          (c : ℂ) • (C.projector j * B.projector i) := by
        have h := congrArg conjTranspose hc
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, hρh,
          (B.rankOne i).1, (C.rankOne j).1, ← mul_assoc] at h
        simpa using h
      have h : trace (B.projector i * ρ * C.projector j * ρ) = (c : ℂ) ^ 2 * (d : ℂ)⁻¹ := by
        rw [hc, smul_mul_assoc, trace_smul,
          show B.projector i * C.projector j * ρ = B.projector i * (C.projector j * ρ) from
            mul_assoc _ _ _,
          trace_mul_comm, ← (B.rankOne i).2.1, ← mul_assoc, hc', smul_mul_assoc, trace_smul,
          mul_assoc, (B.rankOne i).2.1, trace_unbiased hCB]
        simp only [smul_eq_mul]
        ring
      rw [hmC] at h
      have h' : ((m i j : ℝ) : ℂ) = ((c ^ 2 * (d : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [h]
        push_cast
        rfl
      exact Complex.ofReal_injective h'
    have hquad (i j : Fin d) :
        (d : ℝ) * (d * a i) * (d * b j) = (d * a i + d * b j - 1) ^ 2 := by
      have h := (hmeq i j).symm.trans (hmval i j)
      calc (d : ℝ) * (d * a i) * (d * b j) = d ^ 3 * (a i * b j) := by ring
        _ = d ^ 3 * ((a i + b j - (d : ℝ)⁻¹) ^ 2 * (d : ℝ)⁻¹) := by rw [h]
        _ = _ := by field_simp
    have hmean (f : Fin d → ℝ) (hf : ∑ i, f i = 1) : ∑ i, ((d : ℝ) * f i - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hf]
      simp
    -- a scaled probability one on one side makes the other side deterministic
    have hdet (f : Fin d → ℝ) (hf : ∑ i, f i = 1)
        (hq : ∀ i, (d : ℝ) * (d * f i) * 1 = (d * f i + 1 - 1) ^ 2) : ∃ i, f i = 1 := by
      by_contra! hne
      have hz (i : Fin d) : f i = 0 := by
        have h : (d : ℝ) ^ 2 * (f i * (f i - 1)) = 0 := by linear_combination -hq i
        rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hdR)) with h0 | h0
        · exact h0
        · exact absurd (sub_eq_zero.mp h0) (hne i)
      simp [hz] at hf
    rcases exists_eq_one_of_quadratic (by exact_mod_cast hd2) (fun i => (d : ℝ) * a i)
      (fun j => (d : ℝ) * b j) (hmean a hasum) (hmean b hbsum) hquad with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨j, hj⟩ := hdet b hbsum fun j => by
        have h := hquad i j
        rw [hi] at h
        linear_combination h
      exact .inr ⟨j, eq_projector_of_purity hρh (C.rankOne j) hpure (by rw [hbC, hj]; simp)⟩
    · obtain ⟨i, hi⟩ := hdet a hasum fun i => by
        have h := hquad i j
        rw [hj] at h
        linear_combination h
      exact .inl ⟨i, eq_projector_of_purity hρh (B.rankOne i) hpure (by rw [haC, hi]; simp)⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · subst hi
      exact projector_attains hdR hBC i
    · subst hj
      rw [add_comm]
      exact projector_attains hdR hCB j

end D5.S3.Quantum.Tomography.UnbiasedPurityEquality
