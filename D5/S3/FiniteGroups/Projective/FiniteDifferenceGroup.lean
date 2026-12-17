/- GID: D5/S3/FiniteGroups/Projective/FiniteDifferenceGroup
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/Projective/FiniteDifferenceGroup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite normalized projective difference group in odd size is cyclic. -/

import D5.S3.LinearAlgebra.Matrix.OddHermitianLine
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.RingTheory.IntegralDomain

/-! In odd size the conjugated finite difference group is trivial or embeds in complex units. -/

open Matrix
open scoped MatrixGroups ComplexOrder MatrixOrder

namespace SkewPlaneProjections

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

private theorem finite_sl_preimage (H : Subgroup PGL(d, ℂ)) [Finite H] :
    Finite (H.comap SpecialLinearGroup.toPGL) := by
  let p := SpecialLinearGroup.toPGL (n := d) (R := ℂ)
  let f := p.subgroupComap H
  have hk : Finite p.ker := by
    dsimp [p]
    rw [SpecialLinearGroup.toPGL_ker]
    have : NeZero (max (Fintype.card d) 1) := ⟨by omega⟩
    exact Finite.of_injective _ SpecialLinearGroup.center_equiv_rootsOfUnity.injective
  have hfk : Finite f.ker := by
    apply Finite.of_injective (f := fun x : f.ker => (⟨x.1.1, ?_⟩ : p.ker))
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : p.ker => z.val) h))
    · exact congrArg Subtype.val x.2
  exact f.finite_iff_finite_ker_range.mpr ⟨hfk, inferInstance⟩

theorem pgl_has_sl_lift (g : PGL(d, ℂ)) : ∃ h : SpecialLinearGroup d ℂ,
    SpecialLinearGroup.toPGL h = g := by
  have hs : Function.Surjective (ProjectiveSpecialLinearGroup.toPGL (n := d) (R := ℂ)) := by
    by_cases hd : Nonempty d
    · let _ := hd
      exact (ProjectiveSpecialLinearGroup.isoPSLOfAlgClosedOfNonempty
        (n := d) (F := ℂ)).symm.surjective
    · let _ : IsEmpty d := not_nonempty_iff.mp hd
      have : Subsingleton PGL(d, ℂ) := ProjGenLinGroup.mk_surjective.subsingleton
      exact Function.surjective_to_subsingleton _
  obtain ⟨a, ha⟩ := hs g
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨b, ha⟩

private theorem finite_gl_invariant_gram {G : Type*} [Group G] [Finite G]
    (r : G →* GL d ℂ) :
    ∃ Q : Mat, Q.PosDef ∧ ∀ a, (r a).valᴴ * Q * (r a).val = Q := by
  classical
  let _ := Fintype.ofFinite G
  let A : G → Mat := fun a => (r a).val
  let Q := ∑ a, (A a)ᴴ * A a
  refine ⟨Q, ?_, ?_⟩
  · apply Matrix.posDef_sum Finset.univ_nonempty
    intro a _
    have hu : IsUnit (A a) := (r a).isUnit
    simpa [Matrix.star_eq_conjTranspose] using
      hu.posDef_star_left_conjugate_iff.mpr (Matrix.PosDef.one : (1 : Mat).PosDef)
  · intro a
    change (A a)ᴴ * Q * A a = Q
    dsimp [Q]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    calc
      _ = ∑ x, (A (x * a))ᴴ * A (x * a) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [A, map_mul, Units.val_mul, Matrix.conjTranspose_mul, mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.mulRight a) (fun x => (A x)ᴴ * A x)

private theorem finite_pgl_scalar_gram (H : Subgroup PGL(d, ℂ)) [Finite H] :
    ∃ Q : Mat, Q.PosDef ∧ ∀ g : GL d ℂ, ProjGenLinGroup.mk g ∈ H →
      ∃ t : ℝ, g.valᴴ * Q * g.val = (t : ℂ) • Q := by
  let p := SpecialLinearGroup.toPGL (n := d) (R := ℂ)
  let L := H.comap p
  have : Finite L := finite_sl_preimage H
  obtain ⟨Q, hQ, hQinv⟩ :=
    finite_gl_invariant_gram (SpecialLinearGroup.toGL.comp L.subtype)
  refine ⟨Q, hQ, ?_⟩
  intro g hg
  obtain ⟨a, ha⟩ := pgl_has_sl_lift (ProjGenLinGroup.mk g)
  have haL : a ∈ L := by change p a ∈ H; rwa [ha]
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp ha
  have hm : g.val = (u : ℂ) • (SpecialLinearGroup.toGL a).val := by
    rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar]
    rw [Matrix.scalar_apply, ← Matrix.smul_eq_mul_diagonal]
  refine ⟨Complex.normSq (u : ℂ), ?_⟩
  have hqa : (SpecialLinearGroup.toGL a).valᴴ * Q * (SpecialLinearGroup.toGL a).val = Q :=
    hQinv (⟨a, haL⟩ : L)
  rw [hm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      hqa, smul_smul]
  change ((starRingEnd ℂ) (u : ℂ) * (u : ℂ)) • Q = _
  rw [← Complex.normSq_eq_conj_mul_self]

private theorem finite_pgl_scalar_unitary_conjugates (H : Subgroup PGL(d, ℂ)) [Finite H] :
    ∃ S : GL d ℂ, ∀ g : GL d ℂ, ProjGenLinGroup.mk g ∈ H →
      ∃ t : ℝ, (S * g * S⁻¹).valᴴ * (S * g * S⁻¹).val = (t : ℂ) • (1 : Mat) := by
  obtain ⟨Q, hQ, hQinv⟩ := finite_pgl_scalar_gram H
  let B := CFC.sqrt Q
  have hB : B.IsHermitian := (CFC.sqrt_nonneg Q).posSemidef.isHermitian
  have hBsq : B * B = Q := by
    simpa only [sq] using CFC.sq_sqrt Q hQ.posSemidef.nonneg
  have hBu : IsUnit B := by
    have hBB : IsUnit (B * B) := hBsq.symm ▸ hQ.isUnit
    exact (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (by simpa only [pow_two] using hBB)
  let S : GL d ℂ := hBu.unit
  have hS : S.val = B := hBu.unit_spec
  have hSI : (S⁻¹).valᴴ * Q * (S⁻¹).val = 1 := by
    have hSstar : S.valᴴ = S.val := by rw [hS, hB.eq]
    have hQ' : Q = S.valᴴ * S.val := by rw [hSstar, hS, hBsq]
    rw [hQ']
    calc
      _ = ((S⁻¹).valᴴ * S.valᴴ) * (S.val * (S⁻¹).val) := by simp only [mul_assoc]
      _ = _ := by
        rw [← Matrix.conjTranspose_mul]
        simp only [← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.conjTranspose_one, one_mul]
  refine ⟨S, ?_⟩
  intro g hg
  obtain ⟨t, ht⟩ := hQinv g hg
  refine ⟨t, ?_⟩
  simp only [Units.val_mul, Matrix.conjTranspose_mul]
  calc
    _ = (S⁻¹).valᴴ * (g.valᴴ * (S.valᴴ * S.val) * g.val) * (S⁻¹).val := by
      simp only [mul_assoc]
    _ = _ := by
      rw [hS, hB.eq, hBsq, ht, Matrix.mul_smul, Matrix.smul_mul, hSI]

private theorem span_has_complementary_idempotent {X : Mat} {s : ℝ}
    (hs : X * X = (s : ℂ) • (1 : Mat)) (hs0 : s ≠ 0) :
    ∃ P : Mat, P * P = P ∧ ∃ r : ℂ, X = r • (P - (1 - P)) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (s : ℂ) (n := 2) (by decide)
  have hr0 : r ≠ 0 := by
    intro h
    apply hs0
    apply Complex.ofReal_eq_zero.mp
    simpa [h] using hr.symm
  let J := r⁻¹ • X
  have hj : J * J = 1 := by
    simp only [J, Matrix.smul_mul, Matrix.mul_smul, hs, smul_smul]
    have h : r⁻¹ * (r⁻¹ * (s : ℂ)) = 1 := by rw [← hr]; field_simp
    rw [h, one_smul]
  let P : Mat := (2 : ℂ)⁻¹ • (1 + J)
  have hP : P * P = P := by
    have he : (1 + J) * (1 + J) = (2 : ℂ) • (1 + J) := by
      simp only [mul_add, add_mul, one_mul, mul_one, hj, two_smul]
      abel
    rw [show P = (2 : ℂ)⁻¹ • (1 + J) from rfl, Matrix.smul_mul, Matrix.mul_smul, he,
      smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one]
  refine ⟨P, hP, r, ?_⟩
  have hJ : P - (1 - P) = J := by
    calc
      _ = (2 : ℂ) • P - 1 := by rw [two_smul]; abel
      _ = J := by
        dsimp [P]
        rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, add_sub_cancel_left]
  rw [hJ, show J = r⁻¹ • X from rfl, smul_smul, mul_inv_cancel₀ hr0, one_smul]

private def idempotentPair (P : Mat) (a b : ℂ) : Mat := a • P + b • (1 - P)

omit [Fintype d] in
private theorem idempotentPair_one (P : Mat) : idempotentPair P 1 1 = 1 := by
  simp [idempotentPair]

private theorem idempotentPair_mul (P : Mat) (hP : P * P = P) (a b c e : ℂ) :
    idempotentPair P a b * idempotentPair P c e = idempotentPair P (a * c) (b * e) := by
  have hpq : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hqp : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  have hqq : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, one_mul, hpq, sub_zero]
  simp only [idempotentPair, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hP, hpq, hqp, hqq, smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm c a, mul_comm e b]

private theorem idempotentPair_injective {P : Mat} (hP : P * P = P) (hp : P ≠ 0)
    (hq : 1 - P ≠ 0) {a b c e : ℂ}
    (h : idempotentPair P a b = idempotentPair P c e) : a = c ∧ b = e := by
  have h1 := congrArg (fun A => A * idempotentPair P 1 0) h
  have h2 := congrArg (fun A => A * idempotentPair P 0 1) h
  rw [idempotentPair_mul P hP, idempotentPair_mul P hP] at h1 h2
  simp only [mul_one, mul_zero, idempotentPair, zero_smul,
    add_zero, zero_add] at h1 h2
  exact ⟨(smul_left_injective ℂ hp) h1, (smul_left_injective ℂ hq) h2⟩

private def idempotentTorusGL (P : Mat) (hP : P * P = P) : ℂˣ →* GL d ℂ where
  toFun u :=
    { val := idempotentPair P (u : ℂ) 1
      inv := idempotentPair P ((u⁻¹ : ℂˣ) : ℂ) 1
      val_inv := by rw [idempotentPair_mul P hP, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        mul_one, idempotentPair_one]
      inv_val := by rw [idempotentPair_mul P hP, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        mul_one, idempotentPair_one] }
  map_one' := Units.ext (idempotentPair_one P)
  map_mul' u v := Units.ext (by
    change idempotentPair P ((u : ℂ) * (v : ℂ)) 1 =
      idempotentPair P (u : ℂ) 1 * idempotentPair P (v : ℂ) 1
    rw [idempotentPair_mul P hP, mul_one])

private theorem gl_mul_scalar_val (g : GL d ℂ) (u : ℂˣ) :
    (g * GeneralLinearGroup.scalar d u).val = (u : ℂ) • g.val := by
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_mul_diagonal]

private theorem idempotentTorus_pgl_injective {P : Mat} (hP : P * P = P) (hp : P ≠ 0)
    (hq : 1 - P ≠ 0) :
    Function.Injective (ProjGenLinGroup.mk.comp (idempotentTorusGL P hP)) := by
  intro u v h
  obtain ⟨w, hw⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h
  have hval := congrArg Units.val hw
  rw [gl_mul_scalar_val] at hval
  change (w : ℂ) • idempotentPair P (u : ℂ) 1 = idempotentPair P (v : ℂ) 1 at hval
  have hleft : (w : ℂ) • idempotentPair P (u : ℂ) 1 =
      idempotentPair P ((w : ℂ) * (u : ℂ)) (w : ℂ) := by
    simp [idempotentPair, smul_add, smul_smul]
  rw [hleft] at hval
  obtain ⟨h1, h2⟩ := idempotentPair_injective hP hp hq hval
  apply Units.ext
  rw [h2, one_mul] at h1
  exact h1

theorem mk_eq_one_of_scalar_val [Nonempty d] {g : GL d ℂ} {a : ℂ}
    (hg : g.val = a • (1 : Mat)) : ProjGenLinGroup.mk g = 1 := by
  have ha : a ≠ 0 := by
    intro h
    have H : IsUnit (0 : Mat) := by simpa [hg, h] using g.isUnit
    exact not_isUnit_zero H
  let u := Units.mk0 a ha
  have he : (1 : GL d ℂ) * GeneralLinearGroup.scalar d u = g := by
    apply Units.ext
    rw [gl_mul_scalar_val, hg]
    rfl
  exact (ProjGenLinGroup.mk_eq_mk_iff.mpr
    ⟨u⁻¹, by rw [← he, one_mul, ← map_mul, mul_inv_cancel, map_one]⟩).trans
    ProjGenLinGroup.mk_one

private theorem mem_idempotentTorus_range {P : Mat} (hP : P * P = P) (hp : P ≠ 0)
    (hq : 1 - P ≠ 0) {g : GL d ℂ} {a b : ℂ}
    (hg : g.val = idempotentPair P a b) :
    ProjGenLinGroup.mk g ∈ (ProjGenLinGroup.mk.comp (idempotentTorusGL P hP)).range := by
  have ha : a ≠ 0 := by
    intro h
    have hh : g.val * P = 0 := by
      rw [hg, h]
      simpa [idempotentPair] using idempotentPair_mul P hP 0 b 1 0
    apply hp
    have he := congrArg (fun A : Mat => (g⁻¹).val * A) hh
    simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero]
      using he
  have hb : b ≠ 0 := by
    intro h
    have hh : g.val * (1 - P) = 0 := by
      rw [hg, h]
      simpa [idempotentPair] using idempotentPair_mul P hP a 0 0 1
    apply hq
    have he := congrArg (fun A : Mat => (g⁻¹).val * A) hh
    simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero]
      using he
  let v := Units.mk0 b hb
  let u := Units.mk0 a ha / v
  refine ⟨u, ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨v, Units.ext ?_⟩⟩
  rw [gl_mul_scalar_val, hg]
  change b • idempotentPair P (a / b) 1 = idempotentPair P a b
  have hd : b * (a / b) = a := by field_simp
  simp [idempotentPair, smul_add, smul_smul, hd]

private theorem finite_pgl_isCyclic_of_le_injective_range (H : Subgroup PGL(d, ℂ)) [Finite H]
    (f : ℂˣ →* PGL(d, ℂ)) (hf : Function.Injective f) (hH : H ≤ f.range) : IsCyclic H := by
  have hinj : Function.Injective (f.subgroupComap H) := f.subgroupComap_injective H hf
  have hsurj : Function.Surjective (f.subgroupComap H) := by
    intro h
    obtain ⟨a, ha⟩ := hH h.2
    exact ⟨⟨a, show f a ∈ H by rw [ha]; exact h.2⟩, Subtype.ext ha⟩
  have : Finite (H.comap f) := Finite.of_injective _ hinj
  have : IsCyclic (H.comap f) := inferInstance
  exact isCyclic_of_surjective _ hsurj

def differenceClasses {ι : Type*} (M : ι → Mat)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) : Set PGL(d, ℂ) :=
  {g | ∃ (i j : ι) (h : i ≠ j), ProjGenLinGroup.mk ((hu i j h).unit) = g}

theorem finite_difference_group_isCyclic {ι : Type*} (M : ι → Mat)
    (zeroIdx oneIdx : ι) (h0 : M zeroIdx = 0) (h1 : M oneIdx = 1)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) (hodd : Odd (Fintype.card d))
    [Finite (Subgroup.closure (differenceClasses M hu))] :
    IsCyclic (Subgroup.closure (differenceClasses M hu)) := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.mp hodd.pos
  let H := Subgroup.closure (differenceClasses M hu)
  obtain ⟨S, hS⟩ := finite_pgl_scalar_unitary_conjugates H
  let N : ι → Mat := fun i => S.val * M i * (S⁻¹).val
  let f := MulAut.conj (ProjGenLinGroup.mk S)
  let K := H.map f.toMonoidHom
  let e := Subgroup.equivMapOfInjective H f.toMonoidHom f.injective
  have : Finite K := Finite.of_equiv H e.toEquiv
  suffices IsCyclic K by exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  have hN0 : N zeroIdx = 0 := by simp [N, h0]
  have hN1 : N oneIdx = 1 := by simp [N, h1]
  have hd (i j : ι) (h : i ≠ j) :
      (S * (hu i j h).unit * S⁻¹).val = N i - N j := by
    change S.val * (hu i j h).unit.val * (S⁻¹).val = N i - N j
    rw [(hu i j h).unit_spec, mul_sub, sub_mul]
  have hn i j : ∃ t : ℝ, (N i - N j)ᴴ * (N i - N j) = (t : ℂ) • (1 : Mat) := by
    by_cases h : i = j
    · subst j
      exact ⟨0, by simp⟩
    · have hm : ProjGenLinGroup.mk (hu i j h).unit ∈ H :=
        Subgroup.subset_closure ⟨i, j, h, rfl⟩
      obtain ⟨t, ht⟩ := hS (hu i j h).unit hm
      exact ⟨t, by rw [hd i j h] at ht; exact ht⟩
  obtain ⟨X, hX, ⟨s, hs⟩, hN⟩ :=
    normalized_differences_lie_in_hermitian_span N zeroIdx oneIdx hN0 hN1 hn hodd
  have hprop (K' : Subgroup PGL(d, ℂ))
      (hgen : ∀ i j (h : i ≠ j), ProjGenLinGroup.mk (S * (hu i j h).unit * S⁻¹) ∈ K') :
      K ≤ K' := by
    change H.map f.toMonoidHom ≤ K'
    rw [Subgroup.map_le_iff_le_comap]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, h, rfl⟩
    change f (ProjGenLinGroup.mk (hu i j h).unit) ∈ K'
    simpa only [f, MulAut.conj_apply, map_mul, map_inv] using hgen i j h
  have hdiff i j (h : i ≠ j) :
      ∃ a c : ℂ, (S * (hu i j h).unit * S⁻¹).val = a • (1 : Mat) + c • X := by
    obtain ⟨a, c, hi⟩ := hN i
    obtain ⟨b, e, hj⟩ := hN j
    refine ⟨a - b, c - e, ?_⟩
    rw [hd i j h, hi, hj, sub_smul, sub_smul]
    abel
  by_cases hscalar : ∃ z : ℂ, X = z • (1 : Mat)
  · obtain ⟨z, hz⟩ := hscalar
    have hk : K ≤ ⊥ := by
      apply hprop
      intro i j h
      obtain ⟨a, c, ha⟩ := hdiff i j h
      rw [Subgroup.mem_bot]
      exact mk_eq_one_of_scalar_val (a := a + c * z) (by rw [ha, hz, smul_smul, add_smul])
    have : Subsingleton K := by
      rw [le_bot_iff.mp hk]
      infer_instance
    exact isCyclic_of_subsingleton
  · have hs0 : s ≠ 0 := by
      intro hz
      apply hscalar
      refine ⟨0, ?_⟩
      simp only [zero_smul]
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [hX.eq, hs, hz, Complex.ofReal_zero, zero_smul]
    obtain ⟨P, hP, r, hXr⟩ := span_has_complementary_idempotent hs hs0
    have hp : P ≠ 0 := by
      intro h
      apply hscalar
      exact ⟨-r, by rw [hXr, h]; simp⟩
    have hq : 1 - P ≠ 0 := by
      intro h
      apply hscalar
      have he : P = 1 := (sub_eq_zero.mp h).symm
      exact ⟨r, by rw [hXr, he, sub_self, sub_zero]⟩
    apply finite_pgl_isCyclic_of_le_injective_range K _ (idempotentTorus_pgl_injective hP hp hq)
    apply hprop
    intro i j h
    obtain ⟨a, c, ha⟩ := hdiff i j h
    apply mem_idempotentTorus_range hP hp hq (a := a + c * r) (b := a - c * r)
    rw [ha, hXr, smul_smul]
    conv_lhs => rw [show (1 : Mat) = P + (1 - P) by abel]
    simp only [idempotentPair, add_smul, sub_smul, smul_sub, smul_add]
    abel

end SkewPlaneProjections
