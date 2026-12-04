/- GID: D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer
   generality: I
   mirror-B: D5/B/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree]
   utility: none
   digest: An integral bar certificate detects the doubled quaternion cohomology class. -/

import D5.S3.HomologicalAlgebra.BarnesWallQ8CohomologyDetector

/-!
# Quaternion cyclic bar transfer

The nine-term unnormalized cycle `Xi` is the lift constructed in
`BarnesWallQ8CohomologyDetector`. This module proves the integral relation
`boundary4 transferCertificate = 2 • Xi - cyclicChain` using the explicit
33-term certificate supplied with trureturing-requests issue #1392. The
certificate uses `0,…,3 = a^e` and `4,…,7 = x a^e`, with Mathlib's
quaternion multiplication convention. Its verification here is an ordinary
Lean proof over the integers; no normalization of cochains is assumed.

The bar differential and pairing are standard. The particular certificate
and its consequences are repository derivations, not a theorem attributed
to Keller, Roberts and Roberts, arXiv:2411.13646v2. Their Conjecture 5.2
concerns the Barnes–Wall anomaly candidate discussed in the imported
module. The transfer below applies to every additive trivial-coefficient
3-cocycle on Q8; it neither identifies a physical anomaly with that candidate
nor proves that its cyclic evaluation is nonzero. It proves that a nonzero
cyclic evaluation forces the *doubled* class in Mathlib's third group
cohomology to be nonzero.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.HomologicalAlgebra.QuaternionCyclicBarTransfer

open CategoryTheory
open Finsupp (single)
open BarnesWallQ8CohomologyDetector (Q8 i Xi coefficientRep d₃₂_Xi)
open groupCohomology (cochainsIso₂ cochainsIso₃ d₂₃ inhomogeneousCochains)
open groupHomology (d₃₂)

/-- The certificate's encoding, extended to natural indices. -/
def code (n : ℕ) : Q8 :=
  if n < 4 then .a n else .xa (n - 4)

/-- The unnormalized integral bar differential in degree four. -/
def boundary4 : (Q8 × Q8 × Q8 × Q8 →₀ ℤ) →ₗ[ℤ] (Q8 × Q8 × Q8 →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun (a, b, c, d) =>
    single (b, c, d) 1 - single (a * b, c, d) 1 +
      single (a, b * c, d) 1 - single (a, b, c * d) 1 + single (a, b, c) 1

/-- The supplied integral certificate, including its degenerate terms. -/
def transferCertificate : Q8 × Q8 × Q8 × Q8 →₀ ℤ :=
  (-1 : ℤ) • single (code 0, code 1, code 7, code 4) 1 +
  (-1 : ℤ) • single (code 0, code 4, code 2, code 4) 1 +
  (-1 : ℤ) • single (code 0, code 4, code 7, code 3) 1 +
  (-1 : ℤ) • single (code 1, code 0, code 1, code 7) 1 +
  (2 : ℤ) • single (code 1, code 5, code 1, code 4) 1 +
  (-1 : ℤ) • single (code 1, code 5, code 4, code 1) 1 +
  (1 : ℤ) • single (code 1, code 5, code 4, code 7) 1 +
  (-1 : ℤ) • single (code 1, code 5, code 5, code 1) 1 +
  (-1 : ℤ) • single (code 1, code 5, code 6, code 1) 1 +
  (-1 : ℤ) • single (code 1, code 6, code 4, code 7) 1 +
  (1 : ℤ) • single (code 4, code 0, code 0, code 6) 1 +
  (-1 : ℤ) • single (code 4, code 0, code 6, code 1) 1 +
  (1 : ℤ) • single (code 4, code 1, code 0, code 7) 1 +
  (-1 : ℤ) • single (code 4, code 1, code 5, code 1) 1 +
  (1 : ℤ) • single (code 4, code 1, code 5, code 7) 1 +
  (-1 : ℤ) • single (code 4, code 1, code 6, code 1) 1 +
  (-2 : ℤ) • single (code 4, code 6, code 1, code 6) 1 +
  (2 : ℤ) • single (code 4, code 6, code 4, code 6) 1 +
  (-1 : ℤ) • single (code 4, code 6, code 4, code 7) 1 +
  (-2 : ℤ) • single (code 4, code 6, code 5, code 7) 1 +
  (1 : ℤ) • single (code 4, code 7, code 0, code 0) 1 +
  (1 : ℤ) • single (code 4, code 7, code 0, code 6) 1 +
  (2 : ℤ) • single (code 4, code 7, code 6, code 4) 1 +
  (1 : ℤ) • single (code 5, code 0, code 4, code 2) 1 +
  (1 : ℤ) • single (code 5, code 0, code 6, code 1) 1 +
  (-1 : ℤ) • single (code 5, code 4, code 0, code 0) 1 +
  (1 : ℤ) • single (code 5, code 4, code 1, code 7) 1 +
  (-1 : ℤ) • single (code 5, code 4, code 6, code 4) 1 +
  (2 : ℤ) • single (code 5, code 7, code 1, code 6) 1 +
  (-2 : ℤ) • single (code 5, code 7, code 1, code 7) 1 +
  (2 : ℤ) • single (code 5, code 7, code 5, code 7) 1 +
  (-2 : ℤ) • single (code 5, code 7, code 6, code 4) 1 +
  (1 : ℤ) • single (code 7, code 0, code 0, code 6) 1

/-- The order-four cyclic bar chain for `i`. -/
def cyclicChain : Q8 × Q8 × Q8 →₀ ℤ :=
  ∑ r : Fin 4, single (i, i ^ r.val, i) 1

/-- The integral boundary relation underlying the transfer. -/
theorem boundary4_transferCertificate :
    boundary4 transferCertificate = (2 : ℤ) • Xi - cyclicChain := by
  have m0 : code 0 * code 0 = code 0 := by decide
  have m1 : code 0 * code 1 = code 1 := by decide
  have m2 : code 0 * code 4 = code 4 := by decide
  have m3 : code 0 * code 6 = code 6 := by decide
  have m4 : code 0 * code 7 = code 7 := by decide
  have m5 : code 1 * code 0 = code 1 := by decide
  have m6 : code 1 * code 4 = code 7 := by decide
  have m7 : code 1 * code 5 = code 4 := by decide
  have m8 : code 1 * code 6 = code 5 := by decide
  have m9 : code 1 * code 7 = code 6 := by decide
  have m10 : code 2 * code 4 = code 6 := by decide
  have m11 : code 4 * code 0 = code 4 := by decide
  have m12 : code 4 * code 1 = code 5 := by decide
  have m13 : code 4 * code 2 = code 6 := by decide
  have m14 : code 4 * code 6 = code 0 := by decide
  have m15 : code 4 * code 7 = code 1 := by decide
  have m16 : code 5 * code 0 = code 5 := by decide
  have m17 : code 5 * code 1 = code 6 := by decide
  have m18 : code 5 * code 4 = code 1 := by decide
  have m19 : code 5 * code 5 = code 2 := by decide
  have m20 : code 5 * code 6 = code 3 := by decide
  have m21 : code 5 * code 7 = code 0 := by decide
  have m22 : code 6 * code 1 = code 7 := by decide
  have m23 : code 6 * code 4 = code 0 := by decide
  have m24 : code 6 * code 5 = code 1 := by decide
  have m25 : code 7 * code 0 = code 7 := by decide
  have m26 : code 7 * code 1 = code 4 := by decide
  have m27 : code 7 * code 3 = code 6 := by decide
  have m28 : code 7 * code 4 = code 3 := by decide
  have m29 : code 7 * code 5 = code 0 := by decide
  have m30 : code 7 * code 6 = code 1 := by decide
  have hx : Xi =
      -single (code 6, code 5, code 7) 1 - single (code 6, code 1, code 6) 1 +
        single (code 6, code 4, code 6) 1 - single (code 6, code 4, code 7) 1 +
        single (code 7, code 5, code 7) 1 + single (code 7, code 1, code 6) 1 -
        single (code 7, code 1, code 7) 1 + single (code 0, code 0, code 6) 1 +
        single (code 7, code 0, code 0) 1 := by rfl
  have hc : cyclicChain =
      single (code 1, code 0, code 1) 1 + single (code 1, code 1, code 1) 1 +
        single (code 1, code 2, code 1) 1 + single (code 1, code 3, code 1) 1 := by
    simp only [cyclicChain, Fin.sum_univ_four]
    rfl
  simp only [transferCertificate, map_add, map_smul, boundary4,
    Finsupp.linearCombination_single, one_smul, hx, hc,
    m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15,
    m16, m17, m18, m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30]
  abel

variable {M : Type} [AddCommGroup M]

/-- The inhomogeneous 3-cocycle identity for trivial additive coefficients. -/
def IsCocycle (f : Q8 × Q8 × Q8 → M) : Prop :=
  ∀ a b c d : Q8,
    f (b, c, d) - f (a * b, c, d) + f (a, b * c, d) -
      f (a, b, c * d) + f (a, b, c) = 0

/-- Evaluation of the restricted cocycle on the order-four cyclic chain. -/
def cyclicEvaluation (f : Q8 × Q8 × Q8 → M) : M :=
  ∑ r : Fin 4, f (i, i ^ r.val, i)

private theorem evaluation_boundary4 (f : Q8 × Q8 × Q8 → M) (hf : IsCocycle f)
    (c : Q8 × Q8 × Q8 × Q8 →₀ ℤ) :
    Finsupp.linearCombination ℤ f (boundary4 c) = 0 := by
  have h : (Finsupp.linearCombination ℤ f).comp boundary4 = 0 := by
    apply Finsupp.lhom_ext
    rintro ⟨a, b, c, d⟩ n
    simp only [LinearMap.comp_apply, boundary4, Finsupp.linearCombination_single,
      map_smul, map_sub, map_add, one_smul, LinearMap.zero_apply]
    simpa only [smul_zero] using congrArg (fun x : M => n • x) (hf a b c d)
  exact LinearMap.congr_fun h c

/-- For every unnormalized cocycle, twice its `Xi` evaluation is the cyclic sum. -/
theorem doubled_Xi_evaluation (f : Q8 × Q8 × Q8 → M) (hf : IsCocycle f) :
    (2 : ℤ) • Finsupp.linearCombination ℤ f Xi = cyclicEvaluation f := by
  have h := evaluation_boundary4 f hf transferCertificate
  rw [boundary4_transferCertificate, map_sub, map_smul] at h
  have hc : Finsupp.linearCombination ℤ f cyclicChain = cyclicEvaluation f := by
    simp only [cyclicChain, cyclicEvaluation, map_sum, Finsupp.linearCombination_single,
      one_smul]
  rw [hc] at h
  exact sub_eq_zero.mp h

private theorem coboundary_Xi (β : Q8 × Q8 → M) :
    Finsupp.linearCombination ℤ (d₂₃ (coefficientRep M) β) Xi = 0 := by
  have h : Finsupp.linearCombination ℤ (d₂₃ (coefficientRep M) β) =
      (Finsupp.linearCombination ℤ β).comp (d₃₂ (coefficientRep ℤ)).hom := by
    apply Finsupp.lhom_ext
    rintro ⟨a, b, c⟩ n
    change Finsupp.linearCombination ℤ (d₂₃ (coefficientRep M) β) (single (a, b, c) n) =
      Finsupp.linearCombination ℤ β (d₃₂ (coefficientRep ℤ) (single (a, b, c) n))
    rw [Finsupp.linearCombination_single, groupHomology.d₃₂_single]
    change n • (β (b, c) - β (a * b, c) + β (a, b * c) - β (a, b)) =
      Finsupp.linearCombination ℤ β
        (single (b, c) n - single (a * b, c) n + single (a, b * c) n - single (a, b) n)
    simp only [map_sub, map_add, Finsupp.linearCombination_single, smul_sub, smul_add]
  rw [h, LinearMap.comp_apply]
  change Finsupp.linearCombination ℤ β (d₃₂ (coefficientRep ℤ) Xi) = 0
  rw [d₃₂_Xi, map_zero]

/-- A nonzero cyclic evaluation obstructs every coboundary representation of twice `f`. -/
theorem doubled_not_coboundary (f : Q8 × Q8 × Q8 → M) (hf : IsCocycle f)
    (hne : cyclicEvaluation f ≠ 0) (β : Q8 × Q8 → M) :
    d₂₃ (coefficientRep M) β ≠ (2 : ℤ) • f := by
  intro h
  have he := coboundary_Xi β
  rw [h] at he
  have hd : Finsupp.linearCombination ℤ ((2 : ℤ) • f) Xi =
      (2 : ℤ) • Finsupp.linearCombination ℤ f Xi := by
    simp only [Finsupp.linearCombination_apply, Pi.smul_apply,
      Finsupp.sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    exact smul_comm (Xi p) (2 : ℤ) (f p)
  rw [hd, doubled_Xi_evaluation f hf] at he
  exact hne he

/-- The tuple cochain in Mathlib's `Fin 3` presentation. -/
def cocycleCochain (f : Q8 × Q8 × Q8 → M) : (Fin 3 → Q8) → M :=
  (cochainsIso₃ (coefficientRep M)).inv f

private theorem d_three_apply (f : (Fin 3 → Q8) → M) (a b c d : Q8) :
    inhomogeneousCochains.d (coefficientRep M) 3 f ![a, b, c, d] =
      f ![b, c, d] - f ![a * b, c, d] + f ![a, b * c, d]
        - f ![a, b, c * d] + f ![a, b, c] := by
  change f (fun i => ![a, b, c, d] i.succ) + ∑ r : Fin 4, (-1 : ℤ) ^ (r.val + 1) •
    f (Fin.contractNth r (· * ·) ![a, b, c, d]) = _
  have ht : (fun i : Fin 3 => ![a, b, c, d] i.succ) = ![b, c, d] := by
    funext i
    fin_cases i <;> rfl
  have h₀ : Fin.contractNth (0 : Fin 4) (· * ·) ![a, b, c, d] = ![a * b, c, d] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Fin.contractNth (1 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b * c, d] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : Fin.contractNth (2 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c * d] := by
    funext i
    fin_cases i <;> rfl
  have h₃ : Fin.contractNth (3 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  rw [Fin.sum_univ_four, ht, h₀, h₁, h₂, h₃]
  norm_num
  all_goals abel

private theorem d_cocycleCochain (f : Q8 × Q8 × Q8 → M) (hf : IsCocycle f) :
    inhomogeneousCochains.d (coefficientRep M) 3 (cocycleCochain f) = 0 := by
  funext p
  have hp : p = ![p 0, p 1, p 2, p 3] := by
    funext r
    fin_cases r <;> rfl
  change inhomogeneousCochains.d (coefficientRep M) 3 (cocycleCochain f) p = 0
  rw [hp, d_three_apply]
  exact hf (p 0) (p 1) (p 2) (p 3)

/-- The class of a trivial-coefficient additive cocycle in Mathlib's group cohomology. -/
def cocycleClass (f : Q8 × Q8 × Q8 → M) (hf : IsCocycle f) :
    groupCohomology (coefficientRep M) 3 :=
  groupCohomology.π (coefficientRep M) 3
    (groupCohomology.cocyclesMk (A := coefficientRep M)
      (cocycleCochain f) (d_cocycleCochain f hf))

private theorem doubledCochain_not_coboundary
    (f : Q8 × Q8 × Q8 → M) (hf : IsCocycle f) (hne : cyclicEvaluation f ≠ 0)
    (β : (Fin 2 → Q8) → M) :
    inhomogeneousCochains.d (coefficientRep M) 2 β ≠ (2 : ℤ) • cocycleCochain f := by
  intro h
  let A := coefficientRep M
  have hc := ConcreteCategory.congr_hom (groupCohomology.comp_d₂₃_eq A) β
  change d₂₃ A ((cochainsIso₂ A).hom β) =
    (cochainsIso₃ A).hom (inhomogeneousCochains.d A 2 β) at hc
  rw [h, map_smul] at hc
  simp only [cocycleCochain] at hc
  exact doubled_not_coboundary f hf hne _ hc

/-- A nonzero cyclic evaluation detects the doubled class in actual third group cohomology. -/
theorem doubled_class_ne_zero (f : Q8 × Q8 × Q8 → M) (hf : IsCocycle f)
    (hne : cyclicEvaluation f ≠ 0) : (2 : ℤ) • cocycleClass f hf ≠ 0 := by
  intro hz
  let A := coefficientRep M
  let K := groupCohomology.inhomogeneousCochains A
  let S := K.sc 3
  let y : groupCohomology.cocycles A 3 :=
    groupCohomology.cocyclesMk (A := A) (cocycleCochain f) (d_cocycleCochain f hf)
  let x : groupCohomology.cocycles A 3 := (2 : ℤ) • y
  have hx : S.homologyπ x = 0 := by
    change (groupCohomology.π A 3).hom ((2 : ℤ) • y) = 0
    exact ((groupCohomology.π A 3).hom.toAddMonoidHom.map_zsmul (2 : ℤ) y).trans hz
  have hπ := ConcreteCategory.congr_hom S.homology_π_ι x
  change S.homologyι (S.homologyπ x) = S.pOpcycles (S.iCycles x) at hπ
  rw [hx, map_zero] at hπ
  obtain ⟨β, hβ⟩ := (S.moduleCat_pOpcycles_eq_zero_iff (S.iCycles x)).mp hπ.symm
  have hi : S.iCycles x = (2 : ℤ) • cocycleCochain f := by
    change (groupCohomology.iCocycles A 3).hom ((2 : ℤ) • y) = _
    exact ((groupCohomology.iCocycles A 3).hom.toAddMonoidHom.map_zsmul (2 : ℤ) y).trans
      (congrArg (fun z : (Fin 3 → Q8) → M => (2 : ℤ) • z)
        (groupCohomology.iCocycles_mk (A := A) (cocycleCochain f) (d_cocycleCochain f hf)))
  let β' := (K.xPrevIso (i := 2) (j := 3) rfl).hom β
  have hprev : (ComplexShape.up ℕ).prev 3 = 2 :=
    (ComplexShape.up ℕ).prev_eq' (show (2 : ℕ) + 1 = 3 from rfl)
  have hd : (K.xPrevIso (i := 2) (j := 3) rfl).hom ≫ K.d 2 3 = S.f := by
    exact K.eqToHom_comp_d (by rw [hprev]; rfl) rfl
  have hdβ := ConcreteCategory.congr_hom hd β
  change inhomogeneousCochains.d A 2 β' = S.f β at hdβ
  have hβ' : S.f β = S.iCycles x := hβ
  exact doubledCochain_not_coboundary f hf hne β' (hdβ.trans (hβ'.trans hi))

#print axioms boundary4_transferCertificate
#print axioms doubled_Xi_evaluation
#print axioms doubled_class_ne_zero

end D5.S3.HomologicalAlgebra.QuaternionCyclicBarTransfer
