/- GID: D5/S3/Quantum/TensorNetworks/OpenBoundaryMPSNoiseInstability
   generality: I
   mirror-B: D5/B/S3/Quantum/TensorNetworks/OpenBoundaryMPSNoiseInstability
   mirror-E: none(waiver:static-marginal-instability)
   anchors: []
   utility: none
   digest: Exact normalized interior recovery and failure of uniform stability at GHZ. -/

import D5.S3.Quantum.TensorNetworks.OpenBoundaryMPSInteriorGenericity
import D5.S3.Quantum.Foundation.FiniteDiamondDistance
import D5.S3.Quantum.Information.PartialTraceMutualInformation

/-! The actual radial recovery locus has pairs of orthogonal unit amplitudes
whose proper partial traces approach a shared physical GHZ datum. -/

set_option autoImplicit false

noncomputable section

open Set Matrix MvPolynomial
open scoped BigOperators Matrix Topology ComplexOrder MatrixOrder CStarAlgebra

namespace D5.S3.Quantum.TensorNetworks.OpenBoundaryMPSNoiseInstability

open PeriodicMPSParentIntersection (Word Bond)
open OpenBoundaryMPSMarginalBirationality (mpsState openBoundaryMPS)
open OpenBoundaryMPSInteriorGenericity
open OpenBoundaryMPSInteriorCommonCore (rawInterior interiorColumns)
open OpenBoundaryMPSQ2PolynomialFiber (actualPrincipalLocus ObsIndex)
open OpenBoundaryMPSDensityGenericity (realCoordinates)
open Foundation.FiniteStateChannel (DensityState)
open Foundation.FiniteDiamondDistance (pureState)
open Foundation.FiniteTraceDistance
open Information.PartialTraceMutualInformation

private def scale {n : ℕ} (z : ℂ) (ψ : openBoundaryMPS n) : openBoundaryMPS n :=
  ⟨z • ψ.val, actual_phase n ψ z⟩

private lemma right_scale (n : ℕ) (A B : Bond) (l r : Fin 2 → ℂ) (z : ℂ) :
    mpsState n A B l (z • r) = z • mpsState n A B l r := by
  funext w
  simp only [mpsState, Matrix.mulVec_smul, dotProduct_smul, Pi.smul_apply, smul_eq_mul]

private lemma continuous_scale {n : ℕ} (z : ℂ) :
    Continuous (scale (n := n) z) := by
  unfold scale
  apply Continuous.subtype_mk
  exact (continuous_const (y := z)).smul continuous_subtype_val

private lemma raw_scale (p k q : ℕ) (ψ : Word ((p + k) + q) → ℂ) (c : ℝ) :
    rawInterior p k q ((c : ℂ) • ψ) = ((c ^ 2 : ℝ) : ℂ) • rawInterior p k q ψ := by
  have h : interiorColumns p k q ((c : ℂ) • ψ) = (c : ℂ) • interiorColumns p k q ψ := rfl
  rw [rawInterior, h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp [rawInterior, pow_two]

def mass {n : ℕ} (ψ : Word n → ℂ) : ℝ := ∑ w, Complex.normSq (ψ w)

private lemma mass_dot {n : ℕ} (ψ : Word n → ℂ) :
    star ψ ⬝ᵥ ψ = (mass ψ : ℂ) := by
  simp only [mass, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun w _ => by
    rw [mul_comm]
    exact Complex.mul_conj _

private lemma mass_pos {n : ℕ} {ψ : Word n → ℂ} (h : ψ ≠ 0) : 0 < mass ψ := by
  apply Finset.sum_pos'
  · exact fun w _ => Complex.normSq_nonneg (ψ w)
  · obtain ⟨w, hw⟩ : ∃ w, ψ w ≠ 0 := by
      by_contra! hw
      exact h (funext hw)
    exact ⟨w, Finset.mem_univ _, Complex.normSq_pos.mpr hw⟩

private lemma mass_smul {n : ℕ} (z : ℂ) (ψ : Word n → ℂ) :
    mass (z • ψ) = Complex.normSq z * mass ψ := by
  simp [mass, Complex.normSq_mul, Finset.mul_sum]

/-- The actual state image with physical squared mass one. -/
abbrev Normalized (n : ℕ) := {ψ : openBoundaryMPS n // mass ψ.val = 1}

/-- Restrict the positive radial saturation of the actual principal locus to unit mass. -/
def normalizedLocus (m : ℕ) (R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ) :
    Set (Normalized (3 + m)) :=
  {ψ | ∃ c : ℝ, 0 < c ∧ scale (c : ℂ) ψ.val ∈ actualPrincipalLocus m R}

private def normalize {n : ℕ} (ψ : openBoundaryMPS n) (hψ : ψ.val ≠ 0) : Normalized n :=
  ⟨scale ((Real.sqrt (mass ψ.val))⁻¹ : ℝ) ψ, by
    change mass ((((Real.sqrt (mass ψ.val))⁻¹ : ℝ) : ℂ) • ψ.val) = 1
    rw [mass_smul, Complex.normSq_ofReal, ← pow_two, inv_pow, Real.sq_sqrt (mass_pos hψ).le,
      inv_mul_cancel₀ (mass_pos hψ).ne']⟩

private lemma normalize_mem (m : ℕ) (R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ)
    (ψ : openBoundaryMPS (3 + m)) (hψ : ψ.val ≠ 0) (h : ψ ∈ actualPrincipalLocus m R) :
    normalize ψ hψ ∈ normalizedLocus m R := by
  refine ⟨Real.sqrt (mass ψ.val), Real.sqrt_pos.mpr (mass_pos hψ), ?_⟩
  convert h using 1
  apply Subtype.ext
  simp only [normalize, scale, smul_smul, ← Complex.ofReal_mul]
  rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (mass_pos hψ)).ne', Complex.ofReal_one, one_smul]

private lemma normalize_fixed {n : ℕ} (ψ : Normalized n) (hψ : ψ.val.val ≠ 0) :
    normalize ψ.val hψ = ψ := by
  apply Subtype.ext
  apply Subtype.ext
  change (((Real.sqrt (mass ψ.val.val))⁻¹ : ℝ) : ℂ) • ψ.val.val = ψ.val.val
  rw [ψ.property, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]

private lemma nonzero_of_unit {n : ℕ} (ψ : Normalized n) : ψ.val.val ≠ 0 := by
  intro h
  have hu := ψ.property
  simp [h, mass] at hu

private lemma normalized_open (m : ℕ) (R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ)
    (ho : IsOpen (actualPrincipalLocus m R)) : IsOpen (normalizedLocus m R) := by
  rw [show normalizedLocus m R = ⋃ c : {c : ℝ // 0 < c},
      (fun ψ : Normalized (3 + m) => scale (c.val : ℂ) ψ.val) ⁻¹' actualPrincipalLocus m R by
    ext ψ
    simp only [normalizedLocus, mem_ofPred_eq, mem_iUnion, mem_preimage, Subtype.exists,
      exists_prop]]
  exact isOpen_iUnion fun c => ho.preimage ((continuous_scale _).comp continuous_subtype_val)

private lemma continuous_normalize {n : ℕ} {X : Type*} [TopologicalSpace X]
    (p : X → openBoundaryMPS n) (hp : Continuous p) (hne : ∀ x, (p x).val ≠ 0) :
    Continuous (fun x => normalize (p x) (hne x)) := by
  let f : X → Word n → ℂ := fun x => (p x).val
  have hf : Continuous f := continuous_subtype_val.comp hp
  have hm : Continuous (fun x => mass (f x)) := by
    unfold mass
    fun_prop
  have hc : Continuous (fun x => (Real.sqrt (mass (f x)))⁻¹) :=
    hm.sqrt.inv₀ fun x => (Real.sqrt_pos.mpr (mass_pos (hne x))).ne'
  exact (Complex.continuous_ofReal.comp hc |>.smul hf).subtype_mk _ |>.subtype_mk _

private lemma normalized_dense (m : ℕ) (R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ)
    (hd : Dense (actualPrincipalLocus m R)) : Dense (normalizedLocus m R) := by
  let s : Set (openBoundaryMPS (3 + m)) := {ψ | ψ.val ≠ 0}
  have hs : IsOpen s := isOpen_ne_fun continuous_subtype_val continuous_const
  have hds : Dense (Subtype.val ⁻¹' actualPrincipalLocus m R : Set s) :=
    hd.preimage hs.isOpenMap_subtype_val
  intro ψ
  have hcont : Continuous (fun x : s => normalize x.val x.property) :=
    continuous_normalize Subtype.val continuous_subtype_val fun x => x.property
  have hcl := mem_closure_image hcont.continuousAt
    (hds ⟨ψ.val, nonzero_of_unit ψ⟩)
  rw [normalize_fixed] at hcl
  exact closure_mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact normalize_mem m R x.val x.property hx) hcl

/-- The saturated locus is relatively open, dense, phase invariant and exactly recoverable. -/
theorem normalized_interior_recovery (m : ℕ) (hm : 2 ≤ m) :
    ∃ R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ, R ≠ 0 ∧
      (actualPrincipalLocus m R).Nonempty ∧
      IsOpen (normalizedLocus m R) ∧ Dense (normalizedLocus m R) ∧
      (∀ (ψ : Normalized (3 + m)) (z : ℂ), ‖z‖ = 1 →
        ∃ φ : Normalized (3 + m), φ.val.val = z • ψ.val.val ∧
          (φ ∈ normalizedLocus m R ↔ ψ ∈ normalizedLocus m R)) ∧
      ∀ ψ ∈ normalizedLocus m R, ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p + q = m →
        ∀ h : ((p + 3) + q) = 3 + m, ∀ φ : Normalized (3 + m),
        rawInterior p 3 q (castState h φ.val.val) = rawInterior p 3 q (castState h ψ.val.val) ↔
          ∃ z : ℂ, ‖z‖ = 1 ∧ φ.val.val = z • ψ.val.val := by
  obtain ⟨R, hR, hw, ho, hd, _, hr⟩ := intrinsic_interior_recovery m hm
  refine ⟨R, hR, hw, normalized_open m R ho, normalized_dense m R hd, ?_, ?_⟩
  · intro ψ z hz
    have hz' : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    let φ : Normalized (3 + m) := ⟨scale z ψ.val, by
      change mass (z • ψ.val.val) = 1
      rw [mass_smul, hz', ψ.property, mul_one]⟩
    refine ⟨φ, rfl, ?_⟩
    change (∃ c : ℝ, 0 < c ∧ scale (c : ℂ) φ.val ∈ actualPrincipalLocus m R) ↔ _
    apply exists_congr
    intro c
    have hc : scale (c : ℂ) φ.val = scale z (scale (c : ℂ) ψ.val) := by
      apply Subtype.ext
      change (c : ℂ) • (z • ψ.val.val) = z • ((c : ℂ) • ψ.val.val)
      exact smul_comm _ _ _
    rw [hc]
    exact and_congr_right fun _ => locus_phase m R _ z hz
  · rintro ψ ⟨c, hc, hψ⟩ p q hp hq hpq h φ
    have hrec := (hr _ hψ).2.2.2.2.2 p q hp hq hpq h (scale (c : ℂ) φ.val)
    constructor
    · intro he
      have hraw : rawInterior p 3 q (castState h (scale (c : ℂ) φ.val).val) =
          rawInterior p 3 q (castState h (scale (c : ℂ) ψ.val).val) := by
        change rawInterior p 3 q ((c : ℂ) • castState h φ.val.val) =
          rawInterior p 3 q ((c : ℂ) • castState h ψ.val.val)
        rw [raw_scale, raw_scale, he]
      obtain ⟨z, hz, hφ⟩ := hrec.mp hraw
      refine ⟨z, hz, ?_⟩
      have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have e := congrArg (fun f : Word (3 + m) → ℂ => (c : ℂ)⁻¹ • f) hφ
      change (c : ℂ)⁻¹ • ((c : ℂ) • φ.val.val) =
        (c : ℂ)⁻¹ • (z • ((c : ℂ) • ψ.val.val)) at e
      rw [smul_comm z (c : ℂ), smul_smul (c : ℂ)⁻¹ (c : ℂ),
        smul_smul (c : ℂ)⁻¹ (c : ℂ), inv_mul_cancel₀ hc', one_smul, one_smul] at e
      exact e
    · rintro ⟨z, hz, he⟩
      rw [he]
      exact rawInterior_phase p 3 q _ z hz


private def constantWord {n : ℕ} (i : Fin 2) : Word n := fun _ => i

private lemma words_ne {n : ℕ} (hn : 0 < n) :
    (constantWord 0 : Word n) ≠ constantWord 1 := by
  intro h
  have e := congrFun h ⟨0, hn⟩
  exact (by decide : (0 : Fin 2) ≠ 1) e

private def ghzCore (i : Fin 2) : Bond :=
  diagonal (Pi.single i 1)

private def ghzAmplitude (n : ℕ) (r : Fin 2 → ℂ) : Word n → ℂ :=
  Pi.single (constantWord 0) (r 0) + Pi.single (constantWord 1) (r 1)

private lemma ghz_mps (n : ℕ) (r : Fin 2 → ℂ) :
    mpsState n (ghzCore 0) (ghzCore 1) 1 r = ghzAmplitude n r := by
  funext w
  have core (i : Fin 2) :
      (![ghzCore 0, ghzCore 1] : Fin 2 → Bond) i =
        diagonalRingHom (Fin 2) ℂ (Pi.single i 1) := by
    fin_cases i <;> rfl
  have prod (j : Fin 2) :
      ((∏ i : Fin n, (Pi.single (w i) 1 : Fin 2 → ℂ)) j) =
        if w = constantWord j then 1 else 0 := by
    rw [Finset.prod_apply]
    split_ifs with h
    · subst w
      simp [constantWord]
    · obtain ⟨i, hi⟩ : ∃ i, w i ≠ j := by
        by_contra! hall
        exact h (funext hall)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Pi.single_eq_of_ne (M := fun _ : Fin 2 => ℂ) hi.symm 1
  unfold mpsState
  simp_rw [core]
  change (1 : Fin 2 → ℂ) ⬝ᵥ ((List.ofFn (diagonalRingHom (Fin 2) ℂ ∘
    fun j => Pi.single (w j) 1)).prod *ᵥ r) = _
  rw [← List.map_ofFn, ← map_list_prod, List.prod_ofFn]
  change (1 : Fin 2 → ℂ) ⬝ᵥ (diagonal _ *ᵥ r) = _
  simp only [Matrix.mulVec, Matrix.diagonal_apply, dotProduct, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.one_apply, one_mul]
  rw [Fin.sum_univ_two]
  simp only [prod, ghzAmplitude, Pi.add_apply, Pi.single_apply]
  by_cases h₀ : w = constantWord 0 <;> by_cases h₁ : w = constantWord 1 <;>
    simp [h₀, h₁, eq_comm]

private def ghzWeight : ℂ := (Real.sqrt 2 : ℂ)⁻¹

private lemma ghzWeight_conj : (starRingEnd ℂ) ghzWeight = ghzWeight := by
  simp [ghzWeight]

private lemma ghzWeight_sq : ghzWeight * ghzWeight = (1 / 2 : ℂ) := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [ghzWeight, ← mul_inv, ← Complex.ofReal_mul, h, Complex.ofReal_ofNat, one_div]

private def ghzRight (positive : Bool) : Fin 2 → ℂ :=
  ![ghzWeight, if positive then ghzWeight else -ghzWeight]

private lemma ghz_dot {n : ℕ} (hn : 0 < n) (r s : Fin 2 → ℂ) :
    star (ghzAmplitude n r) ⬝ᵥ ghzAmplitude n s = star r ⬝ᵥ s := by
  have h := words_ne hn
  have hstar (w : Word n) (z : ℂ) : star (Pi.single w z : Word n → ℂ) = Pi.single w (star z) := by
    ext i
    simp only [Pi.star_apply, Pi.single_apply]
    split_ifs <;> simp_all
  simp only [ghzAmplitude, star_add, hstar, add_dotProduct, dotProduct_add, single_dotProduct,
    Pi.single_eq_of_ne h, Pi.single_eq_of_ne h.symm, Pi.single_eq_same,
    mul_zero, add_zero, zero_add]
  simp [dotProduct, Fin.sum_univ_two]

/-- The two actual normalized GHZ amplitudes, with a repeated diagonal core. -/
def ghz (n : ℕ) (hn : 0 < n) (positive : Bool) : Normalized n :=
  ⟨⟨ghzAmplitude n (ghzRight positive), ⟨_, _, 1, _, (ghz_mps n _).symm⟩⟩, by
    apply Complex.ofReal_injective
    rw [← mass_dot, ghz_dot hn]
    cases positive <;>
      norm_num [ghzRight, dotProduct, Fin.sum_univ_two, ghzWeight_conj, ghzWeight_sq]⟩

/-- The physical density of an actual unit amplitude. -/
def density {n : ℕ} (ψ : Normalized n) : DensityState (Word n) :=
  pureState ψ.val.val (by rw [mass_dot, ψ.property, Complex.ofReal_one])

private lemma density_matrix {n : ℕ} (ψ : Normalized n) :
    CStarMatrix.ofMatrix.symm (density ψ).val = vecMulVec ψ.val.val (star ψ.val.val) := rfl

private lemma orthogonal_distance {n : ℕ} (ψ φ : Normalized n)
    (h : star ψ.val.val ⬝ᵥ φ.val.val = 0) :
    traceDistance (density ψ) (density φ) = 1 := by
  rw [traceDistance, density_matrix, density_matrix, traceNorm_sub_orthogonal
    _ _ (posSemidef_vecMulVec_self_star _) (posSemidef_vecMulVec_self_star _) (by
      rw [vecMulVec_mul_vecMulVec, h]
      simp)]
  rw [trace_vecMulVec, trace_vecMulVec, dotProduct_comm ψ.val.val, dotProduct_comm φ.val.val,
    mass_dot, mass_dot, ψ.property, φ.property]
  norm_num

private def wordSplit {n : ℕ} (s : Finset (Fin n)) :
    Word n ≃ ((i : {i // i ∈ s}) → Fin 2) × ((i : {i // i ∉ s}) → Fin 2) :=
  Equiv.piEquivPiSubtypeProd (· ∈ s) _

/-- Trace out the complement of the retained set in the physical chain. -/
def reduction {n : ℕ} (s : Finset (Fin n)) (A : Matrix (Word n) (Word n) ℂ) :
    Matrix ({i // i ∈ s} → Fin 2) ({i // i ∈ s} → Fin 2) ℂ :=
  partialTraceRight (A.submatrix (wordSplit s).symm (wordSplit s).symm)

/-- One finite real coordinate space contains the complete data on all proper subsystems. -/
abbrev MarginalCoordinate (n : ℕ) :=
  (Σ s : {s : Finset (Fin n) // s ≠ Finset.univ},
      ({i // i ∈ s.val} → Fin 2) × ({i // i ∈ s.val} → Fin 2)) × Bool

/-- Real and imaginary entries of the actual proper partial traces. -/
def measured {n : ℕ} (A : Matrix (Word n) (Word n) ℂ) : MarginalCoordinate n → ℝ :=
  fun c => if c.2 then (reduction c.1.1.val A c.1.2.1 c.1.2.2).re
           else (reduction c.1.1.val A c.1.2.1 c.1.2.2).im

private lemma continuous_measured_density {n : ℕ} :
    Continuous (fun ψ : Normalized n => measured (CStarMatrix.ofMatrix.symm (density ψ).val)) := by
  simp only [density_matrix]
  have h : Continuous (fun ψ : Normalized n => ψ.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply continuous_pi
  intro c
  let a := fun x => (wordSplit c.1.1.val).symm (c.1.2.1, x)
  let b := fun x => (wordSplit c.1.1.val).symm (c.1.2.2, x)
  have hc : Continuous (fun ψ : Normalized n => ∑ x, ψ.val.val (a x) * star (ψ.val.val (b x))) := by
    apply continuous_finsetSum
    intro x _
    exact ((continuous_apply _).comp h).mul (((continuous_apply _).comp h).star)
  change Continuous (fun ψ : Normalized n => if c.2 then
    (∑ x, ψ.val.val (a x) * star (ψ.val.val (b x))).re
    else (∑ x, ψ.val.val (a x) * star (ψ.val.val (b x))).im)
  cases c.2
  · exact Complex.continuous_im.comp hc
  · exact Complex.continuous_re.comp hc

private def basisDensity {n : ℕ} (i : Fin 2) : DensityState (Word n) :=
  pureState (Pi.single (constantWord i) 1) (by
    simp [dotProduct, Pi.star_apply, Pi.single_apply])

/-- The equally weighted incoherent mixture of the two constant words. -/
def darkDatum (n : ℕ) : DensityState (Word n) :=
  ⟨(1 / 2 : ℝ) • ((basisDensity (n := n) 0).val + (basisDensity 1).val),
    smul_nonneg (by norm_num) (add_nonneg (basisDensity 0).prop.1 (basisDensity 1).prop.1),
    by
      let A := CStarMatrix.ofMatrix.symm (basisDensity (n := n) 0).val
      let B := CStarMatrix.ofMatrix.symm (basisDensity (n := n) 1).val
      change ((1 / 2 : ℝ) • (A + B)).trace = 1
      have ha : A.trace = 1 := (basisDensity 0).prop.2
      have hb : B.trace = 1 := (basisDensity 1).prop.2
      rw [trace_smul, trace_add, ha, hb]
      norm_num [Algebra.smul_def]⟩

private lemma mixed_entries {n : ℕ} (x y : Word n) :
    CStarMatrix.ofMatrix.symm (darkDatum n).val x y =
      (if x = constantWord 0 ∧ y = constantWord 0 then 1 / 2 else 0) +
      (if x = constantWord 1 ∧ y = constantWord 1 then 1 / 2 else 0) := by
  let entry (i : Fin 2) := (Pi.single (constantWord i) 1 : Word n → ℂ)
  change (1 / 2 : ℝ) • (entry 0 x * star (entry 0 y) + entry 1 x * star (entry 1 y)) = _
  simp only [entry, Pi.single_apply]
  split_ifs <;> norm_num [Algebra.smul_def] <;> tauto

private lemma ghz_entries {n : ℕ} (hn : 0 < n) (b : Bool) (x y : Word n)
    (hcross₁ : ¬ (x = constantWord 0 ∧ y = constantWord 1))
    (hcross₂ : ¬ (x = constantWord 1 ∧ y = constantWord 0)) :
    CStarMatrix.ofMatrix.symm (density (ghz n hn b)).val x y =
      CStarMatrix.ofMatrix.symm (darkDatum n).val x y := by
  rw [density_matrix, mixed_entries]
  change ghzAmplitude n (ghzRight b) x * star (ghzAmplitude n (ghzRight b) y) = _
  have h := words_ne hn
  simp only [ghzAmplitude, Pi.add_apply, Pi.single_apply]
  cases b <;> split_ifs <;>
    simp_all [ghzRight, ghzWeight_conj, ghzWeight_sq]

private lemma ghz_reduction (n : ℕ) (hn : 0 < n) (b : Bool)
    (s : Finset (Fin n)) (hs : s ≠ Finset.univ) :
    reduction s (CStarMatrix.ofMatrix.symm (density (ghz n hn b)).val) =
      reduction s (CStarMatrix.ofMatrix.symm (darkDatum n).val) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ s := by
    by_contra! h
    exact hs (Finset.eq_univ_of_forall h)
  ext u v
  apply Finset.sum_congr rfl
  intro a _
  apply ghz_entries
  · rintro ⟨hx, hy⟩
    have ex := congrArg (fun w => (wordSplit s w).2 ⟨i, hi⟩) hx
    have ey := congrArg (fun w => (wordSplit s w).2 ⟨i, hi⟩) hy
    simp only [Equiv.apply_symm_apply] at ex ey
    exact (by decide : (0 : Fin 2) ≠ 1) (ex.symm.trans ey)
  · rintro ⟨hx, hy⟩
    have ex := congrArg (fun w => (wordSplit s w).2 ⟨i, hi⟩) hx
    have ey := congrArg (fun w => (wordSplit s w).2 ⟨i, hi⟩) hy
    simp only [Equiv.apply_symm_apply] at ex ey
    exact (by decide : (1 : Fin 2) ≠ 0) (ex.symm.trans ey)

private lemma ghz_orthogonal (n : ℕ) (hn : 0 < n) :
    star (ghz n hn true).val.val ⬝ᵥ (ghz n hn false).val.val = 0 := by
  change star (ghzAmplitude n _) ⬝ᵥ ghzAmplitude n _ = 0
  rw [ghz_dot hn]
  simp [ghzRight, dotProduct, Fin.sum_univ_two, ghzWeight_conj, ghzWeight_sq]

/-- The two actual GHZ signs are maximally separated with identical proper reductions. -/
theorem ghz_dark (n : ℕ) (hn : 0 < n) :
    traceDistance (density (ghz n hn true)) (density (ghz n hn false)) = 1 ∧
    ∀ (b : Bool) (s : Finset (Fin n)), s ≠ Finset.univ →
      reduction s (CStarMatrix.ofMatrix.symm (density (ghz n hn b)).val) =
        reduction s (CStarMatrix.ofMatrix.symm (darkDatum n).val) :=
  ⟨orthogonal_distance _ _ (ghz_orthogonal n hn), ghz_reduction n hn⟩

open OpenBoundaryMPSMarginalBirationality
  (parameterIndex parameterPolys parameter_image parameter_eval)
open OpenBoundaryMPSQ2PolynomialFiber (ParamRealIndex complexParameters')
open OpenBoundaryMPSDensityGenericity
  (realCoeff imagCoeff coefficient_eval polynomial_nonzero_dense)
open OpenBoundaryMPSDensityRecovery (rawPrefix amplitudeColumns prefixMap state_formula)

private abbrev Parameters := parameterIndex → ℂ
private abbrev Cartesian := ParamRealIndex → ℝ
private abbrev CP := MvPolynomial ParamRealIndex ℂ

private def withRight {α : Type} (x : parameterIndex → α) (r : Fin 2 → α) :
    parameterIndex → α :=
  Sum.elim (fun i => x (.inl i)) (Sum.elim (fun i => x (.inr (.inl i))) r)

private def right {α : Type} (x : parameterIndex → α) (i : Fin 2) := x (.inr (.inr i))

private lemma withRight_self {α : Type} (x : parameterIndex → α) :
    withRight x (right x) = x := by
  funext i
  rcases i with i | (i | i) <;> rfl

private def amplitude (n : ℕ) (x : Parameters) : openBoundaryMPS n :=
  ⟨fun w => eval x (parameterPolys n w), by rw [parameter_image]; exact ⟨x, rfl⟩⟩

private def rightMatrix (n : ℕ) (x : Parameters) : Matrix (Word n) (Fin 2) ℂ :=
  fun w j => (amplitude n (withRight x (Pi.single j 1))).val w

private lemma amplitude_mulVec (n : ℕ) (x : Parameters) (r : Fin 2 → ℂ) :
    (amplitude n (withRight x r)).val = rightMatrix n x *ᵥ r := by
  let A : Fin 2 → Bond := fun i => Matrix.of fun j k => x (.inl (i,j,k))
  let b : Fin 2 → ℂ := fun i => x (.inr (.inl i))
  have h (s : Fin 2 → ℂ) : (amplitude n (withRight x s)).val =
      prefixMap A b n *ᵥ s := by
    change (fun w => eval (withRight x s) (parameterPolys n w)) = _
    rw [parameter_eval]
    funext w
    change mpsState n (A 0) (A 1) b s w = _
    rw [state_formula]
    exact (dotProduct_mulVec b (PeriodicMPSParentIntersection.wordMatrix A w) s)
  rw [h]
  congr 1
  ext w i
  rw [show rightMatrix n x w i = (amplitude n (withRight x (Pi.single i 1))).val w from rfl, h]
  simp

private def gram (n : ℕ) (x : Parameters) : Bond :=
  (rightMatrix n x)ᴴ * rightMatrix n x

private def perpendicular {α : Type} [Neg α] (v : Fin 2 → α) : Fin 2 → α :=
  ![v 1, -v 0]

private def partner (n : ℕ) (x : Parameters) : Parameters :=
  withRight x (perpendicular (star (gram n x *ᵥ right x)))

private lemma partner_dot (n : ℕ) (x : Parameters) :
    star (amplitude n x).val ⬝ᵥ (amplitude n (partner n x)).val = 0 := by
  have hx : (amplitude n x).val = rightMatrix n x *ᵥ right x := by
    simpa only [withRight_self] using amplitude_mulVec n x (right x)
  rw [hx, partner, amplitude_mulVec, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  change (star (right x) ᵥ* gram n x) ⬝ᵥ perpendicular (star (gram n x *ᵥ right x)) = 0
  have h : (gram n x)ᴴ = gram n x := by simp [gram, conjTranspose_mul]
  rw [star_mulVec, h]
  simp [perpendicular, dotProduct, Fin.sum_univ_two]
  ring

private lemma fiber_surjective (n : ℕ) (x : Parameters) (h : (gram n x).det ≠ 0) :
    ∃ y, partner n y = x := by
  have hu : IsUnit (gram n x) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  obtain ⟨r, hr⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hu)
    (star (-perpendicular (right x)))
  let y := withRight x r
  have hK : gram n y = gram n x := by
    unfold gram rightMatrix y
    rfl
  refine ⟨y, ?_⟩
  funext i
  rcases i with i | (i | i)
  · rfl
  · rfl
  · change perpendicular (star (gram n y *ᵥ r)) i = right x i
    rw [hK, hr, star_star]
    fin_cases i <;> simp [perpendicular]

private def ghzParameters (positive : Bool) : Parameters :=
  Sum.elim (fun i => ghzCore i.1 i.2.1 i.2.2) (Sum.elim 1 (ghzRight positive))

private lemma amplitude_ghz (n : ℕ) (hn : 0 < n) (b : Bool) :
    amplitude n (ghzParameters b) = (ghz n hn b).val := by
  apply Subtype.ext
  change (fun w => eval (ghzParameters b) (parameterPolys n w)) = ghzAmplitude n _
  rw [parameter_eval]
  exact ghz_mps n _

private lemma gram_ghz (n : ℕ) (hn : 0 < n) (b : Bool) :
    gram n (ghzParameters b) = 1 := by
  have h (i : Fin 2) : (amplitude n (withRight (ghzParameters b) (Pi.single i 1))).val =
      ghzAmplitude n (Pi.single i 1) := by
    change (fun w => eval _ (parameterPolys n w)) = _
    rw [parameter_eval]
    exact ghz_mps n _
  ext i j
  change star (amplitude n (withRight (ghzParameters b) (Pi.single i 1))).val ⬝ᵥ
    (amplitude n (withRight (ghzParameters b) (Pi.single j 1))).val = _
  rw [h, h, ghz_dot hn]
  simp only [Pi.star_single, star_one, dotProduct_single, mul_one]
  fin_cases i <;> fin_cases j <;> simp

private lemma partner_ghz (n : ℕ) (hn : 0 < n) :
    partner n (ghzParameters true) = ghzParameters false := by
  unfold partner
  rw [gram_ghz n hn, one_mulVec]
  funext i
  rcases i with i | (i | i)
  · rfl
  · rfl
  · change perpendicular (star (ghzRight true)) i = ghzRight false i
    fin_cases i <;> simp [perpendicular, ghzRight, ghzWeight_conj]

private def complexEval (a : Cartesian) : CP →+* ℂ := eval (fun i => (a i : ℂ))

private def parameterVariables (i : parameterIndex) : CP := X (.inl i) + C Complex.I * X (.inr i)

private lemma variables_eval (a : Cartesian) (i : parameterIndex) :
    complexEval a (parameterVariables i) = complexParameters' a i := by
  simp [complexEval, parameterVariables, complexParameters']

private lemma cartesian_section (x : Parameters) : complexParameters' (realCoordinates x) = x := by
  funext i
  apply Complex.ext <;> simp [complexParameters', realCoordinates]

private def amplitudePoly (n : ℕ) (x : parameterIndex → CP) (w : Word n) : CP :=
  eval₂Hom C x (parameterPolys n w)

private lemma amplitudePoly_eval (n : ℕ) (a : Cartesian) (x : parameterIndex → CP) (w : Word n) :
    complexEval a (amplitudePoly n x w) = (amplitude n (complexEval a ∘ x)).val w := by
  rw [amplitudePoly, MvPolynomial.map_eval₂Hom]
  have h : (complexEval a).comp C = RingHom.id ℂ := by
    ext z
    exact eval_C _
  rw [h]
  exact eval₂_id _

private def conjugate (p : CP) : CP := map (starRingEnd ℂ) p

private lemma conjugate_eval (a : Cartesian) (p : CP) :
    complexEval a (conjugate p) = star (complexEval a p) := by
  have h := MvPolynomial.map_eval (starRingEnd ℂ) (fun i => (a i : ℂ)) p
  simpa [complexEval, conjugate, Function.comp_def] using h.symm

private lemma withRight_eval (a : Cartesian) (x : parameterIndex → CP) (r : Fin 2 → CP) :
    complexEval a ∘ withRight x r = withRight (complexEval a ∘ x) (complexEval a ∘ r) := by
  funext i
  rcases i with i | (i | i) <;> rfl

private def rightPoly (n : ℕ) (w : Word n) (i : Fin 2) : CP :=
  amplitudePoly n (withRight parameterVariables (Pi.single i 1)) w

private lemma rightPoly_eval (n : ℕ) (a : Cartesian) (w : Word n) (i : Fin 2) :
    complexEval a (rightPoly n w i) = rightMatrix n (complexParameters' a) w i := by
  rw [rightPoly, amplitudePoly_eval, withRight_eval]
  have h : (complexEval a ∘ parameterVariables) = complexParameters' a := funext (variables_eval a)
  have e : (complexEval a ∘ (Pi.single i 1 : Fin 2 → CP)) = Pi.single i 1 := by
    ext j
    simp only [Function.comp_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [h, e]
  rfl

private def partnerPoly (n : ℕ) : parameterIndex → CP :=
  withRight parameterVariables (perpendicular (fun i => conjugate
    (((Matrix.of fun (i j : Fin 2) => ∑ w, conjugate (rightPoly n w i) * rightPoly n w j) *ᵥ
      right parameterVariables) i)))

private lemma partnerPoly_eval (n : ℕ) (a : Cartesian) :
    complexEval a ∘ partnerPoly n = partner n (complexParameters' a) := by
  have hx : complexEval a ∘ parameterVariables = complexParameters' a :=
    funext (variables_eval a)
  rw [partnerPoly, withRight_eval, hx, partner]
  congr 1
  funext i
  fin_cases i <;>
    simp [perpendicular, conjugate_eval, mulVec, dotProduct, map_sum,
      right, variables_eval, rightPoly_eval, gram, mul_apply, conjTranspose_apply]

private def locusPoly (m : ℕ) (R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ)
    (x : parameterIndex → CP) : MvPolynomial ParamRealIndex ℝ :=
  let q : ObsIndex → CP := fun ij =>
    ∑ w : Word m, amplitudePoly (3 + m) x (Fin.append ij.1 w) *
      conjugate (amplitudePoly (3 + m) x (Fin.append ij.2 w))
  eval₂Hom C (Sum.elim (fun ij => realCoeff (q ij)) (fun ij => imagCoeff (q ij))) R

private lemma locusPoly_iff (m : ℕ) (R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ)
    (x : parameterIndex → CP) (a : Cartesian) :
    eval a (locusPoly m R x) ≠ 0 ↔
      amplitude (3 + m) (complexEval a ∘ x) ∈ actualPrincipalLocus m R := by
  change eval a (eval₂ C _ R) ≠ 0 ↔ eval _ R ≠ 0
  rw [← eval_assoc]
  suffices h : (eval a ∘ _) = realCoordinates
      (fun ij : ObsIndex => rawPrefix 3 m (amplitude (3 + m) (complexEval a ∘ x)).val ij.1 ij.2) by
    rw [h]
  funext i
  have e (ij : ObsIndex) :
      complexEval a (∑ w : Word m, amplitudePoly (3 + m) x (Fin.append ij.1 w) *
        conjugate (amplitudePoly (3 + m) x (Fin.append ij.2 w))) =
        rawPrefix 3 m (amplitude (3 + m) (complexEval a ∘ x)).val ij.1 ij.2 := by
    simp [map_sum, conjugate_eval, amplitudePoly_eval, rawPrefix, amplitudeColumns,
      mul_apply, conjTranspose_apply]
  cases i with
  | inl i => exact (coefficient_eval _ a).1.trans (congrArg Complex.re (e i))
  | inr i => exact (coefficient_eval _ a).2.trans (congrArg Complex.im (e i))

private lemma continuous_amplitude (n : ℕ) (x : parameterIndex → CP) :
    Continuous (fun a : Cartesian => amplitude n (complexEval a ∘ x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  change Continuous (fun a => (amplitude n (complexEval a ∘ x)).val w)
  simp_rw [← amplitudePoly_eval]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (continuous_apply i))

set_option maxHeartbeats 1200000 in
-- Elaborate the two polynomial substitutions and the determinant guard in Cartesian coordinates.
private lemma parameter_pair_dense (m : ℕ) (R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ)
    (hw : (actualPrincipalLocus m R).Nonempty) :
    Dense {a : Cartesian | amplitude (3 + m) (complexParameters' a) ∈ actualPrincipalLocus m R ∧
      amplitude (3 + m) (partner (3 + m) (complexParameters' a)) ∈ actualPrincipalLocus m R} := by
  let n := 3 + m
  let f := locusPoly m R parameterVariables
  let g := locusPoly m R (partnerPoly n)
  have hf (a : Cartesian) : eval a f ≠ 0 ↔ amplitude n (complexParameters' a) ∈
      actualPrincipalLocus m R := by
    have h : complexEval a ∘ parameterVariables = complexParameters' a :=
      funext (variables_eval a)
    simpa only [f, h] using locusPoly_iff m R parameterVariables a
  have hg (a : Cartesian) : eval a g ≠ 0 ↔ amplitude n (partner n (complexParameters' a)) ∈
      actualPrincipalLocus m R := by
    simpa only [g, partnerPoly_eval] using locusPoly_iff m R (partnerPoly n) a
  obtain ⟨ψ, hψ⟩ := hw
  have hx : ψ.val ∈ Set.range fun x : Parameters => (amplitude n x).val := by
    change ψ.val ∈ Set.range (fun x : Parameters => fun w => eval x (parameterPolys n w))
    rw [← parameter_image]
    exact ψ.property
  obtain ⟨x, hx⟩ := hx
  have hf₀ : eval (realCoordinates x) f ≠ 0 := by
    apply (hf _).mpr
    rw [cartesian_section, Subtype.ext hx]
    exact hψ
  have hK : Continuous (fun a : Cartesian => gram n (complexParameters' a)) := by
    have hF : Continuous (fun a : Cartesian => rightMatrix n (complexParameters' a)) := by
      apply continuous_matrix
      intro w j
      simp_rw [← rightPoly_eval]
      exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun i =>
        Complex.continuous_ofReal.comp (continuous_apply i))
    unfold gram
    fun_prop
  have ho : IsOpen {a : Cartesian | (gram n (complexParameters' a)).det ≠ 0} :=
    isOpen_ne_fun hK.matrix_det continuous_const
  have hne : ({a : Cartesian | (gram n (complexParameters' a)).det ≠ 0} :
      Set Cartesian).Nonempty := by
    refine ⟨realCoordinates (ghzParameters true), ?_⟩
    change (gram n (complexParameters' (realCoordinates _))).det ≠ 0
    rw [cartesian_section, gram_ghz n (by dsimp [n]; omega), det_one]
    exact one_ne_zero
  obtain ⟨a, hak, ha⟩ := (polynomial_nonzero_dense f _ hf₀).inter_open_nonempty _ ho hne
  obtain ⟨y, hy⟩ := fiber_surjective n (complexParameters' a) hak
  have hg₀ : eval (realCoordinates y) g ≠ 0 := by
    apply (hg _).mpr
    rw [cartesian_section, hy]
    exact (hf a).mp ha
  have hprod : f * g ≠ 0 := mul_ne_zero
    (fun h => hf₀ (by rw [h, map_zero])) (fun h => hg₀ (by rw [h, map_zero]))
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, eval a₀ (f * g) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext (by simpa only [map_zero] using h))
  simpa only [map_mul, mul_ne_zero_iff, hf, hg] using polynomial_nonzero_dense (f * g) a₀ ha₀


/-- Complete proper marginal data of a normalized amplitude. -/
def readout {n : ℕ} (ψ : Normalized n) : MarginalCoordinate n → ℝ :=
  measured (CStarMatrix.ofMatrix.symm (density ψ).val)

private lemma ghz_readout (n : ℕ) (hn : 0 < n) (b : Bool) :
    readout (ghz n hn b) = measured (CStarMatrix.ofMatrix.symm (darkDatum n).val) := by
  funext c
  unfold readout measured
  rw [(ghz_dark n hn).2 b _ c.1.1.property]

private lemma normalize_dot {n : ℕ} (x y : openBoundaryMPS n) (hx : x.val ≠ 0)
    (hy : y.val ≠ 0) (h : star x.val ⬝ᵥ y.val = 0) :
    star (normalize x hx).val.val ⬝ᵥ (normalize y hy).val.val = 0 := by
  change star ((_ : ℂ) • x.val) ⬝ᵥ ((_ : ℂ) • y.val) = 0
  rw [star_smul, dotProduct_smul, smul_dotProduct, h, smul_zero, smul_zero]

set_option maxHeartbeats 1000000 in
-- Elaborate the normalized coefficient readout over the dependent finite coordinate type.
/-- Orthogonal generic inputs can have data arbitrarily close to the fixed physical GHZ datum. -/
theorem orthogonal_near_dark (m : ℕ) (R : MvPolynomial (ObsIndex ⊕ ObsIndex) ℝ)
    (hw : (actualPrincipalLocus m R).Nonempty) (ε : ℝ) (hε : 0 < ε) :
    let σ := measured (CStarMatrix.ofMatrix.symm (darkDatum (3 + m)).val)
    ∃ ψ ∈ normalizedLocus m R, ∃ φ ∈ normalizedLocus m R,
      dist (readout ψ) σ < ε ∧ dist (readout φ) σ < ε ∧
      dist (readout ψ) (readout φ) < ε ∧
      star ψ.val.val ⬝ᵥ φ.val.val = 0 ∧ traceDistance (density ψ) (density φ) = 1 ∧
      ∀ estimate : DensityState (Word (3 + m)),
        1 / 2 ≤ max (traceDistance (density ψ) estimate) (traceDistance (density φ) estimate) := by
  let n := 3 + m
  have hn : 0 < n := by dsimp [n]; omega
  let A : Cartesian → openBoundaryMPS n := fun a => amplitude n (complexParameters' a)
  let B : Cartesian → openBoundaryMPS n := fun a => amplitude n (partner n (complexParameters' a))
  have hA : Continuous A := by
    have h : (fun a : Cartesian => complexEval a ∘ parameterVariables) = complexParameters' :=
      funext fun a => funext (variables_eval a)
    simpa only [A, congrFun h] using continuous_amplitude n parameterVariables
  have hB : Continuous B := by
    simpa only [B, partnerPoly_eval] using continuous_amplitude n (partnerPoly n)
  let s : Set Cartesian := {a | (A a).val ≠ 0 ∧ (B a).val ≠ 0}
  have hs : IsOpen s := (isOpen_ne_fun (continuous_subtype_val.comp hA) continuous_const).inter
    (isOpen_ne_fun (continuous_subtype_val.comp hB) continuous_const)
  let base := realCoordinates (ghzParameters true)
  have hA₀ : A base = (ghz n hn true).val := by
    unfold A base
    rw [cartesian_section]
    exact amplitude_ghz n hn true
  have hB₀ : B base = (ghz n hn false).val := by
    unfold B base
    rw [cartesian_section, partner_ghz n hn]
    exact amplitude_ghz n hn false
  have hbase : base ∈ s := by
    change (A base).val ≠ 0 ∧ (B base).val ≠ 0
    rw [hA₀, hB₀]
    exact ⟨nonzero_of_unit _, nonzero_of_unit _⟩
  let u : s → Normalized n := fun a => normalize (A a) a.property.1
  let v : s → Normalized n := fun a => normalize (B a) a.property.2
  have hsub : Continuous (Subtype.val : s → Cartesian) := continuous_subtype_val
  have hu : Continuous u :=
    continuous_normalize (fun a : s => A a.val) (hA.comp hsub) fun a => a.property.1
  have hv : Continuous v :=
    continuous_normalize (fun a : s => B a.val) (hB.comp hsub) fun a => a.property.2
  let σ := measured (CStarMatrix.ofMatrix.symm (darkDatum n).val)
  let O : Set s := (readout ∘ u) ⁻¹' Metric.ball σ (ε / 2) ∩
    (readout ∘ v) ⁻¹' Metric.ball σ (ε / 2)
  have hread : Continuous (readout (n := n)) := continuous_measured_density
  have hopen : IsOpen (Metric.ball σ (ε / 2)) := Metric.isOpen_ball
  have hO : IsOpen O := (hopen.preimage (hread.comp hu)).inter (hopen.preimage (hread.comp hv))
  have hO₀ : O.Nonempty := by
    refine ⟨⟨base, hbase⟩, ?_⟩
    have hu₀ : u ⟨base, hbase⟩ = ghz n hn true := by
      unfold u
      simp only [hA₀, normalize_fixed]
    have hv₀ : v ⟨base, hbase⟩ = ghz n hn false := by
      unfold v
      simp only [hB₀, normalize_fixed]
    change dist (readout (u _)) σ < ε / 2 ∧ dist (readout (v _)) σ < ε / 2
    rw [hu₀, hv₀, ghz_readout, ghz_readout, dist_self]
    exact ⟨half_pos hε, half_pos hε⟩
  have hd : Dense {a : s | A a ∈ actualPrincipalLocus m R ∧ B a ∈ actualPrincipalLocus m R} :=
    (parameter_pair_dense m R hw).preimage hs.isOpenMap_subtype_val
  obtain ⟨a, hao, ha⟩ := hd.inter_open_nonempty O hO hO₀
  have hdot := normalize_dot (A a) (B a) a.property.1 a.property.2 (partner_dot n _)
  have hunit := orthogonal_distance (u a) (v a) hdot
  have huε : dist (readout (u a)) σ < ε / 2 := hao.1
  have hvε : dist (readout (v a)) σ < ε / 2 := hao.2
  refine ⟨u a, normalize_mem m R _ _ ha.1, v a, normalize_mem m R _ _ ha.2,
    huε.trans (half_lt_self hε), hvε.trans (half_lt_self hε), ?_, hdot, hunit, ?_⟩
  · have h := dist_triangle_right (readout (u a)) (readout (v a)) σ
    linarith
  · intro estimate
    have h := traceDistance_triangle (density (u a)) estimate (density (v a))
    rw [hunit, traceDistance_symm estimate] at h
    linarith [le_max_left (traceDistance (density (u a)) estimate)
      (traceDistance (density (v a)) estimate),
      le_max_right (traceDistance (density (u a)) estimate)
        (traceDistance (density (v a)) estimate)]

end D5.S3.Quantum.TensorNetworks.OpenBoundaryMPSNoiseInstability
