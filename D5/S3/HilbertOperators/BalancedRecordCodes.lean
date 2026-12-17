/- GID: D5/S3/HilbertOperators/BalancedRecordCodes
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/BalancedRecordCodes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every intermediate complementary split fraction admits an infinite-dimensional closed code with exact optimal recovery. -/

module

public import D5.S3.HilbertOperators.ComplementaryRecordCodes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.HilbertOperators.BalancedRecordCodes

open D5.S3.HilbertOperators.ComplementaryRecordCodes
open Filter Topology
open scoped InnerProductSpace ENNReal

universe u

-- An infinite orthonormal family cannot be injected linearly into
-- a finite list of scalar constraints.
private theorem unit_in_kernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Submodule ℂ H) (e : ℕ → C) (he : Orthonormal ℂ e)
    {I : Type*} [Fintype I] (row : I → C →ₗ[ℂ] ℂ) :
    ∃ x : C, ‖x‖ = 1 ∧ ∀ i, row i x = 0 := by
  let F := LinearMap.pi row
  have hnon : ¬ Function.Injective F := by
    intro hinj
    have hli := he.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hinj)
    have hf : Finite ℕ := hli.finite
    exact not_finite ℕ
  obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hnon
  let x := a-b
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let y := ((‖x‖ : ℂ)⁻¹) • x
  refine ⟨y, ?_, ?_⟩
  · rw [show y = ((‖x‖ : ℂ)⁻¹) • x from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact inv_mul_cancel₀ hpos.ne'
  · intro i
    have hx : F x = 0 := by
      change F (a-b) = 0
      rw [map_sub, hab, sub_self]
    have hy : F y = 0 := by
      change F (((‖x‖ : ℂ)⁻¹) • x) = 0
      rw [map_smul,hx,smul_zero]
    exact congrFun hy i

private noncomputable def constraints (p : Problem.{u}) (C : Submodule ℂ p.H)
    {n : ℕ} (b : Fin n → p.H) : Sum (Fin n) (Fin n) → C →ₗ[ℂ] ℂ
  | .inl i => ((innerSL ℂ (b i)).toLinearMap).comp C.subtype
  | .inr i => ((innerSL ℂ (p.V (b i))).toLinearMap).comp
      (p.V.toLinearMap.comp C.subtype)

private theorem choose_balanced (p : Problem.{u}) (h : ExtremalInputs p)
    {ε q : ℝ} (C : CodePair p ε) (_he : 0 < ε)
    (hqlo : ε^2 < q) (hqhi : q < 1-ε^2)
    {n : ℕ} (b : Fin n → p.H) :
    ∃ z : p.H, ‖z‖=1 ∧ ‖p.V z‖^2=q ∧
      ∀ i, ⟪b i,z⟫_ℂ=0 ∧ ⟪p.V (b i),p.V z⟫_ℂ=0 := by
  obtain ⟨a₀,ha₀,has⟩ := unit_in_kernel C.C₀ C.e₀ C.orthonormal₀ (constraints p C.C₀ b)
  let a : p.H := a₀
  have ha : ‖a‖=1 := ha₀
  let highRow : Option (Sum (Fin n) (Fin n)) → C.C₁ →ₗ[ℂ] ℂ := fun i =>
    match i with
    | none => ((innerSL ℂ (p.V a)).toLinearMap).comp
        (p.V.toLinearMap.comp C.C₁.subtype)
    | some j => constraints p C.C₁ b j
  obtain ⟨v₀,hv₀,hvs⟩ := unit_in_kernel C.C₁ C.e₁ C.orthonormal₁ highRow
  let v : p.H := v₀
  have hv : ‖v‖=1 := hv₀
  have hiav : ⟪a,v⟫_ℂ=0 := by
    have hh := C.orthogonal a₀.property
    exact (Submodule.mem_orthogonal' _ _).mp hh v v₀.property
  have hVav : ⟪p.V a,p.V v⟫_ℂ=0 := hvs none
  let low := ‖p.V a‖^2
  let high := ‖p.V v‖^2
  have hlo : low < q := by
    have hle := C.leak₀ a a₀.property
    rw [ha,mul_one] at hle
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_lt hqlo
  have hhi : q < high := by
    have hle := C.leak₁ v v₀.property
    rw [hv,mul_one] at hle
    have hs := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hb := h.balance v
    rw [hv] at hb
    dsimp only [high]
    linarith
  have hd : 0 < high-low := by linarith
  let θ := (q-low)/(high-low)
  have ht : 0 < θ := div_pos (by linarith) hd
  have ht1 : θ < 1 := (div_lt_one hd).mpr (by linarith)
  have hθ : θ*(high-low)=q-low := by
    dsimp [θ]
    exact div_mul_cancel₀ _ hd.ne'
  let ca : ℂ := Real.sqrt (1-θ)
  let cv : ℂ := Real.sqrt θ
  have hca : ‖ca‖^2=1-θ := by
    dsimp [ca]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
  have hcv : ‖cv‖^2=θ := by
    dsimp [cv]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ht.le]
  let z := ca • a + cv • v
  refine ⟨z, ?_, ?_, ?_⟩
  · have horth : ⟪ca • a,cv • v⟫_ℂ=0 := by
      simp [inner_smul_left,inner_smul_right,hiav]
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [← pow_two] at hs
    change ‖z‖^2 = ‖ca • a‖^2 + ‖cv • v‖^2 at hs
    rw [norm_smul,norm_smul,ha,hv,mul_one,mul_one,hca,hcv] at hs
    nlinarith [norm_nonneg z]
  · have horth : ⟪ca • p.V a,cv • p.V v⟫_ℂ=0 := by
      simp [inner_smul_left,inner_smul_right,hVav]
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    simp only [← pow_two] at hs
    simp only [norm_smul,mul_pow,hca,hcv] at hs
    change ‖p.V z‖^2=q
    dsimp only [z]
    rw [map_add,map_smul,map_smul,hs]
    change (1-θ)*low+θ*high=q
    nlinarith
  · intro i
    have ha' : ⟪b i,a⟫_ℂ=0 := has (.inl i)
    have hv' : ⟪b i,v⟫_ℂ=0 := hvs (some (.inl i))
    have haV' : ⟪p.V (b i),p.V a⟫_ℂ=0 := has (.inr i)
    have hvV' : ⟪p.V (b i),p.V v⟫_ℂ=0 := hvs (some (.inr i))
    dsimp [z]
    simp [map_add,map_smul,inner_add_right,inner_smul_right,ha',hv',haV',hvV']


private theorem exact_span
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (V : H →L[ℂ] G) (w : ℕ → H) (hw : Orthonormal ℂ w)
    {q : ℝ} (hq : 0 < q) (hn : ∀ i, ‖V (w i)‖^2=q)
    (ho : Pairwise (fun i j => ⟪V (w i),V (w j)⟫_ℂ=0)) :
    ∀ x ∈ (Submodule.span ℂ (Set.range w)).topologicalClosure,
      ‖V x‖^2=q*‖x‖^2 := by
  have hspos := Real.sqrt_pos.2 hq
  let v (n : ℕ) := ((Real.sqrt q : ℂ)⁻¹) • V (w n)
  have hv : Orthonormal ℂ v := by
    constructor
    · intro i
      have hh : ‖V (w i)‖ = Real.sqrt q := by
        rw [← hn i, Real.sqrt_sq (norm_nonneg _)]
      dsimp [v]
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hspos,hh]
      exact inv_mul_cancel₀ hspos.ne'
    · intro i j hij
      dsimp [v]
      simp [inner_smul_left,inner_smul_right,ho hij]
  have hin (i : ℕ) : V (w i) = (Real.sqrt q : ℂ) • v i := by
    change V (w i)=(Real.sqrt q : ℂ) • (((Real.sqrt q : ℂ)⁻¹) • V (w i))
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hspos.ne'),one_smul]
  have hclosed : IsClosed {x : H | ‖V x‖^2=q*‖x‖^2} := by
    exact isClosed_eq (V.continuous.norm.pow _) (continuous_const.mul (continuous_norm.pow _))
  rw [show (∀ x ∈ (Submodule.span ℂ (Set.range w)).topologicalClosure,
    ‖V x‖^2=q*‖x‖^2) =
    ((↑(Submodule.span ℂ (Set.range w)).topologicalClosure : Set H) ⊆
      {x : H | ‖V x‖^2=q*‖x‖^2}) from rfl,
    Submodule.topologicalClosure_coe,hclosed.closure_subset_iff]
  intro x hx
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let y := ∑ i ∈ a.support, a i • v i
  have he : ⟪y,y⟫_ℂ=⟪x,x⟫_ℂ := by
    have hh := hw.inner_sum (fun i=>a i) (fun i=>a i) a.support
    change ⟪a.sum (fun i a => a • w i),a.sum (fun i a => a • w i)⟫_ℂ = _ at hh
    rw [ha] at hh
    exact (hv.inner_sum (fun i=>a i) (fun i=>a i) a.support).trans hh.symm
  have he' : ‖y‖^2=‖x‖^2 := by
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
    exact_mod_cast he
  have hV : V x=(Real.sqrt q : ℂ) • y := by
    rw [← ha]
    change V (∑ i ∈ a.support, a i • w i) = _
    simp only [map_sum,map_smul,hin]
    dsimp [y]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm]
  change ‖V x‖^2=q*‖x‖^2
  rw [hV,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hspos,mul_pow,
    Real.sq_sqrt hq.le,he']

private theorem normalized_isometry
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (A : H →L[ℂ] G) {q : ℝ} (hq : 0 < q)
    (hnorm : ∀ x, ‖A x‖^2=q*‖x‖^2) :
    ∃ I : H →ₗᵢ[ℂ] G, ∀ x, A x=(Real.sqrt q : ℂ) • I x := by
  have hspos := Real.sqrt_pos.2 hq
  let a : ℂ := Real.sqrt q
  let I : H →ₗᵢ[ℂ] G := {
    toLinearMap := a⁻¹ • A.toLinearMap
    norm_map' := by
      intro x
      change ‖a⁻¹ • A x‖ = ‖x‖
      have hA : ‖A x‖ = Real.sqrt q * ‖x‖ := by
        have hn := hnorm x
        have hs : (Real.sqrt q * ‖x‖)^2 = q*‖x‖^2 := by
          rw [mul_pow,Real.sq_sqrt hq.le]
        nlinarith [norm_nonneg (A x),mul_nonneg hspos.le (norm_nonneg x)]
      rw [norm_smul,norm_inv,show ‖a‖=Real.sqrt q by
        dsimp [a]; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hspos],
        hA,← mul_assoc,inv_mul_cancel₀ hspos.ne',one_mul] }
  refine ⟨I,?_⟩
  intro x
  change A x=a • (a⁻¹ • A x)
  rw [smul_smul,mul_inv_cancel₀ (by dsimp [a]; exact_mod_cast hspos.ne'),one_smul]

private theorem exact_code_aux (p : Problem.{u}) (h : ExtremalInputs p) {q : ℝ}
    (hq : 0 < q) (hq1 : q < 1) :
    ∃ C : Submodule ℂ p.H, IsClosed (C : Set p.H) ∧
      (∃ e : ℕ → C, Orthonormal ℂ e) ∧
      (∀ x ∈ C, ‖p.V x‖^2=q*‖x‖^2) ∧
      (∀ x ∈ C, ‖p.O x‖^2=(1-q)*‖x‖^2) := by
  let ε := min q (1-q)/2
  have he : 0 < ε := by dsimp [ε]; exact div_pos (lt_min hq (by linarith)) (by norm_num)
  have helo : ε ≤ q/2 := by
    dsimp [ε]; gcongr; exact min_le_left _ _
  have hehi : ε ≤ (1-q)/2 := by
    dsimp [ε]; gcongr; exact min_le_right _ _
  have he1 : ε < 1 := by linarith
  have heq : ε^2 < q := by nlinarith
  have heq1 : q < 1-ε^2 := by nlinarith
  obtain ⟨C,_,_⟩ := complementary_codes p h ε he he1
  classical
  let next : (n : ℕ) → (Fin n → p.H) → p.H := fun n b =>
    Classical.choose (choose_balanced p h C he heq heq1 b)
  let w : ℕ → p.H := fun n => Nat.strongRecOn n
    (fun n prev => next n (fun i => prev i i.isLt))
  have hw (n : ℕ) : w n=next n (fun i => w i) := by
    dsimp only [w]
    rw [Nat.strongRecOn_eq]
  have hall (n : ℕ) : ‖w n‖=1 ∧ ‖p.V (w n)‖^2=q ∧
      ∀ i < n, ⟪w i,w n⟫_ℂ=0 ∧ ⟪p.V (w i),p.V (w n)⟫_ℂ=0 := by
    have hh := Classical.choose_spec (choose_balanced p h C he heq heq1 (fun i : Fin n => w i))
    rw [hw]
    refine ⟨hh.1,hh.2.1,?_⟩
    intro i hi
    exact hh.2.2 ⟨i,hi⟩
  have horth : Orthonormal ℂ w := by
    refine ⟨fun i => (hall i).1,?_⟩
    intro i j hij
    by_cases hlt : i<j
    · exact ((hall j).2.2 i hlt).1
    · have hgt : j < i := by omega
      rw [← inner_conj_symm,((hall i).2.2 j hgt).1]
      simp
  have hVorth : Pairwise (fun i j => ⟪p.V (w i),p.V (w j)⟫_ℂ=0) := by
    intro i j hij
    by_cases hlt : i<j
    · exact ((hall j).2.2 i hlt).2
    · have hgt : j < i := by omega
      rw [← inner_conj_symm,((hall i).2.2 j hgt).2]
      simp
  let K := (Submodule.span ℂ (Set.range w)).topologicalClosure
  let e : ℕ → K := fun i => ⟨w i, Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self i))⟩
  have he' : Orthonormal ℂ e := (K.subtypeₗᵢ.orthonormal_comp_iff).mp
    (show Orthonormal ℂ (K.subtypeₗᵢ ∘ e) from horth)
  have hV : ∀ x ∈ K, ‖p.V x‖^2=q*‖x‖^2 :=
    exact_span p.V w horth hq (fun i => (hall i).2.1) hVorth
  refine ⟨K,Submodule.isClosed_topologicalClosure _,⟨e,he'⟩,hV,?_⟩
  intro x hx
  linarith [h.balance x,hV x hx]


-- Recover and bound every other exact probability using the previously
-- frozen coherent single-filter criterion and a nonzero code vector.
private theorem optimal_decoder
    {H G : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A : H →L[ℂ] G) {q : ℝ} (hq : 0 < q)
    (x₀ : H) (hx₀ : ‖x₀‖=1)
    (hnorm : ∀ x, ‖A x‖^2=q*‖x‖^2) :
    (∃ D : G →L[ℂ] H, ‖D‖≤1 ∧ ∀ x, D (A x)=(Real.sqrt q : ℂ) • x) ∧
    (∀ r : ℝ, 0<r → (∃ D : G →L[ℂ] H, ‖D‖≤1 ∧
      ∀ x, D (A x)=(Real.sqrt r : ℂ) • x) → r≤q) := by
  let P : InverseProblem.{u} := { H := H, G := G, A := A }
  refine ⟨(heralded_inverse_iff P q hq).mpr (fun x => (hnorm x).ge),?_⟩
  intro r hr hrec
  have hl := (heralded_inverse_iff P r hr).mp hrec x₀
  change r*‖x₀‖^2≤‖A x₀‖^2 at hl
  rw [hnorm x₀,hx₀] at hl
  simpa using hl

/-- A closed code with exact split norm and normalized receiving isometries,
together with the two optimal coherent filters. -/
public structure BalancedCode (p : Problem.{u}) (q : ℝ) where
  space : Submodule ℂ p.H
  closed : IsClosed (space : Set p.H)
  e : ℕ → space
  orthonormal : Orthonormal ℂ e
  bulkNorm : ∀ x : space, ‖p.V x‖^2=q*‖x‖^2
  recordNorm : ∀ x : space, ‖p.O x‖^2=(1-q)*‖x‖^2
  bulkIsometry : space →ₗᵢ[ℂ] p.G
  recordIsometry : space →ₗᵢ[ℂ] p.K
  bulkDecoder : p.G →L[ℂ] space
  recordDecoder : p.K →L[ℂ] space
  bulkContract : ‖bulkDecoder‖≤1
  recordContract : ‖recordDecoder‖≤1
  bulkOptimal : ∀ r : ℝ, 0<r →
    (∃ D : p.G →L[ℂ] space, ‖D‖≤1 ∧ ∀ x : space,
      D (p.V x)=(Real.sqrt r : ℂ) • x) → r≤q
  recordOptimal : ∀ r : ℝ, 0<r →
    (∃ D : p.K →L[ℂ] space, ‖D‖≤1 ∧ ∀ x : space,
      D (p.O x)=(Real.sqrt r : ℂ) • x) → r≤1-q

/-- The amplitude at a prescribed split probability. -/
@[expose] public noncomputable def splitAmplitude (_ : Problem.{u}) (q : ℝ) : ℝ := Real.sqrt q

/-- Every strictly intermediate split fraction is realized exactly on a
closed infinite-dimensional code. Its two normalized outputs are isometries
and both constant-probability coherent recovery filters attain optimality. -/
public theorem balanced_record_code :
    ∀ p : Problem.{u},
      let observe := splitAmplitude p
      ExtremalInputs p → ∀ q : ℝ, 0<q → q<1 →
      ∃ C : BalancedCode p q,
        (∀ x : C.space, p.V x=(observe q : ℂ) • C.bulkIsometry x) ∧
        (∀ x : C.space, p.O x=(observe (1-q) : ℂ) • C.recordIsometry x) ∧
        (∀ x : C.space, C.bulkDecoder (p.V x)=(observe q : ℂ) • x) ∧
        (∀ x : C.space, C.recordDecoder (p.O x)=(observe (1-q) : ℂ) • x) := by
  intro p observe h q hq hq1
  obtain ⟨C,hC,⟨e,he⟩,hV,hO⟩ := exact_code_aux p h hq hq1
  have : CompleteSpace C := IsClosed.completeSpace_coe (hs := hC)
  have hq' : 0<1-q := by linarith
  have hv (x : C) : ‖(p.V.comp C.subtypeL) x‖^2=q*‖x‖^2 := hV x x.property
  have ho (x : C) : ‖(p.O.comp C.subtypeL) x‖^2=(1-q)*‖x‖^2 := hO x x.property
  obtain ⟨IV,hIV⟩ := normalized_isometry (p.V.comp C.subtypeL) hq hv
  obtain ⟨IO,hIO⟩ := normalized_isometry (p.O.comp C.subtypeL) hq' ho
  obtain ⟨⟨DV,hDV,hrecV⟩,optV⟩ :=
    optimal_decoder (p.V.comp C.subtypeL) hq (e 0) (he.1 0) hv
  obtain ⟨⟨DO,hDO,hrecO⟩,optO⟩ :=
    optimal_decoder (p.O.comp C.subtypeL) hq' (e 0) (he.1 0) ho
  exact ⟨⟨C,hC,e,he,hv,ho,IV,IO,DV,DO,hDV,hDO,optV,optO⟩,hIV,hIO,hrecV,hrecO⟩

end D5.S3.HilbertOperators.BalancedRecordCodes
