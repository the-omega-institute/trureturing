/- GID: D5/S3/HilbertOperators/ComplementaryRecordCodes
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/ComplementaryRecordCodes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complementary extremal weak-null sequences give orthogonal closed infinite codes with exact common heralded recovery. -/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.HilbertOperators.ComplementaryRecordCodes

open Filter Topology Set Submodule
open scoped InnerProductSpace ENNReal

variable {H G K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A positive amplitude can be recovered by a contraction exactly when the
output norm has the corresponding uniform lower frame bound. -/
private theorem heralded_inverse_iff_aux [CompleteSpace H] [CompleteSpace G]
    (A : H →L[ℂ] G) (p : ℝ) (hp : 0 < p) :
    (∃ D : G →L[ℂ] H, ‖D‖ ≤ 1 ∧ ∀ x, D (A x) = (Real.sqrt p : ℂ) • x) ↔
      ∀ x, p * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 := by
  have hp' := Real.sqrt_pos.2 hp
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  constructor
  · rintro ⟨D, hD, hDA⟩ x
    have h : ‖D (A x)‖ ≤ ‖A x‖ := (D.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hD (norm_nonneg (A x)))
    rw [hDA, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp'] at h
    calc
      _ = (Real.sqrt p * ‖x‖) ^ 2 := by rw [mul_pow, hs]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h 2
  · intro hb
    have hbound (x : H) : Real.sqrt p * ‖x‖ ≤ ‖A x‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow, hs]
      exact hb x
    let c : NNReal := ⟨(Real.sqrt p)⁻¹, by positivity⟩
    have hanti : AntilipschitzWith c A := by
      rw [antilipschitzWith_iff_le_mul_dist]
      intro x y
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      change ‖x-y‖ ≤ (Real.sqrt p)⁻¹ * ‖A (x-y)‖
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hp').mpr (by simpa [mul_comm] using hbound (x-y))
    have hc := hanti.isClosed_range A.uniformContinuous
    have hi := hanti.injective
    let L := A.equivRange hi hc
    have : CompleteSpace A.range := IsClosed.completeSpace_coe (hs := hc)
    let D : G →L[ℂ] H := (Real.sqrt p : ℂ) •
      (L.symm.toContinuousLinearMap.comp A.range.orthogonalProjectionOnto)
    refine ⟨D, ?_, ?_⟩
    · apply D.opNorm_le_bound zero_le_one
      intro y
      let z := A.range.orthogonalProjectionOnto y
      have he : A (L.symm z) = (z:G) := by
        have h := L.apply_symm_apply z
        apply_fun Subtype.val at h
        exact h
      change ‖(Real.sqrt p : ℂ) • L.symm z‖ ≤ 1 * ‖y‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp', one_mul]
      exact (hbound (L.symm z)).trans (by rw [he]; exact A.range.norm_orthogonalProjectionOnto_apply_le y)
    · intro x
      change (Real.sqrt p : ℂ) • L.symm (A.range.orthogonalProjectionOnto (A x)) = (Real.sqrt p : ℂ) • x
      rw [show A.range.orthogonalProjectionOnto (A x) = L x by
        exact A.range.orthogonalProjectionOnto_mem_subspace_eq_self (L x)]
      rw [L.symm_apply_apply]


private theorem exists_small_orthogonal (T : H →L[ℂ] G) (u : ℕ → H)
    (unit : ∀ i, ‖u i‖ = 1)
    (weak : ∀ x : H, Tendsto (fun i => ⟪x, u i⟫_ℂ) atTop (𝓝 0))
    (small : Tendsto (fun i => ‖T (u i)‖) atTop (𝓝 0))
    {n : ℕ} (b : Fin n → H) (hb : Orthonormal ℂ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : H, ‖x‖ = 1 ∧ (∀ i, ⟪b i, x⟫_ℂ = 0) ∧ ‖T x‖ ≤ ε := by
  let projection : ℕ → H := fun k => ∑ i, ⟪b i,u k⟫_ℂ • b i
  have hproj : Tendsto projection atTop (𝓝 0) := by
    have h := tendsto_finsetSum (s := (Finset.univ : Finset (Fin n)))
      (f := fun i k => ⟪b i, u k⟫_ℂ • b i) (a := fun _ => (0 : H))
      (fun i _ => by simpa using (weak (b i)).smul (show Tendsto (fun _ : ℕ => b i) atTop (𝓝 (b i)) from tendsto_const_nhds))
    simpa [projection] using h
  let δ := min (1/2 : ℝ) (ε/(4*(‖T‖+1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp (by simpa using hproj.norm :
    Tendsto (fun k => ‖projection k‖) atTop (𝓝 0))).2 δ hδ).and
      ((tendsto_order.mp small).2 (ε/4) (by positivity)) |>.exists
  let x := u k - projection k
  have hx1 : (1/2 : ℝ) ≤ ‖x‖ := by
    have h := norm_sub_norm_le (u k) (projection k)
    rw [unit k] at h
    have hp := hk.1.trans_le (min_le_left _ _)
    change 1 - ‖projection k‖ ≤ ‖x‖ at h
    linarith
  have hxpos : 0 < ‖x‖ := by linarith
  have hTx : ‖T x‖ ≤ ε/2 := by
    change ‖T (u k - projection k)‖ ≤ ε/2
    rw [map_sub]
    have h1 := norm_sub_le (T (u k)) (T (projection k))
    have h2 := T.le_opNorm (projection k)
    have hp := hk.1.trans_le (min_le_right _ _)
    have h3 := mul_le_mul_of_nonneg_left hp.le (norm_nonneg T)
    have h4 : ‖T‖ * (ε/(4*(‖T‖+1))) ≤ ε/4 := by
      have ht : 0 < ‖T‖+1 := by positivity
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (show 0 < 4*(‖T‖+1) by positivity)).mpr
      nlinarith
    linarith [hk.2]
  let y : H := ((‖x‖ : ℂ)⁻¹) • x
  refine ⟨y, ?_, ?_, ?_⟩
  · dsimp [y]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
    exact inv_mul_cancel₀ hxpos.ne'
  · intro i
    change ⟪b i, ((‖x‖ : ℂ)⁻¹) • x⟫_ℂ = 0
    rw [inner_smul_right]
    have hx : ⟪b i,x⟫_ℂ = 0 := by
      change ⟪b i, u k - projection k⟫_ℂ = 0
      rw [inner_sub_right]
      dsimp [projection]
      rw [hb.inner_right_fintype]
      exact sub_self _
    rw [hx, mul_zero]
  · change ‖T (((‖x‖ : ℂ)⁻¹) • x)‖ ≤ ε
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos,
      inv_mul_eq_div]
    apply (div_le_iff₀ hxpos).mpr
    nlinarith


-- A single recursively selected family makes the two subsequent code
-- subspaces exactly orthogonal, including vectors selected at later stages.
private theorem exists_joint_family (good : ℕ → H → Prop)
    (select : ∀ n (b : Fin n → H), Orthonormal ℂ b →
      ∃ x : H, ‖x‖ = 1 ∧ (∀ i, ⟪b i,x⟫_ℂ = 0) ∧ good n x) :
    ∃ w : ℕ → H, Orthonormal ℂ w ∧ ∀ n, good n (w n) := by
  classical
  let next : (n : ℕ) → (Fin n → H) → H := fun n b =>
    if hb : Orthonormal ℂ b then Classical.choose (select n b hb) else 0
  let w : ℕ → H := fun n => Nat.strongRecOn n
    (fun n prev => next n (fun i => prev i i.isLt))
  have hw (n : ℕ) : w n = next n (fun i => w i) := by
    dsimp only [w]
    rw [Nat.strongRecOn_eq]
  have allGood : ∀ n, ‖w n‖ = 1 ∧ (∀ i < n, ⟪w i,w n⟫_ℂ = 0) ∧ good n (w n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hb : Orthonormal ℂ (fun i : Fin n => w i) := by
        constructor
        · intro i
          exact (ih i i.isLt).1
        · intro i j hij
          have hneq : i.val ≠ j.val := fun he => hij (Fin.ext he)
          by_cases h : i.val < j.val
          · exact (ih j j.isLt).2.1 i h
          · have hj : j.val < i.val := by omega
            rw [← inner_conj_symm]
            rw [(ih i i.isLt).2.1 j hj]
            simp
      have h := Classical.choose_spec (select n (fun i => w i) hb)
      have hn : w n = Classical.choose (select n (fun i => w i) hb) := by
        rw [hw]
        exact dite_eq_left hb
      rw [hn]
      refine ⟨h.1, ?_, h.2.2⟩
      intro i hi
      exact h.2.1 ⟨i,hi⟩
  refine ⟨w, ⟨fun n => (allGood n).1, ?_⟩, fun n => (allGood n).2.2⟩
  intro i j hij
  by_cases h : i<j
  · exact (allGood j).2.1 i h
  · have hj : j < i := by omega
    rw [← inner_conj_symm, (allGood i).2.1 j hj]
    simp

private theorem closed_span_small (T : H →L[ℂ] G) (v : ℕ → H)
    (hv : Orthonormal ℂ v) {ε : ℝ} (hε : 0 ≤ ε)
    (hleak : ∀ n, ‖T (v n)‖ ≤ ε / 2 / 2^n) :
    ∀ x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure,
      ‖T x‖ ≤ ε * ‖x‖ := by
  have hclosed : IsClosed {x : H | ‖T x‖ ≤ ε * ‖x‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  rw [show (∀ x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure,
      ‖T x‖ ≤ ε * ‖x‖) =
      ((↑(Submodule.span ℂ (Set.range v)).topologicalClosure : Set H) ⊆
        {x : H | ‖T x‖ ≤ ε * ‖x‖}) from rfl,
      Submodule.topologicalClosure_coe, hclosed.closure_subset_iff]
  intro x hx
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hcoef (i : ℕ) : ‖a i‖ ≤ ‖x‖ := by
    have h := hv.inner_right_finsupp a i
    rw [Finsupp.linearCombination_apply,ha] at h
    rw [← h]
    simpa [hv.norm_eq_one] using norm_inner_le_norm (v i) x
  change ‖T x‖ ≤ ε * ‖x‖
  conv_lhs => rw [← ha]
  change ‖T (∑ i ∈ a.support, a i • v i)‖ ≤ _
  rw [map_sum]
  simp only [map_smul]
  calc
    _ ≤ ∑ i ∈ a.support, ‖a i • T (v i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ a.support, ‖x‖ * (ε / 2 / 2^i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact mul_le_mul (hcoef i) (hleak i) (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖x‖ * ε := by
      rw [← Finset.mul_sum]
      gcongr
      have hh := (summable_geometric_two' ε).sum_le_tsum a.support
        (fun _ _ => by positivity)
      rw [tsum_geometric_two'] at hh
      exact hh
    _ = _ := mul_comm _ _


private theorem closed_spans_orthogonal (u v : ℕ → H)
    (h : ∀ i j, ⟪v j,u i⟫_ℂ = 0) :
    (Submodule.span ℂ (range u)).topologicalClosure ≤
      (Submodule.span ℂ (range v)).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change u i ∈ (Submodule.span ℂ (range v))ᗮ
  rw [Submodule.mem_orthogonal]
  intro x hx
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  rw [← ha]
  change ⟪∑ j ∈ a.support, a j • v j, u i⟫_ℂ = 0
  simp [sum_inner, inner_smul_left, h]

private theorem closed_span_has_family (v : ℕ → H) (hv : Orthonormal ℂ v) :
    ∃ b : ℕ → (Submodule.span ℂ (range v)).topologicalClosure, Orthonormal ℂ b := by
  let b : ℕ → (Submodule.span ℂ (range v)).topologicalClosure := fun i =>
    ⟨v i, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self i))⟩
  refine ⟨b, ?_⟩
  exact ((Submodule.subtypeₗᵢ (Submodule.span ℂ (range v)).topologicalClosure).orthonormal_comp_iff).mp
    (show Orthonormal ℂ ((Submodule.subtypeₗᵢ (Submodule.span ℂ (range v)).topologicalClosure) ∘ b) from hv)

private theorem complementary_codes_aux [CompleteSpace H] [CompleteSpace G] [CompleteSpace K]
    (V : H →L[ℂ] G) (O : H →L[ℂ] K)
    (balance : ∀ x, ‖V x‖^2 + ‖O x‖^2 = ‖x‖^2)
    (u v : ℕ → H)
    (hu : ∀ n, ‖u n‖=1) (hv : ∀ n, ‖v n‖=1)
    (hwu : ∀ x, Tendsto (fun i => ⟪x,u i⟫_ℂ) atTop (𝓝 0))
    (hwv : ∀ x, Tendsto (fun i => ⟪x,v i⟫_ℂ) atTop (𝓝 0))
    (hVu : Tendsto (fun i => ‖V (u i)‖) atTop (𝓝 0))
    (hOv : Tendsto (fun i => ‖O (v i)‖) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    ∃ C₀ C₁ : Submodule ℂ H,
      IsClosed (C₀ : Set H) ∧ IsClosed (C₁ : Set H) ∧ C₀ ≤ C₁ᗮ ∧
      (∃ e₀ : ℕ → C₀, Orthonormal ℂ e₀) ∧
      (∃ e₁ : ℕ → C₁, Orthonormal ℂ e₁) ∧
      (∀ x ∈ C₀, ‖V x‖ ≤ ε*‖x‖) ∧
      (∀ x ∈ C₁, ‖O x‖ ≤ ε*‖x‖) ∧
      (∃ D₀ : K →L[ℂ] C₀, ‖D₀‖ ≤ 1 ∧
        ∀ x : C₀, D₀ (O x) = (Real.sqrt (1-ε^2) : ℂ) • x) ∧
      (∃ D₁ : G →L[ℂ] C₁, ‖D₁‖ ≤ 1 ∧
        ∀ x : C₁, D₁ (V x) = (Real.sqrt (1-ε^2) : ℂ) • x) := by
  let budget (n : ℕ) := ε/2/2^(n/2)
  let good (n : ℕ) (x : H) :=
    if n % 2 = 0 then ‖V x‖ ≤ budget n else ‖O x‖ ≤ budget n
  have hselect n (b : Fin n → H) (hb : Orthonormal ℂ b) :
      ∃ x : H, ‖x‖=1 ∧ (∀ i, ⟪b i,x⟫_ℂ=0) ∧ good n x := by
    have hp : 0 < budget n := by dsimp [budget]; positivity
    by_cases hn : n % 2 = 0
    · simpa [good, hn] using exists_small_orthogonal V u hu hwu hVu b hb hp
    · simpa [good, hn] using exists_small_orthogonal O v hv hwv hOv b hb hp
  obtain ⟨w,hw,hgood⟩ := exists_joint_family good hselect
  let u₀ (n : ℕ) := w (2*n)
  let u₁ (n : ℕ) := w (2*n+1)
  have hu₀ : Orthonormal ℂ u₀ := hw.comp (fun n : ℕ => 2*n) (by intro a b h; change 2*a=2*b at h; omega)
  have hu₁ : Orthonormal ℂ u₁ := hw.comp (fun n : ℕ => 2*n+1) (by intro a b h; change 2*a+1=2*b+1 at h; omega)
  have hl₀ n : ‖V (u₀ n)‖ ≤ ε/2/2^n := by
    have h := hgood (2*n)
    have hm : (2*n)%2=0 := by omega
    have hd : (2*n)/2=n := by omega
    simpa [good,budget,hm,hd,u₀] using h
  have hl₁ n : ‖O (u₁ n)‖ ≤ ε/2/2^n := by
    have h := hgood (2*n+1)
    have hm : (2*n+1)%2 ≠ 0 := by omega
    have hd : (2*n+1)/2=n := by omega
    simpa [good,budget,hm,hd,u₁] using h
  let C₀ := (Submodule.span ℂ (range u₀)).topologicalClosure
  let C₁ := (Submodule.span ℂ (range u₁)).topologicalClosure
  have hc₀ : IsClosed (C₀ : Set H) := Submodule.isClosed_topologicalClosure _
  have hc₁ : IsClosed (C₁ : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace C₀ := IsClosed.completeSpace_coe (hs := hc₀)
  have : CompleteSpace C₁ := IsClosed.completeSpace_coe (hs := hc₁)
  have hortho : C₀ ≤ C₁ᗮ := closed_spans_orthogonal u₀ u₁
    (fun i j => hw.inner_eq_zero (show 2*j+1 ≠ 2*i from by omega))
  have h₀ : ∀ x ∈ C₀, ‖V x‖ ≤ ε*‖x‖ := closed_span_small V u₀ hu₀ he.le hl₀
  have h₁ : ∀ x ∈ C₁, ‖O x‖ ≤ ε*‖x‖ := closed_span_small O u₁ hu₁ he.le hl₁
  have hp : 0 < 1-ε^2 := by nlinarith
  refine ⟨C₀,C₁,hc₀,hc₁,hortho,closed_span_has_family u₀ hu₀,
    closed_span_has_family u₁ hu₁,h₀,h₁,?_,?_⟩
  · have hb (x : C₀) : (1-ε^2)*‖x‖^2 ≤ ‖(O.comp C₀.subtypeL) x‖^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (h₀ x x.property) 2
      have hh := balance (x:H)
      change (1-ε^2)*‖(x:H)‖^2 ≤ ‖O (x:H)‖^2
      rw [mul_pow] at h
      linarith
    exact (heralded_inverse_iff_aux (O.comp C₀.subtypeL) (1-ε^2) hp).mpr hb
  · have hb (x : C₁) : (1-ε^2)*‖x‖^2 ≤ ‖(V.comp C₁.subtypeL) x‖^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (h₁ x x.property) 2
      have hh := balance (x:H)
      change (1-ε^2)*‖(x:H)‖^2 ≤ ‖V (x:H)‖^2
      rw [mul_pow] at h
      linarith
    exact (heralded_inverse_iff_aux (V.comp C₁.subtypeL) (1-ε^2) hp).mpr hb


universe u

/-- A coherent single-output filter on complete code and output spaces. -/
public structure InverseProblem where
  H : Type u
  G : Type u
  [addH : NormedAddCommGroup H]
  [addG : NormedAddCommGroup G]
  [innerH : InnerProductSpace ℂ H]
  [innerG : InnerProductSpace ℂ G]
  [completeH : CompleteSpace H]
  [completeG : CompleteSpace G]
  A : H →L[ℂ] G

attribute [instance] InverseProblem.addH InverseProblem.addG InverseProblem.innerH
  InverseProblem.innerG InverseProblem.completeH InverseProblem.completeG

/-- Squared norm arriving in the receiving Hilbert space. -/
@[expose] public noncomputable def arrival (p : InverseProblem.{u}) (x : p.H) : ℝ := ‖p.A x‖^2

/-- Exact single-filter recovery is feasible at a positive probability precisely
when every input has at least that uniform arrival probability. -/
public theorem heralded_inverse_iff :
    ∀ p : InverseProblem.{u},
      let observe := arrival p
      ∀ q : ℝ, 0 < q →
      ((∃ D : p.G →L[ℂ] p.H, ‖D‖ ≤ 1 ∧ ∀ x, D (p.A x) = (Real.sqrt q : ℂ) • x) ↔
        ∀ x, q * ‖x‖ ^ 2 ≤ observe x) := by
  intro p observe q hq
  exact heralded_inverse_iff_aux p.A q hq

/-- A complementary pair of linear receiving maps and two extreme input sequences. -/
public structure Problem where
  H : Type u
  G : Type u
  K : Type u
  [addH : NormedAddCommGroup H]
  [addG : NormedAddCommGroup G]
  [addK : NormedAddCommGroup K]
  [innerH : InnerProductSpace ℂ H]
  [innerG : InnerProductSpace ℂ G]
  [innerK : InnerProductSpace ℂ K]
  [completeH : CompleteSpace H]
  [completeG : CompleteSpace G]
  [completeK : CompleteSpace K]
  V : H →L[ℂ] G
  O : H →L[ℂ] K
  u : ℕ → H
  v : ℕ → H

attribute [instance] Problem.addH Problem.addG Problem.addK Problem.innerH
  Problem.innerG Problem.innerK Problem.completeH Problem.completeG Problem.completeK

/-- The guaranteed coherent success amplitude on the selected full code. -/
@[expose] public noncomputable def successAmplitude (_ : Problem.{u}) (ε : ℝ) : ℝ := Real.sqrt (1-ε^2)

/-- Exact split norm and opposite weakly null unit inputs. -/
public structure ExtremalInputs (p : Problem.{u}) : Prop where
  balance : ∀ x, ‖p.V x‖^2 + ‖p.O x‖^2 = ‖x‖^2
  unitU : ∀ n, ‖p.u n‖=1
  unitV : ∀ n, ‖p.v n‖=1
  weakU : ∀ x, Tendsto (fun i => ⟪x,p.u i⟫_ℂ) atTop (𝓝 0)
  weakV : ∀ x, Tendsto (fun i => ⟪x,p.v i⟫_ℂ) atTop (𝓝 0)
  smallV : Tendsto (fun i => ‖p.V (p.u i)‖) atTop (𝓝 0)
  smallO : Tendsto (fun i => ‖p.O (p.v i)‖) atTop (𝓝 0)

/-- The two code spaces, their uniform opposite leakage and bounded decoders. -/
public structure CodePair (p : Problem.{u}) (ε : ℝ) where
  C₀ : Submodule ℂ p.H
  C₁ : Submodule ℂ p.H
  closed₀ : IsClosed (C₀ : Set p.H)
  closed₁ : IsClosed (C₁ : Set p.H)
  orthogonal : C₀ ≤ C₁ᗮ
  e₀ : ℕ → C₀
  e₁ : ℕ → C₁
  orthonormal₀ : Orthonormal ℂ e₀
  orthonormal₁ : Orthonormal ℂ e₁
  leak₀ : ∀ x ∈ C₀, ‖p.V x‖ ≤ ε * ‖x‖
  leak₁ : ∀ x ∈ C₁, ‖p.O x‖ ≤ ε * ‖x‖
  D₀ : p.K →L[ℂ] C₀
  D₁ : p.G →L[ℂ] C₁
  contract₀ : ‖D₀‖ ≤ 1
  contract₁ : ‖D₁‖ ≤ 1

/-- Complementary weakly null extreme sequences generate two mutually
orthogonal closed code spaces with infinite orthonormal families, uniform
opposite leakage, and exact one-filter recovery on every logical vector. -/
public theorem complementary_codes :
    ∀ p : Problem.{u},
      let observe := successAmplitude p
      ExtremalInputs p →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : CodePair p ε,
        (∀ x : C.C₀, C.D₀ (p.O x) = (observe ε : ℂ) • x) ∧
        (∀ x : C.C₁, C.D₁ (p.V x) = (observe ε : ℂ) • x) := by
  intro p observe h ε he he1
  obtain ⟨C₀,C₁,hc₀,hc₁,horth,⟨e₀,he₀⟩,⟨e₁,he₁⟩,hl₀,hl₁,
      ⟨D₀,hD₀,hr₀⟩,⟨D₁,hD₁,hr₁⟩⟩ :=
    complementary_codes_aux p.V p.O h.balance p.u p.v h.unitU h.unitV
      h.weakU h.weakV h.smallV h.smallO he he1
  exact ⟨⟨C₀,C₁,hc₀,hc₁,horth,e₀,e₁,he₀,he₁,hl₀,hl₁,D₀,D₁,hD₀,hD₁⟩, hr₀, hr₁⟩

end D5.S3.HilbertOperators.ComplementaryRecordCodes
