/- GID: D5/S3/QuantumBounds/Designs/FixedStateFourObservableEquality
   generality: I
   mirror-B: D5/B/S3/QuantumBounds/Designs/FixedStateFourObservableEquality
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Maximizers of the fixed-state four-observable determinant ratio. -/

import D5.S3.QuantumBounds.Designs.FixedStateFourObservable

/-! Equality at a positive endpoint of the four-observable determinant range. -/

noncomputable section

open scoped InnerProductSpace NNReal
open Matrix LinearMap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.Designs.FixedStateFourObservable

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
open SkewBlock (Four skewCanonical)
open FixedStateWeightedCoordinates (LivePair diagonalState)
open FixedStateObservableGram (pairing covariance alternating densityMatrix)
open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition (DensityState)
open FourObservableCompression

variable {d : Type*} [Fintype d] [LinearOrder d]

private abbrev basis := EuclideanSpace.basisFun Four ℝ

/-- The sum of live pair planes indexed by a set, in the orthogonal covariance coordinates.
The diagonal component and the two coordinates of each excluded pair vanish. -/
def pairSum (p : d → ℝ) (s : Set (LivePair p)) : Submodule ℝ (Space p) where
  carrier := {x | x.fst = 0 ∧ ∀ i ∉ s, x.snd.fst i = 0 ∧ x.snd.snd i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by simp [hx, hy], fun i hi => by simp [(hx' i hi).1, (hx' i hi).2,
      (hy' i hi).1, (hy' i hi).2]⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨by simp [hx], fun i hi => by simp [(hx' i hi).1, (hx' i hi).2]⟩

/-- The real two-plane of one live pair. -/
def pairPlane (p : d → ℝ) (i : LivePair p) : Submodule ℝ (Space p) :=
  pairSum p {i}

private theorem mem_pairSum {p : d → ℝ} {s : Set (LivePair p)} {x : Space p} :
    x ∈ pairSum p s ↔ x.fst = 0 ∧ ∀ i ∉ s, x.snd.fst i = 0 ∧ x.snd.snd i = 0 := Iff.rfl

private theorem pairSum_mono (p : d → ℝ) {s t : Set (LivePair p)} (h : s ⊆ t) :
    pairSum p s ≤ pairSum p t := fun _ hx =>
  mem_pairSum.mpr ⟨(mem_pairSum.mp hx).1, fun i hi =>
    (mem_pairSum.mp hx).2 i (fun hs => hi (h hs))⟩

private theorem pairSum_eq_zero {p : d → ℝ} {x : Space p}
    (h₀ : x.fst = 0) (h : ∀ i, x.snd.fst i = 0 ∧ x.snd.snd i = 0) : x = 0 := by
  apply (spaceEquiv p).injective
  exact Prod.ext h₀ (Prod.ext (PiLp.ext fun i => (h i).1) (PiLp.ext fun i => (h i).2))

private theorem realDirection_mem (p : d → ℝ) (i : LivePair p) :
    realDirection p i ∈ pairPlane p i := by
  classical
  refine ⟨rfl, fun j hj => ⟨?_, rfl⟩⟩
  simpa [realDirection, EuclideanSpace.basisFun_apply, PiLp.single_apply, hj]

private theorem realDirection_at (p : d → ℝ) (i : LivePair p) :
    (realDirection p i).snd.fst i = 1 := by
  simp [realDirection, EuclideanSpace.basisFun_apply]

private theorem imagDirection_mem (p : d → ℝ) (i : LivePair p) :
    imagDirection p i ∈ pairPlane p i := by
  classical
  refine ⟨rfl, fun j hj => ⟨rfl, ?_⟩⟩
  simpa [imagDirection, EuclideanSpace.basisFun_apply, PiLp.single_apply, hj]

private theorem pairSum_eq_iSup (p : d → ℝ) (s : Set (LivePair p)) :
    pairSum p s = ⨆ i : s, pairPlane p i.1 := by
  classical
  let V := ⨆ i : s, pairPlane p i.1
  apply le_antisymm
  · intro x hx
    obtain ⟨hdiag, hout⟩ := mem_pairSum.mp hx
    let P := EuclideanSpace ℝ (LivePair p)
    let D := (FixedStateWeightedCoordinates.diagonalMean p).ker
    let re : P →ₗ[ℝ] Space p := (spaceEquiv p).symm.toLinearMap ∘ₗ
      LinearMap.inr ℝ D (P × P) ∘ₗ LinearMap.inl ℝ P P
    let im : P →ₗ[ℝ] Space p := (spaceEquiv p).symm.toLinearMap ∘ₗ
      LinearMap.inr ℝ D (P × P) ∘ₗ LinearMap.inr ℝ P P
    have hsplit : x = re x.snd.fst + im x.snd.snd := by
      apply (spaceEquiv p).injective
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change x.fst = 0 + 0
        simpa only [zero_add] using hdiag
      · change x.snd.fst = x.snd.fst + 0
        simp
      · change x.snd.snd = 0 + x.snd.snd
        simp
    let b := EuclideanSpace.basisFun (LivePair p) ℝ
    rw [hsplit, ← b.sum_repr x.snd.fst, ← b.sum_repr x.snd.snd, map_sum, map_sum]
    apply V.add_mem <;> apply V.sum_mem
    · intro i _
      rw [map_smul]
      change x.snd.fst i • realDirection p i ∈ V
      by_cases hi : i ∈ s
      · exact V.smul_mem _ (le_iSup (fun j : s => pairPlane p j.1) ⟨i, hi⟩
          (realDirection_mem p i))
      · rw [(hout i hi).1, zero_smul]
        exact V.zero_mem
    · intro i _
      rw [map_smul]
      change x.snd.snd i • imagDirection p i ∈ V
      by_cases hi : i ∈ s
      · exact V.smul_mem _ (le_iSup (fun j : s => pairPlane p j.1) ⟨i, hi⟩
          (imagDirection_mem p i))
      · rw [(hout i hi).2, zero_smul]
        exact V.zero_mem
  · exact iSup_le fun i => pairSum_mono p (Set.singleton_subset_iff.mpr i.2)

private theorem pairPlane_finrank_le (p : d → ℝ) (i : LivePair p) :
    Module.finrank ℝ (pairPlane p i) ≤ 2 := by
  let f : pairPlane p i →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x.1.snd.fst i, x.1.snd.snd i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := LinearMap.ker_eq_bot.mp (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hz : (x.1.snd.fst i, x.1.snd.snd i) = (0, 0) := LinearMap.mem_ker.mp hx
    have h := mem_pairSum.mp x.2
    apply Subtype.ext
    apply pairSum_eq_zero h.1
    intro j
    by_cases hj : j = i
    · subst j
      exact ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
    · exact h.2 j hj)
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hf

private theorem skew_sq_coordinates (p : d → ℝ) (x : Space p) (s : ℝ)
    (h : skewMap p (skewMap p x) = -(s ^ 2) • x) :
    (s ≠ 0 → x.fst = 0) ∧
      ∀ i, (pairSpeed p i : ℝ) ≠ s → 0 ≤ s →
        x.snd.fst i = 0 ∧ x.snd.snd i = 0 := by
  constructor
  · intro hs
    have he : (0 : (FixedStateWeightedCoordinates.diagonalMean p).ker) =
        -(s ^ 2) • x.fst := congrArg (fun y : Space p => y.fst) h
    exact (smul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hs))
  · intro i hi hs
    have hn : s ^ 2 - signedWeight p i ^ 2 ≠ 0 := by
      rw [← sq_abs (signedWeight p i), sub_ne_zero]
      exact fun he => hi ((sq_eq_sq₀ (abs_nonneg _) hs).mp he.symm)
    have hr : signedWeight p i * -(signedWeight p i * x.snd.fst i) =
        -(s ^ 2) * x.snd.fst i := congrArg (fun y : Space p => y.snd.fst i) h
    have hm : -(signedWeight p i * (signedWeight p i * x.snd.snd i)) =
        -(s ^ 2) * x.snd.snd i := congrArg (fun y : Space p => y.snd.snd i) h
    exact ⟨(mul_eq_zero.mp (show (s ^ 2 - signedWeight p i ^ 2) * x.snd.fst i = 0 by
      linear_combination hr)).resolve_left hn,
      (mul_eq_zero.mp (show (s ^ 2 - signedWeight p i ^ 2) * x.snd.snd i = 0 by
        linear_combination hm)).resolve_left hn⟩

private theorem basis_range_le {p : d → ℝ} (R : Frame (Space p))
    (V : Submodule ℝ (Space p)) (h : ∀ i, R (basis i) ∈ V) : R.toLinearMap.range ≤ V := by
  rintro _ ⟨x, rfl⟩
  change R x ∈ V
  rw [← basis.sum_repr x, map_sum]
  exact V.sum_mem fun i _ => by simpa only [map_smul] using V.smul_mem (basis.repr x i) (h i)

private abbrev blockSpeed (a b : ℝ) (i : Four) : ℝ :=
  Sum.elim (![a, b] : Fin 2 → ℝ) (![a, b] : Fin 2 → ℝ) i

private theorem square_action {p : d → ℝ} (R : Frame (Space p)) (a b : ℝ)
    (h : ∀ x : Coordinates, skewMap p (R x) = R ((skewCanonical a b).toEuclideanLin x))
    (i : Four) :
    skewMap p (skewMap p (R (basis i))) = -(blockSpeed a b i ^ 2) • R (basis i) := by
  rcases i with j | j
  · rw [h, canonical_action_left, map_smul, map_smul, h, canonical_action_right, map_smul,
      smul_smul]
    congr 1
    change _ = -((![a, b] : Fin 2 → ℝ) j ^ 2)
    ring
  · rw [h, canonical_action_right, map_smul, map_smul, h, canonical_action_left, map_smul,
      smul_smul]
    congr 1
    change _ = -((![a, b] : Fin 2 → ℝ) j ^ 2)
    ring

private theorem rest_speed {p : d → ℝ} (h : Nonempty (LivePair p)) (i : LivePair p)
    (hi : i ≠ firstPair p h) : pairSpeed p i ≤ secondSpeed p := by
  classical
  unfold secondSpeed
  rw [dite_eq_left h]
  exact Finset.le_sup (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)

private theorem live_nonempty {p : d → ℝ} (hb : 0 < secondSpeed p) : Nonempty (LivePair p) := by
  classical
  by_contra hn
  simp [secondSpeed, hn] at hb

private theorem range_rebase {p : d → ℝ} (Q : Frame (Space p)) (F : Frame Coordinates) :
    (Q.comp F).toLinearMap.range = Q.toLinearMap.range := by
  have hF : Function.Surjective F := LinearMap.injective_iff_surjective.mp F.injective
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨F y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hF y
    exact ⟨z, rfl⟩

private theorem range_finrank_ge {p : d → ℝ} (Q : Frame (Space p)) :
    4 ≤ Module.finrank ℝ (Space p) := by
  have h := LinearMap.finrank_le_finrank_of_injective Q.injective
  simpa [Coordinates, finrank_euclideanSpace, Four] using h

private theorem forward_spectral {p : d → ℝ} (hb : 0 < secondSpeed p)
    (ha : (secondSpeed p : ℝ) ≤ (firstSpeed p : ℝ))
    (Q R : Frame (Space p)) (hrange : R.toLinearMap.range = Q.toLinearMap.range)
    (hact : ∀ x : Coordinates, skewMap p (R x) =
      R ((skewCanonical (firstSpeed p) (secondSpeed p)).toEuclideanLin x)) :
    (∀ i, secondSpeed p < pairSpeed p i → pairPlane p i ≤ Q.toLinearMap.range) ∧
      Q.toLinearMap.range ≤ pairSum p {i | secondSpeed p ≤ pairSpeed p i} := by
  classical
  let a : ℝ := firstSpeed p
  let b : ℝ := secondSpeed p
  have hb' : 0 < b := hb
  have h := live_nonempty hb
  constructor
  · intro i hi
    have hi₀ : i = firstPair p h := by
      by_contra hn
      exact (not_le_of_gt hi) (rest_speed h i hn)
    have hai : a = (pairSpeed p i : ℝ) := by
      rw [hi₀]
      exact congrArg NNReal.toReal (exists_firstPair p h).choose_spec
    let v : Fin 2 → Space p := ![R (basis (Sum.inl 0)), R (basis (Sum.inr 0))]
    have hv (j : Fin 2) : v j ∈ pairPlane p i := by
      have hsq : skewMap p (skewMap p (v j)) = -(a ^ 2) • v j := by
        fin_cases j
        · exact square_action R a b hact (Sum.inl 0)
        · exact square_action R a b hact (Sum.inr 0)
      obtain ⟨hdiag, hpair⟩ := skew_sq_coordinates p (v j) a hsq
      refine ⟨hdiag (hb'.trans_le ha).ne', fun k hk => hpair k ?_ (hb'.le.trans ha)⟩
      rw [hai]
      exact ne_of_lt ((rest_speed h k (hi₀ ▸ hk)).trans_lt hi)
    have hon := orthonormal_iff_ite.mp (basis.orthonormal.comp_linearIsometry R)
    have hvon : Orthonormal ℝ v := by
      apply orthonormal_iff_ite.mpr
      intro j k
      fin_cases j <;> fin_cases k <;> exact hon _ _
    have heq : Submodule.span ℝ (Set.range v) = pairPlane p i := by
      apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨j, rfl⟩
        exact hv j
      · rw [finrank_span_eq_card hvon.linearIndependent, Fintype.card_fin]
        exact pairPlane_finrank_le p i
    rw [← hrange, ← heq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact ⟨basis (Sum.inl 0), rfl⟩
    · exact ⟨basis (Sum.inr 0), rfl⟩
  · rw [← hrange]
    apply basis_range_le
    intro i
    have hspeed : b ≤ blockSpeed a b i := by
      rcases i with i | i <;> fin_cases i
      · exact ha
      · exact le_rfl
      · exact ha
      · exact le_rfl
    obtain ⟨hdiag, hpair⟩ := skew_sq_coordinates p _ _ (square_action R a b hact i)
    exact ⟨hdiag (hb'.trans_le hspeed).ne', fun k hk =>
      hpair k (ne_of_lt ((lt_of_not_ge hk : (pairSpeed p k : ℝ) < b).trans_le hspeed))
        (hb'.le.trans hspeed)⟩

private theorem invariant_canonical_action {p : d → ℝ} (Q : Frame (Space p))
    (hInv : Submodule.map (skewMap p) Q.toLinearMap.range ≤ Q.toLinearMap.range)
    {a b : ℝ} {U : Matrix Four Four ℝ} (hU : Uᵀ * U = 1)
    (hC : compression (skewMap p) Q = U * skewCanonical a b * Uᵀ) :
    let R := Q.comp (orthogonalFrame U hU)
    ∀ x : Coordinates, skewMap p (R x) = R ((skewCanonical a b).toEuclideanLin x) := by
  dsimp only
  intro x
  let F := orthogonalFrame U hU
  change skewMap p (Q (F x)) = Q (F ((skewCanonical a b).toEuclideanLin x))
  rw [← compression_in_canonical_frame (skewMap p) Q hU hC]
  obtain ⟨y, hy⟩ := hInv (Submodule.mem_map_of_mem (show Q (F x) ∈ Q.toLinearMap.range from
    ⟨F x, rfl⟩))
  change Q y = skewMap p (Q (F x)) at hy
  rw [← hy]
  congr 1
  exact (DFunLike.congr_fun Q.adjoint_comp_self' y).symm

/-- At positive second speed the maximum occurs exactly on invariant four-planes
that contain every faster pair plane and are supported on pairs at or above the second speed. -/
theorem compression_spectral_maximum_iff (p : d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (hb : 0 < secondSpeed p) (Q : Frame (Space p)) :
    let V := Q.toLinearMap.range
    (compression (skewMap p) Q).det = (firstSpeed p : ℝ) ^ 2 * (secondSpeed p : ℝ) ^ 2 ↔
      Submodule.map (skewMap p) V ≤ V ∧
      (∀ i, secondSpeed p < pairSpeed p i → pairPlane p i ≤ V) ∧
      V ≤ ⨆ i : {i // secondSpeed p ≤ pairSpeed p i}, pairPlane p i.1 := by
  dsimp only
  have hsum : pairSum p {i | secondSpeed p ≤ pairSpeed p i} =
      ⨆ i : {i // secondSpeed p ≤ pairSpeed p i}, pairPlane p i.1 :=
    pairSum_eq_iSup p _
  rw [← hsum]
  let a : ℝ := firstSpeed p
  let b : ℝ := secondSpeed p
  let L := leadingPlanes p hp ht (range_finrank_ge Q)
  have hb' : 0 < b := hb
  constructor
  · intro hmax
    obtain ⟨U, hU, hact⟩ := (compression_maximum_iff L hb' Q).mp hmax
    let R := Q.comp (orthogonalFrame U hU)
    have hR : ∀ x : Coordinates, skewMap p (R x) = R ((skewCanonical a b).toEuclideanLin x) := hact
    have hrange := range_rebase Q (orthogonalFrame U hU)
    refine ⟨?_, forward_spectral hb L.ordered Q R hrange hR⟩
    rw [← hrange]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(skewCanonical a b).toEuclideanLin x, (hR x).symm⟩
  · rintro ⟨hInv, hfast, hslow⟩
    obtain ⟨M, m, U, hm, hmM, hMa, hmb, hU, hC, hd⟩ :=
      ordered_blocks (skewMap p) L.skew Q a b _ _ L.upper L.upper_perp
    let R := Q.comp (orthogonalFrame U hU)
    have hrange := range_rebase Q (orthogonalFrame U hU)
    have hR := invariant_canonical_action Q hInv hU hC
    have hm_eq : m = b := by
      apply le_antisymm hmb
      by_contra! hlt
      let x := R (basis (Sum.inl 1))
      have hx : x ∈ Q.toLinearMap.range := hrange ▸ (show x ∈ R.toLinearMap.range from
        ⟨basis (Sum.inl 1), rfl⟩)
      have hs := mem_pairSum.mp (hslow hx)
      have he := (skew_sq_coordinates p x m (square_action R M m hR (Sum.inl 1))).2
      have hz : x = 0 := pairSum_eq_zero hs.1 (fun i => by
        by_cases hi : secondSpeed p ≤ pairSpeed p i
        · exact he i (ne_of_gt (hlt.trans_le hi)) hm
        · exact hs.2 i hi)
      have hn : ‖x‖ = 1 := by simp [x]
      simp [hz] at hn
    have hM_eq : M = a := by
      apply le_antisymm hMa
      rcases eq_or_lt_of_le L.ordered with hab | hab
      · change b = a at hab
        simpa only [hm_eq, hab] using hmM
      · by_contra! hlt
        have h := live_nonempty hb
        let i := firstPair p h
        have hai : a = (pairSpeed p i : ℝ) :=
          congrArg NNReal.toReal (exists_firstPair p h).choose_spec
        have hi : secondSpeed p < pairSpeed p i := by
          change b < a at hab
          exact_mod_cast (hai ▸ hab)
        have hz : Q.toLinearMap.range ≤ pairSum p {j | j ≠ i} := by
          rw [← hrange]
          apply basis_range_le
          intro j
          have h₁ : m ≤ blockSpeed M m j := by
            rcases j with j | j <;> fin_cases j
            · exact hmM
            · exact le_rfl
            · exact hmM
            · exact le_rfl
          have h₂ : blockSpeed M m j ≤ M := by
            rcases j with j | j <;> fin_cases j
            · exact le_rfl
            · exact hmM
            · exact le_rfl
            · exact hmM
          obtain ⟨hdiag, hs⟩ := skew_sq_coordinates p _ _ (square_action R M m hR j)
          refine ⟨hdiag (by linarith), fun k hk => ?_⟩
          have hki : k = i := not_ne_iff.mp hk
          subst k
          exact hs i (ne_of_gt (hai ▸ h₂.trans_lt hlt)) (hm.trans h₁)
        have he := (mem_pairSum.mp (hz (hfast i hi (realDirection_mem p i)))).2 i (by simp)
        rw [realDirection_at] at he
        exact one_ne_zero he.1
    rw [hd, hM_eq, hm_eq]

/-- The covariance quotient plane of four Hermitian observables in a diagonal basis. -/
def observablePlane (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (A : Four → selfAdjoint.submodule ℝ (Matrix d d ℂ)) : Submodule ℝ (Space p) :=
  Submodule.span ℝ (Set.range (observableCoordinates p hp ht ∘ A))

private theorem diagonal_maximum_iff (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hb : 0 < secondSpeed p) (A : Four → selfAdjoint.submodule ℝ (Matrix d d ℂ))
    (hpos : (covariance (diagonalState p hp ht) (fun i => (A i).1)).PosDef) :
    let V := observablePlane p hp ht A
    (alternating (diagonalState p hp ht) (fun i => (A i).1)).det /
        (covariance (diagonalState p hp ht) (fun i => (A i).1)).det =
      (firstSpeed p : ℝ) ^ 2 * (secondSpeed p : ℝ) ^ 2 ↔
      Submodule.map (skewMap p) V ≤ V ∧
      (∀ i, secondSpeed p < pairSpeed p i → pairPlane p i ≤ V) ∧
      V ≤ ⨆ i : {i // secondSpeed p ≤ pairSpeed p i}, pairPlane p i.1 := by
  classical
  dsimp only
  let cols := observableCoordinates p hp ht ∘ A
  let M := basis.toBasis.constr ℝ cols
  have hM : ∀ i, M (basis i) = cols i := basis.toBasis.constr_basis ℝ cols
  have hG : covariance (diagonalState p hp ht) (fun i => (A i).1) =
      pullbackMatrix LinearMap.id M := by
    ext i j
    simpa only [covariance, pullbackMatrix_apply, LinearMap.id_apply, hM, cols, Function.comp_apply] using
      (pairing_orthogonal_coordinates p hp ht (A i) (A j)).1
  have hW : alternating (diagonalState p hp ht) (fun i => (A i).1) =
      pullbackMatrix (skewMap p) M := by
    ext i j
    simpa only [alternating, pullbackMatrix_apply, hM, cols, Function.comp_apply] using
      (pairing_orthogonal_coordinates p hp ht (A i) (A j)).2
  obtain ⟨Q, hQ, heq⟩ := whiten_pullback (skewMap p) M (hG ▸ hpos)
  have hspan : M.range = observablePlane p hp ht A := by
    change M.range = Submodule.span ℝ (Set.range cols)
    rw [← funext hM, ← Function.comp_def M basis, Set.range_comp, Submodule.span_image]
    change M.range = Submodule.map M (Submodule.span ℝ (Set.range ⇑basis.toBasis))
    rw [basis.toBasis.span_eq, Submodule.map_top]
  rw [hG, hW, heq, ← hspan, ← hQ]
  exact compression_spectral_maximum_iff p hp ht hb Q

/-- An eigenbasis chosen for the state gives the positive-endpoint equality criterion
simultaneously for every admissible Hermitian quadruple. -/
theorem fixed_state_maximum_iff (ρ : DensityState d) :
    ∃ (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
      (U : Matrix.unitaryGroup d ℂ),
      let φ := (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U).symm
      densityMatrix (diagonalState p hp ht) = φ (densityMatrix ρ) ∧
      ∀ (hb : 0 < secondSpeed p) (A : Four → Matrix d d ℂ)
        (hA : ∀ i, (A i).IsHermitian) (_ : (covariance ρ A).PosDef),
        let B : Four → selfAdjoint.submodule ℝ (Matrix d d ℂ) := fun i =>
          ⟨φ (A i), isHermitian_iff_isSelfAdjoint.mp (by
            rw [isHermitian_iff_isSelfAdjoint]
            change star (φ (A i)) = φ (A i)
            rw [← map_star]
            exact congrArg φ (isHermitian_iff_isSelfAdjoint.mp (hA i)))⟩
        let V := observablePlane p hp ht B
        (alternating ρ A).det / (covariance ρ A).det =
            (firstSpeed p : ℝ) ^ 2 * (secondSpeed p : ℝ) ^ 2 ↔
          Submodule.map (skewMap p) V ≤ V ∧
          (∀ i, secondSpeed p < pairSpeed p i → pairPlane p i ≤ V) ∧
          V ≤ ⨆ i : {i // secondSpeed p ≤ pairSpeed p i}, pairPlane p i.1 := by
  obtain ⟨p, hp, ht, U, hstate, hherm, hpair, _⟩ :=
    FixedStateWeightedCoordinates.eigenbasis_transport ρ
  refine ⟨p, hp, ht, U, hstate, ?_⟩
  dsimp only
  intro hb A hA hpos
  let φ := (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U).symm
  let B : Four → selfAdjoint.submodule ℝ (Matrix d d ℂ) := fun i =>
    ⟨φ (A i), isHermitian_iff_isSelfAdjoint.mp ((hherm (A i)).mpr (hA i))⟩
  have hG : covariance (diagonalState p hp ht) (fun i => (B i).1) = covariance ρ A :=
    Matrix.ext fun i j => congrArg Complex.re (hpair (A i) (A j))
  have hW : alternating (diagonalState p hp ht) (fun i => (B i).1) = alternating ρ A :=
    Matrix.ext fun i j => congrArg Complex.im (hpair (A i) (A j))
  have h := diagonal_maximum_iff p hp ht hb B (hG.symm ▸ hpos)
  dsimp only at h
  rwa [hG, hW] at h

end D5.S3.QuantumBounds.Designs.FixedStateFourObservable
