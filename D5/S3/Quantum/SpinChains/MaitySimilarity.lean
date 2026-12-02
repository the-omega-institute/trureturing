/- GID: D5/S3/Quantum/SpinChains/MaitySimilarity
   generality: I
   mirror-B: D5/B/S3/Quantum/SpinChains/MaitySimilarity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A fixed on-site similarity gives an irreducible bond star algebra on every open chain. -/

import D5.S3.Quantum.SpinChains.MaitySimilarityLocal
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The adjacent-pair embedding of the two-site witness into open spin-1 chains. -/

open Matrix
open scoped Matrix Kronecker BigOperators

namespace D5.S3.Quantum.SpinChains.MaitySimilarity

abbrev Word (L : ℕ) := Fin L → Site
abbrev ChainMatrix (L : ℕ) := Matrix (Word L) (Word L) ℂ

private def splitWord {L : ℕ} (i j : Fin L) (hij : i ≠ j) :
    Word L ≃ (Site × Site) × ({k : Fin L // k ≠ i ∧ k ≠ j} → Site) where
  toFun x := ((x i, x j), fun k => x k)
  invFun x k := if hi : k = i then x.1.1 else if hj : k = j then x.1.2 else x.2 ⟨k, hi, hj⟩
  left_inv x := by
    funext k
    by_cases hi : k = i
    · subst k
      simp
    · by_cases hj : k = j
      · subst k
        simp [hij.symm]
      · simp [hi, hj]
  right_inv x := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp [hij.symm]
    · funext k
      simp [k.prop.1, k.prop.2]

private def splitBond {L : ℕ} (i j : Fin L) (hij : i ≠ j) :
    Word L ≃ Bond × ({k : Fin L // k ≠ i ∧ k ≠ j} → Site) :=
  (splitWord i j hij).trans (Equiv.prodCongr finProdFinEquiv (Equiv.refl _))

private noncomputable def pairEmbedding {L : ℕ} (i j : Fin L) (hij : i ≠ j) :
    M ℂ →⋆ₐ[ℂ] ChainMatrix L where
  toFun B := reindex (splitBond i j hij).symm (splitBond i j hij).symm (B ⊗ₖ 1)
  map_one' := by
    change reindexAlgEquiv ℂ ℂ _ (_ ⊗ₖ _) = _
    rw [one_kronecker_one, map_one]
  map_mul' B C := by
    let e := reindexAlgEquiv ℂ ℂ (splitBond i j hij).symm
    change e ((B * C) ⊗ₖ 1) = e (B ⊗ₖ 1) * e (C ⊗ₖ 1)
    rw [← map_mul, ← mul_kronecker_mul, one_mul]
  map_add' B C := by
    let e := reindexAlgEquiv ℂ ℂ (splitBond i j hij).symm
    change e ((B + C) ⊗ₖ 1) = e (B ⊗ₖ 1) + e (C ⊗ₖ 1)
    rw [add_kronecker, map_add]
  map_zero' := by
    let e := reindexAlgEquiv ℂ ℂ (splitBond i j hij).symm
    change e (0 ⊗ₖ 1) = _
    rw [zero_kronecker, map_zero]
  commutes' z := by
    let e := reindexAlgEquiv ℂ ℂ (splitBond i j hij).symm
    change e ((algebraMap ℂ (M ℂ) z) ⊗ₖ 1) = _
    rw [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one, map_smul,
      map_one, Algebra.algebraMap_eq_smul_one]
  map_star' B := by
    change reindex _ _ (Bᴴ ⊗ₖ 1) = (reindex _ _ (B ⊗ₖ 1))ᴴ
    rw [conjTranspose_reindex, conjTranspose_kronecker, conjTranspose_one]

noncomputable def wordTensor {ι : Type} [Fintype ι] (A : ι → Matrix Site Site ℂ) :
    Matrix (ι → Site) (ι → Site) ℂ :=
  Matrix.of fun x y => ∏ k, A k (x k) (y k)

private theorem wordTensor_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : ι → Matrix Site Site ℂ) :
    wordTensor A * wordTensor B = wordTensor (fun i => A i * B i) := by
  ext x y
  simp only [mul_apply, wordTensor, of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem wordTensor_one {ι : Type} [Fintype ι] :
    wordTensor (fun _ : ι => (1 : Matrix Site Site ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [wordTensor]
  · obtain ⟨k, hk⟩ : ∃ k : ι, x k ≠ y k := by
      simpa only [not_forall] using (mt funext h)
    rw [one_apply, ite_eq_right h]
    change (∏ j, (1 : Matrix Site Site ℂ) (x j) (y j)) = 0
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [one_apply, hk])

private noncomputable def onSite {L : ℕ} (i : Fin L) (A : Matrix Site Site ℂ) : ChainMatrix L :=
  wordTensor (Function.update (fun _ => 1) i A)

private theorem onSite_apply {L : ℕ} (i : Fin L) (A : Matrix Site Site ℂ) (x y : Word L) :
    onSite i A x y =
      if ∀ k, k ≠ i → x k = y k then A (x i) (y i) else 0 := by
  classical
  change (∏ k, Function.update (fun _ : Fin L => (1 : Matrix Site Site ℂ)) i A k (x k) (y k)) = _
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [ite_eq_left h, ← Fintype.prod_ite_eq' i (fun k => A (x k) (y k))]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk, h k hk]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨k, hki, hk⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Function.update_of_ne hki, one_apply, hk])

private theorem pair_left {L : ℕ} (i j : Fin L) (hij : i ≠ j) (A : Matrix Site Site ℂ) :
    pairEmbedding i j hij (tensor A 1) = onSite i A := by
  classical
  ext x y
  rw [onSite_apply]
  change tensor A 1 (finProdFinEquiv (x i, x j)) (finProdFinEquiv (y i, y j)) *
      (1 : Matrix ({k : Fin L // k ≠ i ∧ k ≠ j} → Site)
        ({k : Fin L // k ≠ i ∧ k ≠ j} → Site) ℂ)
        (fun k => x k) (fun k => y k) = _
  simp only [tensor, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kronecker_apply]
  have heq : (∀ k, k ≠ i → x k = y k) ↔
      x j = y j ∧ (fun k : {k : Fin L // k ≠ i ∧ k ≠ j} => x k) = (fun k : {k : Fin L // k ≠ i ∧ k ≠ j} => y k) := by
    constructor
    · intro hh
      exact ⟨hh j hij.symm, funext fun k => hh k k.prop.1⟩
    · rintro ⟨hj, hr⟩ k hki
      by_cases hkj : k = j
      · exact hkj ▸ hj
      · exact congrFun hr ⟨k, hki, hkj⟩
  by_cases hj : x j = y j <;>
    by_cases hr : (fun k : {k : Fin L // k ≠ i ∧ k ≠ j} => x k) = (fun k : {k : Fin L // k ≠ i ∧ k ≠ j} => y k) <;>
    simp [one_apply, heq, hj, hr]

private theorem pair_right {L : ℕ} (i j : Fin L) (hij : i ≠ j) (A : Matrix Site Site ℂ) :
    pairEmbedding i j hij (tensor 1 A) = onSite j A := by
  classical
  ext x y
  rw [onSite_apply]
  change tensor 1 A (finProdFinEquiv (x i, x j)) (finProdFinEquiv (y i, y j)) *
      (1 : Matrix ({k : Fin L // k ≠ i ∧ k ≠ j} → Site)
        ({k : Fin L // k ≠ i ∧ k ≠ j} → Site) ℂ)
        (fun k => x k) (fun k => y k) = _
  simp only [tensor, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kronecker_apply]
  have heq : (∀ k, k ≠ j → x k = y k) ↔
      x i = y i ∧ (fun k : {k : Fin L // k ≠ i ∧ k ≠ j} => x k) = (fun k : {k : Fin L // k ≠ i ∧ k ≠ j} => y k) := by
    constructor
    · intro hh
      exact ⟨hh i hij, funext fun k => hh k k.prop.2⟩
    · rintro ⟨hi, hr⟩ k hkj
      by_cases hki : k = i
      · exact hki ▸ hi
      · exact congrFun hr ⟨k, hki, hkj⟩
  by_cases hi : x i = y i <;>
    by_cases hr : (fun k : {k : Fin L // k ≠ i ∧ k ≠ j} => x k) = (fun k : {k : Fin L // k ≠ i ∧ k ≠ j} => y k) <;>
    simp [one_apply, heq, hi, hr]

/-- An edge of the open chain, oriented toward increasing site index. -/
abbrev Edge (L : ℕ) := {p : Fin L × Fin L // p.1.val + 1 = p.2.val}

private theorem edge_ne {L : ℕ} (e : Edge L) : e.val.1 ≠ e.val.2 := by
  have he := e.prop
  intro heq
  rw [heq] at he
  omega

private theorem touches_edge {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    ∃ e : Edge L, i = e.val.1 ∨ i = e.val.2 := by
  by_cases hi : i.val + 1 < L
  · exact ⟨⟨(i, ⟨i.val + 1, hi⟩), rfl⟩, Or.inl rfl⟩
  · let j : Fin L := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 = i.val := by
      have hh := i.isLt
      dsimp [j]
      omega
    exact ⟨⟨(j, i), hj⟩, Or.inr rfl⟩

noncomputable def chainBond {L : ℕ} (B : M ℂ) (e : Edge L) : ChainMatrix L :=
  pairEmbedding e.val.1 e.val.2 (edge_ne e) B

noncomputable def chainAlgebra (L : ℕ) (B : M ℂ) : StarSubalgebra ℂ (ChainMatrix L) :=
  StarAlgebra.adjoin ℂ (Set.range (chainBond B))

private theorem bond_embedding_mem {L : ℕ} (B C : M ℂ) (e : Edge L)
    (hC : C ∈ bondAlgebra B) : chainBond C e ∈ chainAlgebra L B := by
  let f := pairEmbedding e.val.1 e.val.2 (edge_ne e)
  have hh : f C ∈ StarSubalgebra.map f (bondAlgebra B) := ⟨C, hC, rfl⟩
  change f C ∈ StarSubalgebra.map f (StarAlgebra.adjoin ℂ {B}) at hh
  rw [StarAlgHom.map_adjoin] at hh
  apply StarAlgebra.adjoin_mono (R := ℂ) _ hh
  rintro _ ⟨D, hD, rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp hD
  exact ⟨e, rfl⟩

private theorem onSite_mem {L : ℕ} (hL : 2 ≤ L) (i : Fin L) (A : Matrix Site Site ℂ) :
    onSite i A ∈ chainAlgebra L transformed := by
  obtain ⟨e, hie | hie⟩ := touches_edge hL i
  · rw [hie, ← pair_left _ e.val.2 (edge_ne e)]
    apply bond_embedding_mem transformed (tensor A 1) e
    rw [transformed_bond_algebra]
    trivial
  · rw [hie, ← pair_right e.val.1 _ (edge_ne e)]
    apply bond_embedding_mem transformed (tensor 1 A) e
    rw [transformed_bond_algebra]
    trivial

private theorem wordTensor_mem_of_onSite {L : ℕ}
    (S : StarSubalgebra ℂ (ChainMatrix L)) (A : Fin L → Matrix Site Site ℂ)
    (hA : ∀ i, onSite i (A i) ∈ S) : wordTensor A ∈ S := by
  have hprod (s : Finset (Fin L)) :
      wordTensor (fun k => if k ∈ s then A k else 1) ∈ S := by
    induction s using Finset.induction_on with
    | empty =>
        rw [show (fun k : Fin L => if k ∈ (∅ : Finset (Fin L)) then A k else 1) =
          (fun _ => 1) by simp, wordTensor_one]
        exact one_mem _
    | @insert i s hi ih =>
        have hm := S.mul_mem (hA i) ih
        rw [onSite, wordTensor_mul] at hm
        have hupdate :
            (fun k => Function.update (fun _ : Fin L => 1) i (A i) k *
              (if k ∈ s then A k else 1)) = (fun k => if k ∈ insert i s then A k else 1) := by
          funext k
          by_cases hk : k = i
          · subst k
            simp [hi]
          · simp [hk]
        rw [hupdate] at hm
        exact hm
  simpa using hprod Finset.univ

private theorem wordTensor_single {L : ℕ} (x y : Word L) :
    wordTensor (fun i => Matrix.single (x i) (y i) 1) = Matrix.single x y 1 := by
  ext a b
  by_cases h : x = a ∧ y = b
  · obtain ⟨rfl, rfl⟩ := h
    simp [wordTensor]
  · simp only [single_apply, h, ite_false]
    obtain ⟨k, hk⟩ : ∃ k, ¬(x k = a k ∧ y k = b k) := by
      by_contra! hh
      exact h ⟨funext fun k => (hh k).1, funext fun k => (hh k).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Every open chain of length at least two has a full transformed bond star algebra. -/
private theorem transformed_chain_algebra {L : ℕ} (hL : 2 ≤ L) :
    chainAlgebra L transformed = ⊤ := by
  apply top_unique
  intro B _
  rw [matrix_eq_sum_single B]
  apply sum_mem
  intro x _
  apply sum_mem
  intro y _
  have hs : Matrix.single x y (B x y) = B x y • Matrix.single x y (1 : ℂ) := by
    ext a b
    by_cases h : x = a ∧ y = b <;> simp [Matrix.smul_apply, h]
  rw [hs]
  apply (chainAlgebra L transformed).smul_mem
  rw [← wordTensor_single]
  exact wordTensor_mem_of_onSite _ _ (fun i => onSite_mem hL i _)

private abbrev Remaining {L : ℕ} (i j : Fin L) := {k : Fin L // k ≠ i ∧ k ≠ j}

private theorem prod_split {L : ℕ} (i j : Fin L) (hij : i ≠ j) (f : Fin L → ℂ) :
    (∏ k, f k) = f i * f j * ∏ k : Remaining i j, f k := by
  have hj : j ∈ (Finset.univ : Finset (Fin L)).erase i := by simp [hij.symm]
  have hsub : ∀ k, k ∈ ((Finset.univ : Finset (Fin L)).erase i).erase j ↔
      k ≠ i ∧ k ≠ j := by simp [and_comm]
  calc
    (∏ k, f k) = (∏ k ∈ (Finset.univ : Finset (Fin L)).erase i, f k) * f i :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    _ = ((∏ k ∈ ((Finset.univ : Finset (Fin L)).erase i).erase j, f k) * f j) * f i := by
      rw [Finset.prod_erase_mul _ _ hj]
    _ = _ := by
      rw [Finset.prod_subtype _ hsub]
      ac_rfl

private theorem wordTensor_split {L : ℕ} (i j : Fin L) (hij : i ≠ j)
    (A : Fin L → Matrix Site Site ℂ) :
    wordTensor A = reindexAlgEquiv ℂ ℂ (splitBond i j hij).symm
      (tensor (A i) (A j) ⊗ₖ wordTensor (fun k : Remaining i j => A k)) := by
  ext x y
  change (∏ k, A k (x k) (y k)) =
    tensor (A i) (A j) (finProdFinEquiv (x i, x j)) (finProdFinEquiv (y i, y j)) *
      ∏ k : Remaining i j, A k (x k) (y k)
  simp only [tensor, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, kronecker_apply]
  exact prod_split i j hij _

/-- Each transformed chain bond uses the same on-site similarity on the full chain. -/
private theorem chain_bond_similarity {L : ℕ} (e : Edge L) :
    wordTensor (fun _ : Fin L => G) * chainBond h e *
        wordTensor (fun _ : Fin L => GInv) = chainBond transformed e := by
  let i := e.val.1
  let j := e.val.2
  let f := reindexAlgEquiv ℂ ℂ (splitBond i j (edge_ne e)).symm
  rw [wordTensor_split i j (edge_ne e), wordTensor_split i j (edge_ne e)]
  change f (tensor G G ⊗ₖ wordTensor (fun _ : Remaining i j => G)) * f (h ⊗ₖ 1) *
    f (tensor GInv GInv ⊗ₖ wordTensor (fun _ : Remaining i j => GInv)) =
      f (transformed ⊗ₖ 1)
  rw [← map_mul, ← map_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one,
    wordTensor_mul]
  simp only [g_inverse.1, wordTensor_one, transformed]

private theorem chain_similarity_inverse (L : ℕ) :
    wordTensor (fun _ : Fin L => G) * wordTensor (fun _ : Fin L => GInv) = 1 ∧
      wordTensor (fun _ : Fin L => GInv) * wordTensor (fun _ : Fin L => G) = 1 := by
  simp only [wordTensor_mul, g_inverse.1, g_inverse.2, wordTensor_one, and_self]

private theorem siteTwo_commutes_with_bond {L : ℕ} (k : Fin L) (e : Edge L) :
    Commute (chainBond h e) (onSite k siteTwo) := by
  let i := e.val.1
  let j := e.val.2
  let p := pairEmbedding i j (edge_ne e)
  by_cases hi : k = i
  · rw [hi, ← pair_left i j (edge_ne e)]
    exact (show Commute h qLeft from
      original_left_central.2.2.2 h (StarAlgebra.self_mem_adjoin_singleton ℂ h)).map p
  · by_cases hj : k = j
    · rw [hj, ← pair_right i j (edge_ne e)]
      exact (show Commute h qRight from
        original_right_central.2.2.2 h (StarAlgebra.self_mem_adjoin_singleton ℂ h)).map p
    · rw [onSite, wordTensor_split i j (edge_ne e)]
      let f := reindexAlgEquiv ℂ ℂ (splitBond i j (edge_ne e)).symm
      simp only [Function.update_of_ne (Ne.symm hi), Function.update_of_ne (Ne.symm hj), tensor_one]
      let D := wordTensor (fun a : Remaining i j => Function.update
        (fun _ : Fin L => (1 : Matrix Site Site ℂ)) k siteTwo a)
      change f (h ⊗ₖ (1 : Matrix (Remaining i j → Site) (Remaining i j → Site) ℂ)) *
        f ((1 : M ℂ) ⊗ₖ D) =
        f ((1 : M ℂ) ⊗ₖ D) * f (h ⊗ₖ 1)
      rw [← map_mul, ← map_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp

/-- The projector onto local state 2 at every site belongs to the original bond algebra
and commutes with the whole algebra. -/
private theorem original_chain_site_projector {L : ℕ} (hL : 2 ≤ L) (k : Fin L) :
    onSite k siteTwo ∈ chainAlgebra L h ∧ (onSite k siteTwo)ᴴ = onSite k siteTwo ∧
      onSite k siteTwo * onSite k siteTwo = onSite k siteTwo ∧
      ∀ B ∈ chainAlgebra L h, B * onSite k siteTwo = onSite k siteTwo * B := by
  obtain ⟨e, hk⟩ := touches_edge hL k
  obtain ⟨Q, he, hQ⟩ : ∃ Q, onSite k siteTwo = chainBond Q e ∧ CentralProjector Q := by
    rcases hk with hleft | hright
    · exact ⟨qLeft, by simpa [chainBond, hleft, qLeft] using (pair_left _ _ (edge_ne e) siteTwo).symm,
        original_left_central⟩
    · exact ⟨qRight, by simpa [chainBond, hright, qRight] using (pair_right _ _ (edge_ne e) siteTwo).symm,
        original_right_central⟩
  refine ⟨he.symm ▸ bond_embedding_mem h Q e hQ.1, ?_, ?_, ?_⟩
  · rw [he, chainBond, ← star_eq_conjTranspose, ← map_star, star_eq_conjTranspose, hQ.2.1]
  · rw [he, chainBond, ← map_mul, hQ.2.2.1]
  · let generators : Set (ChainMatrix L) := Set.range (chainBond h)
    have hmem : onSite k siteTwo ∈ StarSubalgebra.centralizer ℂ generators := by
      apply (StarSubalgebra.mem_centralizer_iff ℂ).2
      rintro _ ⟨e, rfl⟩
      have he : star (chainBond h e) = chainBond h e := by
        rw [chainBond, ← map_star, star_eq_conjTranspose, original_hermitian]
      rw [he]
      exact ⟨siteTwo_commutes_with_bond k e, siteTwo_commutes_with_bond k e⟩
    intro B hB
    have hB' := StarAlgebra.adjoin_le_centralizer_centralizer ℂ generators hB
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hB' _ hmem).1.symm

private theorem siteTwo_diagonal : siteTwo = diagonal (fun a : Site => if a = 2 then 1 else 0) := by
  rw [siteTwo_eq_single]
  ext a b
  by_cases ha : a = 2
  · subst a
    simp [diagonal_apply, single_apply]
  · simp [diagonal_apply, ha, Ne.symm ha]

private theorem onSite_sub {L : ℕ} (i : Fin L) (A B : Matrix Site Site ℂ) :
    onSite i (A - B) = onSite i A - onSite i B := by
  ext x y
  rw [Matrix.sub_apply, onSite_apply, onSite_apply, onSite_apply]
  by_cases hh : ∀ k, k ≠ i → x k = y k
  · simp only [ite_eq_left hh, Matrix.sub_apply]
  · simp only [ite_eq_right hh, sub_zero]

private theorem onSite_one {L : ℕ} (i : Fin L) : onSite i 1 = 1 := by
  unfold onSite
  have hupdate : Function.update (fun _ : Fin L => (1 : Matrix Site Site ℂ)) i 1 = fun _ => 1 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [hupdate, wordTensor_one]

/-- The configuration words for a prescribed pattern of sites in state 2. -/
private abbrev wordMatches {L : ℕ} (ε : Fin L → Bool) (x : Word L) : Prop :=
  ∀ i, x i = 2 ↔ ε i = true

private noncomputable def patternProjector {L : ℕ} (ε : Fin L → Bool) : ChainMatrix L :=
  diagonal (fun x => if wordMatches ε x then 1 else 0)

private theorem patternProjector_tensor {L : ℕ} (ε : Fin L → Bool) :
    patternProjector ε = wordTensor (fun i => if ε i then siteTwo else 1 - siteTwo) := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst y
    simp only [patternProjector, diagonal_apply_eq, wordTensor, of_apply]
    have hlocal (i : Fin L) : (if ε i then siteTwo else 1 - siteTwo) (x i) (x i) =
        (if (x i = 2 ↔ ε i = true) then 1 else 0 : ℂ) := by
      cases ε i <;> by_cases hx : x i = 2 <;> simp [siteTwo_diagonal, hx]
    simp only [hlocal]
    by_cases hm : wordMatches ε x
    · rw [ite_eq_left hm]
      symm
      apply Finset.prod_eq_one
      intro i _
      simp [hm i]
    · rw [ite_eq_right hm]
      obtain ⟨k, hk⟩ : ∃ k, ¬(x k = 2 ↔ ε k = true) := not_forall.mp hm
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
  · simp only [patternProjector, diagonal_apply_ne _ hxy, wordTensor, of_apply]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := not_forall.mp (mt funext hxy)
    apply Eq.symm
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    cases ε k <;> simp [siteTwo_diagonal, one_apply, hk]

private theorem pattern_in_center {L : ℕ} (hL : 2 ≤ L) (ε : Fin L → Bool) :
    patternProjector ε ∈ chainAlgebra L h ⊓
      StarSubalgebra.centralizer ℂ (chainAlgebra L h : Set (ChainMatrix L)) := by
  rw [patternProjector_tensor]
  apply wordTensor_mem_of_onSite
  intro i
  let T := chainAlgebra L h
  let Center := T ⊓ StarSubalgebra.centralizer ℂ (T : Set (ChainMatrix L))
  have hi := original_chain_site_projector hL i
  have hm : onSite i siteTwo ∈ Center := by
    refine ⟨hi.1, (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_⟩
    intro g hg
    exact ⟨hi.2.2.2 g hg, hi.2.2.2 _ (T.star_mem' hg)⟩
  change _ ∈ Center
  cases hc : ε i
  · simp only [Bool.false_eq_true, ite_false, onSite_sub, onSite_one]
    exact Center.sub_mem (one_mem Center) hm
  · simpa [hc] using hm

private theorem original_pattern_projector {L : ℕ} (hL : 2 ≤ L) (ε : Fin L → Bool) :
    patternProjector ε ∈ chainAlgebra L h ∧ (patternProjector ε)ᴴ = patternProjector ε ∧
      patternProjector ε * patternProjector ε = patternProjector ε ∧
      ∀ B ∈ chainAlgebra L h, B * patternProjector ε = patternProjector ε * B := by
  have hc := pattern_in_center hL ε
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · ext x y
    by_cases hxy : x = y
    · subst y
      by_cases hm : wordMatches ε x <;> simp [patternProjector, hm]
    · simp [patternProjector, hxy, Ne.symm hxy]
  · rw [patternProjector, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext x
    by_cases hm : wordMatches ε x <;> simp [hm]
  · intro B hB
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hc.2 B hB).1

private def patternWord {L : ℕ} (ε : Fin L → Bool) : Word L :=
  fun i => if ε i then 2 else 0

private theorem patternWord_matches {L : ℕ} (ε : Fin L → Bool) :
    wordMatches ε (patternWord ε) := by
  intro i
  cases he : ε i <;> simp [patternWord, he]

private theorem original_pattern_nonzero {L : ℕ} (ε : Fin L → Bool) : patternProjector ε ≠ 0 := by
  intro hn
  have he := congrArg (fun A : ChainMatrix L => A (patternWord ε) (patternWord ε)) hn
  simp [patternProjector, patternWord_matches] at he

private theorem original_patterns_orthogonal {L : ℕ} {ε δ : Fin L → Bool} (hne : ε ≠ δ) :
    patternProjector ε * patternProjector δ = 0 := by
  rw [patternProjector, patternProjector, diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst y
    by_cases he : wordMatches ε x
    · have hd : ¬wordMatches δ x := by
        intro hd
        apply hne
        funext i
        have hh := (he i).symm.trans (hd i)
        cases hε : ε i <;> cases hδ : δ i <;> simp_all
      simp [hd]
    · simp [he]
  · simp [hxy]

private theorem pattern_fiber_card (b : Bool) :
    Fintype.card {a : Site // a = 2 ↔ b = true} = if b then 1 else 2 := by
  cases b <;> decide +kernel

/-- The rank is the product of the numbers of available local states. -/
private theorem original_pattern_rank {L : ℕ} (ε : Fin L → Bool) :
    (patternProjector ε).rank = ∏ i, if ε i then 1 else 2 := by
  classical
  rw [patternProjector, Matrix.rank_diagonal]
  let e : {x : Word L // (if wordMatches ε x then (1 : ℂ) else 0) ≠ 0} ≃
      ((i : Fin L) → {a : Site // a = 2 ↔ ε i = true}) :=
    { toFun := fun x i => ⟨x.val i, (show wordMatches ε x.val by simpa using x.prop) i⟩
      invFun := fun f => ⟨fun i => (f i).val, by
        have hm : wordMatches ε (fun i => (f i).val) := fun i => (f i).prop
        simp [hm]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => pattern_fiber_card (ε i)

private theorem original_pattern_rank_le {L : ℕ} (ε : Fin L → Bool) :
    (patternProjector ε).rank ≤ 2 ^ L := by
  rw [original_pattern_rank]
  calc
    _ ≤ ∏ _i : Fin L, (2 : ℕ) :=
      Finset.prod_le_prod (fun i _ => by cases ε i <;> decide)
    _ = _ := by simp

private def stateTwoPattern {L : ℕ} (x : Word L) : Fin L → Bool :=
  fun i => decide (x i = 2)

private theorem wordMatches_iff {L : ℕ} (ε : Fin L → Bool) (x : Word L) :
    wordMatches ε x ↔ stateTwoPattern x = ε := by
  constructor
  · intro hmatch
    funext i
    have hi := hmatch i
    unfold stateTwoPattern
    cases he : ε i <;> simp_all
  · intro he i
    rw [← he]
    simp [stateTwoPattern]

private theorem original_patterns_sum {L : ℕ} :
    (∑ ε : Fin L → Bool, patternProjector ε) = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [Matrix.sum_apply, patternProjector, wordMatches_iff]
  · simp [Matrix.sum_apply, patternProjector, hxy, one_apply]

private theorem pattern_count (L : ℕ) : Fintype.card (Fin L → Bool) = 2 ^ L := by
  rw [Fintype.card_pi_const, Fintype.card_bool]

/-- A reducing subspace is represented by its orthogonal projection, which commutes with
every element of the bond star algebra. -/
def ReducingProjector {L : ℕ} (A : StarSubalgebra ℂ (ChainMatrix L)) (P : ChainMatrix L) : Prop :=
  Pᴴ = P ∧ P * P = P ∧ ∀ B ∈ A, Commute P B

/-- A sector is a minimal nonzero reducing subspace, expressed by its projection. -/
def Sector {L : ℕ} (A : StarSubalgebra ℂ (ChainMatrix L)) (P : ChainMatrix L) : Prop :=
  ReducingProjector A P ∧ P ≠ 0 ∧
    ∀ Q, ReducingProjector A Q → Q ≠ 0 → Q * P = Q → Q = P

private theorem original_sector_rank_le {L : ℕ} (hL : 2 ≤ L) {P : ChainMatrix L}
    (hP : Sector (chainAlgebra L h) P) : P.rank ≤ 2 ^ L := by
  obtain ⟨ε, hε⟩ : ∃ ε : Fin L → Bool, patternProjector ε * P ≠ 0 := by
    by_contra! hh
    apply hP.2.1
    calc
      P = (∑ ε : Fin L → Bool, patternProjector ε) * P := by rw [original_patterns_sum, one_mul]
      _ = 0 := by simp [Finset.sum_mul, hh]
  let Q := patternProjector ε
  have hQ := original_pattern_projector hL ε
  have hpq : Commute P Q := hP.1.2.2 Q hQ.1
  have hred : ReducingProjector (chainAlgebra L h) (Q * P) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [conjTranspose_mul, hP.1.1, hQ.2.1, hpq.eq]
    · exact (hpq.mul_mul_mul_comm Q P).trans (by rw [hQ.2.2.1, hP.1.2.1])
    · intro B hB
      exact (show Commute Q B from (hQ.2.2.2 B hB).symm).mul_left (hP.1.2.2 B hB)
  have hsub : Q * P * P = Q * P := by rw [Matrix.mul_assoc, hP.1.2.1]
  have hsector := hP.2.2 (Q * P) hred hε hsub
  calc
    P.rank = (Q * P).rank := congrArg Matrix.rank hsector.symm
    _ ≤ Q.rank := Matrix.rank_mul_le_left Q P
    _ ≤ 2 ^ L := original_pattern_rank_le ε


private theorem subprojection_eq_of_rank_le {L : ℕ} {P Q : ChainMatrix L}
    (hp : Pᴴ = P) (hq : Qᴴ = Q) (hqq : Q * Q = Q) (hsub : Q * P = Q)
    (hrank : P.rank ≤ Q.rank) : Q = P := by
  have hPQ : P * Q = Q := by
    have he := congrArg Matrix.conjTranspose hsub
    simpa only [conjTranspose_mul, hp, hq] using he
  have hrange :
      LinearMap.range (Matrix.toLin' Q) ≤ LinearMap.range (Matrix.toLin' P) := by
    calc
      LinearMap.range (Matrix.toLin' Q) = LinearMap.range (Matrix.toLin' (P * Q)) := by rw [hPQ]
      _ ≤ _ := by rw [Matrix.toLin'_mul]; exact LinearMap.range_comp_le_range _ _
  have heq := Submodule.eq_of_le_of_finrank_le hrange
    (show Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) ≤
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' Q)) from hrank)
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ : Matrix.toLin' P x ∈ LinearMap.range (Matrix.toLin' Q) :=
    heq.symm ▸ LinearMap.mem_range_self _ x
  calc
    Matrix.toLin' Q x = Matrix.toLin' (Q * P) x := by rw [hsub]
    _ = Matrix.toLin' Q (Matrix.toLin' P x) := Matrix.toLin'_mul_apply _ _ _
    _ = Matrix.toLin' Q (Matrix.toLin' Q y) := by rw [hy]
    _ = Matrix.toLin' P x := by rw [← Matrix.toLin'_mul_apply, hqq, hy]

private theorem sector_below {L : ℕ} {A : StarSubalgebra ℂ (ChainMatrix L)}
    {B : ChainMatrix L} (hB : ReducingProjector A B) (hnz : B ≠ 0) :
    ∃ P, Sector A P ∧ P * B = P := by
  classical
  let admissible (n : ℕ) := ∃ P : ChainMatrix L,
    ReducingProjector A P ∧ P ≠ 0 ∧ P * B = P ∧ P.rank = n
  have hex : ∃ n, admissible n := ⟨B.rank, B, hB, hnz, hB.2.1, rfl⟩
  obtain ⟨P, hred, hP, hPB, hrank⟩ := Nat.find_spec hex
  refine ⟨P, ⟨hred, hP, ?_⟩, hPB⟩
  intro Q hQ hQnz hQP
  have hQB : Q * B = Q := by
    calc
      Q * B = (Q * P) * B := by rw [hQP]
      _ = Q := by rw [Matrix.mul_assoc, hPB, hQP]
  have hle : P.rank ≤ Q.rank := hrank.trans_le (Nat.find_min' hex ⟨Q, hQ, hQnz, hQB, rfl⟩)
  exact subprojection_eq_of_rank_le hred.1 hQ.1 hQ.2.1 hQP hle

/-- Each binary pattern contains a distinct sector of the original open chain. -/
private theorem original_sectors_embedding {L : ℕ} (hL : 2 ≤ L) :
    (∃ P : (Fin L → Bool) ↪ {P : ChainMatrix L // Sector (chainAlgebra L h) P},
      Pairwise (fun ε δ => (P ε).val * (P δ).val = 0)) := by
  classical
  have hex (ε : Fin L → Bool) :
      ∃ P, Sector (chainAlgebra L h) P ∧ P * patternProjector ε = P := by
    obtain ⟨_, hself, hsq, hcomm⟩ := original_pattern_projector hL ε
    exact sector_below ⟨hself, hsq, fun B hB => (hcomm B hB).symm⟩
      (original_pattern_nonzero ε)
  choose P hsector hP using hex
  have horth : Pairwise (fun ε δ => P ε * P δ = 0) := by
    intro ε δ hne
    have hleft : P ε * patternProjector ε = P ε := hP ε
    have hright : patternProjector δ * P δ = P δ := by
      have hd := congrArg Matrix.conjTranspose (hP δ)
      rwa [conjTranspose_mul, (original_pattern_projector hL δ).2.1, (hsector δ).1.1] at hd
    calc
      P ε * P δ = (P ε * patternProjector ε) * (patternProjector δ * P δ) := by
        rw [hleft, hright]
      _ = P ε * (patternProjector ε * patternProjector δ) * P δ := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [original_patterns_orthogonal hne, mul_zero, zero_mul]
  refine ⟨⟨fun ε => ⟨P ε, hsector ε⟩, ?_⟩, horth⟩
  intro ε δ hEq
  have heq : P ε = P δ := congrArg Subtype.val hEq
  by_contra hne
  apply (hsector ε).2.1
  calc
    P ε = (P ε * patternProjector ε) * patternProjector δ := by rw [hP ε, heq, hP δ]
    _ = 0 := by rw [Matrix.mul_assoc, original_patterns_orthogonal hne, mul_zero]

private theorem chain_dimension (L : ℕ) : Fintype.card (Word L) = 3 ^ L := by
  rw [Fintype.card_pi_const, Fintype.card_fin]

/-- The only orthogonal reducing projections for the transformed bond algebra are
zero and the identity. -/
private theorem transformed_reducing_projector {L : ℕ} (hL : 2 ≤ L) {P : ChainMatrix L}
    (hP : ReducingProjector (chainAlgebra L transformed) P) : P = 0 ∨ P = 1 := by
  have hcomm : ∀ x y : Word L, Commute (single x y 1) P := by
    intro x y
    apply Commute.symm
    apply hP.2.2
    rw [transformed_chain_algebra hL]
    trivial
  obtain ⟨z, hz⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := P)).mpr hcomm
  change (scalar (Word L)) z = P at hz
  have hidem : IsIdempotentElem ((scalar (Word L)) z) := by
    rw [hz]
    exact hP.2.1
  have hz' : z * z = z := by
    change scalar (Word L) z * scalar (Word L) z = scalar (Word L) z at hidem
    rw [← map_mul] at hidem
    let x : Word L := fun _ => 0
    have hx := congrArg (fun A : ChainMatrix L => A x x) hidem
    simpa [scalar_apply] using hx
  have hzeroProduct : z * (z - 1) = 0 := by rw [mul_sub, hz', mul_one, sub_self]
  rcases mul_eq_zero.mp hzeroProduct with hzero | hone
  · left
    rw [← hz, hzero, map_zero]
  · right
    rw [← hz, sub_eq_zero.mp hone, map_one]

/-- A fixed site-wise similarity removes orthogonal reducing fragmentation on every
open chain of length at least two. -/
theorem result {L : ℕ} (hL : 2 ≤ L) :
    hᴴ = h ∧
    (wordTensor (fun _ : Fin L => G) * wordTensor (fun _ : Fin L => GInv) = 1 ∧
      wordTensor (fun _ : Fin L => GInv) * wordTensor (fun _ : Fin L => G) = 1) ∧
    (∀ e : Edge L, wordTensor (fun _ : Fin L => G) * chainBond h e *
        wordTensor (fun _ : Fin L => GInv) = chainBond transformed e) ∧
    Fintype.card (Fin L → Bool) = 2 ^ L ∧
    Fintype.card (Word L) = 3 ^ L ∧
    (∃ P : (Fin L → Bool) ↪ {Q : ChainMatrix L // Sector (chainAlgebra L h) Q},
      Pairwise (fun ε δ => (P ε).val * (P δ).val = 0)) ∧
    (∀ P : ChainMatrix L, Sector (chainAlgebra L h) P → P.rank ≤ 2 ^ L) ∧
    chainAlgebra L transformed = ⊤ ∧
    (∀ P : ChainMatrix L, ReducingProjector (chainAlgebra L transformed) P → P = 0 ∨ P = 1) :=
  ⟨original_hermitian, chain_similarity_inverse L, chain_bond_similarity, pattern_count L,
    chain_dimension L, original_sectors_embedding hL, fun _ hP => original_sector_rank_le hL hP,
    transformed_chain_algebra hL, fun _ hP => transformed_reducing_projector hL hP⟩

end D5.S3.Quantum.SpinChains.MaitySimilarity
