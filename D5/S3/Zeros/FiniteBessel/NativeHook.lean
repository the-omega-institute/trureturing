/- GID: D5/S3/Zeros/FiniteBessel/NativeHook
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/NativeHook
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact marked hook exponent on the native filling group. -/

import D5.S3.Zeros.GRH.New.Filling.LevelBridge

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open NumberField Matrix Finset Classical Complex Fint Fintype

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

section HookExponent

section AdjacentInverse

variable {R n : Type} [CommRing R] [Fintype n] {lev : n → ℕ}

/-- Adjacent levels have no intermediate matrix-index contribution to A A⁻¹. -/
private theorem unitriangular_inv_adjacent {A : GL n R}
    (hA : A ∈ unitriangular lev R) {i j : n} (hij : lev j = lev i + 1) :
    A⁻¹ i j = -A i j := by
  classical
  have hne : i ≠ j := by intro h; subst j; omega
  have hAi : A⁻¹ ∈ unitriangular lev R := inv_mem hA
  have hzero (t : n) (ht : t ≠ i ∧ t ≠ j) : A i t * A⁻¹ t j = 0 := by
    by_cases hti : lev t ≤ lev i
    · simp [hA i t hti, Matrix.one_apply, ht.1, Ne.symm ht.1]
    · have hjt : lev j ≤ lev t := by omega
      simp [hAi t j hjt, Matrix.one_apply, ht.2]
  have hsum : (∑ t, A i t * A⁻¹ t j) = A⁻¹ i j + A i j := by
    calc
      (∑ t, A i t * A⁻¹ t j) = ∑ t ∈ ({i, j} : Finset n), A i t * A⁻¹ t j := by
        symm
        apply Finset.sum_subset (by simp)
        intro t _ ht
        apply hzero t
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using ht
      _ = A⁻¹ i j + A i j := by
        simp [hne, hA i i le_rfl, hAi j j le_rfl, Matrix.one_apply]
  have hmul : (A.val * A⁻¹.val) i j = 0 := by
    simpa [Matrix.one_apply, hne] using
      congrArg (fun g : GL n R ↦ g i j) (mul_inv_cancel A)
  rw [Matrix.mul_apply, hsum] at hmul
  calc
    A⁻¹ i j = (A⁻¹ i j + A i j) - A i j := by ring
    _ = -A i j := by rw [hmul]; simp

end AdjacentInverse

variable {F : Type} [CommRing F]

attribute [local instance 0] starRingOfComm

/-- This identity uses the very Gram unit selected by idOrInvAdjoint. -/
private theorem idOrInvAdjoint_gram_mul (A : GL 𝔰.BesselIndex F) :
    (S.latMiddle F).splitGram * (S.idOrInvAdjoint true A).val =
      A⁻¹.valᵀ * (S.latMiddle F).splitGram := by
  let j : GL 𝔰.BesselIndex F :=
    (IsHermUnit.isUnit (J := (S.latMiddle F).splitGram)).unit
  have hj : j.val = (S.latMiddle F).splitGram := IsUnit.unit_spec _
  have h : j * S.idOrInvAdjoint true A = invTransposeGL A * j := by
    simp [idOrInvAdjoint, j, mul_assoc]
  simpa [hj, invTransposeGL, transposeGL] using congrArg Units.val h

/-- The hyperbolic rows and columns of the actual Gram matrix select dual indices. -/
private theorem idOrInvAdjoint_left_left (A : GL 𝔰.BesselIndex F) (a b : Fin 𝔰.ϱ) :
    S.idOrInvAdjoint true A (Sum.inl a) (Sum.inl b) = A⁻¹ (eStar b) (eStar a) := by
  have h := congrArg (fun M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex F ↦
    M (eStar a) (Sum.inl b)) (S.idOrInvAdjoint_gram_mul A)
  simpa [Matrix.mul_apply, Shape.Form.splitGram, hyperbolicGram,
    Fintype.sum_sum_type, Matrix.one_apply] using h

/-- The marked middle Gram column is -v-Nz, not just a scalar multiple of z. -/
private theorem idOrInvAdjoint_left_z (A : GL 𝔰.BesselIndex F) (a : Fin 𝔰.ϱ) :
    S.idOrInvAdjoint true A (Sum.inl a) 𝔰.z =
      -A⁻¹ (𝔰.indexX₀ 𝔰.k₀) (eStar a) - (S.N : F) * A⁻¹ 𝔰.z (eStar a) := by
  classical
  have h := congrArg (fun M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex F ↦
    M (eStar a) 𝔰.z) (S.idOrInvAdjoint_gram_mul A)
  simpa [Matrix.mul_apply, Shape.Form.splitGram, hyperbolicGram,
    Fintype.sum_sum_type, latMiddle, latMiddleGram, Matrix.diagonal,
    Matrix.one_apply, sub_eq_add_neg, mul_comm] using h

/-- Every frame-root entry of the inverse adjoint is either a negative right-tail
entry or, at the last root, the actual marked-middle combination v+Nz. -/
private theorem idOrInvAdjoint_frame_root
    {A : GL 𝔰.BesselIndex F} (hA : A ∈ unitriangular FI.level F) (a : Fin 𝔰.ϱ) :
    S.idOrInvAdjoint true A (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ) =
      if h : a.val + 1 < 𝔰.ϱ then
        -A (eStar (⟨a.val + 1, h⟩ : Fin 𝔰.ϱ)) (eStar a)
      else A (𝔰.indexX₀ 𝔰.k₀) (eStar a) + (S.N : F) * A 𝔰.z (eStar a) := by
  classical
  by_cases ha : a.val + 1 < 𝔰.ϱ
  · let b : Fin 𝔰.ϱ := ⟨a.val + 1, ha⟩
    have hf : 𝔰.besselFrame a.succ = Sum.inl b := by
      have he : a.succ = b.castSucc := Fin.ext rfl
      rw [he, besselFrame_castSucc]
    rw [dif_pos ha, besselFrame_castSucc, hf, S.idOrInvAdjoint_left_left]
    apply unitriangular_inv_adjacent hA
    dsimp [FI.level, b]
    omega
  · have hlast : a.val + 1 = 𝔰.ϱ := by omega
    have hf : a.succ = 𝔰.top := Fin.ext (by simpa [Shape.top] using hlast)
    rw [dif_neg ha, besselFrame_castSucc, hf, besselFrame_last,
      S.idOrInvAdjoint_left_z]
    have hv : A⁻¹ (𝔰.indexX₀ 𝔰.k₀) (eStar a) =
        -A (𝔰.indexX₀ 𝔰.k₀) (eStar a) := by
      apply unitriangular_inv_adjacent hA
      dsimp [FI.level]
      omega
    have hz : A⁻¹ 𝔰.z (eStar a) = -A 𝔰.z (eStar a) := by
      apply unitriangular_inv_adjacent hA
      dsimp [FI.level]
      omega
    rw [hv, hz]
    ring

def hookRootSum (A : GL 𝔰.BesselIndex F) : F :=
  ∑ a : Fin 𝔰.ϱ, A (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)

/-- The actual residue exponent is the two-tail hook functional with the marked
middle term retained. The conditional selects precisely the last frame root. -/
theorem native_hook_exponent {A : GL 𝔰.BesselIndex F}
    (hA : A ∈ unitriangular FI.level F) :
    hookRootSum A - hookRootSum (S.idOrInvAdjoint true A) =
      (∑ a : Fin 𝔰.ϱ, A (Sum.inl a) (𝔰.besselFrame a.succ)) +
      ∑ a : Fin 𝔰.ϱ,
        if h : a.val + 1 < 𝔰.ϱ then
          A (eStar (⟨a.val + 1, h⟩ : Fin 𝔰.ϱ)) (eStar a)
        else -A (𝔰.indexX₀ 𝔰.k₀) (eStar a) - (S.N : F) * A 𝔰.z (eStar a) := by
  classical
  simp only [hookRootSum, besselFrame_castSucc]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hroot := S.idOrInvAdjoint_frame_root hA a
  simp only [besselFrame_castSucc] at hroot
  rw [hroot]
  split_ifs <;> ring

/-- Splitting the last frame root gives the ordinary two tails and the exact three
middle terms. The rank equality only supplies the canonical Fin reindexing. -/
theorem native_hook_exponent_succ {m : ℕ} (hρ : 𝔰.ϱ = m + 1)
    {A : GL 𝔰.BesselIndex F} (hA : A ∈ unitriangular FI.level F) :
    let q : Fin (m + 1) ≃ Fin 𝔰.ϱ := finCongr hρ.symm
    hookRootSum A - hookRootSum (S.idOrInvAdjoint true A) =
      (∑ a : Fin m, A (Sum.inl (q a.castSucc)) (Sum.inl (q a.succ))) +
      (∑ a : Fin m, A (eStar (q a.succ)) (eStar (q a.castSucc))) +
      A (Sum.inl (q (Fin.last m))) 𝔰.z -
      A (𝔰.indexX₀ 𝔰.k₀) (eStar (q (Fin.last m))) -
      (S.N : F) * A 𝔰.z (eStar (q (Fin.last m))) := by
  classical
  let q : Fin (m + 1) ≃ Fin 𝔰.ϱ := finCongr hρ.symm
  have hf (a : Fin m) :
      𝔰.besselFrame (q a.castSucc).succ = Sum.inl (q a.succ) := by
    have he : (q a.castSucc).succ = (q a.succ).castSucc := Fin.ext rfl
    rw [he, besselFrame_castSucc]
  have hg : 𝔰.besselFrame (q (Fin.last m)).succ = 𝔰.z := by
    have he : (q (Fin.last m)).succ = 𝔰.top := by
      apply Fin.ext
      simp [q, Shape.top, hρ]
    rw [he, besselFrame_last]
  have hleft :
      (∑ a : Fin 𝔰.ϱ, A (Sum.inl a) (𝔰.besselFrame a.succ)) =
        (∑ a : Fin m, A (Sum.inl (q a.castSucc)) (Sum.inl (q a.succ))) +
          A (Sum.inl (q (Fin.last m))) 𝔰.z := by
    rw [← q.sum_comp (fun a ↦ A (Sum.inl a) (𝔰.besselFrame a.succ)),
      Fin.sum_univ_castSucc]
    simp only [hf, hg]
  let d (a : Fin 𝔰.ϱ) : F :=
    if h : a.val + 1 < 𝔰.ϱ then
      A (eStar (⟨a.val + 1, h⟩ : Fin 𝔰.ϱ)) (eStar a)
    else -A (𝔰.indexX₀ 𝔰.k₀) (eStar a) - (S.N : F) * A 𝔰.z (eStar a)
  have hdcast (a : Fin m) :
      d (q a.castSucc) = A (eStar (q a.succ)) (eStar (q a.castSucc)) := by
    have ha : (q a.castSucc).val + 1 < 𝔰.ϱ := by
      change a.val + 1 < 𝔰.ϱ
      have := a.isLt
      omega
    dsimp only [d]
    rw [dif_pos ha]
    have he : (⟨(q a.castSucc).val + 1, ha⟩ : Fin 𝔰.ϱ) = q a.succ := Fin.ext rfl
    rw [he]
  have hdlast : d (q (Fin.last m)) =
      -A (𝔰.indexX₀ 𝔰.k₀) (eStar (q (Fin.last m))) -
        (S.N : F) * A 𝔰.z (eStar (q (Fin.last m))) := by
    have hn : ¬(q (Fin.last m)).val + 1 < 𝔰.ϱ := by simp [q, hρ]
    simp [d, hn]
  have hright : (∑ a : Fin 𝔰.ϱ, d a) =
      (∑ a : Fin m, A (eStar (q a.succ)) (eStar (q a.castSucc))) -
        A (𝔰.indexX₀ 𝔰.k₀) (eStar (q (Fin.last m))) -
        (S.N : F) * A 𝔰.z (eStar (q (Fin.last m))) := by
    rw [← q.sum_comp d, Fin.sum_univ_castSucc, hdlast]
    simp only [hdcast]
    ring
  dsimp only
  rw [S.native_hook_exponent hA]
  change (∑ a : Fin 𝔰.ϱ, A (Sum.inl a) (𝔰.besselFrame a.succ)) + (∑ a, d a) = _
  rw [hleft, hright]
  ring

end HookExponent

end Filling
