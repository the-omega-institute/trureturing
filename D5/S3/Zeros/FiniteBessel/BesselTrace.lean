/- GID: D5/S3/Zeros/FiniteBessel/BesselTrace
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/BesselTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native single-prime Bessel trace as a finite unipotent character sum. -/

-- Source adapter: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Unfolding/Moments.lean
-- Apache 2.0 license; compact-source normalization uses columnDim and unipCovolume.
import OmegaBuild.Commands
import D5.S3.Zeros.GRH.New.Filling.AmplitudeSums
import D5.S3.Zeros.FiniteBessel.ResidueCharacter
import D5.S3.Zeros.FiniteBessel.UnipotentImage

compile_only_with_mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open NumberField Matrix Finset Classical Complex Fint Fintype

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The character of the actual integral Bessel-unipotent image, extended by zero.
Its representative is chosen from the actual lattice stabilizer. -/
private def finiteBesselReducedChar (s : S.GRes) : ℂ :=
  if h : ∃ u : S.latStabilizer, u.val ∈ besselU ∧ S.reduction u = s then
    S.unipotentChar h.choose
  else 0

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
  have hsum : (∑ t, A i t * A⁻¹ t j) = A⁻¹ i j + A i j :=
    (Fintype.sum_eq_add i j hne hzero).trans (by
      simp [hA i i le_rfl, hAi j j le_rfl, Matrix.one_apply])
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

private def hookRootSum (A : GL 𝔰.BesselIndex F) : F :=
  ∑ a : Fin 𝔰.ϱ, A (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)

/-- The actual residue exponent is the two-tail hook functional with the marked
middle term retained. The conditional selects precisely the last frame root. -/
private theorem native_hook_exponent {A : GL 𝔰.BesselIndex F}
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
private theorem native_hook_exponent_succ {m : ℕ} (hρ : 𝔰.ϱ = m + 1)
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

variable [StablyUnram E]

/-- A diagonal rational Bessel term whose integral position reduces to one above one
level prime has trivial rational middle factor. -/
private theorem mem_besselU_of_reduction_eq_one
    {c : S.Classes} {γ : S.G E} {j : Fin 2} {k : S.latStabilizer}
    (hγ : γ ∈ (S.ratMiddle E).besselS)
    (hk : k.val = S.termPosition c c γ) (hk_red : S.reduction k j = 1) :
    k.val ∈ (S.latMiddle (𝔸f E)).besselU := by
  obtain ⟨u, hu, δ, rfl⟩ := exists_besselU_mul_toBesselH hγ
  let y := c.out⁻¹ * stdEmbFin δ * c.out
  have hy : k * (S.inclHFin y)⁻¹ ∈ besselU := by
    simpa [y, hk, termPosition, ratToFin_toBesselH, mul_assoc] using
      hu.termPosition_mem_besselU c
  have hyK : S.inclHFin y ∈ S.latStabilizer :=
    (mem_unitaryLevel_of_besselU_mul hy (inclHFin_mem_besselH y)
      (unitaryLevel_one.ge (by simpa [latStabilizer] using k.prop))).1
  have h_red (w : S.chosenPlaces j) : S.reduction ⟨S.inclHFin y, hyK⟩ j w = 1 := by
    ext a b
    rcases besselH_apply_eq_or hy (inclHFin_mem_besselH y) a b with h_entry | h_entry
    · simpa [hk_red] using
        (reduction_apply_congr (S := S) k j w (by simpa using h_entry) :
          S.reduction ⟨S.inclHFin y, hyK⟩ j w a b = S.reduction k j w a b)
    · simpa using reduction_apply_congr 1 j w h_entry
  obtain rfl := eq_one_of_reduceAt_eq_one le_rfl j _ fun w ↦
    (S.reduction_inclHFin_eq_one_iff hyK j w).mp (h_red w)
  simpa [y] using hy

variable [S.IsAdmissible]

/-- Moving by an actual integral Bessel unipotent scales the normalized diagonal
trace by its actual filling character. -/
private theorem bessel_trace_reduction
    {u : S.latStabilizer} (hu : u.val ∈ besselU) :
    (∑ y : S.Classes × S.BesselCoord,
      S.amplitudeSum (S.ratMiddle E).besselS y.1 (S.reduction u)⁻¹ y.1 (y.2, y.2) /
        S.unipCovolume) = (S.columnDim : ℂ) * S.unipotentChar u := by
  have h_move (c : S.Classes) :
      S.amplitudeSum (S.ratMiddle E).besselS c (S.reduction u)⁻¹ c =
        S.unipotentChar u • S.amplitudeSum (S.ratMiddle E).besselS c 1 c := by
    simpa using amplitudeSum_besselU_mul isStable_besselS
      (u := 1) (one_mem _) hu c 1 c
  simp [h_move, amplitudeSum_besselS_one, S.unipCovolume_pos.ne', columnDim]

/-- The actual normalized diagonal amplitude trace at a reduction with one trivial
prime coordinate equals columnDim times the constructed unipotent character. -/
private theorem bessel_trace_eq_reducedChar {j : Fin 2} {s : S.GRes} (hs : s j = 1) :
    (∑ y : S.Classes × S.BesselCoord,
      S.amplitudeSum (S.ratMiddle E).besselS y.1 s⁻¹ y.1 (y.2, y.2) /
        S.unipCovolume) = (S.columnDim : ℂ) * S.finiteBesselReducedChar s := by
  rw [finiteBesselReducedChar]
  split_ifs with h
  · obtain ⟨hu, hr⟩ := h.choose_spec
    simpa [hr] using S.bessel_trace_reduction hu
  · have h_empty (c : S.Classes) :
        IsEmpty ↥((S.ratMiddle E).besselS ∩ S.termsOver c s⁻¹ c) := by
      refine ⟨fun ⟨γ, hγ, k, hk_red, hk⟩ ↦ ?_⟩
      have hk_unip : k.val ∈ (S.latMiddle (𝔸f E)).besselU :=
        S.mem_besselU_of_reduction_eq_one hγ hk (by simp [hk_red, hs])
      exact h ⟨k⁻¹, inv_mem hk_unip, by simp [hk_red]⟩
    simp [amplitudeSum, tsum_empty]

/-- The source's exact single-prime trace sum is a finite character sum, with the
original column dimension and no additional covolume or cardinality factor. -/
private theorem single_prime_bessel_trace_eq_reducedChar
    {i : Fin 2} (a : (∀ w : S.chosenPlaces i,
      GL 𝔰.BesselIndex (ResField w.val)) → ℂ) :
    (∑ s, a s * ∑ y : S.Classes × S.BesselCoord,
      S.amplitudeSum (S.ratMiddle E).besselS y.1 (Pi.mulSingle i s)⁻¹ y.1
        (y.2, y.2) / S.unipCovolume) =
      (S.columnDim : ℂ) * ∑ s, a s * S.finiteBesselReducedChar (Pi.mulSingle i s) := by
  simp_rw [S.bessel_trace_eq_reducedChar (j := i + 1) (by simp)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

private def finiteBesselRootSum {F : Type} [CommRing F]
    (g : GL 𝔰.BesselIndex F) : F :=
  ∑ a : Fin 𝔰.ϱ, g (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)

private abbrev finiteBesselUnipotent (i : Fin 2) :=
  Subgroup.pi Set.univ (fun w : S.chosenPlaces i ↦
    unitriangular FI.level (ResField w.val))

/-- The native Bessel trace is a finite sum over the full actual block-unipotent
residue group. The residue characters are constructed from the original filling character. -/
private theorem exists_native_bessel_trace_formula :
    ∃ θ : ∀ p : (Σ i, S.chosenPlaces i), AddChar (ResField p.2.val) ℂ,
      (∀ p, θ p ≠ 1) ∧
      ∀ (i : Fin 2) (a : (∀ w : S.chosenPlaces i,
        GL 𝔰.BesselIndex (ResField w.val)) → ℂ),
      (∑ s, a s * ∑ y : S.Classes × S.BesselCoord,
        S.amplitudeSum (S.ratMiddle E).besselS y.1 (Pi.mulSingle i s)⁻¹ y.1
          (y.2, y.2) / S.unipCovolume) =
        (S.columnDim : ℂ) * ∑ u : S.finiteBesselUnipotent i,
          a u.val * ∏ w : S.chosenPlaces i,
            θ ⟨i, w⟩ (finiteBesselRootSum (u.val w) -
              finiteBesselRootSum (S.idOrInvAdjoint true (u.val w))) := by
  classical
  obtain ⟨θ, hθ, _, hsource⟩ := S.exists_residue_characters
  have hvalue (s : S.GRes) : S.finiteBesselReducedChar s =
      if s ∈ S.reducedImage besselU then
        ∏ p, θ p (finiteBesselRootSum (s p.1 p.2) -
          finiteBesselRootSum (S.idOrInvAdjoint true (s p.1 p.2)))
      else 0 := by
    by_cases hs : s ∈ S.reducedImage besselU
    · have hs' : ∃ u : S.latStabilizer, u.val ∈ besselU ∧ S.reduction u = s := hs
      rw [finiteBesselReducedChar, dif_pos hs', if_pos hs]
      simpa only [finiteBesselRootSum, hs'.choose_spec.2] using hsource hs'.choose
    · have hs' : ¬∃ u : S.latStabilizer, u.val ∈ besselU ∧ S.reduction u = s := hs
      simp [finiteBesselReducedChar, hs', hs]
  refine ⟨θ, hθ, ?_⟩
  intro i a
  have hmem (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
      Pi.mulSingle i s ∈ S.reducedImage besselU ↔ s ∈ S.finiteBesselUnipotent i := by
    rw [S.reducedImage_besselU_eq]
    simp only [finiteBesselUnipotent, Subgroup.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h
      simpa using h i
    · intro h j w
      by_cases hji : j = i
      · subst j
        simpa using h w
      · simp [Pi.mulSingle, hji]
  have hprod (s : ∀ w : S.chosenPlaces i, GL 𝔰.BesselIndex (ResField w.val)) :
      (∏ p : (Σ j, S.chosenPlaces j),
        θ p (finiteBesselRootSum (Pi.mulSingle i s p.1 p.2) -
          finiteBesselRootSum (S.idOrInvAdjoint true (Pi.mulSingle i s p.1 p.2)))) =
        ∏ w : S.chosenPlaces i,
          θ ⟨i, w⟩ (finiteBesselRootSum (s w) -
            finiteBesselRootSum (S.idOrInvAdjoint true (s w))) := by
    rw [Fintype.prod_sigma]
    calc
      _ = ∏ w : S.chosenPlaces i,
          θ ⟨i, w⟩ (finiteBesselRootSum (Pi.mulSingle i s i w) -
            finiteBesselRootSum (S.idOrInvAdjoint true (Pi.mulSingle i s i w))) := by
        apply Finset.prod_eq_single i
        · intro j _ hji
          simp [Pi.mulSingle, hji, idOrInvAdjoint]
        · simp
      _ = _ := by simp
  rw [S.single_prime_bessel_trace_eq_reducedChar]
  congr 1
  calc
    (∑ s, a s * S.finiteBesselReducedChar (Pi.mulSingle i s)) =
        ∑ s, if s ∈ S.finiteBesselUnipotent i then
          a s * ∏ w : S.chosenPlaces i,
            θ ⟨i, w⟩ (finiteBesselRootSum (s w) -
              finiteBesselRootSum (S.idOrInvAdjoint true (s w))) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hvalue, hmem, hprod]
      split_ifs <;> simp
    _ = ∑ s ∈ Finset.univ.filter (fun s ↦ s ∈ S.finiteBesselUnipotent i),
          a s * ∏ w : S.chosenPlaces i,
            θ ⟨i, w⟩ (finiteBesselRootSum (s w) -
              finiteBesselRootSum (S.idOrInvAdjoint true (s w))) :=
      (Finset.sum_filter _ _).symm
    _ = _ := Finset.sum_subtype _ (by simp) _

/-- The native single-prime Bessel trace is the explicit two-tail hook-character sum
for a residue-character family constructed from the original filling character. -/
theorem exists_native_bessel_hook_trace_formula :
    let m := 𝔰.ϱ - 1
    let hρ : 𝔰.ϱ = m + 1 := by have h := S.ϱ_le; dsimp [m]; omega
    let q : Fin (m + 1) ≃ Fin 𝔰.ϱ := finCongr hρ.symm
    ∃ θ : ∀ p : (Σ i, S.chosenPlaces i), AddChar (ResField p.2.val) ℂ,
      (∀ p, θ p ≠ 1) ∧
      ∀ (i : Fin 2) (a : (∀ w : S.chosenPlaces i,
        GL 𝔰.BesselIndex (ResField w.val)) → ℂ),
      (∑ s, a s * ∑ y : S.Classes × S.BesselCoord,
        S.amplitudeSum (S.ratMiddle E).besselS y.1 (Pi.mulSingle i s)⁻¹ y.1
          (y.2, y.2) / S.unipCovolume) =
        (S.columnDim : ℂ) *
          ∑ u : Subgroup.pi Set.univ (fun w : S.chosenPlaces i ↦
              unitriangular FI.level (ResField w.val)),
            a u.val * ∏ w : S.chosenPlaces i, θ ⟨i, w⟩
              ((∑ j : Fin m,
                  u.val w (Sum.inl (q j.castSucc)) (Sum.inl (q j.succ))) +
                (∑ j : Fin m,
                  u.val w (eStar (q j.succ)) (eStar (q j.castSucc))) +
                u.val w (Sum.inl (q (Fin.last m))) 𝔰.z -
                u.val w (𝔰.indexX₀ 𝔰.k₀) (eStar (q (Fin.last m))) -
                (S.N : ResField w.val) * u.val w 𝔰.z (eStar (q (Fin.last m)))) := by
  classical
  dsimp only
  let m := 𝔰.ϱ - 1
  have hρ : 𝔰.ϱ = m + 1 := by have h := S.ϱ_le; dsimp [m]; omega
  let q : Fin (m + 1) ≃ Fin 𝔰.ϱ := finCongr hρ.symm
  obtain ⟨θ, hθ, htrace⟩ := S.exists_native_bessel_trace_formula
  refine ⟨θ, hθ, ?_⟩
  intro i a
  rw [htrace i a]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (fun z : ℂ ↦ a u.val * z)
  apply Finset.prod_congr rfl
  intro w _
  apply congrArg (θ ⟨i, w⟩)
  have hUw : u.val w ∈ unitriangular FI.level (ResField w.val) := by
    have hu := u.property
    simp only [finiteBesselUnipotent, Subgroup.mem_pi, Set.mem_univ, forall_true_left] at hu
    exact hu w
  simpa only [finiteBesselRootSum, hookRootSum] using
    S.native_hook_exponent_succ hρ hUw

end Filling
