/- GID: D5/S3/Zeros/FiniteBessel/NativeTrace
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/NativeTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native Bessel amplitude trace as a constructed finite hook-character sum. -/

import D5.S3.Zeros.GRH.New.Filling.AmplitudeSums
import D5.S3.Zeros.FiniteBessel.ResidueCharacter
import D5.S3.Zeros.FiniteBessel.UnipotentImage
import D5.S3.Zeros.FiniteBessel.NativeHook

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open NumberField Matrix Finset Classical Complex Fint Fintype

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

/-- The character of the actual integral Bessel-unipotent image, extended by zero.
Its representative is chosen from the actual lattice stabilizer. -/
def finiteBesselReducedChar (s : S.GRes) : ℂ :=
  if h : ∃ u : S.latStabilizer, u.val ∈ besselU ∧ S.reduction u = s then
    S.unipotentChar h.choose
  else 0

/-- The actual zero-extended unipotent character is the full product of constructed
nontrivial residue characters on the complete native block-unipotent image. -/
theorem exists_finite_bessel_character_formula :
    ∃ θ : ∀ p : (Σ i, S.chosenPlaces i), AddChar (ResField p.2.val) ℂ,
      (∀ p, θ p ≠ 1) ∧ ∀ s : S.GRes,
        S.finiteBesselReducedChar s =
          if s ∈ Subgroup.pi Set.univ (fun i ↦ Subgroup.pi Set.univ
            (fun w : S.chosenPlaces i ↦ unitriangular FI.level (ResField w.val))) then
            ∏ p, θ p (hookRootSum (s p.1 p.2) -
              hookRootSum (S.idOrInvAdjoint true (s p.1 p.2)))
          else 0 := by
  classical
  obtain ⟨θ, hθ, _, hsource⟩ := S.exists_residue_characters
  have hvalue (s : S.GRes) : S.finiteBesselReducedChar s =
      if s ∈ S.reducedImage besselU then
        ∏ p, θ p (hookRootSum (s p.1 p.2) -
          hookRootSum (S.idOrInvAdjoint true (s p.1 p.2)))
      else 0 := by
    by_cases hs : s ∈ S.reducedImage besselU
    · have hs' : ∃ u : S.latStabilizer, u.val ∈ besselU ∧ S.reduction u = s := hs
      rw [finiteBesselReducedChar, dif_pos hs', if_pos hs]
      simpa only [hookRootSum, hs'.choose_spec.2] using hsource hs'.choose
    · have hs' : ¬∃ u : S.latStabilizer, u.val ∈ besselU ∧ S.reduction u = s := hs
      simp [finiteBesselReducedChar, hs', hs]
  refine ⟨θ, hθ, fun s ↦ ?_⟩
  simpa only [S.reducedImage_besselU_eq] using hvalue s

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
            θ ⟨i, w⟩ (hookRootSum (u.val w) -
              hookRootSum (S.idOrInvAdjoint true (u.val w))) := by
  classical
  obtain ⟨θ, hθ, hvalue⟩ := S.exists_finite_bessel_character_formula
  rw [← S.reducedImage_besselU_eq] at hvalue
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
        θ p (hookRootSum (Pi.mulSingle i s p.1 p.2) -
          hookRootSum (S.idOrInvAdjoint true (Pi.mulSingle i s p.1 p.2)))) =
        ∏ w : S.chosenPlaces i,
          θ ⟨i, w⟩ (hookRootSum (s w) -
            hookRootSum (S.idOrInvAdjoint true (s w))) := by
    rw [Fintype.prod_sigma]
    calc
      _ = ∏ w : S.chosenPlaces i,
          θ ⟨i, w⟩ (hookRootSum (Pi.mulSingle i s i w) -
            hookRootSum (S.idOrInvAdjoint true (Pi.mulSingle i s i w))) := by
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
            θ ⟨i, w⟩ (hookRootSum (s w) -
              hookRootSum (S.idOrInvAdjoint true (s w))) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hvalue, hmem, hprod]
      split_ifs <;> simp
    _ = ∑ s ∈ Finset.univ.filter (fun s ↦ s ∈ S.finiteBesselUnipotent i),
          a s * ∏ w : S.chosenPlaces i,
            θ ⟨i, w⟩ (hookRootSum (s w) -
              hookRootSum (S.idOrInvAdjoint true (s w))) :=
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
  simpa only [hookRootSum] using
    S.native_hook_exponent_succ hρ hUw

end Filling
