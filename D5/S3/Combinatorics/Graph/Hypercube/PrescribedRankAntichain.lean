/- GID: D5/S3/Combinatorics/Graph/Hypercube/PrescribedRankAntichain
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Hypercube/PrescribedRankAntichain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct a Sperner family with a prescribed multiplicity in each interior rank. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

/-!
# Prescribed-rank antichains for liminal burning

The seed is the rainbow Sperner family of Bonato, Marbach, Marcoux and Mishura
(arXiv:2505.10727v1, Lemma 1), with the middle ranks filled by the full induction
range. Two disjoint reserves give multiple sets per
rank. A marker and relative complements combine two bands of ranks.
-/

namespace D5.S3.Combinatorics.Graph.Hypercube.PrescribedRankAntichain

open Finset

variable {α : Type*}

/-- One subset of each size from two to one less than the size of the ground set. -/
private theorem exists_rainbow_seed (U : Finset α) :
    ∃ A : ℕ → Finset α,
      (∀ r, 2 ≤ r → r < U.card → A r ⊆ U ∧ (A r).card = r) ∧
      (∀ i j, 2 ≤ i → i < j → j < U.card → ¬ A i ⊆ A j) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hsize : 2 ≤ U.card
    · obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < U.card)
      have hU₁ := card_erase_of_mem hz
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (U.erase z).card)
      let W := (U.erase z).erase w
      have hW : W.card = U.card - 2 := by
        dsimp [W]
        rw [card_erase_of_mem hw, hU₁]
        omega
      have hWz : W ⊆ U.erase z := erase_subset _ _
      have hWw : w ∉ W := notMem_erase _ _
      have hzW : z ∉ W := fun hz' => notMem_erase _ _ (hWz hz')
      obtain ⟨A, hA, hSep⟩ :=
        ih W (Finset.ssubset_of_subset_of_ssubset hWz (erase_ssubset hz))
      let B (r : ℕ) :=
        if r = 2 then ({w, z} : Finset α)
        else if r + 1 = U.card then U.erase z
        else insert z (A (r - 1))
      have hmid (r : ℕ) (hr : 2 < r) (htop : r + 1 < U.card) :
          B r = insert z (A (r - 1)) ∧ A (r - 1) ⊆ W := by
        exact ⟨by simp [B, show r ≠ 2 by omega, show r + 1 ≠ U.card by omega],
          (hA _ (by omega) (by omega)).1⟩
      refine ⟨B, ?_, ?_⟩
      · intro r hr hu
        by_cases htwo : r = 2
        · subst r
          simp [B, insert_subset_iff, (mem_erase.mp hw).1,
            (mem_erase.mp hw).2, hz]
        · by_cases htop : r + 1 = U.card
          · simp [B, htwo, htop, erase_subset, hU₁, show U.card - 1 = r by omega]
          · obtain ⟨hB, hsub⟩ := hmid r (by omega) (by omega)
            have hcard := (hA (r - 1) (by omega) (by omega)).2
            rw [hB]
            exact ⟨insert_subset_iff.mpr ⟨hz, hsub.trans (hWz.trans (erase_subset _ _))⟩,
              by rw [card_insert_of_notMem (fun hz' => hzW (hsub hz')), hcard]; omega⟩
      · intro i j hi hij hj hsub
        by_cases hjtop : j + 1 = U.card
        · have hzBi : z ∈ B i := by
            by_cases hi2 : i = 2
            · simp [B, hi2]
            · rw [(hmid i (by omega) (by omega)).1]
              exact mem_insert_self _ _
          exact notMem_erase z U (by simpa [B, show j ≠ 2 by omega, hjtop] using hsub hzBi)
        · obtain ⟨hjB, hjW⟩ := hmid j (by omega) (by omega)
          rw [hjB] at hsub
          by_cases hi2 : i = 2
          · have hwBi : w ∈ B i := by simp [B, hi2]
            exact hWw (hjW ((mem_insert.mp (hsub hwBi)).resolve_left (mem_erase.mp hw).1))
          · obtain ⟨hiB, hiW⟩ := hmid i (by omega) (by omega)
            rw [hiB] at hsub
            have htrim := erase_subset_erase z hsub
            rw [erase_insert (fun hz' => hzW (hiW hz')),
                erase_insert (fun hz' => hzW (hjW hz'))] at htrim
            exact hSep (i - 1) (j - 1) (by omega) (by omega) (by omega) htrim
    · exact ⟨fun _ => ∅, by intro r hr hu; omega, by intro i j hi hij hj; omega⟩

/-- Reserve one point of the core for the singleton, and use the seed on the remainder. -/
private theorem exists_rainbow_with_singleton (C : Finset α) (hC : 0 < C.card) :
    ∃ A : ℕ → Finset α,
      (∀ r, 1 ≤ r → r + 1 < C.card → A r ⊆ C ∧ (A r).card = r) ∧
      (∀ i j, 1 ≤ i → i < j → j + 1 < C.card → ¬ A i ⊆ A j) := by
  classical
  obtain ⟨q, hq⟩ := card_pos.mp hC
  obtain ⟨B, hB, hSep⟩ := exists_rainbow_seed (C.erase q)
  have hErase := card_erase_of_mem hq
  let A (r : ℕ) := if r = 1 then ({q} : Finset α) else B r
  refine ⟨A, ?_, ?_⟩
  · intro r hr htop
    by_cases h : r = 1
    · subst r
      simp [A, hq]
    · obtain ⟨hsub, hcard⟩ := hB r (by omega) (by omega)
      simpa [A, h] using And.intro (hsub.trans (erase_subset q C)) hcard
  · intro i j hi hij htop
    have hj : j ≠ 1 := by omega
    have hjB : B j ⊆ C.erase q := (hB j (by omega) (by omega)).1
    by_cases h : i = 1
    · subst i
      intro hsub
      exact notMem_erase q C (hjB (by simpa [A, hj] using hsub (by simp [A])))
    · simpa [A, h, hj] using hSep i j (by omega) hij (by omega)

/-- Two disjoint reserves yield `k` sets at every size from one through `L`. -/
private theorem exists_small_rank_antichain (U : Finset α) (k L : ℕ)
    (hU : 2 * k + L + 1 ≤ U.card) :
    ∃ F : ℕ → Finset (Finset α),
      (∀ r, 1 ≤ r → r ≤ L → (F r).card = k ∧ ∀ S ∈ F r, S ⊆ U ∧ S.card = r) ∧
      (∀ i j, 1 ≤ i → i < j → j ≤ L → ∀ S ∈ F i, ∀ T ∈ F j, ¬ S ⊆ T) := by
  classical
  obtain ⟨P, hPU, hP⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  have hUP := card_sdiff_of_subset hPU
  obtain ⟨V, hVUP, hV⟩ := exists_subset_card_eq (show k ≤ (U \ P).card by omega)
  have hUPV := card_sdiff_of_subset hVUP
  obtain ⟨C, hCUPV, hC⟩ :=
    exists_subset_card_eq (show L + 1 ≤ ((U \ P) \ V).card by omega)
  obtain ⟨A, hA, hSep⟩ := exists_rainbow_with_singleton C (by omega)
  have hAPV (r : ℕ) (hr : 2 ≤ r) (hrL : r ≤ L) : A (r - 1) ⊆ (U \ P) \ V :=
    ((hA (r - 1) (by omega) (by omega)).1).trans hCUPV
  let F (r : ℕ) : Finset (Finset α) :=
    if r = 1 then P.image (fun p => {p}) else V.image (fun v => insert v (A (r - 1)))
  refine ⟨F, ?_, ?_⟩
  · intro r hr hrL
    by_cases h : r = 1
    · subst r
      have hc : (P.image (fun p : α => ({p} : Finset α))).card = k :=
        (card_image_of_injOn singleton_injective.injOn).trans hP
      refine ⟨by simpa only [F, ite_eq_left rfl] using hc, ?_⟩
      intro S hS
      simp only [F, ite_eq_left rfl, mem_image] at hS
      obtain ⟨p, hp, rfl⟩ := hS
      simp [hPU hp]
    · have hsub := hAPV r (by omega) hrL
      have hnot (v : α) (hv : v ∈ V) : v ∉ A (r - 1) :=
        fun hvA => (mem_sdiff.mp (hsub hvA)).2 hv
      have hc : (V.image (fun v => insert v (A (r - 1)))).card = k :=
        (card_image_of_injOn (fun v hv _ _ hEq => (insert_inj (hnot v hv)).mp hEq)).trans hV
      refine ⟨by simpa only [F, ite_eq_right h] using hc, ?_⟩
      intro S hS
      simp only [F, ite_eq_right h, mem_image] at hS
      obtain ⟨v, hv, rfl⟩ := hS
      have hAr := (hA (r - 1) (by omega) (by omega)).2
      exact ⟨insert_subset_iff.mpr ⟨sdiff_subset (hVUP hv),
        hsub.trans (sdiff_subset.trans sdiff_subset)⟩,
        by rw [card_insert_of_notMem (hnot v hv), hAr]; omega⟩
  · intro i j hi hij hj S hS T hT hsub
    have hj₁ : j ≠ 1 := by omega
    simp only [F, ite_eq_right hj₁, mem_image] at hT
    obtain ⟨w, hw, rfl⟩ := hT
    have hjA := hAPV j (by omega) hj
    by_cases hi₁ : i = 1
    · simp only [F, ite_eq_left hi₁, mem_image] at hS
      obtain ⟨p, hp, rfl⟩ := hS
      have hwA : insert w (A (j - 1)) ⊆ U \ P :=
        insert_subset_iff.mpr ⟨hVUP hw, hjA.trans sdiff_subset⟩
      exact (mem_sdiff.mp (hwA (hsub (mem_singleton_self p)))).2 hp
    · simp only [F, ite_eq_right hi₁, mem_image] at hS
      obtain ⟨v, hv, rfl⟩ := hS
      have hiA := hAPV i (by omega) (by omega)
      have hwNot : w ∉ A (i - 1) := fun hwA => (mem_sdiff.mp (hiA hwA)).2 hw
      exact hSep (i - 1) (j - 1) (by omega) (by omega) (by omega)
        ((subset_insert_iff_of_notMem hwNot).mp ((subset_insert _ _).trans hsub))

/-- A ground set of size at least `4 * k + 4` admits one antichain with exactly
`k` subsets at each rank from three through two below the size of the ground set.
The family is empty at all other ranks. -/
theorem exists_fixed_k_rank_antichain (U : Finset α) (k : ℕ) (hk : 1 ≤ k)
    (hU : 4 * k + 4 ≤ U.card) :
    ∃ F : ℕ → Finset (Finset α),
      (∀ r, 3 ≤ r → r ≤ U.card - 2 →
        (F r).card = k ∧ ∀ S ∈ F r, S ⊆ U ∧ S.card = r) ∧
      (∀ ⦃i j : ℕ⦄ ⦃S T : Finset α⦄, S ∈ F i → T ∈ F j → S ≠ T → ¬ S ⊆ T) ∧
      (∀ r, ¬ (3 ≤ r ∧ r ≤ U.card - 2) → F r = ∅) := by
  classical
  let m := U.card
  let h := m / 2
  have hm : 8 ≤ m := by omega
  obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < U.card)
  let W := U.erase z
  have hW : W.card = m - 1 := card_erase_of_mem hz
  have hzW : z ∉ W := notMem_erase z U
  obtain ⟨L, hL, hLsep⟩ := exists_small_rank_antichain W k (h - 1) (by omega)
  obtain ⟨H, hH, hHsep⟩ := exists_small_rank_antichain W k (m - h - 2) (by omega)
  -- The lower band uses the marker. The upper band takes complements inside W.
  let G (r : ℕ) :=
    if r ≤ h then (L (r - 1)).image (insert z)
    else (H (m - 1 - r)).image (fun S => W \ S)
  let F (r : ℕ) := if 3 ≤ r ∧ r ≤ m - 2 then G r else ∅
  have lowRank (r : ℕ) (hr : 3 ≤ r) (hlo : r ≤ h) :
      (L (r - 1)).card = k ∧ ∀ S ∈ L (r - 1), S ⊆ W ∧ S.card = r - 1 :=
    hL _ (by omega) (by omega)
  have highRank (r : ℕ) (hr : r ≤ m - 2) (hhi : h < r) :
      (H (m - 1 - r)).card = k ∧ ∀ S ∈ H (m - 1 - r), S ⊆ W ∧ S.card = m - 1 - r :=
    hH _ (by omega) (by omega)
  have hG (r : ℕ) (hr : 3 ≤ r) (htop : r ≤ m - 2) :
      (G r).card = k ∧ ∀ S ∈ G r, S ⊆ U ∧ S.card = r := by
    by_cases hlo : r ≤ h
    · rw [show G r = (L (r - 1)).image (insert z) by simp [G, hlo]]
      obtain ⟨hc, hsets⟩ := lowRank r hr hlo
      refine ⟨(card_image_of_injOn ?_).trans hc, ?_⟩
      · intro S hS T hT heq
        have hErase := congrArg (fun X : Finset α => X.erase z) heq
        rwa [erase_insert (fun h => hzW ((hsets S hS).1 h)),
          erase_insert (fun h => hzW ((hsets T hT).1 h))] at hErase
      · intro S hS
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
        obtain ⟨hAW, hcA⟩ := hsets A hA
        exact ⟨insert_subset_iff.mpr ⟨hz, hAW.trans (erase_subset z U)⟩,
          by rw [card_insert_of_notMem (fun h => hzW (hAW h)), hcA]; omega⟩
    · rw [show G r = (H (m - 1 - r)).image (fun S => W \ S) by simp [G, hlo]]
      obtain ⟨hc, hsets⟩ := highRank r htop (by omega)
      refine ⟨(card_image_of_injOn ?_).trans hc, ?_⟩
      · intro S hS T hT heq
        have hCompl := congrArg (fun X : Finset α => W \ X) heq
        rwa [Finset.sdiff_sdiff_eq_self (hsets S hS).1,
          Finset.sdiff_sdiff_eq_self (hsets T hT).1] at hCompl
      · intro S hS
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
        obtain ⟨hAW, hcA⟩ := hsets A hA
        exact ⟨sdiff_subset.trans (erase_subset z U),
          by rw [card_sdiff_of_subset hAW, hW, hcA]; omega⟩
  have hGsep (i j : ℕ) (hi : 3 ≤ i) (hij : i < j) (hj : j ≤ m - 2)
      (S T : Finset α) (hS : S ∈ G i) (hT : T ∈ G j) : ¬ S ⊆ T := by
    intro hsub
    by_cases hjlo : j ≤ h
    · have hilo : i ≤ h := by omega
      simp only [G, ite_eq_left hilo, ite_eq_left hjlo, mem_image] at hS hT
      obtain ⟨A, hA, rfl⟩ := hS
      obtain ⟨B, hB, rfl⟩ := hT
      have hAW := ((lowRank i hi hilo).2 A hA).1
      have hzA : z ∉ A := fun ha => hzW (hAW ha)
      have hAB := (subset_insert_iff_of_notMem hzA).mp ((subset_insert z A).trans hsub)
      exact hLsep (i - 1) (j - 1) (by omega) (by omega) (by omega) A hA B hB hAB
    · simp only [G, ite_eq_right hjlo, mem_image] at hT
      obtain ⟨B, hB, rfl⟩ := hT
      by_cases hilo : i ≤ h
      · simp only [G, ite_eq_left hilo, mem_image] at hS
        obtain ⟨A, _, rfl⟩ := hS
        exact hzW (sdiff_subset (hsub (mem_insert_self z A)))
      · simp only [G, ite_eq_right hilo, mem_image] at hS
        obtain ⟨A, hA, rfl⟩ := hS
        have hAW := ((highRank i (by omega) (by omega)).2 A hA).1
        have hBW := ((highRank j hj (by omega)).2 B hB).1
        exact hHsep (m - 1 - j) (m - 1 - i) (by omega) (by omega) (by omega) B hB A hA
          ((sdiff_subset_sdiff_iff_subset hAW hBW).mp hsub)
  have rankOfMem {r : ℕ} {S : Finset α} (hS : S ∈ F r) :
      (3 ≤ r ∧ r ≤ m - 2) ∧ S ∈ G r := by
    by_cases hr : 3 ≤ r ∧ r ≤ m - 2
    · exact ⟨hr, by simpa [F, hr] using hS⟩
    · simp [F, hr] at hS
  refine ⟨F, ?_, ?_, ?_⟩
  · intro r hr htop
    simpa [F, hr, show r ≤ m - 2 from htop] using hG r hr htop
  · intro i j S T hS hT hne hsub
    obtain ⟨⟨hi, hitop⟩, hSG⟩ := rankOfMem hS
    obtain ⟨⟨hj, hjtop⟩, hTG⟩ := rankOfMem hT
    have hSc := ((hG i hi hitop).2 S hSG).2
    have hTc := ((hG j hj hjtop).2 T hTG).2
    have hcard : S.card ≤ T.card := card_le_card hsub
    by_cases hij : i < j
    · exact hGsep i j hi hij hjtop S T hSG hTG hsub
    · exact hne (eq_of_subset_of_card_le hsub (by omega))
  · intro r hr
    exact ite_eq_right hr

end D5.S3.Combinatorics.Graph.Hypercube.PrescribedRankAntichain
