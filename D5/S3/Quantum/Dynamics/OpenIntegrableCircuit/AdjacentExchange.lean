/- GID: D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adjacent exchanges have unit depth variation and realize every consecutive depth pair. -/

import D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
The depth of the fixed open integrable circuit is controlled by constant-sign intervals.
At fixed sign counts, adjacent exchanges realize every consecutive pair of feasible depths.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Dynamics.OpenIntegrableCircuit

open D5.S3.Quantum.Dynamics.OpenIntegrableCircuitDepthRefutation
open D5.S3.Quantum.Dynamics.OpenIntegrableCircuitMinDepth

/-- The placements exchange opposite signs at two consecutive sites in `1, …, N`, preserving
membership everywhere else. -/
def AdjacentExchange (N : ℕ) (S T : Finset ℕ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ i < N ∧ (i ∈ S ↔ i + 1 ∉ S) ∧
    (i ∈ T ↔ i + 1 ∈ S) ∧ (i + 1 ∈ T ↔ i ∈ S) ∧
    ∀ j, j ≠ i → j ≠ i + 1 → (j ∈ T ↔ j ∈ S)

private theorem exchange_symm {N : ℕ} {S T : Finset ℕ} (h : AdjacentExchange N S T) :
    AdjacentExchange N T S := by
  obtain ⟨i, hi, hiN, hOpp, hLeft, hRight, hOther⟩ := h
  exact ⟨i, hi, hiN, by tauto, hRight.symm, hLeft.symm, fun j hj hj' => (hOther j hj hj').symm⟩

private theorem trim_constant {P Q : ℕ → Prop} {i a b : ℕ} (hab : a ≤ b)
    (hOpp : ¬ (P i ∧ P (i + 1))) (hOther : ∀ j, j ≠ i → j ≠ i + 1 → P j → Q j)
    (hP : ∀ j, a < j → j ≤ b → P j) :
    ∃ c d : ℕ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ b - a ≤ d - c + 1 ∧
      ∀ j, c < j → j ≤ d → Q j := by
  by_cases hLeft : a < i ∧ i ≤ b
  · have hend : b = i := by
      by_contra h
      exact hOpp ⟨hP i hLeft.1 hLeft.2, hP (i + 1) (by omega) (by omega)⟩
    refine ⟨a, b - 1, le_rfl, by omega, by omega, by omega, ?_⟩
    intro j hj₁ hj₂
    exact hOther j (by omega) (by omega) (hP j hj₁ (by omega))
  · by_cases hRight : a < i + 1 ∧ i + 1 ≤ b
    · have hend : a = i := by omega
      refine ⟨a + 1, b, by omega, by omega, le_rfl, by omega, ?_⟩
      intro j hj₁ hj₂
      exact hOther j (by omega) (by omega) (hP j (by omega) hj₂)
    · refine ⟨a, b, le_rfl, hab, le_rfl, by omega, ?_⟩
      intro j hj₁ hj₂
      exact hOther j (by rintro rfl; exact hLeft ⟨hj₁, hj₂⟩)
        (by intro he; exact hRight ⟨he ▸ hj₁, he ▸ hj₂⟩) (hP j hj₁ hj₂)

private theorem runCap_exchange {N L : ℕ} {S T : Finset ℕ} (h : AdjacentExchange N S T)
    (hCap : RunCap N S L) : RunCap N T (L + 1) := by
  obtain ⟨i, _, _, hOpp, hLeft, hRight, hOther⟩ := h
  intro a b hab hb hSign
  have transfer (P Q : ℕ → Prop) (hP : ∀ j, a < j → j ≤ b → P j)
      (hMixed : ¬ (P i ∧ P (i + 1))) (hSame : ∀ j, j ≠ i → j ≠ i + 1 → P j → Q j)
      (hOld : ∀ c d, c ≤ d → d ≤ N → (∀ j, c < j → j ≤ d → Q j) → d - c < L) :
      b - a < L + 1 := by
    obtain ⟨c, d, _, hcd, hdb, hLength, hQ⟩ := trim_constant hab hMixed hSame hP
    have := hOld c d hcd (hdb.trans hb) hQ
    omega
  rcases hSign with hSign | hSign
  · exact transfer (· ∈ T) (· ∈ S) hSign (by tauto)
      (fun j hj hj' => (hOther j hj hj').mp) (fun c d hcd hd hQ => hCap c d hcd hd (.inl hQ))
  · exact transfer (· ∉ T) (· ∉ S) hSign (by tauto)
      (fun j hj hj' => (hOther j hj hj').not.mp)
      (fun c d hcd hd hQ => hCap c d hcd hd (.inr hQ))

/-- The actual circuit depths differ by at most one in either direction. -/
theorem depth_adjacentExchange (N : ℕ) (S T : Finset ℕ) (h : AdjacentExchange N S T) :
    depth N (circuit N T) ≤ depth N (circuit N S) + 1 ∧
      depth N (circuit N S) ≤ depth N (circuit N T) + 1 := by
  have step {U V : Finset ℕ} (he : AdjacentExchange N U V) :
      depth N (circuit N V) ≤ depth N (circuit N U) + 1 :=
    (depth_le_iff_runCap N V _).mpr
      (runCap_exchange he ((depth_le_iff_runCap N U _).mp le_rfl))
  exact ⟨step h, step (exchange_symm h)⟩

private theorem card_prefix (k : ℕ) : (Finset.Icc 1 k).card = k := by simp

private theorem depth_le_grouped (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    depth N (circuit N S) ≤ 1 + max S.card (N - S.card) := by
  apply (depth_le_iff_runCap N S _).mpr
  intro a b hab hb hSign
  have hcard : (Finset.Icc (a + 1) b).card = b - a := by simp [Nat.card_Icc]
  rcases hSign with hPlus | hMinus
  · have hSub : Finset.Icc (a + 1) b ⊆ S := by
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      exact hPlus j (by omega) hj₂
    have h := Finset.card_le_card hSub
    rw [hcard] at h
    simpa only [Nat.add_comm 1] using Nat.lt_succ_of_le (h.trans (le_max_left _ (N - S.card)))
  · have hSub : Finset.Icc (a + 1) b ⊆ Finset.Icc 1 N \ S := by
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hMinus j (by omega) hj₂⟩
    have h := Finset.card_le_card hSub
    rw [hcard, Finset.card_sdiff_of_subset hS, card_prefix] at h
    simpa only [Nat.add_comm 1] using Nat.lt_succ_of_le (h.trans (le_max_right S.card _))

private theorem depth_grouped {N κ : ℕ} (hκ : κ ≤ N) :
    depth N (circuit N (Finset.Icc 1 κ)) = 1 + max κ (N - κ) := by
  have hSub : Finset.Icc 1 κ ⊆ Finset.Icc 1 N := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hj₁, hj₂.trans hκ⟩
  apply le_antisymm
  · simpa only [card_prefix] using depth_le_grouped N _ hSub
  · have hCap := (depth_le_iff_runCap N (Finset.Icc 1 κ) _).mp le_rfl
    have hPlus := hCap 0 κ (Nat.zero_le κ) hκ (.inl fun j hj₁ hj₂ =>
      Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩)
    have hMinus := hCap κ N hκ le_rfl (.inr fun j hj₁ _ hj =>
      (Nat.not_le_of_gt hj₁) (Finset.mem_Icc.mp hj).2)
    omega

private theorem min_depth_attained {N κ : ℕ} (hκ : κ ≤ N) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = κ ∧
      depth N (circuit N S) = 1 + N / (min κ (N - κ) + 1) := by
  have hNonempty : {d | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = κ ∧
      depth N (circuit N S) = d}.Nonempty := by
    refine ⟨_, Finset.Icc 1 κ, ?_, card_prefix κ, rfl⟩
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hj₁, hj₂.trans hκ⟩
  have h := Nat.sInf_mem hNonempty
  change ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = κ ∧
    depth N (circuit N S) = minDepth N κ at h
  simpa only [minDepth_all N κ hκ, Nat.add_comm] using h

private theorem exchange_erase_insert {N i : ℕ} {S : Finset ℕ}
    (hi : 1 ≤ i) (hiN : i < N) (hLeft : i ∉ S) (hRight : i + 1 ∈ S) :
    AdjacentExchange N S (insert i (S.erase (i + 1))) := by
  refine ⟨i, hi, hiN, by simp [hLeft, hRight], by simp [hRight],
    by simp [hLeft], ?_⟩
  intro j hj hj'
  simp [hj, hj']

private theorem prefix_of_no_inversion {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hSorted : ∀ i, 1 ≤ i → i < N → i + 1 ∈ S → i ∈ S) :
    S = Finset.Icc 1 S.card := by
  have hDown (j : ℕ) (hj : j ∈ S) : ∀ i, 1 ≤ i → i ≤ j → i ∈ S := by
    have hjN := (Finset.mem_Icc.mp (hS hj)).2
    induction j with
    | zero => intro i hi hij; omega
    | succ j ih =>
      intro i hi hij
      by_cases h : i = j + 1
      · simpa only [h] using hj
      · have hj' : j ∈ S := hSorted j (by omega) (by omega) hj
        exact ih hj' (by omega) i hi (by omega)
  by_cases hEmpty : S.Nonempty
  · let j := S.max' hEmpty
    have hj : j ∈ S := S.max'_mem hEmpty
    have he : S = Finset.Icc 1 j := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hi)).1, S.le_max' i hi⟩
      · intro hi
        obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
        exact hDown j hj i hi₁ hi₂
    have hc : S.card = j := by rw [he, card_prefix]
    exact hc ▸ he
  · rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty]
    simp

private theorem crossing_from {N κ d : ℕ} (hκ : κ ≤ N) (hHigh : d < 1 + max κ (N - κ))
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hCard : S.card = κ)
    (hLow : depth N (circuit N S) ≤ d) :
    ∃ U V : Finset ℕ, U ⊆ Finset.Icc 1 N ∧ V ⊆ Finset.Icc 1 N ∧
      U.card = κ ∧ V.card = κ ∧ AdjacentExchange N U V ∧
      depth N (circuit N U) = d ∧ depth N (circuit N V) = d + 1 := by
  classical
  have hMove : ∃ i, 1 ≤ i ∧ i < N ∧ i ∉ S ∧ i + 1 ∈ S := by
    by_contra h
    have he := prefix_of_no_inversion hS (fun i hi hiN hj => by
      by_contra hni
      exact h ⟨i, hi, hiN, hni, hj⟩)
    rw [hCard] at he
    rw [he, depth_grouped hκ] at hLow
    omega
  obtain ⟨i, hi, hiN, hiS, hiSucc⟩ := hMove
  let T := insert i (S.erase (i + 1))
  have hFresh : i ∉ S.erase (i + 1) := fun hm => hiS (Finset.mem_of_mem_erase hm)
  have hT : T ⊆ Finset.Icc 1 N := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_Icc.mpr ⟨hi, by omega⟩
    · exact hS (Finset.mem_of_mem_erase hj)
  have hCardT : T.card = κ := by
    rw [Finset.card_insert_of_notMem hFresh, Finset.card_erase_add_one hiSucc, hCard]
  have hSwap : AdjacentExchange N S T := exchange_erase_insert hi hiN hiS hiSucc
  by_cases h : depth N (circuit N T) ≤ d
  · have hMeasure : T.sum (fun j => j) + 1 = S.sum (fun j => j) := by
      calc
        _ = (S.erase (i + 1)).sum (fun j => j) + (i + 1) := by
          rw [Finset.sum_insert hFresh]
          change i + _ + 1 = _
          rw [Nat.add_comm i, Nat.add_assoc]
        _ = _ := Finset.sum_erase_add S (fun j => j) hiSucc
    have hDecrease : T.sum (fun j => j) < S.sum (fun j => j) :=
      Nat.lt_of_succ_le hMeasure.le
    exact crossing_from hκ hHigh T hT hCardT h
  · obtain ⟨hUp, _⟩ := depth_adjacentExchange N S T hSwap
    exact ⟨S, T, hS, hT, hCard, hCardT, hSwap, by omega, by omega⟩
termination_by S.sum (fun j => j)
decreasing_by exact hDecrease

/-- A feasible exchange from depth `d` to `d + 1` exists exactly when the sign count
fits the chain and `d` lies in the feasible depth interval below its upper endpoint. -/
theorem exists_adjacentExchange_depth_succ (N κ d : ℕ) :
    (∃ S T : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ T ⊆ Finset.Icc 1 N ∧
      S.card = κ ∧ T.card = κ ∧ AdjacentExchange N S T ∧
      depth N (circuit N S) = d ∧ depth N (circuit N T) = d + 1) ↔
      κ ≤ N ∧ 1 + N / (min κ (N - κ) + 1) ≤ d ∧ d < 1 + max κ (N - κ) := by
  constructor
  · rintro ⟨S, T, hS, hT, hCardS, hCardT, _, hDepthS, hDepthT⟩
    have hκ : κ ≤ N := by simpa only [hCardS, card_prefix] using Finset.card_le_card hS
    have hMin : minDepth N κ ≤ d := Nat.sInf_le ⟨S, hS, hCardS, hDepthS⟩
    rw [minDepth_all N κ hκ, Nat.add_comm] at hMin
    have hMax := depth_le_grouped N T hT
    rw [hDepthT, hCardT] at hMax
    exact ⟨hκ, hMin, Nat.lt_of_succ_le hMax⟩
  · rintro ⟨hκ, hLow, hHigh⟩
    obtain ⟨S, hS, hCard, hDepth⟩ := min_depth_attained hκ
    exact crossing_from hκ hHigh S hS hCard (hDepth ▸ hLow)

/-- When the sign count fits the chain, the feasible depths run from the known minimum
through one plus the size of the larger sign fiber. -/
theorem exists_depth_iff (N κ d : ℕ) :
    (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ S.card = κ ∧ depth N (circuit N S) = d) ↔
      κ ≤ N ∧ 1 + N / (min κ (N - κ) + 1) ≤ d ∧ d ≤ 1 + max κ (N - κ) := by
  constructor
  · rintro ⟨S, hS, hCard, rfl⟩
    have hκ : κ ≤ N := by simpa only [hCard, card_prefix] using Finset.card_le_card hS
    have hMin : minDepth N κ ≤ depth N (circuit N S) := Nat.sInf_le ⟨S, hS, hCard, rfl⟩
    rw [minDepth_all N κ hκ, Nat.add_comm] at hMin
    exact ⟨hκ, hMin, hCard ▸ depth_le_grouped N S hS⟩
  · rintro ⟨hκ, hLow, hHigh⟩
    rcases lt_or_eq_of_le hHigh with h | rfl
    · obtain ⟨S, _, hS, _, hCard, _, _, hDepth, _⟩ :=
        (exists_adjacentExchange_depth_succ N κ d).mpr ⟨hκ, hLow, h⟩
      exact ⟨S, hS, hCard, hDepth⟩
    · refine ⟨Finset.Icc 1 κ, ?_, card_prefix κ, depth_grouped hκ⟩
      intro j hj
      obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨hj₁, hj₂.trans hκ⟩

private theorem depth_exchanged_grouped {N κ : ℕ} (hκ : 0 < κ) (hκN : κ < N) :
    depth N (circuit N (insert (κ + 1) (Finset.Icc 1 (κ - 1)))) =
      1 + max 1 (max (κ - 1) (N - κ - 1)) := by
  let T := insert (κ + 1) (Finset.Icc 1 (κ - 1))
  have hMem (j : ℕ) : j ∈ T ↔ j = κ + 1 ∨ 1 ≤ j ∧ j ≤ κ - 1 := by
    simp [T]
  have hMiddle : κ ∉ T := by simp [hMem]; omega
  have hNext : κ + 1 ∈ T := (hMem _).mpr (.inl rfl)
  change depth N (circuit N T) = _
  apply le_antisymm
  · apply (depth_le_iff_runCap N T _).mpr
    intro a b hab hb hSign
    by_cases hEmpty : a = b
    · omega
    rcases hSign with hPlus | hMinus
    · rcases (hMem _).mp (hPlus (a + 1) (by omega) (by omega)) with h | ⟨_, h⟩
      · have hEnd : b ≤ κ + 1 := by
          by_contra! hEnd
          have := (hMem _).mp (hPlus (κ + 2) (by omega) (by omega))
          omega
        omega
      · have hEnd : b ≤ κ - 1 := by
          by_contra! hEnd
          exact hMiddle (hPlus κ (by omega) (by omega))
        omega
    · have hStart : a + 1 = κ ∨ κ + 2 ≤ a + 1 := by
        have h := hMinus (a + 1) (by omega) (by omega)
        rw [hMem] at h
        omega
      rcases hStart with h | h
      · have hEnd : b ≤ κ := by
          by_contra! hEnd
          exact hMinus (κ + 1) (by omega) (by omega) hNext
        omega
      · omega
  · have hCap := (depth_le_iff_runCap N T _).mp le_rfl
    have hLeft := hCap 0 (κ - 1) (by omega) (by omega)
      (.inl fun j hj₁ hj₂ => (hMem j).mpr (.inr ⟨hj₁, hj₂⟩))
    have hRight := hCap (κ + 1) N (by omega) le_rfl
      (.inr fun j hj₁ _ hj => by have := (hMem j).mp hj; omega)
    have hOne := hCap (κ - 1) κ (by omega) (by omega)
      (.inr fun j hj₁ hj₂ => by rwa [show j = κ by omega])
    omega

/-- Swapping at the boundary of the two nonempty grouped blocks leaves outer blocks of lengths
`κ - 1` and `N - κ - 1` and two singletons. This gives the exact depths on both sides. -/
theorem grouped_boundary_exchange (N κ : ℕ) (hκ : 0 < κ) (hκN : κ < N) :
    let S := Finset.Icc 1 κ
    let T := insert (κ + 1) (Finset.Icc 1 (κ - 1))
    AdjacentExchange N S T ∧ S ⊆ Finset.Icc 1 N ∧ T ⊆ Finset.Icc 1 N ∧
      S.card = κ ∧ T.card = κ ∧
      depth N (circuit N S) = 1 + max κ (N - κ) ∧
      depth N (circuit N T) = 1 + max 1 (max (κ - 1) (N - κ - 1)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, card_prefix κ, ?_, depth_grouped hκN.le, depth_exchanged_grouped hκ hκN⟩
  · refine ⟨κ, hκ, hκN, by simp [Finset.mem_Icc]; omega,
      by simp [Finset.mem_Icc]; omega, by simp [Finset.mem_Icc]; omega, ?_⟩
    intro j hj hj'
    simp only [Finset.mem_insert, Finset.mem_Icc, hj', false_or]
    omega
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hj₁, by omega⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨hj₁, by omega⟩
  · rw [Finset.card_insert_of_notMem (by simp; omega), card_prefix]
    omega

/-- A feasible fixed-cardinality class admits an exchange exactly when it has both signs. -/
theorem exists_adjacentExchange_iff (N κ : ℕ) :
    (∃ S T : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ T ⊆ Finset.Icc 1 N ∧
      S.card = κ ∧ T.card = κ ∧ AdjacentExchange N S T) ↔ 0 < κ ∧ κ < N := by
  constructor
  · rintro ⟨S, T, hS, _, hCard, _, i, hi, hiN, hOpp, _, _, _⟩
    have hSites (j : ℕ) (hj : j = i ∨ j = i + 1) : j ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hSome : S.Nonempty := by
      by_cases h : i + 1 ∈ S
      · exact ⟨_, h⟩
      · exact ⟨_, hOpp.mpr h⟩
    have hProper : S ⊂ Finset.Icc 1 N := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hS, fun he => ?_⟩
      exact (hOpp.mp (he ▸ hSites i (.inl rfl))) (he ▸ hSites (i + 1) (.inr rfl))
    have hPos := Finset.card_pos.mpr hSome
    have hLt := Finset.card_lt_card hProper
    rw [hCard, card_prefix] at hLt
    exact ⟨hCard ▸ hPos, hLt⟩
  · rintro ⟨hκ, hκN⟩
    obtain ⟨he, hS, hT, hcS, hcT, _, _⟩ := grouped_boundary_exchange N κ hκ hκN
    exact ⟨_, _, hS, hT, hcS, hcT, he⟩

/-- There exists a feasible exchange that changes depth exactly when the chain has both
signs and length at least three.
The mixed length-two chain admits exchanges, all with depth two. -/
theorem exists_adjacentExchange_depth_ne_iff (N κ : ℕ) :
    (∃ S T : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ T ⊆ Finset.Icc 1 N ∧
      S.card = κ ∧ T.card = κ ∧ AdjacentExchange N S T ∧
      depth N (circuit N S) ≠ depth N (circuit N T)) ↔
    0 < κ ∧ κ < N ∧ 3 ≤ N := by
  constructor
  · rintro ⟨S, T, hS, hT, hcS, hcT, he, hne⟩
    obtain ⟨hκ, hκN⟩ := (exists_adjacentExchange_iff N κ).mp ⟨S, T, hS, hT, hcS, hcT, he⟩
    refine ⟨hκ, hκN, ?_⟩
    by_contra! hN
    have hN2 : N = 2 := by omega
    have hk1 : κ = 1 := by omega
    subst hN2
    subst hk1
    obtain ⟨_, hSlo, hShi⟩ := (exists_depth_iff 2 1 _).mp ⟨S, hS, hcS, rfl⟩
    obtain ⟨_, hTlo, hThi⟩ := (exists_depth_iff 2 1 _).mp ⟨T, hT, hcT, rfl⟩
    exact hne (le_antisymm (hShi.trans hTlo) (hThi.trans hSlo))
  · rintro ⟨hκ, hκN, hN⟩
    obtain ⟨he, hS, hT, hcS, hcT, hdS, hdT⟩ := grouped_boundary_exchange N κ hκ hκN
    exact ⟨_, _, hS, hT, hcS, hcT, he, by omega⟩

end D5.S3.Quantum.Dynamics.OpenIntegrableCircuit
