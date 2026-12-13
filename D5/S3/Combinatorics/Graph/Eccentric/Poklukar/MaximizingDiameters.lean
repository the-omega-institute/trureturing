/- GID: D5/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Eccentric/Poklukar/MaximizingDiameters
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Maximizing trees and diameters for the inverse connective eccentricity index. -/

import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.CaterpillarOptimum
import D5.S3.Combinatorics.Graph.Eccentric.Poklukar.DiameterCandidates

/-! The inverse-index case of Poklukar's Theorem 4.9 and the maximizing
diameters from the residue-class optimization of Equation (8). -/

set_option autoImplicit false

open SimpleGraph
open scoped Classical

namespace Poklukar.Classification

open Poklukar.Caterpillar

private theorem floor_nat_div (a b : ℕ) (hb : 0 < b) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = (a / b : ℕ) := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor
  · rw [le_div_iff₀ hb']
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hb', add_mul]
    simp only [one_mul]
    exact_mod_cast (show a < a / b * b + b by
      have := Nat.mod_add_div a b
      have := Nat.mod_lt a hb
      rw [mul_comm]
      omega)

private theorem ceil_half_succ (q : ℕ) :
    ⌈((q : ℚ) + 1) / 2⌉ = ((q + 2) / 2 : ℕ) := by
  apply Int.ceil_eq_iff.mpr
  simp only [Int.cast_natCast]
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    have h : (q + 2) / 2 * 2 < q + 3 := by omega
    have hc : (((q + 2) / 2 : ℕ) : ℚ) * 2 < (q : ℚ) + 3 := by exact_mod_cast h
    linarith
  · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast (show q + 1 ≤ (q + 2) / 2 * 2 by omega)

private theorem feasibleDiameter_int_iff {n c D : ℕ} (hn : c + 3 ≤ n) :
    FeasibleDiameter n c D ↔ Poklukar.Feasible n c D := by
  have hs : 1 ≤ n + c := by omega
  have hbound : D ≤ n - c - 1 ↔ (D : ℤ) ≤ (n : ℤ) - c - 1 := by omega
  unfold FeasibleDiameter Poklukar.Feasible Poklukar.firstDiameter Poklukar.lastDiameter
  rw [Nat.cast_sub hs, hbound]
  push_cast
  rfl

private theorem int_feasible_ge_two {n c d : ℤ} (hc : 0 < c) (hd : Poklukar.Feasible n c d) :
    2 ≤ d := by
  obtain ⟨hl, hr⟩ := (Poklukar.feasible_iff_leaf_budget hc).mp hd
  by_contra! h
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos hc.le (show d - 1 ≤ 0 by omega)
  omega

/-- The natural graph-score formula and the integer residue formula agree at
every feasible diameter, including full capacity and zero remainder. -/
private theorem publishedScore_eq_arithmetic {n c D : ℕ} (hn : c + 3 ≤ n)
    (hD : FeasibleDiameter n c D) : publishedScore n c D = Poklukar.score n c D := by
  have hi := ((feasibleDiameter_iff n c D).mp hD).2
  have hsub₁ : D ≤ n := by omega
  have hsub₂ : 1 ≤ n - D := by omega
  let K := n - D - 1
  let q := K / c
  let r := K % c
  have hK : (n : ℤ) - 1 - D = (K : ℤ) := by
    dsimp [K]
    rw [Int.ofNat_sub hsub₂, Int.ofNat_sub hsub₁]
    omega
  have hf : ⌊((q : ℚ) + 1) ^ 2 / 4⌋ = (((q + 1) ^ 2 / 4 : ℕ) : ℤ) := by
    have h := floor_nat_div ((q + 1) ^ 2) 4 (by decide)
    push_cast at h
    exact h
  unfold publishedScore Poklukar.score
  dsimp only
  rw [hK, ← Int.natCast_ediv, ← Int.natCast_emod]
  simp only [Int.cast_natCast]
  change _ = 3 * (D : ℚ)^2 / 8 + 3 * D / 2 + Poklukar.parity D / 8 + (K : ℚ) +
    Poklukar.attachment c * ((q : ℚ) * D - (⌊((q : ℚ) + 1)^2 / 4⌋ : ℤ)) +
    Poklukar.attachment r * (D - (⌈((q : ℚ) + 1) / 2⌉ : ℤ))
  rw [hf, ceil_half_succ]
  unfold Poklukar.parity Poklukar.attachment attachmentCoeff rankedEcc rankDepth
  have hpar : (D : ℤ) % 2 = ((D % 2 : ℕ) : ℤ) := (Int.natCast_emod D 2).symm
  rw [hpar]
  have hKR : (K : ℚ) = (n : ℚ) - D - 1 := by
    dsimp [K]
    rw [Nat.cast_sub hsub₂, Nat.cast_sub hsub₁, Nat.cast_one]
  simp only [Int.cast_natCast]
  rw [hKR]
  ring

universe u v

variable {V : Type u} [Fintype V] {n c : ℕ}

local notation "index" => SimpleGraph.Poklukar.inverseIndex

/-- Maximal inverse index over trees on this carrier of the same exact maximum degree. -/
def IsMaximizer (T : SimpleGraph V) : Prop :=
  ∀ H : SimpleGraph V, H.IsTree → H.maxDegree = T.maxDegree → index H ≤ index T

private theorem classical_maxDegree_eq (G : SimpleGraph V) [inst : DecidableRel G.Adj] :
    @SimpleGraph.maxDegree V G _ (Classical.decRel G.Adj) = @SimpleGraph.maxDegree V G _ inst :=
  congrArg (fun i : DecidableRel G.Adj => @SimpleGraph.maxDegree V G _ i) (Subsingleton.elim _ _)

private theorem le_of_isMaximizer {W : Type v} [Fintype W] {T : SimpleGraph V}
    (hmax : IsMaximizer T) {H : SimpleGraph W} (hH : H.IsTree)
    (hcard : Fintype.card W = Fintype.card V) (hdegree : H.maxDegree = T.maxDegree) :
    index H ≤ index T := by
  let e : V ≃ W := Fintype.equivOfCardEq hcard.symm
  let g := Iso.comap e H
  rw [← inverseIndex_iso g]
  exact hmax _ (g.isTree_iff.mpr hH) (g.maxDegree_eq.trans hdegree)

private theorem exists_isMaximizer_of_nonempty {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ H : SimpleGraph V, H.IsTree ∧ H.maxDegree = T.maxDegree ∧ IsMaximizer H := by
  let s := Finset.univ.filter fun G : SimpleGraph V => G.IsTree ∧ G.maxDegree = T.maxDegree
  have ht : T ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, rfl⟩
  obtain ⟨H, hH, hmax⟩ := Finset.exists_max_image s index ⟨T, ht⟩
  obtain ⟨_, htree, hdeg⟩ := Finset.mem_filter.mp hH
  refine ⟨H, htree, hdeg, fun G hG hd => hmax G ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG, hd.trans hdeg⟩

/-- The canonical caterpillar realizes the exact order, maximum degree,
diameter and rational score at every feasible diameter. -/
theorem canonical_realizes_arithmetic {D : ℕ} (hc : 0 < c) (hn : c + 3 ≤ n)
    (hD : FeasibleDiameter n c D) :
    (canonicalCaterpillar n c D).IsTree ∧
      Fintype.card (Trureturing.OpenProblems.BinghamCaterpillarPs3Family.Vertex
        (parts (extend (canonicalCounts (D - 1) c (n - D - 1))))) = n ∧
      (canonicalCaterpillar n c D).maxDegree = c + 2 ∧
      (canonicalCaterpillar n c D).diam = D ∧
      index (canonicalCaterpillar n c D) = Poklukar.score n c D := by
  obtain ⟨ht, hv, hd, hdiam, hscore⟩ := canonical_at_feasible_diameter hc hn hD
  exact ⟨ht, hv, hd, hdiam,
    (inverseIndex_eq_canonicalScore _).trans (hscore.trans (publishedScore_eq_arithmetic hn hD))⟩

private theorem feasible_of_counts {m : ℕ} {k : Fin m → ℕ} (hc : 0 < c)
    (hcap : ∀ i, k i ≤ c) (hfull : ∃ i, k i = c) (htotal : (∑ i, k i) = n - (m + 2)) :
    FeasibleDiameter n c (m + 1) := by
  obtain ⟨i, hi⟩ := hfull
  have hlow : c ≤ ∑ j, k j :=
    hi ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
  have hhi : (∑ j, k j) ≤ m * c := by
    simpa using (Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcap j))
  rw [htotal] at hlow hhi
  exact (feasibleDiameter_iff n c (m + 1)).mpr ((feasible_iff_capacity hc).mpr ⟨hlow, hhi⟩)

set_option maxHeartbeats 2000000 in
/-- Structural direction of Theorem 4.9 for the inverse index, with the full
arithmetic maximizing condition at the realized diameter. -/
private theorem maximizer_has_canonical {T : SimpleGraph V} (hc : 0 < c) (hn : c + 3 ≤ n)
    (hV : Fintype.card V = n) (hT : T.IsTree) (hΔ : T.maxDegree = c + 2)
    (hmax : IsMaximizer T) :
    Nonempty (T ≃g canonicalCaterpillar n c T.diam) ∧
      Poklukar.MaximizesScore n c (T.diam : ℤ) := by
  let : Nonempty V := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp, hpd⟩ := hT.connected.exists_path_of_dist a b
  have hoff (x : V) (hx : x ∉ p.support) : T.degree x = 1 :=
    SimpleGraph.Poklukar.degree_eq_one_of_off_diametral_of_maximizes hT p hp hab hx hmax
  obtain ⟨m, k, hm, ⟨e⟩, hcap, hfull, htotal⟩ :=
    exists_caterpillar_model hT p hp (hpd.trans hab) hab hV hΔ hoff
  have hD : FeasibleDiameter n c T.diam := hm ▸ feasible_of_counts hc hcap hfull htotal
  obtain ⟨hCan, hCanN, hCanΔ, _, hCanScore⟩ := canonical_realizes_arithmetic hc hn hD
  have hle₁ : index (canonicalCaterpillar n c T.diam) ≤ index T :=
    le_of_isMaximizer hmax hCan (hCanN.trans hV.symm)
      ((classical_maxDegree_eq _).trans (hCanΔ.trans hΔ.symm))
  have hrepr : index (Graph (extend k)) = index T := inverseIndex_iso e
  have hDsub : T.diam - 1 = m := by omega
  have hKsub : n - T.diam - 1 = n - (m + 2) := by omega
  have hle₂ : index T ≤ index (canonicalCaterpillar n c T.diam) := by
    rw [← hrepr, inverseIndex_eq_canonicalScore, inverseIndex_eq_canonicalScore]
    unfold canonicalCaterpillar
    rw [hDsub, hKsub]
    exact allocation_score_le hcap htotal
  have hscore := le_antisymm hle₂ hle₁
  have hEq : Poklukar.Caterpillar.inverseIndex (Graph (extend k)) =
      Poklukar.Caterpillar.inverseIndex (canonicalGraph m c (n - (m + 2))) := by
    rw [← inverseIndex_eq_canonicalScore, ← inverseIndex_eq_canonicalScore, hrepr, hscore]
    unfold canonicalCaterpillar
    rw [hDsub, hKsub]
  refine ⟨?_, (feasibleDiameter_int_iff hn).mp hD, ?_⟩
  · obtain ⟨f⟩ := canonical_iso_of_score_eq hc hcap htotal hEq
    unfold canonicalCaterpillar
    rw [hDsub, hKsub]
    exact ⟨e.symm.trans f⟩
  · intro d hd
    have hd0 : 0 ≤ d := le_trans (by decide : (0 : ℤ) ≤ 2)
      (int_feasible_ge_two (by exact_mod_cast hc) hd)
    let D := d.toNat
    have he : (D : ℤ) = d := Int.toNat_of_nonneg hd0
    have hN : FeasibleDiameter n c D := (feasibleDiameter_int_iff hn).mpr (he.symm ▸ hd)
    obtain ⟨hG, hGN, hGΔ, _, hGscore⟩ := canonical_realizes_arithmetic hc hn hN
    have hle := le_of_isMaximizer hmax hG (hGN.trans hV.symm)
      ((classical_maxDegree_eq _).trans (hGΔ.trans hΔ.symm))
    rw [hGscore, he, hscore, hCanScore] at hle
    exact hle

/-- Every canonical graph at an arithmetic optimum globally maximizes the inverse index. -/
private theorem isMaximizer_of_canonical {T : SimpleGraph V} {D : ℕ} (hc : 0 < c) (hn : c + 3 ≤ n)
    (hV : Fintype.card V = n) (hT : T.IsTree) (hΔ : T.maxDegree = c + 2)
    (e : T ≃g canonicalCaterpillar n c D) (hD : Poklukar.MaximizesScore n c D) :
    IsMaximizer T := by
  obtain ⟨H, hH, hHΔ, hmax⟩ := exists_isMaximizer_of_nonempty hT
  have hHΔ' := hHΔ.trans hΔ
  obtain ⟨⟨f⟩, hopt⟩ := maximizer_has_canonical hc hn hV hH hHΔ' hmax
  have hfeas_H := (feasibleDiameter_int_iff hn).mpr hopt.1
  have hfeas_T := (feasibleDiameter_int_iff hn).mpr hD.1
  obtain ⟨_, _, _, _, hscore_H⟩ := canonical_realizes_arithmetic hc hn hfeas_H
  obtain ⟨_, _, _, _, hscore_T⟩ := canonical_realizes_arithmetic hc hn hfeas_T
  have hle : index H ≤ index T := by
    rw [inverseIndex_iso f, inverseIndex_iso e, hscore_H, hscore_T]
    exact hD.2 _ hopt.1
  exact fun G hG hGΔ => (hmax G hG (hGΔ.trans hHΔ.symm)).trans hle

/-- The complete maximizing-tree classification for exactly (4 \leq \Delta \leq n-1).
Every tied arithmetic winner is kept. -/
theorem maximizer_iff {T : SimpleGraph V} {Δ : ℕ} (h4 : 4 ≤ Δ) (hΔn : Δ ≤ n - 1)
    (hV : Fintype.card V = n) (hT : T.IsTree) (hΔ : T.maxDegree = Δ) :
    IsMaximizer T ↔
      Nonempty (T ≃g canonicalCaterpillar n (Δ - 2) T.diam) ∧
      (T.diam : ℤ) ∈ Poklukar.candidates n (Δ - 2 : ℕ) ∧
      ∀ d ∈ Poklukar.candidates n (Δ - 2 : ℕ),
        Poklukar.score n (Δ - 2 : ℕ) d ≤ Poklukar.score n (Δ - 2 : ℕ) T.diam := by
  let c := Δ - 2
  have hc : 0 < c := by dsimp [c]; omega
  have hc₂ : (2 : ℤ) ≤ (c : ℤ) := by dsimp [c]; omega
  have hn : c + 3 ≤ n := by dsimp [c]; omega
  have hd : T.maxDegree = c + 2 := hΔ.trans (by dsimp [c]; omega)
  change IsMaximizer T ↔ Nonempty (T ≃g canonicalCaterpillar n c T.diam) ∧ _
  rw [← Poklukar.maximizesScore_iff hc₂]
  exact ⟨maximizer_has_canonical hc hn hV hT hd, fun ⟨⟨e⟩, hopt⟩ =>
    isMaximizer_of_canonical hc hn hV hT hd e hopt⟩

/-- A proposed candidate belongs to the candidate set and its score dominates
the challenger score at every candidate. -/
def CandidateScoreComparison (n c : ℤ) (challenger winner : ℤ → ℚ) (d : ℤ) : Prop :=
  d ∈ Poklukar.candidates n c ∧ ∀ e ∈ Poklukar.candidates n c, challenger e ≤ winner d

/-- The maximizing diameters of (n)-vertex trees of exact degree (Delta)
are exactly the top-scoring candidates of the residue-class algorithm. -/
theorem maximizing_diameter_iff {Δ : ℕ} (h4 : 4 ≤ Δ) (hΔn : Δ ≤ n - 1) (d : ℤ) :
    (∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = Δ ∧
      (T.diam : ℤ) = d ∧ IsMaximizer T) ↔
      CandidateScoreComparison n (Δ - 2 : ℕ)
        (fun e : ℤ => Poklukar.score n (Δ - 2 : ℕ) e)
        (fun e : ℤ => Poklukar.score n (Δ - 2 : ℕ) e) d := by
  let c := Δ - 2
  have hc₀ : 0 < c := by dsimp [c]; omega
  have hc₂ : (2 : ℤ) ≤ (c : ℤ) := by dsimp [c]; omega
  have hn : c + 3 ≤ n := by dsimp [c]; omega
  have hΔeq : c + 2 = Δ := by dsimp [c]; omega
  change _ ↔ d ∈ Poklukar.candidates n c ∧ _
  rw [← Poklukar.maximizesScore_iff hc₂]
  constructor
  · rintro ⟨T, hT, hdegree, rfl, hmax⟩
    exact (maximizer_has_canonical hc₀ hn (Fintype.card_fin n) hT
      (hdegree.trans hΔeq.symm) hmax).2
  · intro hd
    have hd0 : 0 ≤ d := le_trans (by decide : (0 : ℤ) ≤ 2)
      (int_feasible_ge_two (by exact_mod_cast hc₀) hd.1)
    let D := d.toNat
    have he : (D : ℤ) = d := Int.toNat_of_nonneg hd0
    have hD : Poklukar.MaximizesScore n c D := he.symm ▸ hd
    obtain ⟨hG, hGN, hGΔ, hGdiam, _⟩ :=
      canonical_realizes_arithmetic hc₀ hn ((feasibleDiameter_int_iff hn).mpr hD.1)
    let e := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hGN.symm)
    let S : SimpleGraph (Fin n) := (canonicalCaterpillar n c D).comap e
    let iso : S ≃g canonicalCaterpillar n c D := Iso.comap e _
    have hT := iso.isTree_iff.mpr hG
    have hΔT : @SimpleGraph.maxDegree (Fin n) S _ (Classical.decRel S.Adj) = c + 2 :=
      (classical_maxDegree_eq S).trans (iso.maxDegree_eq.trans hGΔ)
    have hDT := (diam_iso iso).symm.trans hGdiam
    exact ⟨S, hT, hΔT.trans hΔeq, (congrArg Int.ofNat hDT).trans he,
      isMaximizer_of_canonical hc₀ hn (Fintype.card_fin n) hT hΔT iso hD⟩

/-- The admissible class has a maximizer and its value is the maximum
of Equation (8) over the feasible diameters. -/
theorem exists_maximizer_with_score {Δ : ℕ} (h4 : 4 ≤ Δ) (hΔn : Δ ≤ n - 1) :
    ∃ T : SimpleGraph (Fin n), T.IsTree ∧ T.maxDegree = Δ ∧ IsMaximizer T ∧
      Poklukar.MaximizesScore n (Δ - 2 : ℕ) T.diam ∧
      index T = Poklukar.score n (Δ - 2 : ℕ) T.diam := by
  let c := Δ - 2
  have hc : 0 < c := by dsimp [c]; omega
  have hn : c + 3 ≤ n := by dsimp [c]; omega
  have hΔeq : c + 2 = Δ := by dsimp [c]; omega
  let D := n - c - 1
  have hD' : (D : ℤ) = Poklukar.lastDiameter (n : ℤ) (c : ℤ) := by
    unfold D Poklukar.lastDiameter
    omega
  have hD : FeasibleDiameter n c D := (feasibleDiameter_int_iff hn).mpr
    (hD'.symm ▸ Poklukar.feasible_last (by exact_mod_cast hc) (by exact_mod_cast hn))
  obtain ⟨hG, hGN, hGΔ, _, _⟩ := canonical_realizes_arithmetic hc hn hD
  let e := Fintype.equivOfCardEq ((Fintype.card_fin n).trans hGN.symm)
  let S : SimpleGraph (Fin n) := (canonicalCaterpillar n c D).comap e
  let iso : S ≃g canonicalCaterpillar n c D := Iso.comap e _
  have hS := iso.isTree_iff.mpr hG
  have hSΔ : @SimpleGraph.maxDegree (Fin n) S _ (Classical.decRel S.Adj) = c + 2 :=
    (classical_maxDegree_eq S).trans (iso.maxDegree_eq.trans hGΔ)
  obtain ⟨T, hT, hTΔ, hmax⟩ := exists_isMaximizer_of_nonempty hS
  have hΔT := hTΔ.trans hSΔ
  obtain ⟨⟨f⟩, hopt⟩ := maximizer_has_canonical hc hn (Fintype.card_fin n) hT hΔT hmax
  obtain ⟨_, _, _, _, hscore⟩ :=
    canonical_realizes_arithmetic hc hn ((feasibleDiameter_int_iff hn).mpr hopt.1)
  exact ⟨T, hT, hΔT.trans hΔeq, hmax, hopt, (inverseIndex_iso f).trans hscore⟩

end Poklukar.Classification
