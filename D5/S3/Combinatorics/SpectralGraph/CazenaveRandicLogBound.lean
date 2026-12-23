/- GID: D5/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CazenaveRandicLogBound
   mirror-E: none(waiver:degree-product-spread-escape-witness)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Log.Basic]
   utility: none
   digest: Strict logarithmic Randic bound with spread and maximum-degree corrections. -/

import D5.S3.Combinatorics.SpectralGraph.CazenaveRandicSpectralBound
import D5.S3.Combinatorics.SignedGraphSpectral.HuHanSquareEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Cazenave, arXiv:2611.03879v2, Table 1 row 29 (corpus #708250).
The proof uses Favaron–Mahéo–Saclé's inequality and the negative square-energy
bound of Liu–Tang–Zhang, arXiv:2607.18031v1, Theorem 1.2, via the existing DNN fold.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound

open Matrix Finset SimpleGraph RHLinalg
open scoped BigOperators Matrix
open D5.S3.Combinatorics.SpectralGraph.CazenaveRandicSpectralBound
  (adjEig randic spectral_upper_of_supersolution)
open D5.S3.Combinatorics.SignedGraphSpectral.HuHanSquareEnergy
open Gram DNN

private theorem rayleigh {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (x : Fin (n+2) → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) ≤ adjEig G 0 * (x ⬝ᵥ x) := by
  have hA := G.isHermitian_adjMatrix ℝ
  have h := RHLinalg.hermForm_le_of_eigenvalues_le hA
    (θ := adjEig G 0) (fun i => hA.eigenvalues₀_antitone (Fin.zero_le _)) x
  simpa only [RHLinalg.hermForm, star_trivial, RCLike.re_to_real,
    Real.norm_eq_abs, sq_abs, dotProduct, ← pow_two] using h

private theorem edgeSum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin n → ℝ) (hf : ∀ u v, f u v = f v u) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ u, ∑ v, G.adjMatrix ℝ u v * f u v := by
  classical
  simp only [adjMatrix_apply, ite_mul, one_mul, zero_mul]
  have hdarts : (∑ u, ∑ v, if G.Adj u v then f u v else 0) =
      ∑ d : G.Dart, f d.fst d.snd := by
    convert (sum_adj G f) using 1
    · apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases h : G.Adj u v <;> simp [h]
    · exact sum_congr (by ext d; simp) (fun _ _ => rfl)
  rw [hdarts]
  calc
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
        ∑ d : G.Dart, Sym2.lift ⟨f, hf⟩ d.edge := by
      convert (sum_darts G (Sym2.lift ⟨f, hf⟩)).symm using 1
      · congr 1
        exact sum_congr (by ext e; simp) (fun _ _ => rfl)
      · exact sum_congr (by ext d; simp) (fun _ _ => rfl)
    _ = _ := sum_congr rfl (fun _ _ => rfl)

private def pairSpread {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (p : (Fin (n+2) × Fin (n+2)) × (Fin (n+2) × Fin (n+2))) : ℝ :=
  if G.Adj p.1.1 p.1.2 ∧ G.Adj p.2.1 p.2.2 then
    (Real.sqrt ((G.degree p.1.1 : ℝ) * G.degree p.1.2) -
      Real.sqrt ((G.degree p.2.1 : ℝ) * G.degree p.2.2))^2
  else 0

/-- Largest squared difference of the square roots of two edge degree products.
The zero default also defines the function for graphs without edges. -/
def edgeSpread {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj] : ℝ :=
  max 0 ((univ.image (pairSpread G)).max' (univ_nonempty.image _))

/-- The square-root degree test vector gives the Favaron–Mahéo–Saclé bound
and an estimate of the spread of edge degree products by its deficit. -/
private theorem favaron {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (hc : G.Connected) :
    0 < adjEig G 0 ∧ (G.edgeFinset.card : ℝ) ≤ adjEig G 0 * randic G ∧
      edgeSpread G ≤ 8 * adjEig G 0 * (G.maxDegree : ℝ) *
        (adjEig G 0 * randic G - G.edgeFinset.card) := by
  classical
  let A := G.adjMatrix ℝ
  let l := adjEig G 0
  let d : Fin (n+2) → ℝ := fun u => G.degree u
  let m : ℝ := G.edgeFinset.card
  have hd (u : Fin (n+2)) : 0 < d u := by
    dsimp [d]
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial u
  let y : Fin (n+2) → ℝ := fun u => Real.sqrt (d u)
  have hray := rayleigh G y
  have hdeg : ∑ u, d u = 2 * m := by
    dsimp [d, m]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hyy : y ⬝ᵥ y = 2 * m := by
    simp only [dotProduct, y]
    rw [← hdeg]
    exact sum_congr rfl fun u _ => Real.mul_self_sqrt (hd u).le
  let S := ∑ u, ∑ v, A u v * (y u * y v)
  have hyAy : y ⬝ᵥ (A *ᵥ y) = S := by
    simp only [dotProduct, mulVec, Finset.mul_sum, S]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  have hR : 2 * randic G = ∑ u, ∑ v, A u v * (1 / Real.sqrt (d u * d v)) :=
    edgeSum G _ _
  have hrow (u : Fin (n+2)) : ∑ v, A u v = d u := by
    have hh := G.adjMatrix_mulVec_const_apply (a := (1 : ℝ)) (v := u)
    simpa [A, d, mulVec, dotProduct] using hh
  have hA2m : ∑ u, ∑ v, A u v = 2 * m := by
    simp_rw [hrow]
    exact hdeg
  have hS : S ≤ l * (2 * m) := by
    rw [← hyAy, ← hyy]
    exact hray
  obtain ⟨v, hv⟩ := (G.degree_pos_iff_exists_adj 0).mp
    (hc.preconnected.degree_pos_of_nontrivial 0)
  have hypos (u : Fin (n+2)) : 0 < y u := Real.sqrt_pos.mpr (hd u)
  have hterm (u v : Fin (n+2)) : 0 ≤ A u v * (y u * y v) := by
    have hA : 0 ≤ A u v := by
      simp only [A, adjMatrix_apply]
      split <;> norm_num
    positivity
  have hSpos : 0 < S := by
    apply sum_pos' (fun u _ => sum_nonneg fun v _ => hterm u v)
    refine ⟨0, mem_univ _, sum_pos' (fun v _ => hterm 0 v) ⟨v, mem_univ _, ?_⟩⟩
    simp [A, adjMatrix_apply, hv]
    exact mul_pos (hypos 0) (hypos v)
  have hm : 0 < m := by
    have hm0 : 0 ≤ m := by positivity
    by_contra! hn
    have hz : m = 0 := le_antisymm hn hm0
    rw [hz, mul_zero, mul_zero] at hS
    linarith
  have hl : 0 < l := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (by positivity))) (hSpos.trans_le hS)
  have hpt (u v : Fin (n+2)) :
      A u v * 2 ≤ A u v * (y u * y v) / l +
        l * (A u v * (1 / Real.sqrt (d u * d v))) := by
    by_cases h : G.Adj u v
    · simp only [A, adjMatrix_apply, h, ite_true, one_mul]
      rw [Real.sqrt_mul (hd u).le]
      change 2 ≤ y u * y v / l + l * (1 / (y u * y v))
      have ha := mul_pos (hypos u) (hypos v)
      rw [show y u * y v / l + l * (1 / (y u * y v)) =
        ((y u * y v)^2 + l^2) / (l * (y u * y v)) by field_simp]
      apply (le_div_iff₀ (mul_pos hl ha)).mpr
      nlinarith [sq_nonneg (y u * y v - l)]
    · simp [A, adjMatrix_apply, h]
  have hsum : ∑ u, ∑ v, A u v * 2 ≤ S / l + l * (2 * randic G) := by
    rw [hR, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_le_sum
    intro u _
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_le_sum fun v _ => hpt u v
  have h4m : ∑ u, ∑ v, A u v * 2 = 2 * (2 * m) := by
    rw [← hA2m, Finset.mul_sum]
    apply sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun v _ => mul_comm _ _
  have hSl : S / l ≤ 2 * m := (div_le_iff₀ hl).mpr (by linarith only [hS])
  have hm : m ≤ l * randic G := by linarith
  refine ⟨hl, hm, ?_⟩
  let f (u v : Fin (n+2)) : ℝ :=
    A u v * (y u * y v) / l + l * (A u v * (1 / Real.sqrt (d u * d v))) - A u v * 2
  have hfnonneg (u v : Fin (n+2)) : 0 ≤ f u v := sub_nonneg.mpr (hpt u v)
  have hF : (∑ u, ∑ v, f u v) ≤ 2 * (l * randic G - m) := by
    have he : (∑ u, ∑ v, f u v) = S / l + l * (2 * randic G) - 2 * (2 * m) := by
      simp only [f, sum_sub_distrib, sum_add_distrib, ← sum_div, ← mul_sum]
      rw [← hR, h4m]
    rw [he]
    linarith
  have hD : (0 : ℝ) ≤ G.maxDegree := by positivity
  have hsingle (u v : Fin (n+2)) (huv : G.Adj u v) :
      (y u * y v - l)^2 ≤ 2 * l * (G.maxDegree : ℝ) * (l * randic G - m) := by
    have hterm : f u v ≤ 2 * (l * randic G - m) := by
      calc
        f u v ≤ ∑ w, f u w := single_le_sum (fun w _ => hfnonneg u w) (mem_univ v)
        _ ≤ ∑ z, ∑ w, f z w := single_le_sum
          (fun z _ => sum_nonneg (fun w _ => hfnonneg z w)) (mem_univ u)
        _ ≤ _ := hF
    have ha : 0 < y u * y v := mul_pos (hypos u) (hypos v)
    have hadeg : y u * y v ≤ (G.maxDegree : ℝ) := by
      have hu : d u ≤ (G.maxDegree : ℝ) := by
        dsimp [d]
        exact_mod_cast G.degree_le_maxDegree u
      have hv : d v ≤ (G.maxDegree : ℝ) := by
        dsimp [d]
        exact_mod_cast G.degree_le_maxDegree v
      change Real.sqrt (d u) * Real.sqrt (d v) ≤ _
      calc
        _ ≤ Real.sqrt (G.maxDegree : ℝ) * Real.sqrt (G.maxDegree : ℝ) :=
          mul_le_mul (Real.sqrt_le_sqrt hu) (Real.sqrt_le_sqrt hv)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := Real.mul_self_sqrt hD
    have hf : f u v = (y u * y v - l)^2 / (l * (y u * y v)) := by
      simp only [f, A, adjMatrix_apply, huv, ite_true, one_mul, Real.sqrt_mul (hd u).le]
      change y u * y v / l + l * (1 / (y u * y v)) - 2 = _
      field_simp [hl.ne', (hypos u).ne', (hypos v).ne']
      ring
    rw [hf] at hterm
    have h := (div_le_iff₀ (mul_pos hl ha)).mp hterm
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hadeg hl.le)
      (show 0 ≤ 2 * (l * randic G - m) by linarith)
    nlinarith only [h, hmul]
  unfold edgeSpread
  apply max_le
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl.le) hD) (sub_nonneg.mpr hm)
  · apply max'_le
    intro x hx
    obtain ⟨⟨⟨u,v⟩,⟨w,z⟩⟩, _, rfl⟩ := mem_image.mp hx
    unfold pairSpread
    split
    · rename_i h
      rw [Real.sqrt_mul (hd u).le, Real.sqrt_mul (hd w).le]
      change (y u * y v - y w * y z)^2 ≤ _
      nlinarith only [hsingle u v h.1, hsingle w z h.2,
        sq_nonneg (y u * y v + y w * y z - 2*l)]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl.le) hD) (sub_nonneg.mpr hm)

private theorem top_le_maxDegree {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj] :
    adjEig G 0 ≤ (G.maxDegree : ℝ) := by
  let hA := G.isHermitian_adjMatrix ℝ
  let i : Fin (n+2) := Fintype.equivOfCardEq (Fintype.card_fin _) (Fin.cast (Fintype.card_fin _).symm 0)
  have h := spectral_upper_of_supersolution (G.adjMatrix ℝ) hA
    (fun _ => 1) (G.maxDegree : ℝ) (fun _ => zero_lt_one)
    (fun u v => by simp only [adjMatrix_apply]; split <;> norm_num)
    (fun u => by
      rw [G.adjMatrix_mulVec_apply]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast G.degree_le_maxDegree u) i
  simpa only [adjEig, Matrix.IsHermitian.eigenvalues, i, Equiv.symm_apply_apply] using h

private def negEnergy {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin (n+2), if adjEig G i < 0 then (adjEig G i)^2 else 0

section

variable {n : ℕ}
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- Reindex the ordinary adjacency spectrum by its decreasing algebraic order.
This preserves each occurrence even when eigenvalues coincide. -/
private theorem eigenvalueSum (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (f : ℝ → ℝ) :
    (∑ i : Fin (n+2), f ((G.isHermitian_adjMatrix ℝ).eigenvalues i)) =
      ∑ i : Fin (n+2), f (adjEig G i) := by
  let hA := G.isHermitian_adjMatrix ℝ
  let e : Fin (Fintype.card (Fin (n+2))) ≃ Fin (n+2) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let e' : Fin (Fintype.card (Fin (n+2))) ≃ Fin (n+2) :=
    finCongr (Fintype.card_fin _)
  refine Fintype.sum_equiv (e.symm.trans e') _ _ (fun i => ?_)
  change f (hA.eigenvalues₀ (e.symm i)) =
    f (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (n+2)).symm (e' (e.symm i))))
  congr 2

end

private theorem traceSquares {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj] :
    ∑ i : Fin (n+2), (adjEig G i)^2 = 2 * (G.edgeFinset.card : ℝ) := by
  let hA := G.isHermitian_adjMatrix ℝ
  have hs : G.adjMatrix ℝ * G.adjMatrix ℝ = RHLinalg.specMap hA (fun x => x^2) := by
    rw [show (fun x : ℝ => x^2) = id * id from funext (fun x => pow_two x),
      RHLinalg.specMap_mul, RHLinalg.specMap_id]
  have ht : trace (G.adjMatrix ℝ * G.adjMatrix ℝ) = ∑ i : Fin (n+2), (hA.eigenvalues i)^2 := by
    rw [hs]
    exact RHLinalg.rtrace_specMap hA (fun x => x^2)
  rw [eigenvalueSum G (fun x => x^2)] at ht
  rw [← ht]
  simp only [trace, diag_apply, G.adjMatrix_mul_self_apply_self]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem energyPartition {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (hp : 0 < adjEig G 0) :
    (adjEig G 0)^2 + (max (adjEig G 1) 0)^2 + negEnergy G ≤
      2 * (G.edgeFinset.card : ℝ) := by
  classical
  let p (i : Fin (n+2)) := if 0 < adjEig G i then (adjEig G i)^2 else 0
  have hp0 : p 0 = (adjEig G 0)^2 := by simp [p, hp]
  have hp1 : p 1 = (max (adjEig G 1) 0)^2 := by
    by_cases h : 0 < adjEig G 1
    · simp [p, h, max_eq_left h.le]
    · simp [p, h, max_eq_right (le_of_not_gt h)]
  have hsub : ({0, 1} : Finset (Fin (n+2))) ⊆ univ := subset_univ _
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => show 0 ≤ p i by dsimp [p]; split <;> positivity)
  rw [sum_pair (by intro h; have hh := congrArg Fin.val h; simp at hh : (0 : Fin (n+2)) ≠ 1), hp0, hp1] at hle
  have hsplit : (∑ i, p i) + negEnergy G = ∑ i, (adjEig G i)^2 := by
    unfold negEnergy
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (adjEig G i) 0 with h | h | h
    · simp [p, h, not_lt_of_ge h.le]
    · simp [p, h]
    · simp [p, h, not_lt_of_ge h.le]
  rw [traceSquares G] at hsplit
  linarith

private theorem log_lt_half {x : ℝ} (hx : 0 < x) : Real.log x < x / 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
  have h2 := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num)
  linarith

private theorem quantitativeGap {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (hc : G.Connected) (hneg : (n+2 : ℝ) - 1 ≤ negEnergy G) :
    ((n+2 : ℝ) - 1) / (2 * G.maxDegree) + edgeSpread G / (8 * (G.maxDegree : ℝ)^3) ≤
      randic G - adjEig G 1 := by
  obtain ⟨hp, hm, hspread⟩ := favaron G hc
  have hD := top_le_maxDegree G
  have hE := energyPartition G hp
  let D : ℝ := G.maxDegree
  have hDpos : 0 < D := hp.trans_le hD
  let q : ℝ := adjEig G 0 * randic G - G.edgeFinset.card
  have hq : 0 ≤ q := sub_nonneg.mpr hm
  have hSpread : edgeSpread G ≤ 8 * D^2 * q := by
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 8)) hDpos.le) hq
    change edgeSpread G ≤ 8 * adjEig G 0 * D * q at hspread
    nlinarith only [hspread, hs]
  have hdefect : edgeSpread G / (8 * D^2) ≤ q := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * D^2)).mpr
    linarith only [hSpread]
  have ht := le_max_left (adjEig G 1) 0
  have hgap : (n+2 : ℝ) - 1 + 2 * q ≤ 2 * adjEig G 0 * (randic G - adjEig G 1) := by
    dsimp only [q]
    nlinarith [sq_nonneg (adjEig G 0 - max (adjEig G 1) 0),
      mul_nonneg hp.le (sub_nonneg.mpr ht)]
  have hg : 0 ≤ randic G - adjEig G 1 := by
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg (show 0 < 2 * adjEig G 0 by positivity) hn
    linarith
  have hmain : (n+2 : ℝ) - 1 + 2 * (edgeSpread G / (8 * D^2)) ≤
      2 * D * (randic G - adjEig G 1) := by
    have hs := mul_nonneg (sub_nonneg.mpr hD) hg
    change 0 ≤ (D - adjEig G 0) * (randic G - adjEig G 1) at hs
    nlinarith only [hdefect, hgap, hs]
  change ((n+2 : ℝ) - 1) / (2 * D) + edgeSpread G / (8 * D^3) ≤ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * D)
  have hs : 2 * D * (((n+2 : ℝ) - 1) / (2 * D) + edgeSpread G / (8 * D^3)) =
      (n+2 : ℝ) - 1 + 2 * (edgeSpread G / (8 * D^2)) := by
    field_simp [hDpos.ne']
  rw [hs]
  exact hmain

section

variable {n : ℕ}
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

/-- The DNN fold of the positive spectral part gives the negative-energy bound
on the same graph and spectrum as the Randić derivation. -/
private theorem negativeEnergyBound (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (hc : G.Connected) : (n+2 : ℝ) - 1 ≤ negEnergy G := by
  let A := G.adjMatrix ℝ
  let hA := G.isHermitian_adjMatrix ℝ
  let X := hermPosPart hA
  let M := foldNonedges G X
  have hX : X.PosSemidef := hermPosPart_posSemidef hA
  have hM : SupportedDNN G M := foldNonedges_supportedDNN G hX
  let S : ℝ := trace (X * X)
  have hS : S = ∑ i : Fin (n+2), (max (adjEig G i) 0)^2 := by
    have hf : frobSq X = S := by
      rw [frobSq, hX.isHermitian.eq, RCLike.re_to_real]
    rw [← hf, show X = hermPosPart hA from rfl, frobSq_hermPosPart,
      eigenvalueSum G (fun x => x⁺ ^ 2)]
    rfl
  have hsplit : S + negEnergy G = 2 * (G.edgeFinset.card : ℝ) := by
    rw [hS, negEnergy, ← sum_add_distrib, ← traceSquares G]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (adjEig G i) 0 with h | h | h
    · simp [h, max_eq_right h.le]
    · simp [h]
    · simp [max_eq_left h.le, not_lt_of_ge h.le]
  have hMass : mass M = S := by
    have hEq : mass M = quadratic M (fun _ => 1) := by simp [mass, quadratic, dotProduct, mulVec]
    rw [hEq, show M = foldNonedges G X from rfl, fold_quadratic]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sum_const_zero, add_zero, quadratic, dotProduct, mulVec, one_mul, mul_one,
      hadamard_apply, S, trace, diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hX.isHermitian.isSymm.apply u v]
  have hTrace : trace (A * X) = S := by
    have hAX : A * X = X * X := by
      calc
        A * X = (hermPosPart hA - hermNegPart hA) * X :=
          congrArg (· * X) (hermPosPart_sub_hermNegPart hA).symm
        _ = X * X := by
          rw [sub_mul, show X = hermPosPart hA from rfl, hermNegPart_mul_hermPosPart, sub_zero]
    rw [hAX]
  have hSigned : (∑ i : Fin (n+2), ∑ j : Fin (n+2), A i j * X i j) = S := by
    rw [← hTrace]
    simp only [trace, diag_apply, Matrix.mul_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hX.isHermitian.isSymm.apply i j]
  have hAbs : (∑ i : Fin (n+2), ∑ j : Fin (n+2), if G.Adj i j then |X i j| else 0) =
      2 * edgeMass G M hM.symm := by
    have hdarts : (∑ i : Fin (n+2), ∑ j : Fin (n+2), if G.Adj i j then |X i j| else 0) =
        ∑ d : G.Dart, |X d.fst d.snd| := by
      convert (sum_adj G (fun i j => |X i j|)) using 1
      · apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        by_cases h : G.Adj i j <;> simp [h]
      · exact sum_congr (by ext d; simp) (fun _ _ => rfl)
    rw [hdarts, edgeMass_eq_sum, ← sum_darts]
    refine sum_congr (by ext d; simp) fun d _ => ?_
    change |X d.fst d.snd| = Real.sqrt (M d.fst d.snd)
    rw [show M d.fst d.snd = (X d.fst d.snd) ^ 2 from fold_on_edge X d.adj,
      Real.sqrt_sq_eq_abs]
  have hLower : S ≤ 2 * edgeMass G M hM.symm := by
    rw [← hSigned, ← hAbs]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    by_cases h : G.Adj i j
    · simpa [A, SimpleGraph.adjMatrix, h] using le_abs_self (X i j)
    · simp [A, SimpleGraph.adjMatrix, h]
  have hBound := supported_bound G M hM hc
  change (2 * edgeMass G M hM.symm)^2 ≤ budget G * mass M at hBound
  rw [hMass, budget_eq] at hBound
  have hSpos : 0 < S := by
    obtain ⟨hp, _, _⟩ := favaron G hc
    have hpart := energyPartition G hp
    nlinarith only [hsplit, hpart, sq_pos_of_pos hp, sq_nonneg (max (adjEig G 1) 0)]
  have hSsq : S^2 ≤ (2 * edgeMass G M hM.symm)^2 :=
    (sq_le_sq₀ hSpos.le (hSpos.le.trans hLower)).mpr hLower
  have hUpper : S ≤ 2 * (G.edgeFinset.card : ℝ) - (n+2 : ℝ) + 1 := by
    have hh := hSsq.trans hBound
    rw [Fintype.card_fin] at hh
    push_cast at hh
    apply (le_of_mul_le_mul_right ?_ hSpos)
    nlinarith only [hh]
  linarith only [hsplit, hUpper]

end

private theorem stronger {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (hc : G.Connected) :
    Real.log (((n+2 : ℝ) - G.maxDegree) / G.maxDegree) <
      ((n+2 : ℝ) - G.maxDegree) / (2 * G.maxDegree) ∧
    ((n+2 : ℝ) - 1) / (2 * G.maxDegree) + edgeSpread G / (8 * (G.maxDegree : ℝ)^3) ≤
      randic G - adjEig G 1 := by
  refine ⟨?_, quantitativeGap G hc (negativeEnergyBound G hc)⟩
  obtain ⟨hp, _, _⟩ := favaron G hc
  have hDpos : (0 : ℝ) < G.maxDegree := hp.trans_le (top_le_maxDegree G)
  have hDn : (G.maxDegree : ℝ) < (n+2 : ℝ) := by
    exact_mod_cast (show G.maxDegree < n+2 by simpa using G.maxDegree_lt_card_verts)
  have hx := div_pos (sub_pos.mpr hDn) hDpos
  have hlog := log_lt_half hx
  rw [div_div, mul_comm (G.maxDegree : ℝ) 2] at hlog
  exact hlog

def score {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj] (v : Fin (n+2)) : ℝ :=
  randic G + Real.log ((G.degree v : ℝ) / ((n+2 : ℝ) - G.degree v))

private theorem maximum_score {n : ℕ} (G : SimpleGraph (Fin (n+2))) [DecidableRel G.Adj]
    (hc : G.Connected) :
    ∃ v, (∀ w, score G w ≤ score G v) ∧
      adjEig G 1 + edgeSpread G / (8 * (G.maxDegree : ℝ)^3) +
        ((G.maxDegree : ℝ) - 1) / (2 * G.maxDegree) < score G v := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hd (w : Fin (n+2)) : (0 : ℝ) < G.degree w := by
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial w
  have hn (w : Fin (n+2)) : (G.degree w : ℝ) < (n+2 : ℝ) := by
    exact_mod_cast (show G.degree w < n+2 by simpa using G.degree_lt_card_verts w)
  obtain ⟨hlog, hgap⟩ := stronger G hc
  rw [hv] at hlog hgap
  have hrev : Real.log ((G.degree v : ℝ) / ((n+2 : ℝ) - G.degree v)) =
      -Real.log (((n+2 : ℝ) - G.degree v) / G.degree v) := by
    rw [Real.log_div (hd v).ne' (sub_pos.mpr (hn v)).ne',
      Real.log_div (sub_pos.mpr (hn v)).ne' (hd v).ne']
    ring
  refine ⟨v, ?_, ?_⟩
  · intro w
    unfold score
    apply add_le_add_right
    apply Real.log_le_log (div_pos (hd w) (sub_pos.mpr (hn w)))
    apply (div_le_div_iff₀ (sub_pos.mpr (hn w)) (sub_pos.mpr (hn v))).mpr
    have hle : (G.degree w : ℝ) ≤ G.degree v := by
      exact_mod_cast (hv ▸ G.degree_le_maxDegree w)
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (n+2 : ℝ) by positivity)]
  · unfold score
    rw [hrev, hv]
    have hmargin : ((n + 2 : ℝ) - G.degree v) / (2 * G.degree v) +
        ((G.degree v : ℝ) - 1) / (2 * G.degree v) =
        ((n + 2 : ℝ) - 1) / (2 * G.degree v) := by
      rw [← add_div]
      congr 1
      ring
    linarith only [hlog, hgap, hmargin]

section

attribute [local instance] Classical.propDecidable

/-- Cazenave arXiv:2611.03879v2, §2 Table 1 row 29, with spread and maximum-degree corrections.
The finite image of the scores has a maximum because every order is n+2. -/
theorem result {n : ℕ} (G : SimpleGraph (Fin (n+2)))
    (hc : G.Connected) :
    adjEig G 1 + edgeSpread G / (8 * (G.maxDegree : ℝ)^3) +
        ((G.maxDegree : ℝ) - 1) / (2 * G.maxDegree) <
      ((univ : Finset (Fin (n+2))).image (score G)).max'
        (univ_nonempty.image _) := by
  classical
  obtain ⟨v, _, hv⟩ := maximum_score G hc
  exact hv.trans_le (le_max' _ _ (mem_image.mpr ⟨v, mem_univ _, rfl⟩))

end

end D5.S3.Combinatorics.SpectralGraph.CazenaveRandicLogBound
