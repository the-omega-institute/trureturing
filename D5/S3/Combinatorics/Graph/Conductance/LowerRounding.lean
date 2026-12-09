/- GID: D5/S3/Combinatorics/Graph/Conductance/LowerRounding
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted rounding gives a two-thirds conductance cut above an edge threshold. -/

import D5.S3.Combinatorics.Graph.Conductance.UpperInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Degree-weighted rounding preserves half the graph volume while controlling the cut. -/

open Finset
open ConductanceUpper (crossing volume)
open scoped BigOperators

namespace ConductanceLower

private def variance (x : ℚ) : ℚ := x * (1 - x)

private theorem better_of_convex_mean {p a b c : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : (1 - p) * a + p * b ≤ c) : a ≤ c ∨ b ≤ c := by
  by_contra! hn
  have h₀ := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hn.1.le)
  rcases lt_or_eq_of_le hp with hpos | rfl
  · have := mul_pos hpos (sub_pos.mpr hn.2)
    nlinarith only [h, h₀, this]
  · exact hn.1.not_ge (by simpa using h)

private theorem better_of_quadratic {l r A B C : ℚ} (hl : 0 < l) (hr : 0 < r) (hA : A ≤ 0) :
    A * (-l)^2 + B * (-l) + C ≤ C ∨ A * r^2 + B * r + C ≤ C := by
  let p := l / (l + r)
  have hs : 0 < l + r := add_pos hl hr
  apply better_of_convex_mean (p := p) (div_nonneg hl.le hs.le)
    ((div_le_one₀ hs).2 (by linarith))
  have h₀ : p = l / (l+r) := rfl
  have h₁ : 1 - p = r / (l+r) := by dsimp [p]; field_simp; ring
  rw [h₁, h₀]
  calc
    _ = C + A * (l * r) := by field_simp; ring
    _ ≤ C := by linarith [mul_nonpos_of_nonpos_of_nonneg hA (mul_nonneg hl.le hr.le)]

/-- The feasible segment has two endpoints on the boundary of the unit square. -/
private theorem two_coordinate_endpoints {a b x y : ℚ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hx' : x < 1) (hy : 0 < y) (hy' : y < 1) :
    ∃ l r : ℚ, 0 < l ∧ 0 < r ∧
      ∀ t ∈ ({-l, r} : Finset ℚ),
        (0 ≤ x + b * t ∧ x + b * t ≤ 1) ∧
        (0 ≤ y - a * t ∧ y - a * t ≤ 1) ∧
        (x + b * t = 0 ∨ x + b * t = 1 ∨ y - a * t = 0 ∨ y - a * t = 1) ∧
        a * (x + b * t) + b * (y - a * t) = a * x + b * y := by
  let l := min (x / b) ((1 - y) / a)
  let r := min ((1 - x) / b) (y / a)
  have hl : 0 < l := lt_min (div_pos hx hb) (div_pos (sub_pos.mpr hy') ha)
  have hr : 0 < r := lt_min (div_pos (sub_pos.mpr hx') hb) (div_pos hy ha)
  have h₁ := (le_div_iff₀ hb).mp (min_le_left (x / b) ((1 - y) / a))
  have h₂ := (le_div_iff₀ ha).mp (min_le_right (x / b) ((1 - y) / a))
  have h₃ := (le_div_iff₀ hb).mp (min_le_left ((1 - x) / b) (y / a))
  have h₄ := (le_div_iff₀ ha).mp (min_le_right ((1 - x) / b) (y / a))
  refine ⟨l, r, hl, hr, ?_⟩
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, by ring⟩
    · nlinarith only [show l * b ≤ x from h₁]
    · nlinarith only [hx', mul_pos hb hl]
    · nlinarith only [hy, mul_pos ha hl]
    · nlinarith only [show l * a ≤ 1 - y from h₂]
    · rcases min_choice (x / b) ((1 - y) / a) with he | he
      · left
        have := (eq_div_iff hb.ne').mp (show l = x / b from he)
        nlinarith only [this]
      · right; right; right
        have := (eq_div_iff ha.ne').mp (show l = (1 - y) / a from he)
        nlinarith only [this]
  · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, by ring⟩
    · nlinarith only [hx, mul_pos hb hr]
    · nlinarith only [show r * b ≤ 1 - x from h₃]
    · nlinarith only [show r * a ≤ y from h₄]
    · nlinarith only [hy', mul_pos ha hr]
    · rcases min_choice ((1 - x) / b) (y / a) with he | he
      · right; left
        have := (eq_div_iff hb.ne').mp (show r = (1 - x) / b from he)
        nlinarith only [this]
      · right; right; left
        have := (eq_div_iff ha.ne').mp (show r = y / a from he)
        nlinarith only [this]

/-- Projected smaller volumes and the deterministic comparison for a final fractional coordinate. -/
private theorem last_fractional_comparison {m d Δ k p c₀ c₁ : ℚ}
    (hd : 1 ≤ d) (hdΔ : d ≤ Δ) (hk : 1 ≤ k) (hp : 0 < p) (hp' : p < 1)
    (hsize : 4 * Δ + 3 * (k - 1) ≤ 2 * m)
    (hpotential : (1 - p) * c₀ + p * c₁ + variance p ≤ m / 2 + k / 4) :
    let v₀ := m - d * p
    let v₁ := m - d * (1 - p)
    0 < v₀ ∧ 0 < v₁ ∧ v₀ ≤ m ∧ v₁ ≤ m ∧
    (1 - p) * v₀ + p * v₁ = m - 2 * d * variance p ∧
    (3 * c₀ ≤ 2 * v₀ ∨ 3 * c₁ ≤ 2 * v₁) := by
  dsimp
  have hdp : 0 < d := by linarith
  have hdm : d ≤ m := by linarith
  have hp₁ : 0 < 1 - p := by linarith
  have hvar : variance p ≤ 1 / 4 := by
    unfold variance
    nlinarith only [sq_nonneg (p - 1 / 2)]
  have hmul := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 4 * d - 3 by linarith)
  refine ⟨?_, ?_, ?_, ?_, by unfold variance; ring, ?_⟩
  · nlinarith only [hdm, mul_pos hdp hp₁]
  · nlinarith only [hdm, mul_pos hdp hp]
  · linarith only [mul_nonneg hdp.le hp.le]
  · linarith only [mul_nonneg hdp.le hp₁.le]
  have hc : (1 - p) * (3 * c₀ - 2 * (m - d * p)) + p * (3 * c₁ - 2 * (m - d * (1 - p))) ≤ 0 := by
    unfold variance at hpotential hmul
    nlinarith only [hsize, hdΔ, hpotential, hmul]
  rcases better_of_convex_mean hp.le hp'.le hc with h | h
  · left; linarith
  · right; linarith

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def cut (x : V → ℚ) : ℚ :=
  ∑ i, ∑ j, if G.Adj i j then x i * (1 - x j) else 0

private def totalVariance (x : V → ℚ) : ℚ := ∑ i, variance (x i)

private def weightedVolume (w x : V → ℚ) : ℚ := ∑ i, w i * x i

private def fractional (x : V → ℚ) : Finset V :=
  univ.filter fun i => 0 < x i ∧ x i < 1

private def inBox (x : V → ℚ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

private def along (x slope : V → ℚ) (t : ℚ) : V → ℚ := fun i => x i + slope i * t

private def pairSlope (w : V → ℚ) (u v : V) (i : V) : ℚ :=
  if i = u then w v else if i = v then -w u else 0

omit [Fintype V] in
private theorem along_pair_values (w x : V → ℚ) {u v : V} (huv : u ≠ v) (t : ℚ) :
    along x (pairSlope w u v) t u = x u + w v * t ∧
    along x (pairSlope w u v) t v = x v - w u * t ∧
    ∀ i, i ≠ u → i ≠ v → along x (pairSlope w u v) t i = x i := by
  refine ⟨by simp [along, pairSlope], by simp [along, pairSlope, huv.symm, sub_eq_add_neg], ?_⟩
  intro i hiu hiv
  simp [along, pairSlope, hiu, hiv]

omit [DecidableEq V] in
private theorem sum_two_supported (f : V → ℚ) {u v : V} (huv : u ≠ v)
    (hf : ∀ i, i ≠ u → i ≠ v → f i = 0) : (∑ i, f i) = f u + f v := by
  classical
  rw [← Finset.sum_subset (s₁ := {u,v}) (subset_univ _) (fun i _ hi =>
    hf i (fun h => hi (by simp [h])) (fun h => hi (by simp [h])))]
  simp [huv]

private theorem volume_along_pair (w x : V → ℚ) {u v : V} (huv : u ≠ v) (t : ℚ) :
    weightedVolume w (along x (pairSlope w u v) t) = weightedVolume w x := by
  unfold weightedVolume along
  simp_rw [mul_add, sum_add_distrib]
  suffices (∑ i, w i * (pairSlope w u v i * t)) = 0 by rw [this, add_zero]
  rw [sum_two_supported _ huv (by intro i hi hj; simp [pairSlope, hi, hj])]
  simp [pairSlope, huv.symm]
  ring

omit [DecidableEq V] in
private theorem potential_along (x s : V → ℚ) (e t : ℚ) :
    cut G (along x s t) + e * totalVariance (along x s t) =
      ((∑ i, ∑ j, if G.Adj i j then -(s i * s j) else 0) - e * ∑ i, (s i)^2) * t^2 +
      ((∑ i, ∑ j, if G.Adj i j then s i * (1 - x j) - x i * s j else 0) +
        e * ∑ i, s i * (1 - 2 * x i)) * t +
      (cut G x + e * totalVariance x) := by
  have hcut : cut G (along x s t) =
      (∑ i, ∑ j, if G.Adj i j then -(s i * s j) else 0) * t^2 +
      (∑ i, ∑ j, if G.Adj i j then s i * (1 - x j) - x i * s j else 0) * t +
      cut G x := by
    unfold cut
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i j <;> simp [h, along]; ring
  have hvar : totalVariance (along x s t) =
      -(∑ i, (s i)^2) * t^2 + (∑ i, s i * (1 - 2 * x i)) * t + totalVariance x := by
    unfold totalVariance variance
    rw [neg_mul]
    simp_rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [along]
    ring
  rw [hcut, hvar]
  ring

private theorem cutQuadratic_pair (w : V → ℚ) {u v : V} (huv : u ≠ v) :
    (∑ i, ∑ j, if G.Adj i j then -(pairSlope w u v i * pairSlope w u v j) else 0) =
    if G.Adj u v then 2 * w u * w v else 0 := by
  let s := pairSlope w u v
  change (∑ i, ∑ j, if G.Adj i j then -(s i * s j) else 0) = _
  have hcol (i : V) (hi : i ≠ u) (hj : i ≠ v) :
      (∑ j, if G.Adj i j then -(s i * s j) else 0) = 0 := by
    have hz : s i = 0 := by simp [s, pairSlope, hi, hj]
    simp [hz]
  have hrow (i : V) :
      (∑ j, if G.Adj i j then -(s i * s j) else 0) =
      (if G.Adj i u then -(s i * s u) else 0) +
      (if G.Adj i v then -(s i * s v) else 0) := by
    apply sum_two_supported _ huv
    intro j hj hk
    have hz : s j = 0 := by simp [s, pairSlope, hj, hk]
    simp [hz]
  rw [sum_two_supported _ huv hcol, hrow u, hrow v]
  simp only [s, pairSlope, ite_eq_right huv.symm, G.irrefl, ite_false, zero_add, add_zero]
  by_cases h : G.Adj u v
  · simp [h, h.symm]; ring
  · have hr : ¬ G.Adj v u := fun ha => h ha.symm
    simp [h, hr]

private theorem varianceQuadratic_pair (w : V → ℚ) {u v : V} (huv : u ≠ v) :
    (∑ i, (pairSlope w u v i)^2) = (w u)^2 + (w v)^2 := by
  rw [sum_two_supported _ huv (by intro i hi hj; simp [pairSlope, hi, hj])]
  simp [pairSlope, huv.symm, add_comm]

omit [DecidableEq V] in
private theorem round_pair (w x : V → ℚ) {u v : V} (huv : u ≠ v) (hwu : 0 < w u)
    (hwv : 0 < w v) (hx : inBox x) (hu : u ∈ fractional x) (hv : v ∈ fractional x)
    (e : ℚ) (he : e = if G.Adj u v then 1 else 0) :
    ∃ y, inBox y ∧ weightedVolume w y = weightedVolume w x ∧
      fractional y ⊂ fractional x ∧
      cut G y + e * totalVariance y ≤ cut G x + e * totalVariance x := by
  classical
  obtain ⟨hxu, hxu'⟩ : 0 < x u ∧ x u < 1 := by simpa [fractional] using hu
  obtain ⟨hxv, hxv'⟩ : 0 < x v ∧ x v < 1 := by simpa [fractional] using hv
  obtain ⟨l, r, hl, hr, ht⟩ := two_coordinate_endpoints hwu hwv hxu hxu' hxv hxv'
  let s := pairSlope w u v
  have hA : (∑ i, ∑ j, if G.Adj i j then -(s i * s j) else 0) -
      e * ∑ i, (s i)^2 ≤ 0 := by
    dsimp [s]
    rw [cutQuadratic_pair G w huv, varianceQuadratic_pair w huv, he]
    split <;> rename_i ha
    · simp
      nlinarith only [sq_nonneg (w u - w v)]
    · simp
  obtain ⟨t, htm, hpot⟩ : ∃ t ∈ ({-l, r} : Finset ℚ),
      cut G (along x s t) + e * totalVariance (along x s t) ≤
        cut G x + e * totalVariance x := by
    rcases better_of_quadratic hl hr hA with h | h
    · exact ⟨-l, by simp, by rwa [potential_along]⟩
    · exact ⟨r, by simp, by rwa [potential_along]⟩
  obtain ⟨h₀, h₁, hboundary, _⟩ := ht t htm
  obtain ⟨eyu, eyv, eother⟩ := along_pair_values w x huv t
  let y := along x s t
  have hsub : fractional y ⊆ fractional x := by
    intro i hi
    by_cases hiu : i = u
    · simpa [hiu] using hu
    by_cases hiv : i = v
    · simpa [hiv] using hv
    · simpa [fractional, y, s, eother i hiu hiv] using hi
  refine ⟨y, ?_, volume_along_pair w x huv t, ?_, hpot⟩
  · intro i
    by_cases hiu : i = u
    · simpa [hiu, y, s, eyu] using h₀
    by_cases hiv : i = v
    · simpa [hiv, y, s, eyv] using h₁
    · simpa [y, s, eother i hiu hiv] using hx i
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
    have hu' : u ∈ fractional y := heq ▸ hu
    have hv' : v ∈ fractional y := heq ▸ hv
    simp only [fractional, mem_filter, mem_univ, true_and, y, s, eyu, eyv] at hu' hv'
    rcases hboundary with h | h | h | h
    · linarith only [hu'.1, h]
    · linarith only [hu'.2, h]
    · linarith only [hv'.1, h]
    · linarith only [hv'.2, h]

omit [DecidableEq V] in
private theorem round_nonadjacent_pairs (w : V → ℚ) (hw : ∀ v, 0 < w v)
    (x : V → ℚ) (hx : inBox x) :
    ∃ y, inBox y ∧ weightedVolume w y = weightedVolume w x ∧
      cut G y ≤ cut G x ∧
      ∀ u ∈ fractional y, ∀ v ∈ fractional y, u ≠ v → G.Adj u v := by
  classical
  generalize hn : (fractional x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hcl : ∀ u ∈ fractional x, ∀ v ∈ fractional x, u ≠ v → G.Adj u v
    · exact ⟨x, hx, rfl, le_rfl, hcl⟩
    push Not at hcl
    obtain ⟨u, hu, v, hv, huv, hna⟩ := hcl
    obtain ⟨y, hy, hyv, hsub, hpot⟩ :=
      round_pair G w x huv (hw u) (hw v) hx hu hv 0 (by simp [hna])
    have hlt := card_lt_card hsub
    rw [hn] at hlt
    obtain ⟨z, hz, hzv, hcut, hcl⟩ := ih _ hlt y hy rfl
    exact ⟨z, hz, hzv.trans hyv, hcut.trans (by simpa using hpot), hcl⟩

omit [DecidableEq V] in
private theorem round_clique_pairs (w : V → ℚ) (hw : ∀ v, 0 < w v)
    (x : V → ℚ) (hx : inBox x)
    (hcl : ∀ u ∈ fractional x, ∀ v ∈ fractional x, u ≠ v → G.Adj u v) :
    ∃ y, inBox y ∧ weightedVolume w y = weightedVolume w x ∧
      (fractional y).card ≤ 1 ∧
      cut G y + totalVariance y ≤ cut G x + totalVariance x := by
  classical
  generalize hn : (fractional x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hsmall : (fractional x).card ≤ 1
    · exact ⟨x, hx, rfl, hsmall, le_rfl⟩
    rw [Finset.card_le_one] at hsmall
    push Not at hsmall
    obtain ⟨u, hu, v, hv, huv⟩ := hsmall
    obtain ⟨y, hy, hyv, hsub, hpot⟩ :=
      round_pair G w x huv (hw u) (hw v) hx hu hv 1 (by simp [hcl u hu v hv huv])
    have hlt := card_lt_card hsub
    rw [hn] at hlt
    have hcl' : ∀ i ∈ fractional y, ∀ j ∈ fractional y, i ≠ j → G.Adj i j :=
      fun i hi j hj hij => hcl i (hsub.subset hi) j (hsub.subset hj) hij
    obtain ⟨z, hz, hzv, hcard, hcut⟩ := ih _ hlt y hy hcl' rfl
    exact ⟨z, hz, hzv.trans hyv, hcard, hcut.trans (by simpa using hpot)⟩

omit [DecidableEq V] in
private theorem totalVariance_le_card (x : V → ℚ) (hx : inBox x) :
    totalVariance x ≤ ((fractional x).card : ℚ) / 4 := by
  unfold totalVariance
  rw [← Finset.sum_subset (s₁ := fractional x) (subset_univ _) (by
    intro i _ hi
    simp only [fractional, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hi
    rcases hi with hi | hi
    · simp [variance, le_antisymm hi (hx i).1]
    · simp [variance, le_antisymm (hx i).2 hi])]
  calc
    _ ≤ ∑ _i ∈ fractional x, (1 / 4 : ℚ) := sum_le_sum fun i _ => by
      unfold variance
      nlinarith only [sq_nonneg (x i - 1 / 2)]
    _ = _ := by simp [div_eq_mul_inv]

private def degreeWeight (i : V) : ℚ := G.degree i

private def sideLabel (S : Finset V) (i : V) : ℚ := if i ∈ S then 1 else 0

private def projectedLabel (S : Finset V) (v : V) (p : ℚ) (i : V) : ℚ :=
  sideLabel S i + if i = v then p else 0

/-- A nontrivial split with conductance at most two thirds. -/
def GoodLowerCut (S : Finset V) : Prop :=
  S.Nonempty ∧ Sᶜ.Nonempty ∧ 3 * crossing G S ≤ 2 * min (volume G S) (volume G Sᶜ)

private theorem weightedVolume_projected (S : Finset V) (v : V) (p : ℚ) :
    weightedVolume (degreeWeight G) (projectedLabel S v p) =
      (volume G S : ℚ) + degreeWeight G v * p := by
  unfold weightedVolume projectedLabel sideLabel degreeWeight volume
  simp_rw [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, Nat.cast_sum]
  congr 1
  · rw [← sum_filter]
    simp
  · rw [Finset.sum_ite_eq']
    simp

private theorem volume_complement (S : Finset V) :
    (volume G S : ℚ) + (volume G Sᶜ : ℚ) = 2 * (G.edgeFinset.card : ℚ) := by
  exact_mod_cast (show volume G S + volume G Sᶜ = 2 * G.edgeFinset.card from
    (sum_add_sum_compl S (fun v => G.degree v)).trans G.sum_degrees_eq_twice_card_edges)

private theorem cut_sideLabel (S : Finset V) : cut G (sideLabel S) = (crossing G S : ℚ) := by
  unfold cut crossing
  let f (ij : V × V) : ℚ := if G.Adj ij.1 ij.2 then
    sideLabel S ij.1 * (1 - sideLabel S ij.2) else 0
  change (∑ i, ∑ j, f (i,j)) = _
  rw [← Fintype.sum_prod_type f]
  have heq : ((S ×ˢ Sᶜ).filter fun ij : V × V => G.Adj ij.1 ij.2) =
      univ.filter (fun ij : V × V => ij.1 ∈ S ∧ ij.2 ∉ S ∧ G.Adj ij.1 ij.2) := by
    ext ij
    simp [and_assoc]
  rw [heq, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases ha : G.Adj i j <;>
    simp [f, sideLabel, hi, hj, ha]

omit [Fintype V] in
private theorem projectedLabel_eq (S : Finset V) (v : V) (hv : v ∉ S) :
    projectedLabel S v 0 = sideLabel S ∧ projectedLabel S v 1 = sideLabel (insert v S) := by
  constructor
  · ext i; simp [projectedLabel]
  · ext i
    by_cases hi : i = v
    · subst i; simp [projectedLabel, sideLabel, hv]
    · simp [projectedLabel, sideLabel, hi]

private theorem cut_projected_mean (S : Finset V) (v : V) (hv : v ∉ S) (p : ℚ) :
    cut G (projectedLabel S v p) =
      (1 - p) * (crossing G S : ℚ) + p * (crossing G (insert v S) : ℚ) := by
  rw [← cut_sideLabel G S, ← cut_sideLabel G (insert v S),
    ← (projectedLabel_eq S v hv).1, ← (projectedLabel_eq S v hv).2]
  unfold cut
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : i = v
  · subst i
    by_cases hj : j = v
    · subst j; simp
    · by_cases ha : G.Adj v j <;> simp [ha, projectedLabel, hj] ; ring
  · by_cases hj : j = v
    · subst j
      by_cases ha : G.Adj i v <;> simp [ha, projectedLabel, hi]; ring
    · by_cases ha : G.Adj i j <;> simp [ha, projectedLabel, hi, hj]; ring

private theorem variance_projected (S : Finset V) (v : V) (hv : v ∉ S) (p : ℚ) :
    totalVariance (projectedLabel S v p) = variance p := by
  unfold totalVariance
  have h (i : V) : variance (projectedLabel S v p i) = if i = v then variance p else 0 := by
    by_cases hi : i = v
    · subst i; simp [projectedLabel, sideLabel, hv]
    · by_cases hs : i ∈ S <;> simp [projectedLabel, sideLabel, variance, hi, hs]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp

omit [DecidableEq V] in
private theorem positive_volume_nonempty {S : Finset V}
    (h : 0 < (volume G S : ℚ)) : S.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty.mp hn] at h
  simp [volume] at h

private theorem goodLowerCut_of_smaller {S : Finset V} (hpos : 0 < (volume G S : ℚ))
    (hvol : (volume G S : ℚ) ≤ G.edgeFinset.card)
    (hcut : (3 : ℚ) * crossing G S ≤ 2 * volume G S) : GoodLowerCut G S := by
  have htotal := volume_complement G S
  have hlarge : (volume G S : ℚ) ≤ volume G Sᶜ := by linarith
  rw [GoodLowerCut, min_eq_left (by exact_mod_cast hlarge)]
  exact ⟨positive_volume_nonempty G hpos, positive_volume_nonempty G (hpos.trans_le hlarge),
    by exact_mod_cast hcut⟩

private theorem last_fractional_graph_cut (S : Finset V) (v : V) (hv : v ∉ S) {p Δ k : ℚ}
    (hd : 1 ≤ degreeWeight G v) (hdΔ : degreeWeight G v ≤ Δ) (hk : 1 ≤ k)
    (hp : 0 < p) (hp' : p < 1)
    (hsize : 4 * Δ + 3 * (k - 1) ≤ 2 * (G.edgeFinset.card : ℚ))
    (hvol : weightedVolume (degreeWeight G) (projectedLabel S v p) = G.edgeFinset.card)
    (hpot : cut G (projectedLabel S v p) + totalVariance (projectedLabel S v p) ≤
      (G.edgeFinset.card : ℚ) / 2 + k / 4) :
    (min (volume G S) (volume G Sᶜ) : ℚ) = G.edgeFinset.card - degreeWeight G v * p ∧
    (min (volume G (insert v S)) (volume G (insert v S)ᶜ) : ℚ) =
      G.edgeFinset.card - degreeWeight G v * (1 - p) ∧
    (GoodLowerCut G S ∨ GoodLowerCut G (insert v S)) := by
  let T := insert v S
  rw [weightedVolume_projected] at hvol
  rw [cut_projected_mean G S v hv, variance_projected S v hv] at hpot
  have hvol₀ : (volume G S : ℚ) = G.edgeFinset.card - degreeWeight G v * p := by linarith
  have hvol₁ : (volume G Tᶜ : ℚ) = G.edgeFinset.card - degreeWeight G v * (1 - p) := by
    have hi : (volume G T : ℚ) = degreeWeight G v + (volume G S : ℚ) := by
      simp [T, volume, degreeWeight, sum_insert, hv]
    linarith [volume_complement G T]
  obtain ⟨hpos₀, hpos₁, hle₀, hle₁, _, hcut⟩ :=
    last_fractional_comparison hd hdΔ hk hp hp' hsize hpot
  rw [← hvol₀] at hpos₀ hle₀ hcut
  rw [← hvol₁] at hpos₁ hle₁ hcut
  have hmin₀ : (volume G S : ℚ) ≤ volume G Sᶜ := by
    linarith [volume_complement G S]
  have hmin₁ : (volume G Tᶜ : ℚ) ≤ volume G T := by
    linarith [volume_complement G T]
  refine ⟨by rw [min_eq_left hmin₀, hvol₀], ?_, ?_⟩
  · change min (volume G T : ℚ) (volume G Tᶜ : ℚ) = _
    rw [min_eq_right hmin₁, hvol₁]
  · rcases hcut with h | h
    · exact Or.inl (goodLowerCut_of_smaller G hpos₀ hle₀ h)
    · rw [← ConductanceUpper.crossing_compl G T] at h
      obtain ⟨hT₁, hT₂, hT₃⟩ := goodLowerCut_of_smaller G hpos₁ hle₁ h
      right
      change GoodLowerCut G T
      simp only [compl_compl, ConductanceUpper.crossing_compl, min_comm] at hT₂ hT₃
      exact ⟨hT₂, hT₁, hT₃⟩

omit [DecidableEq V] in
private theorem half_initial :
    weightedVolume (degreeWeight G) (fun _ => 1 / 2) = (G.edgeFinset.card : ℚ) ∧
      cut G (fun _ => 1 / 2) = (G.edgeFinset.card : ℚ) / 2 := by
  have hdegree : (∑ i, degreeWeight G i) = 2 * (G.edgeFinset.card : ℚ) := by
    unfold degreeWeight
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  constructor
  · unfold weightedVolume
    rw [← Finset.sum_mul, hdegree]
    ring
  · have hrow (i : V) :
        (∑ j, if G.Adj i j then (1 / 4 : ℚ) else 0) = degreeWeight G i * (1 / 4) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilter : (univ.filter (G.Adj i)) = G.neighborFinset i := by
        ext j
        simp
      rw [hfilter, SimpleGraph.card_neighborFinset_eq_degree]
      rfl
    have hh : (1 / 2 : ℚ) * (1 - 1 / 2) = 1 / 4 := by norm_num
    unfold cut
    simp_rw [hh, hrow]
    rw [← Finset.sum_mul, hdegree]
    ring

omit [DecidableEq V] in
private theorem integral_of_not_fractional {x : V → ℚ} (hx : inBox x) {v : V}
    (hv : v ∉ fractional x) : x v = 0 ∨ x v = 1 := by
  simp only [fractional, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hv
  exact hv.imp (fun h => le_antisymm h (hx v).1) (fun h => le_antisymm (hx v).2 h)

/-- Rounding works on every finite simple graph with positive degrees and enough edges. -/
theorem exists_goodLowerCut_of_bound [Nonempty V] (hdeg : ∀ v, 0 < G.degree v)
    (hsize : 4 * (G.maxDegree : ℚ) + 3 * ((G.cliqueNum : ℚ) - 1) ≤
      2 * (G.edgeFinset.card : ℚ)) : ∃ S, GoodLowerCut G S := by
  let w := degreeWeight G
  let m : ℚ := G.edgeFinset.card
  let Δ : ℚ := G.maxDegree
  let k : ℚ := G.cliqueNum
  have hw (v : V) : 0 < w v := by
    change 0 < (G.degree v : ℚ)
    exact_mod_cast hdeg v
  have hd (v : V) : 1 ≤ w v := by
    change 1 ≤ (G.degree v : ℚ)
    exact_mod_cast (Nat.succ_le_of_lt (hdeg v))
  have hdΔ (v : V) : w v ≤ Δ := by
    change (G.degree v : ℚ) ≤ (G.maxDegree : ℚ)
    exact_mod_cast G.degree_le_maxDegree v
  have hΔ : 1 ≤ Δ := (hd (Classical.arbitrary V)).trans (hdΔ _)
  have hk : 1 ≤ k := by
    change 1 ≤ (G.cliqueNum : ℚ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (G.cliqueNum_ne_zero_of_finite))
  have hm : 0 < m := by change _ ≤ 2 * m at hsize; linarith
  have hbox : inBox (fun _ : V => 1 / 2) := fun _ => by norm_num
  obtain ⟨hinitv, hinitc⟩ := half_initial G
  obtain ⟨y, hy, hyv, hcut, hcl⟩ := round_nonadjacent_pairs G w hw _ hbox
  have hcard : ((fractional y).card : ℚ) ≤ k := by
    have hc : G.IsClique (↑(fractional y) : Set V) := fun _ hi _ hj hij => hcl _ hi _ hj hij
    change ((fractional y).card : ℚ) ≤ (G.cliqueNum : ℚ)
    exact_mod_cast hc.card_le_cliqueNum
  obtain ⟨x, hx, hxv, hxcard, hxpot⟩ := round_clique_pairs G w hw y hy hcl
  have hvol : weightedVolume w x = m := hxv.trans (hyv.trans hinitv)
  have hpot : cut G x + totalVariance x ≤ m / 2 + k / 4 := by
    have hvar := totalVariance_le_card y hy
    change cut G (fun _ => 1 / 2) = m / 2 at hinitc
    linarith only [hinitc, hcut, hxpot, hvar, hcard]
  let S := univ.filter fun i => x i = 1
  have hintegral (i : V) (hi : i ∉ fractional x) : x i = sideLabel S i := by
    rcases integral_of_not_fractional hx hi with h | h
    · simp [sideLabel, S, h]
    · simp [sideLabel, S, h]
  by_cases hfrac : (fractional x).Nonempty
  · obtain ⟨v, hv⟩ := hfrac
    have hp : 0 < x v ∧ x v < 1 := by simpa [fractional] using hv
    have hvs : v ∉ S := by simpa [S] using hp.2.ne
    have hxeq : x = projectedLabel S v (x v) := by
      ext i
      by_cases hi : i = v
      · subst i; simp [projectedLabel, sideLabel, hvs]
      · have hi' : i ∉ fractional x := fun h => hi (Finset.card_le_one.mp hxcard i h v hv)
        simpa [projectedLabel, hi] using hintegral i hi'
    rw [hxeq] at hvol hpot
    rcases (last_fractional_graph_cut G S v hvs (hd v) (hdΔ v)
      hk hp.1 hp.2 hsize hvol hpot).2.2 with h | h
    · exact ⟨S, h⟩
    · exact ⟨insert v S, h⟩
  · have hxeq : x = sideLabel S := funext fun i => hintegral i (fun h => hfrac ⟨i, h⟩)
    rw [hxeq, cut_sideLabel] at hpot
    have hvar : totalVariance (sideLabel S) = 0 := by
      unfold totalVariance
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S <;> simp [variance, sideLabel, hi]
    have hS : (volume G S : ℚ) = m := by
      rw [hxeq] at hvol
      unfold weightedVolume w degreeWeight sideLabel at hvol
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at hvol
      simpa [volume, Nat.cast_sum] using hvol
    have hcut : (3 : ℚ) * crossing G S ≤ 2 * volume G S := by
      change 4 * Δ + 3 * (k - 1) ≤ 2 * m at hsize
      linarith only [hsize, hΔ, hpot, hvar, hS]
    exact ⟨S, goodLowerCut_of_smaller G (hS.symm ▸ hm) hS.le hcut⟩

/-- A good lower cut bounds rational conductance in a graph with positive degrees. -/
theorem rationalConductance_le_two_thirds (hdeg : ∀ v, 0 < G.degree v)
    {S : Finset V} (hS : GoodLowerCut G S) :
    ConductanceUpper.rationalConductance G S ≤ 2 / 3 := by
  have hv (T : Finset V) (hT : T.Nonempty) : 0 < volume G T := by
    obtain ⟨v, hv⟩ := hT
    exact sum_pos' (fun x _ => Nat.zero_le (G.degree x)) ⟨v, hv, hdeg v⟩
  have hden : 0 < (min (volume G S) (volume G Sᶜ) : ℚ) := by
    exact_mod_cast (lt_min (hv S hS.1) (hv Sᶜ hS.2.1))
  unfold ConductanceUpper.rationalConductance
  rw [div_le_iff₀ hden, div_mul_eq_mul_div, le_div_iff₀ (by decide : (0 : ℚ) < 3),
    mul_comm (crossing G S : ℚ) 3]
  exact_mod_cast hS.2.2

omit [DecidableEq V] in
private theorem cliqueNum_mul_lower_edge_bound :
    (G.cliqueNum : ℚ) * ((G.cliqueNum : ℚ) - 1) ≤ 2 * (G.edgeFinset.card : ℚ) := by
  classical
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  let H := G.induce (S : Set V)
  have hcard : Fintype.card (S : Set V) = S.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdeg (v : (S : Set V)) : H.degree v = S.card - 1 := by
    have heq : H = ⊤ := SimpleGraph.induce_eq_top.mpr hS.isClique
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : H.neighborFinset v = univ.erase v := by
      ext i
      simp [heq, ne_comm]
    rw [hnb, card_erase_of_mem (mem_univ _), card_univ, hcard]
  have hh := H.sum_degrees_eq_twice_card_edges
  simp_rw [hdeg, sum_const, nsmul_eq_mul, card_univ, hcard] at hh
  change S.card * (S.card - 1) = 2 * H.edgeFinset.card at hh
  have hle : H.edgeFinset.card ≤ G.edgeFinset.card := by
    rw [← G.card_filter_edgeFinset_toFinset_subset S]
    exact Finset.card_filter_le _ _
  have hnat : G.cliqueNum * (G.cliqueNum - 1) ≤ 2 * G.edgeFinset.card := by
    rw [← hS.card_eq, hh]
    omega
  by_cases hk : 1 ≤ G.cliqueNum
  · exact_mod_cast hnat
  · have hz : G.cliqueNum = 0 := by omega
    simp [hz]

private theorem rounding_bound_of_density {n D k E : ℚ}
    (hn : 22 ≤ n) (hD : D ≤ n - 1) (hdensity : 6 * n - 14 ≤ E)
    (hclique : k * (k - 1) ≤ E) :
    4 * D + 3 * (k - 1) ≤ E := by
  by_cases h : 3 * k ≤ 2 * n - 7
  · linarith
  · have hk : 12 ≤ k := by linarith
    have hm := mul_nonneg (show 0 ≤ k by linarith) (show 0 ≤ k - 12 by linarith)
    nlinarith only [h, hD, hclique, hk, hm]

/-- At order at least 22, the density bound implies the rounding threshold. -/
theorem exists_goodLowerCut_of_large_dense [Nonempty V] (hdeg : ∀ v, 0 < G.degree v)
    (hn : 22 ≤ Fintype.card V)
    (hdensity : 6 * (Fintype.card V : ℚ) - 14 ≤ 2 * (G.edgeFinset.card : ℚ)) :
    ∃ S, GoodLowerCut G S := by
  apply exists_goodLowerCut_of_bound G hdeg
  have hmaxNat : G.maxDegree ≤ Fintype.card V - 1 :=
    G.maxDegree_le_of_forall_degree_le _ (fun v => by have := G.degree_lt_card_verts v; omega)
  have hmax : (G.maxDegree : ℚ) ≤ (Fintype.card V : ℚ) - 1 := by
    have hcard : 1 ≤ Fintype.card V := by omega
    exact_mod_cast hmaxNat
  exact rounding_bound_of_density (by exact_mod_cast hn) hmax hdensity
    (cliqueNum_mul_lower_edge_bound G)

end Graph

end ConductanceLower
