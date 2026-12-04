/- GID: D5/S3/Combinatorics/TernaryDoubleCover/WhiteInequality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/TernaryDoubleCover/WhiteInequality
   mirror-E: none(waiver:exact-double-cover-proof)
   anchors: [mathlib/module/Mathlib]
   utility: none
   digest: White's aggregated rigidity inequality for ternary six-cube double covers. -/

import D5.S3.Combinatorics.TernaryDoubleCover.PlaneRigidity

/-
Source: Patrick White, New bounds for double covers of the discrete box {0,1,2}^d,
arXiv:2607.09014v1, §5 and Appendix B. Lean companion: pw/box-double-covers
at 678f3041eee646f14a2adca9fde1a634acf339eb. Adapted by trimming unrelated
results, combining modules, and limiting declaration visibility.

MIT License

Copyright (c) 2026 Patrick White

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset BigOperators

namespace BoxCover

/-! ## Plugging a 1-D cell into a transverse point -/

/-- The point of `[3]⁶` agreeing with `z` off `i`, with coordinate `i` set to `x`. -/
private def plug1 (z : Fin 6 → Fin 3) (i : Fin 6) (x : Fin 3) : Point 6 :=
  fun c => if c = i then x else z c

@[simp] private lemma plug1_apply_self (z : Fin 6 → Fin 3) (i : Fin 6) (x : Fin 3) :
    plug1 z i x i = x := by simp [plug1]

private lemma plug1_apply_other (z : Fin 6 → Fin 3) {i c : Fin 6} (hci : c ≠ i) (x : Fin 3) :
    plug1 z i x c = z c := by simp [plug1, hci]

/-- The trace dictionary, 1-D: the plugged point lies in a box iff `x` lies in its
`i`-side and `z` in every other side. -/
private lemma mem_pts_plug1 {b : Box 6} (i : Fin 6) (z : Fin 6 → Fin 3) (x : Fin 3) :
    plug1 z i x ∈ b.pts ↔ (x ∈ b.side i ∧ ∀ c, c ≠ i → z c ∈ b.side c) := by
  simp only [Box.mem_pts]
  constructor
  · intro hall
    refine ⟨?_, fun c hci => ?_⟩
    · have h' := hall i; rwa [plug1_apply_self] at h'
    · have h' := hall c; rwa [plug1_apply_other z hci] at h'
  · rintro ⟨hx, hz⟩ c
    by_cases hci : c = i
    · subst hci; rwa [plug1_apply_self]
    · rw [plug1_apply_other z hci]; exact hz c hci

/-! ## The trace of a cover on a coordinate line -/

/-- The trace of the family `B` on the direction-`i` line through `z`:
`lineTraceM B i z X` counts (with multiplicity over `ι`) the boxes whose `i`-side codes to
`X` and which contain `z` in every coordinate other than `i`. -/
private def lineTraceM {ι : Type*} [Fintype ι] (B : ι → Box 6) (i : Fin 6) (z : Fin 6 → Fin 3)
    (X : Crossing2D.Side) : ℕ :=
  (univ.filter (fun t => sideCode ((B t).side i) = X ∧
    ∀ c, c ≠ i → z c ∈ (B t).side c)).card

/-- **Line-trace exactness (1-D).** The trace of a `[3]⁶` double cover on any coordinate
line is an exact 1-D double cover: the boxes counted at a cell `x` with `memb x X` are
exactly the boxes through the plugged point `plug1 z i x`, which `IsDoubleCover` covers
exactly twice. Same fiber-regrouping as `traceM_isExactDC`, one coordinate. -/
private theorem lineTraceM_isExactDC1 {ι : Type*} [Fintype ι] {B : ι → Box 6} (h : IsDoubleCover B)
    (i : Fin 6) (z : Fin 6 → Fin 3) (x : Fin 3) :
    ∑ X : Crossing2D.Side, (if Crossing2D.memb x X then lineTraceM B i z X else 0) = 2 := by
  classical
  -- the boxes through the plugged point, fibered by their i side-codes
  have hfiber : (univ.filter (fun t => plug1 z i x ∈ (B t).pts)).card
      = ∑ X : Crossing2D.Side,
          ((univ.filter (fun t => plug1 z i x ∈ (B t).pts)).filter
            (fun t => sideCode ((B t).side i) = X)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ _)
  -- each fiber is the trace count at its code, gated by cell membership
  have hcell : ∀ X : Crossing2D.Side,
      ((univ.filter (fun t => plug1 z i x ∈ (B t).pts)).filter
        (fun t => sideCode ((B t).side i) = X)).card
      = if Crossing2D.memb x X then lineTraceM B i z X else 0 := by
    intro X
    rw [Finset.filter_filter]
    split_ifs with hc
    · simp only [lineTraceM]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hwt, hX⟩
        exact ⟨hX, ((mem_pts_plug1 i z x).mp hwt).2⟩
      · rintro ⟨hX, hz⟩
        refine ⟨(mem_pts_plug1 i z x).mpr ⟨?_, hz⟩, hX⟩
        exact (memb_sideCode ((B t).ne i) ((B t).proper i) x).mp (by rw [hX]; exact hc)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro t - ⟨hwt, hX⟩
      obtain ⟨hx, -⟩ := (mem_pts_plug1 i z x).mp hwt
      exact hc (by rw [← hX]; exact (memb_sideCode ((B t).ne i) ((B t).proper i) x).mpr hx)
  calc ∑ X : Crossing2D.Side, (if Crossing2D.memb x X then lineTraceM B i z X else 0)
      = (univ.filter (fun t => plug1 z i x ∈ (B t).pts)).card := by
        rw [hfiber]; exact Finset.sum_congr rfl (fun X _ => (hcell X).symm)
    _ = 2 := h (plug1 z i x)

/-! ## Pair-only lines -/

/-- The pair-code mass of a line: the number of pair-sides among boxes meeting it,
with multiplicity. -/
private def Pcount {ι : Type*} [Fintype ι] (B : ι → Box 6) (i : Fin 6) (z : Fin 6 → Fin 3) : ℕ :=
  ∑ v : Fin 3, lineTraceM B i z (Crossing2D.prm v)

/-- The line is pair-only: pair-counts all `1`, singleton-counts all `0` — the exact
1-D analogue of `Crossing2D.rowPairOnly`, so the slice-4 bridge
(`rowPairOnly_traceM_iff_pairOnly`) is an unfolding. -/
private def pairOnly {ι : Type*} [Fintype ι] (B : ι → Box 6) (i : Fin 6) (z : Fin 6 → Fin 3) :
    Prop :=
  (∀ v : Fin 3, lineTraceM B i z (Crossing2D.prm v) = 1) ∧
  (∀ v : Fin 3, lineTraceM B i z (Crossing2D.sng v) = 0)

instance pairOnly.instDecidable {ι : Type*} [Fintype ι] (B : ι → Box 6) (i : Fin 6)
    (z : Fin 6 → Fin 3) : Decidable (pairOnly B i z) :=
  inferInstanceAs (Decidable ((∀ v : Fin 3, lineTraceM B i z (Crossing2D.prm v) = 1) ∧
    (∀ v : Fin 3, lineTraceM B i z (Crossing2D.sng v) = 0)))

/-- The three 1-D exactness equations of a line, in explicit side-code atoms
(`(true, v)` = pair missing `v`, `(false, v)` = singleton `{v}`): for each cell `x`,
the two pair-codes not missing `x` and the singleton at `x` sum to `2`. -/
private lemma lineTraceM_cell_eqs {ι : Type*} [Fintype ι] {B : ι → Box 6} (h : IsDoubleCover B)
    (i : Fin 6) (z : Fin 6 → Fin 3) :
    (lineTraceM B i z (true, 1) + lineTraceM B i z (true, 2)
        + lineTraceM B i z (false, 0) = 2) ∧
    (lineTraceM B i z (true, 0) + lineTraceM B i z (true, 2)
        + lineTraceM B i z (false, 1) = 2) ∧
    (lineTraceM B i z (true, 0) + lineTraceM B i z (true, 1)
        + lineTraceM B i z (false, 2) = 2) := by
  have e0 := lineTraceM_isExactDC1 h i z 0
  have e1 := lineTraceM_isExactDC1 h i z 1
  have e2 := lineTraceM_isExactDC1 h i z 2
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, Crossing2D.memb] at e0 e1 e2
  exact ⟨by omega, by omega, by omega⟩

/-- **`Pcount ≤ 3`.** Summing 1-D exactness over the three cells gives
`2·Pcount + Scount = 6`, so `Pcount ≤ 3`. -/
private theorem Pcount_le_three {ι : Type*} [Fintype ι] {B : ι → Box 6} (h : IsDoubleCover B)
    (i : Fin 6) (z : Fin 6 → Fin 3) : Pcount B i z ≤ 3 := by
  obtain ⟨e0, e1, e2⟩ := lineTraceM_cell_eqs h i z
  unfold Pcount
  rw [Fin.sum_univ_three]
  simp only [Crossing2D.prm]
  omega

/-- **Pair-only ⇔ `Pcount = 3`.** Forward is counting; backward uses 1-D exactness:
`Pcount = 3` forces all singleton-counts to `0` and then each pair-count to `1`. -/
private theorem pairOnly_iff_Pcount_eq_three {ι : Type*} [Fintype ι] {B : ι → Box 6}
    (h : IsDoubleCover B) (i : Fin 6) (z : Fin 6 → Fin 3) :
    pairOnly B i z ↔ Pcount B i z = 3 := by
  constructor
  · rintro ⟨hp, -⟩
    unfold Pcount
    rw [Fin.sum_univ_three, hp 0, hp 1, hp 2]
  · intro hP
    obtain ⟨e0, e1, e2⟩ := lineTraceM_cell_eqs h i z
    unfold Pcount at hP
    rw [Fin.sum_univ_three] at hP
    simp only [Crossing2D.prm] at hP
    have hp0 : lineTraceM B i z (Crossing2D.prm 0) = 1 := by
      simp only [Crossing2D.prm]; omega
    have hp1 : lineTraceM B i z (Crossing2D.prm 1) = 1 := by
      simp only [Crossing2D.prm]; omega
    have hp2 : lineTraceM B i z (Crossing2D.prm 2) = 1 := by
      simp only [Crossing2D.prm]; omega
    have hs0 : lineTraceM B i z (Crossing2D.sng 0) = 0 := by
      simp only [Crossing2D.sng]; omega
    have hs1 : lineTraceM B i z (Crossing2D.sng 1) = 0 := by
      simp only [Crossing2D.sng]; omega
    have hs2 : lineTraceM B i z (Crossing2D.sng 2) = 0 := by
      simp only [Crossing2D.sng]; omega
    refine ⟨fun v => ?_, fun v => ?_⟩
    · fin_cases v
      exacts [hp0, hp1, hp2]
    · fin_cases v
      exacts [hs0, hs1, hs2]

/-! ## The line-count identity -/

/-- The canonical section of transverse base points for direction `i`: the `z` with
`z i = 0`. `lineTraceM B i z` only reads `z` off `i`, so summing over this section counts
every geometric line exactly once. -/
private def lineSection (i : Fin 6) : Finset (Fin 6 → Fin 3) :=
  univ.filter (fun z => z i = 0)

/-- Each direction has `3⁵ = 243` lines. -/
private lemma card_lineSection (i : Fin 6) : (lineSection i).card = 243 := by
  have hset : lineSection i
      = Fintype.piFinset (fun c => if c = i then ({0} : Finset (Fin 3)) else univ) := by
    ext z
    simp only [lineSection, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    constructor
    · intro hz c
      by_cases hci : c = i
      · rw [if_pos hci, hci, Finset.mem_singleton]; exact hz
      · rw [if_neg hci]; exact Finset.mem_univ _
    · intro hz
      have h' := hz i
      rwa [if_pos rfl, Finset.mem_singleton] at h'
  have hsplit : ∏ c, ((if c = i then ({0} : Finset (Fin 3)) else univ)).card
      = ∏ c ∈ univ.erase i, (univ : Finset (Fin 3)).card := by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), if_pos rfl,
      Finset.card_singleton, one_mul]
    exact Finset.prod_congr rfl (fun c hc =>
      by rw [if_neg (Finset.ne_of_mem_erase hc)])
  rw [hset, Fintype.card_piFinset, hsplit, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

/-- `sideCode` hits a pair code `prm v` exactly on the non-singleton sides, with `v`
the picked element of the complement. -/
private lemma sideCode_eq_prm_iff (s : Finset (Fin 3)) (v : Fin 3) :
    sideCode s = Crossing2D.prm v ↔ ¬s.card = 1 ∧ pick sᶜ = v := by
  unfold sideCode Crossing2D.prm
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **The line's pair-code mass, box by box.** `Pcount` counts exactly the boxes whose
`i`-side is a pair and which contain `z` off `i`. (Pure counting; no exactness needed.) -/
private lemma Pcount_eq {ι : Type*} [Fintype ι] (B : ι → Box 6) (i : Fin 6) (z : Fin 6 → Fin 3) :
    Pcount B i z
      = (univ.filter (fun t => ((B t).side i).card = 2 ∧
          ∀ c, c ≠ i → z c ∈ (B t).side c)).card := by
  -- fiber the boxes of the target set by the picked values of their i-side complements
  have hfiber : (univ.filter (fun t => ((B t).side i).card = 2 ∧
        ∀ c, c ≠ i → z c ∈ (B t).side c)).card
      = ∑ v : Fin 3,
          ((univ.filter (fun t => ((B t).side i).card = 2 ∧
              ∀ c, c ≠ i → z c ∈ (B t).side c)).filter
            (fun t => pick (((B t).side i)ᶜ) = v)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ _)
  -- each fiber is the trace count at the corresponding pair code
  have hcell : ∀ v : Fin 3,
      lineTraceM B i z (Crossing2D.prm v)
        = ((univ.filter (fun t => ((B t).side i).card = 2 ∧
              ∀ c, c ≠ i → z c ∈ (B t).side c)).filter
            (fun t => pick (((B t).side i)ᶜ) = v)).card := by
    intro v
    rw [Finset.filter_filter]
    simp only [lineTraceM]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sideCode_eq_prm_iff]
    have hcard := (B t).side_card i
    constructor
    · rintro ⟨⟨h1, hpick⟩, hfit⟩
      exact ⟨⟨by omega, hfit⟩, hpick⟩
    · rintro ⟨⟨h2, hfit⟩, hpick⟩
      exact ⟨⟨by omega, hpick⟩, hfit⟩
  calc Pcount B i z
      = ∑ v : Fin 3, lineTraceM B i z (Crossing2D.prm v) := rfl
    _ = ∑ v : Fin 3,
          ((univ.filter (fun t => ((B t).side i).card = 2 ∧
              ∀ c, c ≠ i → z c ∈ (B t).side c)).filter
            (fun t => pick (((B t).side i)ᶜ) = v)).card :=
        Finset.sum_congr rfl (fun v _ => hcell v)
    _ = (univ.filter (fun t => ((B t).side i).card = 2 ∧
          ∀ c, c ≠ i → z c ∈ (B t).side c)).card := hfiber.symm

/-- **The transverse count, doubled.** If a box has a pair side at `i`, the points of the
canonical section it contains off `i` form a `piFinset` of size `∏_{c ≠ i} |side c|
= 2^{k−1}` — stated doubled (`2 · count = 2^k`) to stay division-free in `ℕ`. -/
private lemma card_lineSection_fit (b : Box 6) {i : Fin 6} (hi : (b.side i).card = 2) :
    2 * ((lineSection i).filter (fun z => ∀ c, c ≠ i → z c ∈ b.side c)).card = 2 ^ b.k := by
  have hset : (lineSection i).filter (fun z => ∀ c, c ≠ i → z c ∈ b.side c)
      = Fintype.piFinset
          (fun c => if c = i then ({0} : Finset (Fin 3)) else b.side c) := by
    ext z
    simp only [lineSection, Finset.filter_filter, Finset.mem_filter, Finset.mem_univ,
      true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hzi, hfit⟩ c
      by_cases hci : c = i
      · rw [if_pos hci, hci, Finset.mem_singleton]; exact hzi
      · rw [if_neg hci]; exact hfit c hci
    · intro hz
      refine ⟨?_, fun c hci => ?_⟩
      · have h' := hz i
        rwa [if_pos rfl, Finset.mem_singleton] at h'
      · have h' := hz c
        rwa [if_neg hci] at h'
  have hsplit : ∏ c, ((if c = i then ({0} : Finset (Fin 3)) else b.side c)).card
      = ∏ c ∈ univ.erase i, (b.side c).card := by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), if_pos rfl,
      Finset.card_singleton, one_mul]
    exact Finset.prod_congr rfl (fun c hc =>
      by rw [if_neg (Finset.ne_of_mem_erase hc)])
  have hfull : 2 ^ b.k = 2 * ∏ c ∈ univ.erase i, (b.side c).card := by
    rw [← b.card_pts_eq, Box.card_pts,
      ← Finset.mul_prod_erase univ _ (Finset.mem_univ i), hi]
  rw [hset, Fintype.card_piFinset, hsplit, hfull]

/-- **Per-box contribution, doubled.** Summed over all lines, a single box is counted once
per pair direction (`k` of them) and per fitting transverse point (`2^{k−1}` each):
doubled total `k · 2^k`. -/
private lemma line_box_contribution (b : Box 6) :
    2 * ∑ i : Fin 6, ∑ z ∈ lineSection i,
        (if (b.side i).card = 2 ∧ (∀ c, c ≠ i → z c ∈ b.side c) then (1 : ℕ) else 0)
      = b.k * 2 ^ b.k := by
  have hinner : ∀ i : Fin 6,
      (∑ z ∈ lineSection i,
        (if (b.side i).card = 2 ∧ (∀ c, c ≠ i → z c ∈ b.side c) then (1 : ℕ) else 0))
        = if (b.side i).card = 2
            then ((lineSection i).filter (fun z => ∀ c, c ≠ i → z c ∈ b.side c)).card
            else 0 := by
    intro i
    by_cases hbs : (b.side i).card = 2
    · rw [if_pos hbs]
      have hrw : ∀ z ∈ lineSection i,
          (if (b.side i).card = 2 ∧ (∀ c, c ≠ i → z c ∈ b.side c) then (1 : ℕ) else 0)
            = if (∀ c, c ≠ i → z c ∈ b.side c) then 1 else 0 := by
        intro z _
        by_cases hfit : ∀ c, c ≠ i → z c ∈ b.side c
        · rw [if_pos ⟨hbs, hfit⟩, if_pos hfit]
        · rw [if_neg (fun hc => hfit hc.2), if_neg hfit]
      rw [Finset.sum_congr rfl hrw, ← Finset.card_filter]
    · rw [if_neg hbs]
      exact Finset.sum_eq_zero (fun z _ => if_neg (fun hc => hbs hc.1))
  calc 2 * ∑ i : Fin 6, ∑ z ∈ lineSection i,
        (if (b.side i).card = 2 ∧ (∀ c, c ≠ i → z c ∈ b.side c) then (1 : ℕ) else 0)
      = ∑ i : Fin 6, 2 * (if (b.side i).card = 2
          then ((lineSection i).filter (fun z => ∀ c, c ≠ i → z c ∈ b.side c)).card
          else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [hinner i])
    _ = ∑ i : Fin 6, (if (b.side i).card = 2 then 2 ^ b.k else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hbs : (b.side i).card = 2
        · rw [if_pos hbs, if_pos hbs, card_lineSection_fit b hbs]
        · rw [if_neg hbs, if_neg hbs, mul_zero]
    _ = b.k * 2 ^ b.k := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        simp only [Box.k]

/-- **The line-count identity (doubled).** For any family of proper boxes in `[3]⁶`
(no cover hypothesis), twice the pair-code mass summed over all `6 · 243` lines equals
the box-sum `∑ⱼ kⱼ · 2^{kⱼ}`. -/
private theorem line_count {ι : Type*} [Fintype ι] (B : ι → Box 6) :
    2 * (∑ i : Fin 6, ∑ z ∈ lineSection i, Pcount B i z)
      = ∑ j, (B j).k * 2 ^ (B j).k := by
  have hswap : (∑ i : Fin 6, ∑ z ∈ lineSection i, Pcount B i z)
      = ∑ t, ∑ i : Fin 6, ∑ z ∈ lineSection i,
          (if ((B t).side i).card = 2 ∧ (∀ c, c ≠ i → z c ∈ (B t).side c)
            then (1 : ℕ) else 0) := by
    calc ∑ i : Fin 6, ∑ z ∈ lineSection i, Pcount B i z
        = ∑ i : Fin 6, ∑ z ∈ lineSection i, ∑ t,
            (if ((B t).side i).card = 2 ∧ (∀ c, c ≠ i → z c ∈ (B t).side c)
              then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun z _ => ?_))
          rw [Pcount_eq B i z, Finset.card_filter]
      _ = ∑ i : Fin 6, ∑ t, ∑ z ∈ lineSection i,
            (if ((B t).side i).card = 2 ∧ (∀ c, c ≠ i → z c ∈ (B t).side c)
              then (1 : ℕ) else 0) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ t, ∑ i : Fin 6, ∑ z ∈ lineSection i,
            (if ((B t).side i).card = 2 ∧ (∀ c, c ≠ i → z c ∈ (B t).side c)
              then (1 : ℕ) else 0) :=
          Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t _ => line_box_contribution (B t))

/-! ## The H-identity bound -/

/-- The number of pair-only lines (over all 6 directions × 243 canonical transverse
points each). -/
private def Tcount {ι : Type*} [Fintype ι] (B : ι → Box 6) : ℕ :=
  ∑ i : Fin 6, ∑ z ∈ lineSection i, (if pairOnly B i z then 1 else 0)

/-- Per line: the surplus `Pcount − 2` is at most the pair-only indicator
(`Pcount ≤ 3` with equality iff pair-only). -/
private lemma Pcount_sub_two_le {ι : Type*} [Fintype ι] {B : ι → Box 6} (h : IsDoubleCover B)
    (i : Fin 6) (z : Fin 6 → Fin 3) :
    (Pcount B i z : ℤ) - 2 ≤ (if pairOnly B i z then 1 else 0) := by
  have h3 := Pcount_le_three h i z
  by_cases hp : pairOnly B i z
  · rw [if_pos hp]
    omega
  · rw [if_neg hp]
    have hne : Pcount B i z ≠ 3 :=
      fun hc => hp ((pairOnly_iff_Pcount_eq_three h i z).mpr hc)
    omega

/-- **The H-identity bound (the slice's target).** For an exact double cover of `[3]⁶`,
`∑ⱼ (3·kⱼ − 12)·2^{kⱼ} ≤ 6·Tcount`: per line `Pcount − 2 ≤ [pairOnly]`, summed over all
`6 · 243 = 1458` lines, combined with the doubled line-count identity
(`2·∑ Pcount = ∑ kⱼ·2^{kⱼ}`) and the volume identity (`∑ 2^{kⱼ} = 1458`). This is the
`6·H`-side input to the aggregated rigidity inequality of `LineRigidity.f6_ge_60`. -/
private theorem line_H_bound {ι : Type*} [Fintype ι] {B : ι → Box 6} (h : IsDoubleCover B) :
    (∑ j, ((3 * ((B j).k : ℤ) - 12) * 2 ^ (B j).k)) ≤ 6 * (Tcount B : ℤ) := by
  -- volume: ∑ 2^k = 1458
  have hvol : (∑ j, 2 ^ (B j).k) = 1458 := by
    have hh := volume B h
    simp only [Box.card_pts_eq] at hh
    have h1458 : (2 * 3 ^ 6 : ℕ) = 1458 := by norm_num
    rw [h1458] at hh
    exact hh
  have hvolZ : (∑ j, (2 : ℤ) ^ (B j).k) = 1458 := by exact_mod_cast hvol
  -- the doubled line-count identity, over ℤ
  have hcountZ : 2 * (∑ i : Fin 6, ∑ z ∈ lineSection i, (Pcount B i z : ℤ))
      = ∑ j, ((B j).k : ℤ) * 2 ^ (B j).k := by exact_mod_cast line_count B
  -- per-line surplus, summed over all lines
  have hT : (∑ i : Fin 6, ∑ z ∈ lineSection i, ((Pcount B i z : ℤ) - 2))
      ≤ (Tcount B : ℤ) := by
    have hcast : (Tcount B : ℤ) = ∑ i : Fin 6, ∑ z ∈ lineSection i,
        (if pairOnly B i z then (1 : ℤ) else 0) := by
      unfold Tcount
      push_cast [apply_ite (fun n : ℕ => (n : ℤ))]
      rfl
    rw [hcast]
    exact Finset.sum_le_sum (fun i _ =>
      Finset.sum_le_sum (fun z _ => Pcount_sub_two_le h i z))
  -- the constant part: 6 · 243 lines, 2 each
  have hexp : (∑ i : Fin 6, ∑ z ∈ lineSection i, ((Pcount B i z : ℤ) - 2))
      = (∑ i : Fin 6, ∑ z ∈ lineSection i, (Pcount B i z : ℤ)) - 2916 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, card_lineSection, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  -- split the target box-sum: ∑ (3k − 12)·2^k = 3·∑ k·2^k − 12·∑ 2^k
  have hsplit : (∑ j, ((3 * ((B j).k : ℤ) - 12) * 2 ^ (B j).k))
      = 3 * (∑ j, ((B j).k : ℤ) * 2 ^ (B j).k) - 12 * (∑ j, (2 : ℤ) ^ (B j).k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsplit, ← hcountZ, hvolZ]
  rw [hexp] at hT
  linarith

/-! ## Bridge to slice 4: trace rows are lines -/

/-- Regrouping a line trace through a row of a plane trace: for `i ≠ j`, the direction-`i`
line through `Function.update z j y` sees, at each `i`-code `X`, exactly the row-`y` mass
of the 2-D trace on the plane `{i, j}` through `z`. -/
private lemma lineTraceM_update {ι : Type*} [Fintype ι] (B : ι → Box 6) {i j : Fin 6} (hij : i ≠ j)
    (z : Fin 6 → Fin 3) (y : Fin 3) (X : Crossing2D.Side) :
    lineTraceM B i (Function.update z j y) X
      = ∑ Y : Crossing2D.Side,
          (if Crossing2D.memb y Y then traceM B i j z X Y else 0) := by
  classical
  -- the updated point fits off i ↔ y fits the j-side and z fits off {i, j}
  have hpred : ∀ t : ι, ((∀ c, c ≠ i → Function.update z j y c ∈ (B t).side c) ↔
      (y ∈ (B t).side j ∧ ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)) := by
    intro t
    constructor
    · intro hall
      refine ⟨?_, fun c hci hcj => ?_⟩
      · have h' := hall j (Ne.symm hij)
        rwa [Function.update_self] at h'
      · have h' := hall c hci
        rwa [Function.update_of_ne hcj] at h'
    · rintro ⟨hyj, hfit⟩ c hci
      by_cases hcj : c = j
      · subst hcj; rwa [Function.update_self]
      · rw [Function.update_of_ne hcj]; exact hfit c hci hcj
  have hbase : lineTraceM B i (Function.update z j y) X
      = (univ.filter (fun t => sideCode ((B t).side i) = X ∧ y ∈ (B t).side j ∧
          ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).card := by
    unfold lineTraceM
    congr 1
    exact Finset.filter_congr (fun t _ => and_congr_right (fun _ => hpred t))
  -- fiber by the j side-code
  have hfiber : (univ.filter (fun t => sideCode ((B t).side i) = X ∧ y ∈ (B t).side j ∧
        ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).card
      = ∑ Y : Crossing2D.Side,
          ((univ.filter (fun t => sideCode ((B t).side i) = X ∧ y ∈ (B t).side j ∧
            ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).filter
              (fun t => sideCode ((B t).side j) = Y)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ _)
  have hcell : ∀ Y : Crossing2D.Side,
      ((univ.filter (fun t => sideCode ((B t).side i) = X ∧ y ∈ (B t).side j ∧
        ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).filter
          (fun t => sideCode ((B t).side j) = Y)).card
        = if Crossing2D.memb y Y then traceM B i j z X Y else 0 := by
    intro Y
    rw [Finset.filter_filter]
    split_ifs with hc
    · simp only [traceM]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hX, -, hfit⟩, hY⟩
        exact ⟨hX, hY, hfit⟩
      · rintro ⟨hX, hY, hfit⟩
        refine ⟨⟨hX, ?_, hfit⟩, hY⟩
        exact (memb_sideCode ((B t).ne j) ((B t).proper j) y).mp (by rw [hY]; exact hc)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro t - ⟨⟨-, hyj, -⟩, hY⟩
      exact hc (by rw [← hY]; exact (memb_sideCode ((B t).ne j) ((B t).proper j) y).mpr hyj)
  rw [hbase, hfiber]
  exact Finset.sum_congr rfl (fun Y _ => hcell Y)

/-- **The slice-4 bridge.** Row `y` of the 2-D trace on the plane `{i, j}` through `z`
is pair-only iff the corresponding direction-`i` line — the one through
`Function.update z j y` — is pair-only. (If `z` is in the canonical plane section, the
updated point is in the canonical line section: `(update z j y) i = z i = 0`.) -/
private theorem rowPairOnly_traceM_iff_pairOnly {ι : Type*} [Fintype ι] (B : ι → Box 6)
    {i j : Fin 6} (hij : i ≠ j) (z : Fin 6 → Fin 3) (y : Fin 3) :
    Crossing2D.rowPairOnly (traceM B i j z) y ↔ pairOnly B i (Function.update z j y) := by
  unfold Crossing2D.rowPairOnly pairOnly
  simp only [lineTraceM_update B hij z y]

end BoxCover

open Finset BigOperators

namespace BoxCover

/-! ## The column bridge (slice 4a) — trace columns are lines -/

/-- Regrouping a line trace through a column of a plane trace: for `i ≠ j`, the direction-`j`
line through `Function.update z i x` sees, at each `j`-code `Y`, exactly the column-`x` mass
of the 2-D trace on the plane `{i, j}` through `z`. Symmetric twin of `lineTraceM_update`. -/
private lemma lineTraceM_update_col {ι : Type*} [Fintype ι] (B : ι → Box 6) {i j : Fin 6}
    (hij : i ≠ j) (z : Fin 6 → Fin 3) (x : Fin 3) (Y : Crossing2D.Side) :
    lineTraceM B j (Function.update z i x) Y
      = ∑ X : Crossing2D.Side,
          (if Crossing2D.memb x X then traceM B i j z X Y else 0) := by
  classical
  -- the updated point fits off j ↔ x fits the i-side and z fits off {i, j}
  have hpred : ∀ t : ι, ((∀ c, c ≠ j → Function.update z i x c ∈ (B t).side c) ↔
      (x ∈ (B t).side i ∧ ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)) := by
    intro t
    constructor
    · intro hall
      refine ⟨?_, fun c hci hcj => ?_⟩
      · have h' := hall i hij
        rwa [Function.update_self] at h'
      · have h' := hall c hcj
        rwa [Function.update_of_ne hci] at h'
    · rintro ⟨hxi, hfit⟩ c hcj
      by_cases hci : c = i
      · subst hci; rwa [Function.update_self]
      · rw [Function.update_of_ne hci]; exact hfit c hci hcj
  have hbase : lineTraceM B j (Function.update z i x) Y
      = (univ.filter (fun t => sideCode ((B t).side j) = Y ∧ x ∈ (B t).side i ∧
          ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).card := by
    unfold lineTraceM
    congr 1
    exact Finset.filter_congr (fun t _ => and_congr_right (fun _ => hpred t))
  -- fiber by the i side-code
  have hfiber : (univ.filter (fun t => sideCode ((B t).side j) = Y ∧ x ∈ (B t).side i ∧
        ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).card
      = ∑ X : Crossing2D.Side,
          ((univ.filter (fun t => sideCode ((B t).side j) = Y ∧ x ∈ (B t).side i ∧
            ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).filter
              (fun t => sideCode ((B t).side i) = X)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t _ => Finset.mem_univ _)
  have hcell : ∀ X : Crossing2D.Side,
      ((univ.filter (fun t => sideCode ((B t).side j) = Y ∧ x ∈ (B t).side i ∧
        ∀ c, c ≠ i → c ≠ j → z c ∈ (B t).side c)).filter
          (fun t => sideCode ((B t).side i) = X)).card
        = if Crossing2D.memb x X then traceM B i j z X Y else 0 := by
    intro X
    rw [Finset.filter_filter]
    split_ifs with hc
    · simp only [traceM]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hY, -, hfit⟩, hX⟩
        exact ⟨hX, hY, hfit⟩
      · rintro ⟨hX, hY, hfit⟩
        refine ⟨⟨hY, ?_, hfit⟩, hX⟩
        exact (memb_sideCode ((B t).ne i) ((B t).proper i) x).mp (by rw [hX]; exact hc)
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro t - ⟨⟨-, hxi, -⟩, hX⟩
      exact hc (by rw [← hX]; exact (memb_sideCode ((B t).ne i) ((B t).proper i) x).mpr hxi)
  rw [hbase, hfiber]
  exact Finset.sum_congr rfl (fun X _ => hcell X)

/-- **The column bridge.** Column `x` of the 2-D trace on the plane `{i, j}` through `z`
is pair-only iff the corresponding direction-`j` line — the one through
`Function.update z i x` — is pair-only. -/
private theorem colPairOnly_traceM_iff_pairOnly {ι : Type*} [Fintype ι] (B : ι → Box 6)
    {i j : Fin 6} (hij : i ≠ j) (z : Fin 6 → Fin 3) (x : Fin 3) :
    Crossing2D.colPairOnly (traceM B i j z) x ↔ pairOnly B j (Function.update z i x) := by
  unfold Crossing2D.colPairOnly pairOnly
  simp only [lineTraceM_update_col B hij z x]

/-! ## Decidability for the 2-D pair-only predicates

`Crossing2D` keeps `rowPairOnly`/`colPairOnly` behind `open scoped Classical`; the indicator
sums below want honest instances (same move as `pairOnly.instDecidable`). -/

instance Crossing2D.rowPairOnly.instDecidable (m : Crossing2D.Side → Crossing2D.Side → ℕ)
    (y : Fin 3) : Decidable (Crossing2D.rowPairOnly m y) :=
  inferInstanceAs (Decidable
    ((∀ v : Fin 3, ∑ Y : Crossing2D.Side,
        (if Crossing2D.memb y Y then m (Crossing2D.prm v) Y else 0) = 1) ∧
     (∀ v : Fin 3, ∑ Y : Crossing2D.Side,
        (if Crossing2D.memb y Y then m (Crossing2D.sng v) Y else 0) = 0)))

instance Crossing2D.colPairOnly.instDecidable (m : Crossing2D.Side → Crossing2D.Side → ℕ)
    (x : Fin 3) : Decidable (Crossing2D.colPairOnly m x) :=
  inferInstanceAs (Decidable
    ((∀ v : Fin 3, ∑ X : Crossing2D.Side,
        (if Crossing2D.memb x X then m X (Crossing2D.prm v) else 0) = 1) ∧
     (∀ v : Fin 3, ∑ X : Crossing2D.Side,
        (if Crossing2D.memb x X then m X (Crossing2D.sng v) else 0) = 0)))

/-! ## The lines-through-a-point count -/

/-- The number of pair-only lines through the point `w`: direction `i` contributes when the
direction-`i` line through `w` — canonical base point `Function.update w i 0` — is pair-only. -/
private def Qcount {ι : Type*} [Fintype ι] (B : ι → Box 6) (w : Fin 6 → Fin 3) : ℕ :=
  ∑ i : Fin 6, (if pairOnly B i (Function.update w i 0) then 1 else 0)

/-- At most 6 lines through a point — one per direction. -/
private lemma Qcount_le_six {ι : Type*} [Fintype ι] (B : ι → Box 6) (w : Fin 6 → Fin 3) :
    Qcount B w ≤ 6 := by
  unfold Qcount
  calc (∑ i : Fin 6, (if pairOnly B i (Function.update w i 0) then 1 else 0))
      ≤ ∑ _i : Fin 6, 1 := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
    _ = 6 := by simp

/-! ## `R·S` as a double sum of line indicators -/

/-- `Rcount` as an indicator sum over the three rows. -/
private lemma Rcount_eq_sum (m : Crossing2D.Side → Crossing2D.Side → ℕ) :
    Crossing2D.Rcount m = ∑ y : Fin 3, (if Crossing2D.rowPairOnly m y then 1 else 0) := by
  unfold Crossing2D.Rcount
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun y _ => by
    by_cases h : Crossing2D.rowPairOnly m y <;> simp [h])

/-- `Scount` as an indicator sum over the three columns. -/
private lemma Scount_eq_sum (m : Crossing2D.Side → Crossing2D.Side → ℕ) :
    Crossing2D.Scount m = ∑ x : Fin 3, (if Crossing2D.colPairOnly m x then 1 else 0) := by
  unfold Crossing2D.Scount
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl (fun x _ => by
    by_cases h : Crossing2D.colPairOnly m x <;> simp [h])

/-- **`R·S` through the bridges.** The crossing product of a plane trace is the double sum,
over the 9 cells of the plane, of the product of the two line pair-only indicators — rows
bridged by `rowPairOnly_traceM_iff_pairOnly` (slice 3), columns by the twin above. -/
private lemma Rcount_mul_Scount {ι : Type*} [Fintype ι] (B : ι → Box 6) {i j : Fin 6}
    (hij : i ≠ j) (z : Fin 6 → Fin 3) :
    Crossing2D.Rcount (traceM B i j z) * Crossing2D.Scount (traceM B i j z)
      = ∑ y : Fin 3, ∑ x : Fin 3,
          ((if pairOnly B i (Function.update z j y) then 1 else 0) *
            (if pairOnly B j (Function.update z i x) then 1 else 0) : ℕ) := by
  rw [Rcount_eq_sum, Scount_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : pairOnly B i (Function.update z j y) <;>
    by_cases h2 : pairOnly B j (Function.update z i x) <;>
    simp [h1, h2, rowPairOnly_traceM_iff_pairOnly B hij z y,
      colPairOnly_traceM_iff_pairOnly B hij z x]

/-! ## The reindexing dictionary: plane base point + cell ↔ point of `[3]⁶` -/

/-- Zeroing the `i`-coordinate of a plugged point recovers the row's line base point:
`update (plug z i j x y) i 0 = update z j y` (needs `z i = 0`). -/
private lemma update_plug_left (z : Fin 6 → Fin 3) {i j : Fin 6} (hij : i ≠ j) (hzi : z i = 0)
    (x y : Fin 3) :
    Function.update (plug z i j x y) i 0 = Function.update z j y := by
  funext c
  by_cases hci : c = i
  · subst hci
    rw [Function.update_self, Function.update_of_ne hij, hzi]
  · rw [Function.update_of_ne hci]
    by_cases hcj : c = j
    · subst hcj
      rw [plug_apply_right z hij, Function.update_self]
    · rw [plug_apply_other z hci hcj, Function.update_of_ne hcj]

/-- Zeroing the `j`-coordinate of a plugged point recovers the column's line base point:
`update (plug z i j x y) j 0 = update z i x` (needs `z j = 0`). -/
private lemma update_plug_right (z : Fin 6 → Fin 3) {i j : Fin 6} (hij : i ≠ j) (hzj : z j = 0)
    (x y : Fin 3) :
    Function.update (plug z i j x y) j 0 = Function.update z i x := by
  funext c
  by_cases hcj : c = j
  · subst hcj
    rw [Function.update_self, Function.update_of_ne (Ne.symm hij), hzj]
  · rw [Function.update_of_ne hcj]
    by_cases hci : c = i
    · subst hci
      rw [plug_apply_left, Function.update_self]
    · rw [plug_apply_other z hci hcj, Function.update_of_ne hci]

/-- Zeroing both plugged coordinates recovers the plane base point. -/
private lemma update_update_plug (z : Fin 6 → Fin 3) {i j : Fin 6} (hzi : z i = 0) (hzj : z j = 0)
    (x y : Fin 3) :
    Function.update (Function.update (plug z i j x y) i 0) j 0 = z := by
  funext c
  by_cases hcj : c = j
  · subst hcj; rw [Function.update_self, hzj]
  · rw [Function.update_of_ne hcj]
    by_cases hci : c = i
    · subst hci; rw [Function.update_self, hzi]
    · rw [Function.update_of_ne hci, plug_apply_other z hci hcj]

/-- Plugging a point's own cell values back over its zeroed base point recovers the point. -/
private lemma plug_update_update (w : Fin 6 → Fin 3) {i j : Fin 6} (hij : i ≠ j) :
    plug (Function.update (Function.update w i 0) j 0) i j (w i) (w j) = w := by
  funext c
  by_cases hci : c = i
  · subst hci; rw [plug_apply_left]
  · by_cases hcj : c = j
    · subst hcj; rw [plug_apply_right _ hij]
    · rw [plug_apply_other _ hci hcj, Function.update_of_ne hcj, Function.update_of_ne hci]

/-- **The plane reindexing.** For a fixed axis pair `i ≠ j`, summing the bridged indicator
product over (plane base point, cell) is summing the two-direction line indicator product over
the points of `[3]⁶`: the map `(z, x, y) ↦ plug z i j x y` is a bijection, under which the
row's line base point `update z j y` becomes `update w i 0` and the column's `update z i x`
becomes `update w j 0`. -/
private lemma plane_pair_reindex {ι : Type*} [Fintype ι] (B : ι → Box 6) {i j : Fin 6}
    (hij : i ≠ j) :
    (∑ z ∈ planeSection i j, ∑ y : Fin 3, ∑ x : Fin 3,
        ((if pairOnly B i (Function.update z j y) then 1 else 0) *
          (if pairOnly B j (Function.update z i x) then 1 else 0) : ℕ))
      = ∑ w : Fin 6 → Fin 3,
          ((if pairOnly B i (Function.update w i 0) then 1 else 0) *
            (if pairOnly B j (Function.update w j 0) then 1 else 0) : ℕ) := by
  have hcollapse : (∑ z ∈ planeSection i j, ∑ y : Fin 3, ∑ x : Fin 3,
        ((if pairOnly B i (Function.update z j y) then 1 else 0) *
          (if pairOnly B j (Function.update z i x) then 1 else 0) : ℕ))
      = ∑ r ∈ planeSection i j ×ˢ (univ : Finset (Fin 3 × Fin 3)),
          ((if pairOnly B i (Function.update r.1 j r.2.1) then 1 else 0) *
            (if pairOnly B j (Function.update r.1 i r.2.2) then 1 else 0) : ℕ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact (Fintype.sum_prod_type (f := fun v : Fin 3 × Fin 3 =>
      ((if pairOnly B i (Function.update z j v.1) then 1 else 0) *
        (if pairOnly B j (Function.update z i v.2) then 1 else 0) : ℕ))).symm
  rw [hcollapse]
  refine Finset.sum_nbij' (fun r => plug r.1 i j r.2.2 r.2.1)
    (fun w => (Function.update (Function.update w i 0) j 0, (w j, w i)))
    (fun r _ => Finset.mem_univ _) (fun w _ => ?_) (fun r hr => ?_) (fun w _ => ?_)
    (fun r hr => ?_)
  · -- the zeroed point is a plane base point
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    simp only [planeSection, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rw [Function.update_of_ne hij, Function.update_self]
    · rw [Function.update_self]
  · -- left inverse
    obtain ⟨hz, -⟩ := Finset.mem_product.mp hr
    simp only [planeSection, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    change (Function.update (Function.update (plug r.1 i j r.2.2 r.2.1) i 0) j 0,
        (plug r.1 i j r.2.2 r.2.1 j, plug r.1 i j r.2.2 r.2.1 i)) = r
    rw [update_update_plug r.1 hz.1 hz.2, plug_apply_right r.1 hij, plug_apply_left]
  · -- right inverse
    change plug (Function.update (Function.update w i 0) j 0) i j (w i) (w j) = w
    exact plug_update_update w hij
  · -- the summand transports
    obtain ⟨hz, -⟩ := Finset.mem_product.mp hr
    simp only [planeSection, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [update_plug_left r.1 hij hz.1, update_plug_right r.1 hij hz.2]

/-! ## Pairs of marked directions: `∑_{i<j} [P i]·[P j] = C(#P, 2)` -/

/-- Summing the indicator product over the 15 axis pairs counts the unordered pairs inside
the marked subset — `C(∑ᵢ [P i], 2)` by the ordered-pair cardinality formula. -/
private lemma sum_axisPairs_indicator (P : Fin 6 → Prop) [DecidablePred P] :
    (∑ p ∈ axisPairs, ((if P p.1 then 1 else 0) * (if P p.2 then 1 else 0) : ℕ))
      = (∑ i : Fin 6, (if P i then 1 else 0)).choose 2 := by
  have hq : (∑ i : Fin 6, (if P i then 1 else 0)) = (univ.filter P).card :=
    (Finset.card_filter P univ).symm
  let S := univ.filter P
  have hpair : ((univ : Finset (Fin 6 × Fin 6)).filter
      (fun p => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S)) =
      (S ×ˢ S).filter (fun p => p.1 < p.2) := by
    ext p
    simp [Finset.mem_product, and_comm]
  rw [hq, ← Finset.card_product_filter_lt, ← hpair, Finset.card_filter]
  unfold axisPairs
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h1 : P p.1 <;> by_cases h2 : P p.2 <;> by_cases h3 : p.1 < p.2 <;>
    simp [S, h1, h2, h3]

/-- **Reorganization (slice 4b).** The crossing product `R·S`, summed over all coordinate
2-planes, counts — per point of `[3]⁶` — the unordered pairs of pair-only lines through it:
`∑_planes R·S = ∑_w C(Qcount B w, 2)`. -/
private theorem sum_RS_eq_sum_choose {ι : Type*} [Fintype ι] (B : ι → Box 6) :
    (∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2,
        Crossing2D.Rcount (traceM B p.1 p.2 z) * Crossing2D.Scount (traceM B p.1 p.2 z))
      = ∑ w : Fin 6 → Fin 3, (Qcount B w).choose 2 := by
  calc (∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2,
        Crossing2D.Rcount (traceM B p.1 p.2 z) * Crossing2D.Scount (traceM B p.1 p.2 z))
      = ∑ p ∈ axisPairs, ∑ w : Fin 6 → Fin 3,
          ((if pairOnly B p.1 (Function.update w p.1 0) then 1 else 0) *
            (if pairOnly B p.2 (Function.update w p.2 0) then 1 else 0) : ℕ) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hij : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
        have h1 : ∀ z ∈ planeSection p.1 p.2,
            Crossing2D.Rcount (traceM B p.1 p.2 z) * Crossing2D.Scount (traceM B p.1 p.2 z)
              = ∑ y : Fin 3, ∑ x : Fin 3,
                  ((if pairOnly B p.1 (Function.update z p.2 y) then 1 else 0) *
                    (if pairOnly B p.2 (Function.update z p.1 x) then 1 else 0) : ℕ) :=
          fun z _ => Rcount_mul_Scount B hij z
        rw [Finset.sum_congr rfl h1]
        exact plane_pair_reindex B hij
    _ = ∑ w : Fin 6 → Fin 3, ∑ p ∈ axisPairs,
          ((if pairOnly B p.1 (Function.update w p.1 0) then 1 else 0) *
            (if pairOnly B p.2 (Function.update w p.2 0) then 1 else 0) : ℕ) :=
        Finset.sum_comm
    _ = ∑ w : Fin 6 → Fin 3, (Qcount B w).choose 2 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        exact sum_axisPairs_indicator (fun i => pairOnly B i (Function.update w i 0))

/-! ## Convexity (slice 4c) -/

/-- `C(q, 2) ≥ 2q − 3` — the tangent-line bound at `q = 2, 3` (from `(q−2)(q−3) ≥ 0`);
only needed for `q ≤ 6`, so a 7-case `decide`. -/
private lemma two_mul_sub_three_le_choose_two {n : ℕ} (hn : n ≤ 6) :
    2 * (n : ℤ) - 3 ≤ (n.choose 2 : ℤ) := by
  have h : 2 * n ≤ n.choose 2 + 3 := by
    have hall : ∀ m : ℕ, m ≤ 6 → 2 * m ≤ m.choose 2 + 3 := by decide
    exact hall n hn
  omega

/-! ## Point–line double count (slice 4d) -/

/-- **Each line carries three points.** Summing `Qcount` over the 729 points counts each
pair-only line once per point on it: `∑_w Qcount B w = 3·Tcount B`. Per direction `i`, the
map `w ↦ (update w i 0, w i)` is a bijection onto (line base point, cell). -/
private theorem sum_Qcount_eq_three_mul_Tcount {ι : Type*} [Fintype ι] (B : ι → Box 6) :
    (∑ w : Fin 6 → Fin 3, Qcount B w) = 3 * Tcount B := by
  unfold Qcount Tcount
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hbij : (∑ w : Fin 6 → Fin 3, (if pairOnly B i (Function.update w i 0) then 1 else 0))
      = ∑ r ∈ lineSection i ×ˢ (univ : Finset (Fin 3)),
          (if pairOnly B i r.1 then 1 else 0) := by
    refine Finset.sum_nbij' (fun w => (Function.update w i 0, w i))
      (fun r => plug1 r.1 i r.2) (fun w _ => ?_) (fun r _ => Finset.mem_univ _)
      (fun w _ => ?_) (fun r hr => ?_) (fun w _ => rfl)
    · -- the zeroed point is a line base point
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      simp only [lineSection, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.update_self]
    · -- left inverse
      change plug1 (Function.update w i 0) i (w i) = w
      funext c
      by_cases hci : c = i
      · subst hci; rw [plug1_apply_self]
      · rw [plug1_apply_other _ hci, Function.update_of_ne hci]
    · -- right inverse
      obtain ⟨hz, -⟩ := Finset.mem_product.mp hr
      simp only [lineSection, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      change (Function.update (plug1 r.1 i r.2) i 0, plug1 r.1 i r.2 i) = r
      rw [plug1_apply_self]
      have h1 : Function.update (plug1 r.1 i r.2) i 0 = r.1 := by
        funext c
        by_cases hci : c = i
        · subst hci; rw [Function.update_self, hz]
        · rw [Function.update_of_ne hci, plug1_apply_other _ hci]
      rw [h1]
  rw [hbij, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (∑ _x : Fin 3, (if pairOnly B i z then 1 else 0))
      = 3 * (if pairOnly B i z then 1 else 0)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ## Per-plane rigidity, summed -/

/-- `Crossing2D.lemmaC` (`R·S ≤ 2A`), applied to every plane trace (exact by
`traceM_isExactDC`) and summed. -/
private lemma sum_RS_le_two_mul_sum_Acount {ι : Type*} [Fintype ι] {B : ι → Box 6}
    (h : IsDoubleCover B) :
    (∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2,
        Crossing2D.Rcount (traceM B p.1 p.2 z) * Crossing2D.Scount (traceM B p.1 p.2 z))
      ≤ 2 * ∑ p ∈ axisPairs, ∑ z ∈ planeSection p.1 p.2,
          Crossing2D.Acount (traceM B p.1 p.2 z) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  exact Crossing2D.lemmaC _
    (traceM_isExactDC h (ne_of_lt (Finset.mem_filter.mp hp).2) z)

/-! ## The aggregated rigidity inequality -/

/-- **The aggregated rigidity inequality (Theorem C's aggregation layer, complete).**
For any exact double cover of `[3]⁶`: `∑ⱼ (3kⱼ−12)·2^{kⱼ} ≤ 2·∑ⱼ C(6−kⱼ,2)·2^{kⱼ} + 2187`.
Chain: `line_H_bound`, the point–line double count, convexity summed over the 729 points,
the reorganization identity, per-plane `lemmaC`, and `plane_count`. -/
theorem aggregated_rigidity {ι : Type*} [Fintype ι] {B : ι → Box 6} (h : IsDoubleCover B) :
    (∑ j, ((3 * ((B j).k : ℤ) - 12) * 2 ^ (B j).k))
      ≤ 2 * (∑ j, (((6 - (B j).k).choose 2 : ℤ) * 2 ^ (B j).k)) + 2187 := by
  -- (A) the H-side bound: ∑ (3k−12)2^k ≤ 6·T
  have hH := line_H_bound h
  -- (E) point–line double count, cast: ∑_w Qcount = 3·T
  have hQ : (∑ w : Fin 6 → Fin 3, (Qcount B w : ℤ)) = 3 * (Tcount B : ℤ) := by
    exact_mod_cast sum_Qcount_eq_three_mul_Tcount B
  -- (D) convexity summed over the 729 points: 2·∑ Qcount − 2187 ≤ ∑ C(Qcount, 2)
  have hcard : (Finset.univ : Finset (Fin 6 → Fin 3)).card = 729 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  have hD : 2 * (∑ w : Fin 6 → Fin 3, (Qcount B w : ℤ)) - 2187
      ≤ ∑ w : Fin 6 → Fin 3, ((Qcount B w).choose 2 : ℤ) := by
    calc 2 * (∑ w : Fin 6 → Fin 3, (Qcount B w : ℤ)) - 2187
        = ∑ w : Fin 6 → Fin 3, (2 * (Qcount B w : ℤ) - 3) := by
          rw [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard,
            nsmul_eq_mul]
          norm_num
      _ ≤ ∑ w : Fin 6 → Fin 3, ((Qcount B w).choose 2 : ℤ) :=
          Finset.sum_le_sum fun w _ => two_mul_sub_three_le_choose_two (Qcount_le_six B w)
  -- (C) + lemmaC + (slice 2): ∑ C(Qcount, 2) = ∑ R·S ≤ 2·∑ A = 2·∑ C(6−k,2)·2^k, in ℕ
  have hchain : (∑ w : Fin 6 → Fin 3, (Qcount B w).choose 2)
      ≤ 2 * ∑ j, (6 - (B j).k).choose 2 * 2 ^ (B j).k := by
    rw [← sum_RS_eq_sum_choose B, ← plane_count B]
    exact sum_RS_le_two_mul_sum_Acount h
  have hchain' : (∑ w : Fin 6 → Fin 3, ((Qcount B w).choose 2 : ℤ))
      ≤ 2 * ∑ j, ((6 - (B j).k).choose 2 : ℤ) * 2 ^ (B j).k := by
    exact_mod_cast hchain
  linarith [hH, hQ, hD, hchain']

end BoxCover
