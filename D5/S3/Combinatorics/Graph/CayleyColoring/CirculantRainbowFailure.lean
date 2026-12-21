/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowFailure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent inverse-class coloring bounds each missing shift's failure mass. -/

import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowReduction
import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowProbability
import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowPeriod
import Mathlib.Tactic.Linarith

/-! The single-shift failure estimates for fair or biased color assignments. -/

set_option autoImplicit false

namespace CirculantRainbow

open Finset
open scoped BigOperators

variable {n : ℕ} [NeZero n]

/-- The color weights independently flip the prescribed baseline with probability p. -/
noncomputable def colorWeights (base : Fin n → Fin 2) (p : ℝ) (i : Fin n) (c : Fin 2) : ℝ :=
  if c = base i then 1 - p else p

omit [NeZero n] in
theorem colorWeights_nonneg (base : Fin n → Fin 2) (p : ℝ) (hp : 0 ≤ p)
    (hp' : p ≤ 1 / 2) : ∀ i c, 0 ≤ colorWeights base p i c := by
  intro i c
  unfold colorWeights
  split_ifs <;> linarith

omit [NeZero n] in
theorem colorWeights_normalized (base : Fin n → Fin 2) (p : ℝ) :
    ∀ i, ∑ c, colorWeights base p i c = 1 := by
  intro i
  rw [Fin.sum_univ_two]
  have he : base i = 0 ∨ base i = 1 := by
    generalize base i = c
    fin_cases c <;> simp
  rcases he with h | h <;> simp [colorWeights, h]

omit [NeZero n] in
private theorem pair_mass_bound (base : Fin n → Fin 2) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (a b : Fin n) :
    (∑ c, colorWeights base p a c * colorWeights base p b c) ≤ 1 - p ∧
    (base a ≠ base b → (∑ c, colorWeights base p a c * colorWeights base p b c) ≤ 2 * p) := by
  rw [Fin.sum_univ_two]
  have hprod : 0 ≤ p * (1 - 2 * p) := mul_nonneg hp (by linarith)
  have hprod2 : 0 ≤ (1 - p) * (1 - 2 * p) := mul_nonneg (by linarith) (by linarith)
  have hp2 : 0 ≤ p * p := mul_nonneg hp hp
  have ha : base a = 0 ∨ base a = 1 := by
    generalize base a = c
    fin_cases c <;> simp
  have hb : base b = 0 ∨ base b = 1 := by
    generalize base b = c
    fin_cases c <;> simp
  constructor
  · rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [colorWeights, ha, hb] <;> nlinarith
  · intro hne
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp_all [colorWeights] <;> nlinarith

/-- A shift fails exactly when all its two-step representations are monochromatic. -/
def shiftFailure (S : Finset (ZMod n)) (t : ZMod n) (k : Fin n → Fin 2) : Prop :=
  ∀ x ∈ representations S t, k (signIndex x) = k (signIndex (t - x))

private theorem packing_index_injective (t : ZMod n) (M : Finset (ZMod n))
    (hgood : ∀ x ∈ M, x ≠ t - x ∧ x ≠ -(t - x))
    (hdisj : (M : Set (ZMod n)).Pairwise
      (fun x y => Disjoint (pairSupport t x) (pairSupport t y))) :
    Function.Injective (fun z : M × Fin 2 =>
      signIndex (if z.2 = 0 then z.1.val else t - z.1.val)) := by
  intro ⟨x, a⟩ ⟨y, b⟩ hab
  by_cases hxy : x = y
  · subst y
    suffices a = b by exact Prod.ext rfl this
    by_contra hne
    have hg := hgood x.val x.prop
    have ht : t ≠ 0 := by
      intro ht
      apply hg.2
      simp [ht]
    have hg' : t - x.val ≠ x.val := Ne.symm hg.1
    fin_cases a <;> fin_cases b <;> simp_all [signIndex_eq_iff]
  · exfalso
    let z := if a = 0 then x.val else t - x.val
    let w := if b = 0 then y.val else t - y.val
    have hz : z ∈ pairSupport t x.val := by
      dsimp [z]
      split_ifs <;> simp [pairSupport]
    have hw : w ∈ pairSupport t y.val := by
      dsimp [w]
      split_ifs <;> simp [pairSupport]
    have hwn : -w ∈ pairSupport t y.val := by
      dsimp [w]
      split_ifs <;> simp [pairSupport]
    have he : z = w ∨ z = -w := (signIndex_eq_iff _ _).mp hab
    have hd := hdisj x.prop y.prop (fun h => hxy (Subtype.ext h))
    exact (Finset.disjoint_left.mp hd hz) (he.elim (· ▸ hw) (· ▸ hwn))

/-- For each nonzero shift, a single packing cardinal controls both the general
failure mass and the sharper estimate for opposite-baseline representations. -/
theorem shiftFailure_bound (S : Finset (ZMod n)) (t : ZMod n) (ht : t ≠ 0)
    (base : Fin n → Fin 2) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    ∃ d : ℕ, (representations S t).card ≤ 8 * d + 2 ∧
      eventMass (colorWeights base p) (shiftFailure S t) ≤ (1 - p) ^ d ∧
      ((∀ x ∈ representations S t, base (signIndex x) ≠ base (signIndex (t - x))) →
        eventMass (colorWeights base p) (shiftFailure S t) ≤ (2 * p) ^ d) := by
  classical
  obtain ⟨M, hM, hgood, hdisj, hsize⟩ := exists_pair_packing S t ht
  let f (z : M × Fin 2) := signIndex (if z.2 = 0 then z.1.val else t - z.1.val)
  let W := colorWeights base p
  have hinj : Function.Injective f := packing_index_injective t M hgood hdisj
  have hnon := colorWeights_nonneg base p hp hp'
  have hmass : eventMass W (shiftFailure S t) ≤
      ∏ j : M, ∑ c, W (f (j, 0)) c * W (f (j, 1)) c := by
    rw [← disjoint_pair_mass W (colorWeights_normalized base p) f hinj]
    apply mass_mono W hnon
    intro k hk x
    simpa [f] using hk x.val (hM x.prop)
  have hprod (q : ℝ)
      (hq : ∀ j : M, (∑ c, W (f (j, 0)) c * W (f (j, 1)) c) ≤ q) :
      (∏ j : M, ∑ c, W (f (j, 0)) c * W (f (j, 1)) c) ≤ q ^ M.card := by
    calc
      _ ≤ ∏ _j : M, q := prod_le_prod₀
        (fun j _ => sum_nonneg fun c _ => mul_nonneg (hnon _ _) (hnon _ _)) (fun j _ => hq j)
      _ = _ := by simp
  refine ⟨M.card, hsize, hmass.trans (hprod _ ?_), fun hb => hmass.trans (hprod _ ?_)⟩
  · intro j
    exact (pair_mass_bound base p hp hp' _ _).1
  · intro j
    apply (pair_mass_bound base p hp hp' _ _).2
    simpa [f] using hb j.val (hM j.prop)

/-- Coloring according to the membership of an inverse-closed baseline set. -/
def baselineColor (T : Finset (ZMod n)) (i : Fin n) : Fin 2 :=
  if (i.val : ZMod n) ∈ T then 1 else 0

private theorem baselineColor_signIndex (T : Finset (ZMod n)) (hs : ∀ x ∈ T, -x ∈ T)
    (x : ZMod n) :
    baselineColor T (signIndex x) = if x ∈ T then 1 else 0 := by
  have hn : -x ∈ T ↔ x ∈ T := ⟨fun h => by simpa using hs _ h, hs _⟩
  unfold baselineColor signIndex
  rcases min_cases x.val (-x).val with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, hn]

/-- A complementing shift joins only opposite baseline colors. -/
theorem complement_baseline_opposite (T : Finset (ZMod n)) (hs : ∀ x ∈ T, -x ∈ T)
    (t : ZMod n) (ht : translate T t = univ \ T) (x : ZMod n) :
    baselineColor T (signIndex x) ≠ baselineColor T (signIndex (t - x)) := by
  have h : t - x ∈ T ↔ x ∉ T := by
    have he : x ∈ translate T t ↔ x ∉ T := by rw [ht]; simp
    rw [mem_translate] at he
    exact (show t - x ∈ T ↔ x - t ∈ T from ⟨fun h => by
      have h' := hs _ h
      rwa [show -(t - x) = x - t by abel] at h',
      fun h => by
        have h' := hs _ h
        rwa [show -(x - t) = t - x by abel] at h'⟩).trans he
  simp only [baselineColor_signIndex T hs]
  by_cases hx : x ∈ T <;> simp [h, hx]

#print axioms shiftFailure_bound
#print axioms complement_baseline_opposite

end CirculantRainbow
