/- GID: D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowResult
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Cayley]
   utility: none
   digest: An absolute additive degree surplus suffices for generator-based rc2 on circulants. -/

import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowFailure
import D5.S3.Combinatorics.Graph.CayleyColoring.CirculantRainbowTail

/-! The circulant alternative of Question 6.7 in arXiv:2609.11437v1. -/

set_option autoImplicit false

namespace CirculantRainbow

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.CayleyColoring.BaratBoyadzhiyskaFreschiQuestion67Refutation

variable {n : ℕ} [NeZero n]

def missing (S : Finset (ZMod n)) : Finset (ZMod n) :=
  univ.filter (fun t => t ≠ 0 ∧ t ∉ S)

def smallTargets (S : Finset (ZMod n)) (r : ℕ) : Finset (ZMod n) :=
  (missing S).filter (fun t => (representations S t).card ≤ r)

private theorem failure_exp (S : Finset (ZMod n)) (t : ZMod n) (ht : t ≠ 0)
    (hr : 3 ≤ (representations S t).card) (base : Fin n → Fin 2)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) :
    eventMass (colorWeights base p) (shiftFailure S t) ≤
      Real.exp (-(p / 24) * ((representations S t).card : ℝ)) := by
  obtain ⟨d, hd, hf, _⟩ := shiftFailure_bound S t ht base p hp hp'
  have hD : (representations S t).card ≤ 24 * d := by omega
  have hD' : ((representations S t).card : ℝ) ≤ 24 * (d : ℝ) := by exact_mod_cast hD
  calc
    _ ≤ (1 - p)^d := hf
    _ ≤ (Real.exp (-p))^d := pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp ((d : ℝ) * (-p)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hD')])

private theorem coloring_of_budget (S : Finset (ZMod n))
    (hz : 0 ∉ S) (hs : ∀ x ∈ S, -x ∈ S)
    (base : Fin n → Fin 2) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (h : ∑ t ∈ missing S, eventMass (colorWeights base p) (shiftFailure S t) < 1) :
    GeneratorBasedRC2 (S : Set (ZMod n)) := by
  classical
  rw [generatorBasedRC2_iff_shift_coloring S hz hs]
  have hh : ∑ t : missing S, eventMass (colorWeights base p) (shiftFailure S t.val) < 1 := by
    have he : (∑ t ∈ missing S, eventMass (colorWeights base p) (shiftFailure S t)) =
        ∑ t : missing S, eventMass (colorWeights base p) (shiftFailure S t.val) :=
      Finset.sum_subtype (missing S) (fun _ => Iff.rfl) _
    exact he ▸ h
  obtain ⟨k, hk⟩ := exists_avoiding_events (colorWeights base p)
    (colorWeights_nonneg base p hp hp') (colorWeights_normalized base p)
    (fun t : missing S => shiftFailure S t.val) hh
  refine ⟨k, ?_⟩
  intro t ht htS
  have hmem : t ∈ missing S := by simp [missing, ht, htS]
  have hf := hk ⟨t, hmem⟩
  unfold shiftFailure at hf
  push Not at hf
  exact hf

private theorem level_bound_of_small (S U : Finset (ZMod n)) (hU : U ⊆ missing S)
    (j : ℕ) (h : (smallTargets S j).card ≤ 25 * j) :
    (U.filter (fun t => (representations S t).card = j)).card ≤ 25 * j := by
  apply (card_le_card ?_).trans h
  intro t ht
  obtain ⟨hu, he⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hU hu, he.le⟩

/-- Every symmetric zero-free cyclic generator set above one absolute
additive degree threshold admits a generator-based rc2-coloring. -/
private theorem finite_result :
    ∃ C : ℕ, ∀ (n : ℕ) [NeZero n] (S : Finset (ZMod n)),
      0 ∉ S → (∀ x ∈ S, -x ∈ S) →
      (n : ℝ) / 2 + (C : ℝ) ≤ (S.card : ℝ) →
      GeneratorBasedRC2 (S : Set (ZMod n)) := by
  classical
  obtain ⟨C, hC, hfair, hbiased⟩ := exists_error_threshold
  refine ⟨C, ?_⟩
  intro n hn S hz hs hdegree
  let : NeZero n := hn
  let R (t : ZMod n) := (representations S t).card
  have hdense : n + 2 * C ≤ 2 * S.card := by
    exact_mod_cast (show (n : ℝ) + 2 * (C : ℝ) ≤ 2 * (S.card : ℝ) by linarith)
  have hR (t : ZMod n) : 2 * C ≤ R t := by
    have h := card_representations_lower S t
    dsimp [R]
    omega
  have hR3 (t : ZMod n) : 3 ≤ R t := by have := hR t; omega
  by_cases hsmall : ∀ r, (smallTargets S r).card ≤ 25 * r
  · let base : Fin n → Fin 2 := fun _ => 0
    apply coloring_of_budget S hz hs base (1 / 2) (by norm_num) (by norm_num)
    calc
      _ ≤ ∑ t ∈ missing S, Real.exp (-(1 / 48 : ℝ) * (R t : ℝ)) := by
        apply sum_le_sum
        intro t ht
        have ht0 := (mem_filter.mp ht).2.1
        simpa only [R, show (1 / 2 : ℝ) / 24 = 1 / 48 by norm_num] using
          failure_exp S t ht0 (hR3 t) base (1 / 2) (by norm_num) (by norm_num)
      _ ≤ 400 / (1 / 48 : ℝ)^2 * Real.exp (-(1 / 48 : ℝ) * (2 * C) / 2) :=
        level_exp_sum_le _ R _ _ (by norm_num) (by norm_num)
          (fun t _ => by exact_mod_cast hR t)
          (fun j => level_bound_of_small S _ (fun _ h => h) j (hsmall j))
      _ < 1 := by
        convert hfair using 1
        ring_nf
  · push Not at hsmall
    obtain ⟨r₀, hr₀⟩ := hsmall
    let B := (range (n + 1)).filter (fun r => 25 * r < (smallTargets S r).card)
    have hsize (r : ℕ) : (smallTargets S r).card ≤ n := by
      simpa [ZMod.card] using card_le_univ (smallTargets S r)
    have hr₀n : r₀ ≤ n := by have := hsize r₀; omega
    have hr₀B : r₀ ∈ B := by simp [B, hr₀, Nat.lt_succ_iff.mpr hr₀n]
    let r := B.max' ⟨r₀, hr₀B⟩
    have hrB := B.max'_mem ⟨r₀, hr₀B⟩
    have hr : 25 * r < (smallTargets S r).card := (mem_filter.mp hrB).2
    have hmax (j : ℕ) (hj : r < j) : (smallTargets S j).card ≤ 25 * j := by
      by_contra! hb
      have hjn : j ≤ n := by have := hsize j; omega
      have hm : j ∈ B := by simp [B, hb, Nat.lt_succ_iff.mpr hjn]
      exact (not_le_of_gt hj) (B.le_max' _ hm)
    obtain ⟨t₀, ht₀⟩ := card_pos.mp (show 0 < (smallTargets S r).card by omega)
    have hrC : 2 * C ≤ r := (hR t₀).trans (mem_filter.mp ht₀).2
    obtain ⟨T, hm, hTneg, hhalf, he, hcomp, hcard, hnon⟩ :=
      large_exceptional_set_structure S (smallTargets S r) r hs (by omega) hr
        (fun t ht => (mem_filter.mp ht).2)
    let m := Nat.card (periodSubgroup T)
    have hmC : 50 * C < m := by omega
    have hm4 : 4 ≤ m := by omega
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    let s := Real.sqrt (m : ℝ)
    have hspos : 0 < s := Real.sqrt_pos.2 hmpos
    have hsq : s^2 = (m : ℝ) := Real.sq_sqrt hmpos.le
    have hs2 : 2 ≤ s := by
      have hm4' : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      nlinarith
    let p := 1 / s
    have hp : 0 < p := one_div_pos.mpr hspos
    have hp' : p ≤ 1 / 2 := by
      dsimp [p]
      exact one_div_le_one_div_of_le (by norm_num) hs2
    let base := baselineColor T
    let W := colorWeights base p
    let U := (missing S).filter (fun t => translate T t = univ \ T)
    let V := (missing S).filter (fun t => translate T t ≠ univ \ T)
    have hU : U.card ≤ m := by
      change U.card ≤ Nat.card (periodSubgroup T)
      rw [← hcard]
      rw [← Fintype.card_coe U, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective
        (fun t : U => (⟨t.val, (mem_filter.mp t.prop).2⟩ :
          {t : ZMod n // translate T t = univ \ T}))
        (fun a b h => Subtype.ext (congrArg
          (fun t : {t : ZMod n // translate T t = univ \ T} => t.val) h))
    have hUbound : ∑ t ∈ U, eventMass W (shiftFailure S t) ≤ 16 / (m : ℝ) := by
      calc
        _ ≤ ∑ _t ∈ U, (2 * p)^4 := by
          apply sum_le_sum
          intro t ht
          have ht0 := (mem_filter.mp (mem_filter.mp ht).1).2.1
          obtain ⟨d, hd, _, hb⟩ := shiftFailure_bound S t ht0 base p hp.le hp'
          have hd4 : 4 ≤ d := by
            have hl : 2 * C ≤ (representations S t).card := hR t
            omega
          have hb' := hb (fun x _ =>
            complement_baseline_opposite T hTneg t (mem_filter.mp ht).2 x)
          exact hb'.trans (pow_le_pow_of_le_one (by positivity) (by linarith) hd4)
        _ ≤ (m : ℝ) * (2 * p)^4 := by
          simp only [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hU) (by positivity)
        _ = 16 / (m : ℝ) := by
          dsimp [p]
          rw [← hsq]
          field_simp
          norm_num
    have hVr (t : ZMod n) (ht : t ∈ V) : r < R t := by
      by_contra! hle
      exact (mem_filter.mp ht).2 (hcomp t (mem_filter.mpr ⟨(mem_filter.mp ht).1, hle⟩))
    have hVL (t : ZMod n) (ht : t ∈ V) : (m : ℝ) / 25 ≤ (R t : ℝ) := by
      have h := hnon t (mem_filter.mp ht).2
      have h' : (m : ℝ) < 25 * (R t : ℝ) := by exact_mod_cast h
      linarith
    let a : ℝ := 1 / (48 * s)
    have ha : 0 < a := by dsimp [a]; positivity
    have ha1 : a ≤ 1 := by
      dsimp [a]
      apply div_le_iff₀ (by positivity) |>.2
      linarith
    have hVbound : ∑ t ∈ V, eventMass W (shiftFailure S t) ≤
        921600 * (m : ℝ) * Real.exp (-s / 2400) := by
      calc
        _ ≤ ∑ t ∈ V, Real.exp (-a * (R t : ℝ)) := by
          apply sum_le_sum
          intro t ht
          have ht0 := (mem_filter.mp (mem_filter.mp ht).1).2.1
          refine (failure_exp S t ht0 (hR3 t) base p hp.le hp').trans (Real.exp_le_exp.mpr ?_)
          have he : a = p / 48 := by dsimp [a,p]; ring
          rw [he]
          nlinarith [mul_nonneg hp.le (show 0 ≤ (R t : ℝ) by positivity)]
        _ ≤ 400 / a^2 * Real.exp (-a * ((m : ℝ) / 25) / 2) :=
          level_exp_sum_le V R a _ ha ha1 hVL (fun j => by
            by_cases hj : r < j
            · exact level_bound_of_small S V (filter_subset _ _) j (hmax j hj)
            · have he : V.filter (fun t => R t = j) = ∅ := by
                apply eq_empty_iff_forall_notMem.mpr
                intro t ht
                obtain ⟨hv, he⟩ := mem_filter.mp ht
                exact hj (he ▸ hVr t hv)
              simp [he])
        _ = _ := by
          have h1 : (400 : ℝ) / a^2 = 921600 * (m : ℝ) := by
            dsimp [a]
            rw [← hsq]
            field_simp
            ring
          have h2 : -a * ((m : ℝ) / 25) / 2 = -s / 2400 := by
            dsimp [a]
            rw [← hsq]
            field_simp
            ring
          rw [h1, h2]
    apply coloring_of_budget S hz hs base p hp.le hp'
    have hsum : ∑ t ∈ missing S, eventMass W (shiftFailure S t) =
        (∑ t ∈ U, eventMass W (shiftFailure S t)) +
        (∑ t ∈ V, eventMass W (shiftFailure S t)) := by
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    change ∑ t ∈ missing S, eventMass W (shiftFailure S t) < 1
    rw [hsum]
    exact (add_le_add hUbound hVbound).trans_lt (hbiased m hmC)

/-- The circulant alternative of Question 6.7, with its real universal
threshold and arbitrary symmetric zero-free subsets of the finite cyclic group. -/
theorem result :
    ∃ C : ℝ, ∀ (n : ℕ) [NeZero n] (S : Set (ZMod n)),
      0 ∉ S → (∀ x ∈ S, -x ∈ S) →
      (n : ℝ) / 2 + C ≤ (S.ncard : ℝ) → GeneratorBasedRC2 S := by
  classical
  obtain ⟨C, hC⟩ := finite_result
  refine ⟨(C : ℝ), ?_⟩
  intro n hn S hz hs hdegree
  let : NeZero n := hn
  let U := S.toFinset
  have hU : (U : Set (ZMod n)) = S := Set.coe_toFinset _
  have hcard : U.card = S.ncard := (Set.ncard_eq_toFinset_card' S).symm
  have hz' : 0 ∉ U := by simpa [U] using hz
  have hs' : ∀ x ∈ U, -x ∈ U := by simpa [U] using hs
  have hdegree' : (n : ℝ) / 2 + (C : ℝ) ≤ (U.card : ℝ) := by rwa [hcard]
  simpa only [hU] using hC n U hz' hs' hdegree'

#print axioms result

end CirculantRainbow
