/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9ProfileRows
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original sparse Q9 certificate rows hold for the numerical profile. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9GeometricNumericalBridge
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ProfileRows

open Finset
open scoped BigOperators
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9SevenPureNumericalProfile (Counts Admissible mixed exposed)
open Q9GeometricNumericalBridge (ProbeBounds)

/-- The symbols of the original joint-budget model, before indexing a layout. -/
inductive Variable where
  | chosen (c : Bool) (p : Mask)
  | opposite (c : Bool) (p : Mask)
  | free (c : Bool) (p : Mask)
  | edge (c : Bool) (p : Mask) (i : Fin 4)
  | direction (c : Bool)
  | mix (p : Mask) (a b : ℕ)
  | exposure (c : Bool) (p : Mask)
  deriving DecidableEq

/-- Occupancy and edge counts use the profile directly. The binary variables
are determined by the observed mixed pair and large exposure, respectively. -/
noncomputable def value (K : Counts) (pure : Bool → Finset Mask) : Variable → ℕ
  | .chosen c p => K.chosen c p
  | .opposite c p => K.opposite c p
  | .free c p => K.free c p
  | .edge c p i => K.transverse c p i
  | .direction c => K.direction c
  | .mix p a b => if (a, b) = (K.chosen false p, K.chosen true p) then 1 else 0
  | .exposure c p => by
      classical
      exact if K.largeExposure pure c p then 1 else 0

noncomputable def eval (K : Counts) (pure : Bool → Finset Mask) (v : Variable) : ℤ :=
  (value K pure v : ℤ)

/-- The original model's mixed pairs. The first entry is the false colour. -/
def mixedPairs : Finset (ℕ × ℕ) :=
  {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 2), (3, 1), (4, 1), (5, 1)}

def mixedChosenWeight (c : Bool) (ab : ℕ × ℕ) : ℕ :=
  if c then ab.2 else ab.1

/-- Subtract the chosen banks from the original tuple's total occupancy cap. -/
def mixedOppositeBudget (ab : ℕ × ℕ) : ℕ :=
  min 17 (21 - ab.1 - ab.2) - ab.1 - ab.2

def mixedLargePairs (c : Bool) : Finset (ℕ × ℕ) :=
  mixedPairs.filter (fun ab => mixedChosenWeight c ab = 5)

theorem mixedLargePairs_false : mixedLargePairs false = {(5, 1)} := by decide
theorem mixedLargePairs_true : mixedLargePairs true = {(1, 5)} := by decide

def totalChosen (x : Variable → ℤ) (p : Mask) : ℤ :=
  x (.chosen false p) + x (.chosen true p)

def totalOpposite (x : Variable → ℤ) (p : Mask) : ℤ :=
  x (.opposite false p) + x (.opposite true p)

def total (x : Variable → ℤ) (p : Mask) : ℤ :=
  totalChosen x p + totalOpposite x p

def joint (x : Variable → ℤ) (p : Mask) : ℤ :=
  totalChosen x p + total x p

variable {K : Counts} {pure : Bool → Finset Mask} {uniqueExposure : Bool}

theorem eval_nonneg (v : Variable) : 0 ≤ eval K pure v :=
  Int.natCast_nonneg _

theorem chosen_lower_pure (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ pure c) : 1 ≤ eval K pure (.chosen c p) := by
  simp only [eval, value]
  exact_mod_cast (Nat.succ_le_of_lt (h.pure_positive c p hp))

theorem chosen_lower_mixed (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ mixed pure) : 1 ≤ eval K pure (.chosen c p) := by
  simp only [eval, value]
  exact_mod_cast (Nat.succ_le_of_lt (h.mixed_positive c p hp))

theorem chosen_zero_of_other_pure (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ pure (!c)) : eval K pure (.chosen c p) = 0 := by
  have hz : K.chosen c p = 0 := by simpa only [Bool.not_not] using h.pure_empty (!c) p hp
  simp only [eval, value, hz, Nat.cast_zero]

theorem chosen_upper (h : ProbeBounds K) (c : Bool) (p : Mask) :
    eval K pure (.chosen c p) ≤ 16 := by
  simp only [eval, value]
  exact_mod_cast (h.variable_caps c p).1

theorem chosen_upper_mixed (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ mixed pure) : eval K pure (.chosen c p) ≤ 5 := by
  obtain ⟨_, _, hfalse, htrue, _, _⟩ := h.mixed_cap p hp
  simp only [eval, value]
  cases c
  · exact_mod_cast hfalse
  · exact_mod_cast htrue

theorem opposite_upper (h : ProbeBounds K) (c : Bool) (p : Mask) :
    eval K pure (.opposite c p) ≤ 16 := by
  simp only [eval, value]
  exact_mod_cast (h.variable_caps c p).2.1

theorem free_upper (h : ProbeBounds K) (c : Bool) (p : Mask) :
    eval K pure (.free c p) ≤ 48 := by
  simp only [eval, value]
  exact_mod_cast (h.variable_caps c p).2.2

theorem edge_upper (h : ProbeBounds K) (c : Bool) (p : Mask) (i : Fin 4) :
    eval K pure (.edge c p i) ≤ 16 := by
  simp only [eval, value]
  exact_mod_cast h.edge_upper c p i

theorem direction_lower (h : Admissible K pure uniqueExposure) (c : Bool) :
    11 ≤ eval K pure (.direction c) := by
  simp only [eval, value]
  exact_mod_cast h.direction_lower c

theorem direction_upper (h : ProbeBounds K) (c : Bool) :
    eval K pure (.direction c) ≤ 32 := by
  simp only [eval, value]
  exact_mod_cast h.direction_upper c

theorem mix_upper (p : Mask) (a b : ℕ) : eval K pure (.mix p a b) ≤ 1 := by
  simp only [eval, value]
  split <;> decide

theorem exposure_upper (c : Bool) (p : Mask) : eval K pure (.exposure c p) ≤ 1 := by
  simp only [eval, value]
  split <;> decide

theorem chosen_sum (h : Admissible K pure uniqueExposure) (c : Bool) :
    (∑ p : Mask, eval K pure (.chosen c p)) = 3 * eval K pure (.direction c) := by
  simp only [eval, value]
  exact_mod_cast h.chosen_sum c

theorem opposite_sum (h : Admissible K pure uniqueExposure) (c : Bool) :
    (∑ p : Mask, eval K pure (.opposite c p)) = 3 * eval K pure (.direction c) := by
  simp only [eval, value]
  exact_mod_cast h.opposite_sum c

theorem free_sum (h : Admissible K pure uniqueExposure) (c : Bool) :
    (∑ p : Mask, eval K pure (.free c p)) = 5 * eval K pure (.direction c) := by
  simp only [eval, value]
  exact_mod_cast h.free_sum c

theorem edge_sum (h : Admissible K pure uniqueExposure) (c : Bool) (i : Fin 4) :
    (∑ p : Mask, eval K pure (.edge c p i)) = eval K pure (.direction c) := by
  simp only [eval, value]
  exact_mod_cast h.transverse_sum c i

theorem chosen_degree (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask) :
    3 * eval K pure (.chosen c p) =
      eval K pure (.free c p) + ∑ i : Fin 4, eval K pure (.edge c p i) := by
  simp only [eval, value]
  exact_mod_cast (h.chosen_degree c p).symm

theorem opposite_degree (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask) :
    3 * eval K pure (.opposite c p) =
      eval K pure (.free c p) + ∑ i : Fin 4, eval K pure (.edge c (maskFlip p i) i) := by
  simp only [eval, value]
  exact_mod_cast (h.opposite_degree c p).symm

theorem opposite_zero_of_mixed_degree_le_two (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ pure c)
    (hdegree : ((univ : Finset (Fin 4)).filter (fun i => maskFlip p i ∈ mixed pure)).card ≤ 2) :
    eval K pure (.opposite (!c) p) ≤ 0 := by
  simp only [eval, value, h.absent_opposite c p hp hdegree, Nat.cast_zero, le_refl]

theorem edge_source (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask) (i : Fin 4) :
    eval K pure (.edge c p i) ≤ eval K pure (.chosen c p) := by
  simp only [eval, value]
  exact_mod_cast h.edge_source c p i

theorem edge_target (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask) (i : Fin 4) :
    eval K pure (.edge c p i) ≤ eval K pure (.opposite c (maskFlip p i)) := by
  simp only [eval, value]
  exact_mod_cast h.edge_target c p i

theorem edge_other_source (h : ProbeBounds K) (c : Bool) (p : Mask) (i : Fin 4) :
    eval K pure (.edge c p i) + eval K pure (.chosen (!c) p) ≤ 16 := by
  simp only [eval, value]
  exact_mod_cast h.edge_other_source c p i

theorem edge_other_target (h : ProbeBounds K) (c : Bool) (p : Mask) (i : Fin 4) :
    eval K pure (.edge c p i) + eval K pure (.opposite (!c) (maskFlip p i)) ≤ 16 := by
  simp only [eval, value]
  exact_mod_cast h.edge_other_target c p i

theorem edge_overlap (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask) (i : Fin 4) :
    eval K pure (.chosen c p) + eval K pure (.opposite c (maskFlip p i)) ≤
      16 + eval K pure (.edge c p i) := by
  simp only [eval, value]
  exact_mod_cast h.edge_overlap c p i

theorem mixed_free_selector (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ mixed pure) :
    let ab : ℕ × ℕ := if c then (1, 5) else (5, 1)
    eval K pure (.free c p) + 3 * eval K pure (.mix p ab.1 ab.2) ≤
      3 * eval K pure (.chosen c p) := by
  intro ab
  simp only [eval, value]
  have hdegree := h.chosen_degree c p
  by_cases hpair : (ab.1, ab.2) = (K.chosen false p, K.chosen true p)
  · have h5 : K.chosen c p = 5 := by
      cases c
      · exact (congrArg Prod.fst hpair).symm
      · exact (congrArg Prod.snd hpair).symm
    have h12 := h.mixed_five_free c p hp h5
    rw [if_pos hpair]
    omega
  · rw [if_neg hpair]
    omega

theorem direction_sum (h : Admissible K pure uniqueExposure) :
    eval K pure (.direction false) + eval K pure (.direction true) = 43 := by
  simp only [eval, value]
  exact_mod_cast h.direction_sum

private theorem totalOpposite_cast (p : Mask) :
    totalOpposite (eval K pure) p = (K.totalOpposite p : ℤ) := by
  simp only [totalOpposite, eval, value, Counts.totalOpposite, Nat.cast_add]

private theorem total_cast (p : Mask) :
    total (eval K pure) p = (K.total p : ℤ) := by
  simp only [total, totalChosen, totalOpposite, eval, value, Counts.total,
    Counts.totalChosen, Counts.totalOpposite, Nat.cast_add]

private theorem joint_cast (p : Mask) :
    joint (eval K pure) p = (K.joint p : ℤ) := by
  simp only [joint, total, totalChosen, totalOpposite, eval, value, Counts.joint, Counts.total,
    Counts.totalChosen, Counts.totalOpposite, Nat.cast_add]

theorem total_cap (h : Admissible K pure uniqueExposure) (p : Mask) :
    total (eval K pure) p ≤ 17 := by
  rw [total_cast]
  exact_mod_cast h.total_cap p

theorem exposed_joint_cap (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ pure c) (he : exposed pure p) : joint (eval K pure) p ≤ 29 := by
  rw [joint_cast]
  exact_mod_cast (h.exposed_pure c p hp he).1

theorem interior_joint_cap (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ pure c) (he : ¬ exposed pure p) : joint (eval K pure) p ≤ 30 := by
  rw [joint_cast]
  exact_mod_cast h.interior_pure c p hp he

theorem exposed_chosen_cap (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ pure c) (he : exposed pure p) : eval K pure (.chosen c p) ≤ 14 := by
  simp only [eval, value]
  exact_mod_cast (h.exposed_pure c p hp he).2

private theorem actual_pair_mem (h : Admissible K pure uniqueExposure) (p : Mask)
    (hp : p ∈ mixed pure) :
    (K.chosen false p, K.chosen true p) ∈ mixedPairs := by
  let a := K.chosen false p
  let b := K.chosen true p
  have ha : 0 < a := h.mixed_positive false p hp
  have hb : 0 < b := h.mixed_positive true p hp
  obtain ⟨_, hsum, ha5, hb5, hab, hba⟩ := h.mixed_cap p hp
  change a + b ≤ 6 at hsum
  change a ≤ 5 at ha5
  change b ≤ 5 at hb5
  change 1 < a → b ≤ 2 at hab
  change 1 < b → a ≤ 2 at hba
  change (a, b) ∈ mixedPairs
  simp only [mixedPairs, mem_insert, mem_singleton, Prod.mk.injEq]
  by_cases ha1 : a = 1
  · omega
  by_cases hb1 : b = 1
  · omega
  have ha2 := hba (by omega)
  have hb2 := hab (by omega)
  omega

private theorem sum_mixed_selector (p : Mask) (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℕ) :
    (∑ ab ∈ S, f ab * value K pure (.mix p ab.1 ab.2)) =
      if (K.chosen false p, K.chosen true p) ∈ S then f (K.chosen false p, K.chosen true p)
      else 0 := by
  let ab := (K.chosen false p, K.chosen true p)
  change _ = if ab ∈ S then f ab else 0
  have hzero (xy : ℕ × ℕ) (hne : xy ≠ ab) :
      f xy * value K pure (.mix p xy.1 xy.2) = 0 := by
    obtain ⟨x, y⟩ := xy
    have hn : (x, y) ≠ (K.chosen false p, K.chosen true p) := hne
    simp only [value, Prod.fst, Prod.snd, if_neg hn, Nat.mul_zero]
  by_cases hm : ab ∈ S
  · rw [if_pos hm, sum_eq_single ab]
    · simp [ab, value]
    · intro xy _ hne
      exact hzero xy hne
    · intro hn
      exact (hn hm).elim
  · rw [if_neg hm]
    apply sum_eq_zero
    intro xy hx
    exact hzero xy (fun he => hm (he ▸ hx))

theorem mixed_one_hot (h : Admissible K pure uniqueExposure) (p : Mask) (hp : p ∈ mixed pure) :
    (∑ ab ∈ mixedPairs, eval K pure (.mix p ab.1 ab.2)) = 1 := by
  have hs := sum_mixed_selector (K := K) (pure := pure) p mixedPairs (fun _ => 1)
  simp only [Nat.one_mul, if_pos (actual_pair_mem h p hp)] at hs
  simp only [eval]
  exact_mod_cast hs

theorem mixed_chosen (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask) (hp : p ∈ mixed pure) :
    eval K pure (.chosen c p) =
      ∑ ab ∈ mixedPairs, (mixedChosenWeight c ab : ℤ) * eval K pure (.mix p ab.1 ab.2) := by
  have hs := sum_mixed_selector (K := K) (pure := pure) p mixedPairs (mixedChosenWeight c)
  have hw : mixedChosenWeight c (K.chosen false p, K.chosen true p) = K.chosen c p := by
    cases c <;> rfl
  rw [if_pos (actual_pair_mem h p hp), hw] at hs
  change (K.chosen c p : ℤ) =
    ∑ ab ∈ mixedPairs, (mixedChosenWeight c ab : ℤ) * (value K pure (.mix p ab.1 ab.2) : ℤ)
  exact_mod_cast hs.symm

theorem mixed_opposite_cap (h : Admissible K pure uniqueExposure) (p : Mask) (hp : p ∈ mixed pure) :
    totalOpposite (eval K pure) p ≤
      ∑ ab ∈ mixedPairs, (mixedOppositeBudget ab : ℤ) * eval K pure (.mix p ab.1 ab.2) := by
  let a := K.chosen false p
  let b := K.chosen true p
  have ht := h.total_cap p
  have hj := (h.mixed_cap p hp).1
  change a + b + K.totalOpposite p ≤ 17 at ht
  change (a + b) + (a + b + K.totalOpposite p) ≤ 21 at hj
  have hmin : a + b + K.totalOpposite p ≤ min 17 (21 - a - b) :=
    le_min ht (by omega)
  have hbudget : K.totalOpposite p ≤ mixedOppositeBudget (a, b) := by
    change K.totalOpposite p ≤ min 17 (21 - a - b) - a - b
    omega
  have hs := sum_mixed_selector (K := K) (pure := pure) p mixedPairs mixedOppositeBudget
  rw [if_pos (actual_pair_mem h p hp)] at hs
  have hcap := hbudget.trans_eq hs.symm
  rw [totalOpposite_cast]
  simp only [eval]
  exact_mod_cast hcap

/-- A mixed neighbour with five chosen points in the other colour activates
the pure mask's exposure indicator. -/
theorem exposure_link (c : Bool) (p : Mask) (i : Fin 4) (hp : p ∈ pure c)
    (hq : maskFlip p i ∈ mixed pure) :
    (∑ ab ∈ mixedLargePairs (!c), eval K pure (.mix (maskFlip p i) ab.1 ab.2)) ≤
      eval K pure (.exposure c p) := by
  let q := maskFlip p i
  let ab := (K.chosen false q, K.chosen true q)
  have hs := sum_mixed_selector (K := K) (pure := pure) q (mixedLargePairs (!c)) (fun _ => 1)
  simp only [Nat.one_mul] at hs
  change (∑ xy ∈ mixedLargePairs (!c), value K pure (.mix q xy.1 xy.2)) =
    (if ab ∈ mixedLargePairs (!c) then 1 else 0) at hs
  change (∑ xy ∈ mixedLargePairs (!c), (value K pure (.mix q xy.1 xy.2) : ℤ)) ≤
    (value K pure (.exposure c p) : ℤ)
  rw [← Nat.cast_sum, hs]
  by_cases hm : ab ∈ mixedLargePairs (!c)
  · rw [if_pos hm]
    unfold mixedLargePairs at hm
    have hw : mixedChosenWeight (!c) ab = 5 := (mem_filter.mp hm).2
    have hfive : K.chosen (!c) q = 5 := by cases c <;> exact hw
    have hl : K.largeExposure pure c p := ⟨hp, i, hq, hfive⟩
    simp [value, hl]
  · rw [if_neg hm, Nat.cast_zero]
    exact Int.natCast_nonneg _

theorem exposure_cap (h : Admissible K pure uniqueExposure) (c : Bool) (p : Mask)
    (hp : p ∈ pure c) (he : exposed pure p) :
    eval K pure (.chosen c p) + 6 * eval K pure (.exposure c p) ≤ 14 := by
  classical
  by_cases hl : K.largeExposure pure c p
  · have hc := h.large_pure c p hl
    simp only [eval, value, if_pos hl, Nat.cast_one]
    omega
  · simpa [eval, value, hl] using
      (show (K.chosen c p : ℤ) ≤ 14 by exact_mod_cast (h.exposed_pure c p hp he).2)

private theorem exposure_colour_eq (h : Admissible K pure) {c d : Bool} {p : Mask}
    (hc : K.largeExposure pure c p) (hd : K.largeExposure pure d p) : c = d := by
  by_contra hne
  have hcd : (!c) = d := by cases c <;> cases d <;> simp_all
  have hz := h.pure_empty c p hc.1
  rw [hcd] at hz
  have hpos := h.pure_positive d p hd.1
  omega

/-- The sum can use any finite set of distinct colour/mask pairs. The
original model takes exactly the exposed pure pairs. -/
theorem exposure_sum (h : Admissible K pure) (S : Finset (Bool × Mask)) :
    (∑ cp ∈ S, eval K pure (.exposure cp.1 cp.2)) ≤ 1 := by
  classical
  by_cases hex : ∃ cp ∈ S, K.largeExposure pure cp.1 cp.2
  · obtain ⟨cp, hcp, hl⟩ := hex
    rw [sum_eq_single cp]
    · simp [eval, value, hl]
    · intro dq _ hne
      have hn : ¬ K.largeExposure pure dq.1 dq.2 := by
        intro hd
        have hp := h.one_large dq.1 cp.1 dq.2 cp.2 hd hl
        have hsame : K.largeExposure pure cp.1 dq.2 := by
          rw [hp]
          exact hl
        have hc := exposure_colour_eq h hd hsame
        exact hne (Prod.ext hc hp)
      simp [eval, value, hn]
    · intro hn
      exact (hn hcp).elim
  · have hz (cp : Bool × Mask) (hcp : cp ∈ S) : eval K pure (.exposure cp.1 cp.2) = 0 := by
      have hn : ¬ K.largeExposure pure cp.1 cp.2 := fun hl => hex ⟨cp, hcp, hl⟩
      simp [eval, value, hn]
    rw [sum_eq_zero hz]
    decide

/-- The pure endpoints have colours false and true, and the same mixed
midpoint contributes to both inequalities. -/
theorem midpoint_caps (h : Admissible K pure uniqueExposure) (p q r : Mask) (i j : Fin 4)
    (hp : p ∈ pure false) (hq : q ∈ pure true) (hr : r ∈ mixed pure)
    (hi : maskFlip r i = p) (hj : maskFlip r j = q) :
    (eval K pure (.chosen false p) + eval K pure (.chosen true q) +
        totalOpposite (eval K pure) r ≤ 32) ∧
      (joint (eval K pure) p + joint (eval K pure) r + joint (eval K pure) q ≤ 76) := by
  obtain ⟨hbank, hjoint⟩ := h.midpoint_cap p hp q hq r hr ⟨i, hi⟩ ⟨j, hj⟩
  constructor
  · rw [totalOpposite_cast]
    simp only [eval, value]
    exact_mod_cast hbank
  · simp only [joint_cast]
    exact_mod_cast hjoint

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ProfileRows
