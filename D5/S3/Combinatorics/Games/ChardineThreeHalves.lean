/- GID: D5/S3/Combinatorics/Games/ChardineThreeHalves
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Games/ChardineThreeHalves
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Witnessed up-steps in a finite sign walk are at most three halves of its descents. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
The walk, relative-area witness and counts follow Clément Chardine,
arXiv:2612.03291v1, Definition 3.1 and §7, and the Apache-2.0 reference
implementation at recaman-growth commit a4ead171af5be0f5cc199d4d7eadb16b3afcb75f.
The formalization uses finite-prefix step hypotheses and adds a local collision bound
and a descending capacity argument.
-/

namespace D5.S3.Combinatorics.Games.ChardineThreeHalves

open Finset
open scoped BigOperators

/-- The steps of the walk are unit rises or unit descents through time `N - 1`. -/
def Walk (u : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ i < N, u (i + 1) = u i + 1 ∨ u (i + 1) = u i - 1

/-- The source is one level below the target and the relative half-open area is minus one. -/
def Wit (u : ℕ → ℤ) (s t : ℕ) : Prop :=
  u t = u s + 1 ∧ ∑ i ∈ Ico s t, (u i - u s) = -1

private noncomputable def targets (u : ℕ → ℤ) (N : ℕ) : Finset ℕ :=
  open Classical in
  (range N).filter fun t => u (t + 1) = u t + 1 ∧ ∃ s < t, Wit u s t

private def descents (u : ℕ → ℤ) (N : ℕ) : Finset ℕ :=
  (range N).filter fun i => u (i + 1) = u i - 1

/-- The number of witnessed up-steps, counting each target time once. -/
noncomputable def W (u : ℕ → ℤ) (N : ℕ) : ℕ := (targets u N).card

/-- The number of down-steps. -/
def D (u : ℕ → ℤ) (N : ℕ) : ℕ := (descents u N).card

private theorem target_spec {u : ℕ → ℤ} {N t : ℕ} (ht : t ∈ targets u N) :
    t < N ∧ u (t + 1) = u t + 1 ∧ ∃ s < t, Wit u s t := by
  classical
  simpa [targets] using ht

private theorem crossing {u : ℕ → ℤ} {N : ℕ} (hu : Walk u N) {q : ℤ} {s t : ℕ}
    (hst : s ≤ t) (htN : t ≤ N) (hs : q < u s) (ht : u t ≤ q) :
    ∃ i, s ≤ i ∧ i < t ∧ u i = q + 1 ∧ u (i + 1) = u i - 1 := by
  induction t, hst using Nat.le_induction with
  | base => omega
  | succ t hst ih =>
    by_cases h : u t ≤ q
    · obtain ⟨i, hi, hit, hq, hd⟩ := ih (by omega) h
      exact ⟨i, hi, by omega, hq, hd⟩
    · have := hu t (by omega)
      exact ⟨t, hst, by omega, by omega, by omega⟩

private theorem witness_descent {u : ℕ → ℤ} {N s t : ℕ} (hu : Walk u N)
    (htN : t ≤ N) (hw : Wit u s t) :
    ∃ i, s ≤ i ∧ i < t ∧ u i = u s ∧ u (i + 1) = u i - 1 := by
  obtain ⟨j, hj, hneg⟩ : ∃ j ∈ Ico s t, u j - u s < 0 := by
    by_contra hn
    push Not at hn
    have := sum_nonneg hn
    have := hw.2
    omega
  rw [mem_Ico] at hj
  obtain ⟨i, hi, hij, hq, hd⟩ :=
    crossing hu (q := u s - 1) hj.1 (by omega) (by omega) (by omega)
  exact ⟨i, hi, by omega, by omega, hd⟩

private def prior (u : ℕ → ℤ) (t i : ℕ) : Prop :=
  i < t ∧ u i = u t + 1 ∧ u (i + 1) = u i - 1

private noncomputable def typeA (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Finset ℕ :=
  open Classical in
  (targets u N).filter fun t => u t + 1 = r ∧ ∃ i, prior u t i

private noncomputable def typeB (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Finset ℕ :=
  open Classical in
  (targets u N).filter fun t => u t - 1 = r ∧ ¬ ∃ i, prior u t i

private def atHeight (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Finset ℕ :=
  (descents u N).filter fun i => u i = r

private theorem typeA_spec {u : ℕ → ℤ} {N t : ℕ} {r : ℤ} (ht : t ∈ typeA u N r) :
    t ∈ targets u N ∧ u t + 1 = r ∧ ∃ i, prior u t i := by
  classical
  exact mem_filter.mp ht

private theorem typeB_spec {u : ℕ → ℤ} {N t : ℕ} {r : ℤ} (ht : t ∈ typeB u N r) :
    t ∈ targets u N ∧ u t - 1 = r ∧ ¬ ∃ i, prior u t i := by
  classical
  exact mem_filter.mp ht

private theorem descent_spec {u : ℕ → ℤ} {N i : ℕ} {r : ℤ} (hi : i ∈ atHeight u N r) :
    i < N ∧ u i = r ∧ u (i + 1) = u i - 1 := by
  have h : (i < N ∧ u (i + 1) = u i - 1) ∧ u i = r := by
    simpa [atHeight, descents] using hi
  exact ⟨h.1.1, h.2, h.1.2⟩

private theorem mem_atHeight {u : ℕ → ℤ} {N i : ℕ} {r : ℤ}
    (hi : i < N) (hr : u i = r) (hd : u (i + 1) = u i - 1) : i ∈ atHeight u N r := by
  simp [atHeight, descents, hi, hd, hr]

private theorem between_rises {u : ℕ → ℤ} {N t v : ℕ} (hu : Walk u N)
    (ht : t ∈ targets u N) (hv : v ≤ N) (heq : u t = u v) (hlt : t < v) :
    ∃ i, t < i ∧ prior u v i := by
  have hup := (target_spec ht).2.1
  obtain ⟨i, hi, hiv, hq, hd⟩ :=
    crossing hu (q := u v) (s := t + 1) (by omega) hv (by omega) le_rfl
  exact ⟨i, by omega, hiv, hq, hd⟩

private theorem chargeA_bound {u : ℕ → ℤ} {N : ℕ} (hu : Walk u N) (r : ℤ) :
    (typeA u N r).card ≤ (atHeight u N r).card := by
  have (t : ℕ) : DecidablePred (prior u t) := fun i =>
    inferInstanceAs (Decidable (i < t ∧ u i = u t + 1 ∧ u (i + 1) = u i - 1))
  let charge (t : ℕ) := Nat.findGreatest (prior u t) t
  have hcharge {t} (ht : t ∈ typeA u N r) : prior u t (charge t) := by
    obtain ⟨i, hi⟩ := (typeA_spec ht).2.2
    exact Nat.findGreatest_spec hi.1.le hi
  refine card_le_card_of_injOn charge (fun t ht => ?_) (fun t ht v hv he => ?_)
  · have hc := hcharge ht
    have hs := typeA_spec ht
    exact mem_atHeight (hc.1.trans (target_spec hs.1).1) (hc.2.1.trans hs.2.1) hc.2.2
  · have hts := typeA_spec ht
    have hvs := typeA_spec hv
    have heq : u t = u v := by omega
    have separated {x y : ℕ} (hx : x ∈ typeA u N r) (hy : y ∈ typeA u N r)
        (hxy : u x = u y) (hlt : x < y) : charge x < charge y := by
      obtain ⟨i, hxi, hi⟩ := between_rises hu (typeA_spec hx).1
        (target_spec (typeA_spec hy).1).1.le hxy hlt
      have hle : i ≤ charge y := Nat.le_findGreatest hi.1.le hi
      have hlt' := (hcharge hx).1
      omega
    rcases lt_trichotomy t v with h | h | h
    · exact (ne_of_lt (separated ht hv heq h) he).elim
    · exact h
    · exact (ne_of_lt (separated hv ht heq.symm h) he.symm).elim

private theorem chargeB_one {u : ℕ → ℤ} {N : ℕ} (hu : Walk u N) (r : ℤ) :
    (typeB u N r).card ≤ 1 := by
  refine card_le_one.mpr (fun t ht v hv => ?_)
  have hts := typeB_spec ht
  have hvs := typeB_spec hv
  have heq : u t = u v := by omega
  rcases lt_trichotomy t v with h | h | h
  · exact (hvs.2.2 ((between_rises hu hts.1 (target_spec hvs.1).1.le heq h).imp
      (fun _ hi => hi.2))).elim
  · exact h
  · exact (hts.2.2 ((between_rises hu hvs.1 (target_spec hts.1).1.le heq.symm h).imp
      (fun _ hi => hi.2))).elim

private theorem chargeB_bound {u : ℕ → ℤ} {N : ℕ} (hu : Walk u N) (r : ℤ) :
    (typeB u N r).card ≤ (atHeight u N r).card := by
  by_cases h : (typeB u N r).Nonempty
  · obtain ⟨t, ht⟩ := h
    have hts := typeB_spec ht
    obtain ⟨s, _, hw⟩ := (target_spec hts.1).2.2
    obtain ⟨i, _, hit, hi, hd⟩ := witness_descent hu (target_spec hts.1).1.le hw
    have hm : i ∈ atHeight u N r :=
      mem_atHeight (hit.trans (target_spec hts.1).1) (by have := hw.1; omega) hd
    exact (chargeB_one hu r).trans (card_pos.mpr ⟨i, hm⟩)
  · simp [not_nonempty_iff_eq_empty.mp h]

private theorem charge_support {u : ℕ → ℤ} {N : ℕ} (hu : Walk u N) (r : ℤ)
    (ha : 0 < (typeA u N (r + 2)).card) : 0 < (atHeight u N r).card := by
  obtain ⟨t, ht⟩ := card_pos.mp ha
  have hts := typeA_spec ht
  obtain ⟨s, _, hw⟩ := (target_spec hts.1).2.2
  obtain ⟨i, _, hit, hi, hd⟩ := witness_descent hu (target_spec hts.1).1.le hw
  exact card_pos.mpr ⟨i, mem_atHeight (hit.trans (target_spec hts.1).1)
    (by have := hw.1; omega) hd⟩

private def area (u : ℕ → ℤ) (r : ℤ) (t : ℕ) : ℤ :=
  ∑ i ∈ range t, (u i - r)

private theorem area_diff (u : ℕ → ℤ) (r : ℤ) {s t : ℕ} (hst : s ≤ t) :
    area u r t - area u r s = ∑ i ∈ Ico s t, (u i - r) :=
  (sum_Ico_eq_sub _ hst).symm

private theorem pair_area {u : ℕ → ℤ} {r : ℤ} {s t : ℕ} {C : Finset ℕ}
    (hn : ∀ i ∈ Ico s t, r ≤ u i)
    (hC : ∀ i ∈ C, s ≤ i ∧ i + 1 < t ∧ u i = r + 1 ∧ u (i + 1) = r + 2) :
    (3 : ℤ) * C.card ≤ ∑ i ∈ Ico s t, (u i - r) := by
  let E := C.image (· + 1)
  have hE {j : ℕ} (hj : j ∈ E) : j ∈ Ico s t ∧ u j = r + 2 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨hi₁, hi₂, _, h⟩ := hC i hi
    exact ⟨mem_Ico.mpr ⟨by omega, hi₂⟩, h⟩
  have hdis : Disjoint C E := by
    refine disjoint_left.mpr (fun i hi hj => ?_)
    have := (hC i hi).2.2.1
    have := (hE hj).2
    omega
  have hsub : C ∪ E ⊆ Ico s t := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨hi₁, hi₂, _, _⟩ := hC i hi
      exact mem_Ico.mpr ⟨hi₁, by omega⟩
    · exact (hE hi).1
  have hc : ∑ i ∈ C, (u i - r) = (C.card : ℤ) := by
    calc
      _ = ∑ _i ∈ C, (1 : ℤ) := sum_congr rfl fun i hi => by have := (hC i hi).2.2.1; omega
      _ = _ := by simp
  have he : ∑ i ∈ E, (u i - r) = (C.card : ℤ) * 2 := by
    have hcard : E.card = C.card :=
      card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
    calc
      _ = ∑ _i ∈ E, (2 : ℤ) := sum_congr rfl fun i hi => by have := (hE hi).2; omega
      _ = _ := by simp [hcard]
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f := fun i => u i - r)
    (fun i hi _ => sub_nonneg.mpr (hn i hi))
  rw [sum_union hdis, hc, he] at hsum
  omega

private theorem collision {u : ℕ → ℤ} {N e : ℕ} (hu : Walk u N) (r : ℤ)
    (he : e ∈ atHeight u N r) (hne : (atHeight u N r).card = 1)
    (hb : (typeB u N r).card = 1) :
    3 * (typeA u N (r + 2)).card ≤ ((atHeight u N (r + 1)).filter (· < e)).card := by
  classical
  let A := typeA u N (r + 2)
  by_cases ha : A.Nonempty
  swap
  · simp [← show A = typeA u N (r + 2) from rfl, not_nonempty_iff_eq_empty.mp ha]
  obtain ⟨b, hbmem⟩ := card_pos.mp (show 0 < (typeB u N r).card by omega)
  let t := A.max' ha
  have htmem : t ∈ A := max'_mem _ _
  obtain ⟨hbt, hbr, hbprior⟩ := typeB_spec hbmem
  have hbup := (target_spec hbt).2.1
  obtain ⟨htt, htr, _⟩ := typeA_spec htmem
  have htN := (target_spec htt).1
  have hbN := (target_spec hbt).1
  have huniq {i : ℕ} (hi : i ∈ atHeight u N r) : i = e :=
    card_le_one.mp (by omega : (atHeight u N r).card ≤ 1) i hi e he
  have window {v x : ℕ} (hv : v < N) (hr : u v = r + 1) (hw : Wit u x v) :
      x ≤ e ∧ e < v ∧ u x = r := by
    have hxr : u x = r := by have := hw.1; omega
    obtain ⟨i, hxi, hiv, hi, hd⟩ := witness_descent hu hv.le hw
    have hie := huniq (mem_atHeight (hiv.trans hv) (hi.trans hxr) hd)
    exact ⟨by omega, by omega, hxr⟩
  obtain ⟨s, _, hsw⟩ := (target_spec hbt).2.2
  obtain ⟨v, _, hvw⟩ := (target_spec htt).2.2
  obtain ⟨hse, heb, hsr⟩ := window hbN (by omega) hsw
  obtain ⟨hve, het, hvr⟩ := window htN (by omega) hvw
  have hB_before {i : ℕ} (hi : i ∈ A) : b < i := by
    obtain ⟨_, hir, j, hj⟩ := typeA_spec hi
    have hp := hj.1
    by_contra h
    exact hbprior ⟨j, by
      refine ⟨by omega, ?_, hj.2.2⟩
      have := hj.2.1
      omega⟩
  have hbt' : b < t := hB_before htmem
  have hpost (i : ℕ) (hbi : b ≤ i) (hiN : i ≤ N) : r ≤ u i := by
    by_contra! h
    obtain ⟨j, hj, hji, hjr, hjd⟩ :=
      crossing hu (q := r - 1) hbi hiN (by omega : r - 1 < u b) (by omega)
    have := huniq (mem_atHeight (by omega) (by omega) hjd)
    omega
  let C := insert b (A.erase t)
  have hbnot : b ∉ A.erase t := fun hm => (lt_irrefl b) (hB_before (mem_erase.mp hm).2)
  have hcard : C.card = A.card := by
    rw [show C = insert b (A.erase t) from rfl, card_insert_of_notMem hbnot, card_erase_of_mem htmem]
    have := card_pos.mpr ha
    omega
  have hlower : (3 : ℤ) * A.card ≤ area u r t - area u r b := by
    rw [area_diff u r hbt'.le, ← hcard]
    refine pair_area (fun i hi => hpost i (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hi).2; omega)) ?_
    intro i hi
    have hdata : b ≤ i ∧ i < t ∧ u i = r + 1 ∧ u (i + 1) = u i + 1 := by
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨le_rfl, hbt', by omega, hbup⟩
      · obtain ⟨hne', hiA⟩ := mem_erase.mp hi
        have hil := le_max' A i hiA
        obtain ⟨hitt, hir, _⟩ := typeA_spec hiA
        exact ⟨(hB_before hiA).le, lt_of_le_of_ne hil hne', by omega, (target_spec hitt).2.1⟩
    refine ⟨hdata.1, ?_, hdata.2.2.1, by have := hdata.2.2.2; omega⟩
    have hnext := hdata.2.2.2
    have hheight := hdata.2.2.1
    by_contra! hbad
    have heq : i + 1 = t := by have := hdata.2.1; omega
    rw [heq] at hnext
    have htHeight : u t = r + 1 := by omega
    omega
  have hsw' : area u r b - area u r s = -1 := by
    rw [area_diff u r (by omega)]
    simpa [hsr] using hsw.2
  have hvw' : area u r t - area u r v = -1 := by
    rw [area_diff u r (by omega)]
    simpa [hvr] using hvw.2
  have hpre {x i : ℕ} (hx : u x = r) (hxi : x ≤ i) (hie : i ≤ e) : r ≤ u i := by
    by_contra! h
    obtain ⟨j, _, hji, hjr, hjd⟩ :=
      crossing hu (q := r - 1) hxi (by omega) (by omega) (by omega)
    have := huniq (mem_atHeight (by omega) (by omega) hjd)
    omega
  have hsv : s < v := by
    by_contra! hvs
    have hnonneg : 0 ≤ ∑ i ∈ Ico v s, (u i - r) := by
      refine sum_nonneg fun i hi => sub_nonneg.mpr (hpre hvr (mem_Ico.mp hi).1 ?_)
      have := (mem_Ico.mp hi).2
      omega
    rw [← area_diff u r hvs] at hnonneg
    have hpos := card_pos.mpr ha
    omega
  have hhigh {i : ℕ} (hiv : i ≤ v) : u i ≤ r + 1 := by
    by_contra! hi
    obtain ⟨j, _, hjv, hjr, hjd⟩ :=
      crossing hu (q := r + 1) hiv (by omega) (by omega) (by omega)
    exact hbprior ⟨j, by omega, by omega, hjd⟩
  let P := (atHeight u N (r + 1)).filter (· < e)
  have hupper : ∑ i ∈ Ico s v, (u i - r) ≤ (P.card : ℤ) := by
    calc
      _ = ∑ i ∈ Ico s v, (if i ∈ P then (1 : ℤ) else 0) := by
        refine sum_congr rfl fun i hi => ?_
        have hsi := (mem_Ico.mp hi).1
        have hiv := (mem_Ico.mp hi).2
        have hlo := hpre hsr hsi (by omega)
        have hup := hhigh hiv.le
        have hn := hhigh (i := i + 1) (by omega)
        have hstep := hu i (by omega)
        have hp : i ∈ P ↔ u i = r + 1 := by
          constructor
          · intro hm
            exact (descent_spec (mem_filter.mp hm).1).2.1
          · intro hr
            exact mem_filter.mpr ⟨mem_atHeight (by omega) hr (by omega), by omega⟩
        by_cases h : u i = r + 1
        · rw [ite_eq_left (hp.mpr h)]
          omega
        · rw [ite_eq_right (fun hm => h (hp.mp hm))]
          omega
      _ = (((Ico s v).filter (· ∈ P)).card : ℤ) := by rw [← sum_filter]; simp
      _ ≤ _ := by exact_mod_cast card_le_card (fun _ hi => (mem_filter.mp hi).2)
  rw [← area_diff u r hsv.le] at hupper
  change 3 * A.card ≤ P.card
  omega

/-- Counts indexed from the highest level downward. -/
private structure Counts where
  n : ℕ → ℕ
  a : ℕ → ℕ
  b : ℕ → ℕ
  a_le : ∀ k, a k ≤ n k
  b_le : ∀ k, b k ≤ n k
  b_one : ∀ k, b k ≤ 1
  support : ∀ k, 0 < a k → 0 < n (k + 2)
  collision : ∀ k, n (k + 2) = 1 → b (k + 2) = 1 → 3 * a k ≤ n (k + 1)

private def Counts.good (c : Counts) (k : ℕ) : Prop :=
  c.n k = 1 ∧ c.a k = 1 ∧ c.b k = 1

private instance (c : Counts) (k : ℕ) : Decidable (c.good k) :=
  inferInstanceAs (Decidable (c.n k = 1 ∧ c.a k = 1 ∧ c.b k = 1))

private def Counts.capacity (c : Counts) (k : ℕ) : ℕ :=
  3 * c.n k - 2 * (c.a k + c.b k)

/-- Good levels send their unit. Other levels send the amount they cannot retain. -/
private def Counts.send (c : Counts) (k arrived : ℕ) : ℕ :=
  if c.good k then 1 else arrived - c.capacity k

/-- The two coordinates are the pending arrivals at the current and next levels. -/
private def Counts.pending (c : Counts) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let p := c.pending k
    let m := c.send k p.1
    if c.good (k + 2) then (p.2 + m, 0) else (p.2, m)

private def Counts.valid (c : Counts) (k : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 ≤ 2 ∧ (0 < p.1 → 0 < c.n k ∧ ¬ c.good k) ∧
    (1 < p.1 → 3 ≤ c.n k) ∧ p.2 ≤ 1 ∧
    (0 < p.2 → 0 < c.n (k + 1) ∧ ¬ c.good (k + 1))

private theorem Counts.send_bounds (c : Counts) (k x : ℕ)
    (hx : x ≤ 2) (hocc : 0 < x → 0 < c.n k ∧ ¬ c.good k)
    (htwo : 1 < x → 3 ≤ c.n k) :
    c.send k x ≤ 1 ∧ (0 < c.send k x → 0 < c.a k) ∧
    2 * (c.a k + c.b k) + x ≤ 3 * c.n k + c.send k x := by
  have ha := c.a_le k
  have hb := c.b_le k
  have hb' := c.b_one k
  by_cases hg : c.good k
  · have hx0 : x = 0 := by by_contra! h; exact (hocc (by omega)).2 hg
    have ⟨hn, ha', hb''⟩ := hg
    simp [Counts.send, hg, hn, ha', hb'', hx0]
  · have hn1 : c.n k = 1 → c.a k + c.b k ≤ 1 := by
      intro hn
      by_contra! h
      exact hg ⟨hn, by omega, by omega⟩
    have hk : 2 * (c.a k + c.b k) ≤ 3 * c.n k := by omega
    have hsmall : c.n k ≤ 2 → x ≤ 1 := by
      intro hn
      by_contra! hh
      have := htwo hh
      omega
    have hz : c.n k = 0 → x = 0 := by
      intro hn
      by_contra! hh
      have := (hocc (by omega)).1
      omega
    simp only [Counts.send, ite_eq_right hg, Counts.capacity]
    constructor
    · by_cases h : c.n k ≤ 2
      · have := hsmall h
        omega
      · omega
    constructor
    · intro h
      by_cases hn : c.n k = 0
      · have := hz hn
        omega
      · omega
    · omega

private theorem Counts.pending_valid (c : Counts) (k : ℕ) :
    c.valid k (c.pending k) := by
  induction k with
  | zero => simp [Counts.pending, Counts.valid]
  | succ k ih =>
    obtain ⟨hx, hocc, htwo, hy, hnext⟩ := ih
    obtain ⟨hm, hma, _⟩ := c.send_bounds k (c.pending k).1 hx hocc htwo
    have ht (h : 0 < c.send k (c.pending k).1) : 0 < c.n (k + 2) :=
      c.support k (hma h)
    have hh (hg : c.good (k + 2)) (h : 0 < c.send k (c.pending k).1) :
        3 ≤ c.n (k + 1) := by
      have := c.collision k hg.1 hg.2.2
      have := hma h
      omega
    by_cases hg : c.good (k + 2)
    · simp only [Counts.pending, ite_eq_left hg, Counts.valid]
      refine ⟨by omega, ?_, ?_, by omega, by simp⟩
      · intro hp
        by_cases hm' : 0 < c.send k (c.pending k).1
        · have h := hh hg hm'
          refine ⟨by omega, ?_⟩
          intro hgood
          have := hgood.1
          omega
        · exact hnext (by omega)
      · intro hp
        exact hh hg (by omega)
    · simp only [Counts.pending, ite_eq_right hg, Counts.valid]
      exact ⟨by omega, hnext, fun h => by omega, hm, fun h => ⟨ht h, hg⟩⟩

private theorem Counts.prefix_capacity (c : Counts) (L : ℕ) :
    2 * (∑ k ∈ range L, (c.a k + c.b k)) ≤
      3 * (∑ k ∈ range L, c.n k) + (c.pending L).1 + (c.pending L).2 := by
  induction L with
  | zero => simp
  | succ k ih =>
    obtain ⟨hp, hocc, htwo, _, _⟩ := c.pending_valid k
    have hi := (c.send_bounds k (c.pending k).1 hp hocc htwo).2.2
    have hsum : (c.pending (k + 1)).1 + (c.pending (k + 1)).2 =
        (c.pending k).2 + c.send k (c.pending k).1 := by
      simp only [Counts.pending]
      split <;> simp
    rw [sum_range_succ, sum_range_succ]
    omega

private theorem Counts.capacity_bound (c : Counts) (L : ℕ) (hL : c.n L = 0)
    (hnext : c.n (L + 1) = 0) :
    2 * (∑ k ∈ range L, (c.a k + c.b k)) ≤ 3 * (∑ k ∈ range L, c.n k) := by
  have hv := c.pending_valid L
  have hp : (c.pending L).1 = 0 := by
    by_contra! h
    have := (hv.2.1 (by omega)).1
    omega
  have hq : (c.pending L).2 = 0 := by
    by_contra! h
    have := (hv.2.2.2.2 (by omega)).1
    omega
  simpa [hp, hq] using c.prefix_capacity L

private theorem height_bounds {u : ℕ → ℤ} {N : ℕ} (hu : Walk u N) {i : ℕ} (hi : i ≤ N) :
    u 0 - i ≤ u i ∧ u i ≤ u 0 + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := ih (by omega)
    have := hu i (by omega)
    push_cast
    omega

private theorem charge_totals {u : ℕ → ℤ} {N : ℕ} (hu : Walk u N) :
    let top : ℤ := u 0 + N
    let L := 2 * N + 1
    (∑ k ∈ range L, (atHeight u N (top - k)).card) = D u N ∧
      (∑ k ∈ range L, ((typeA u N (top - k)).card + (typeB u N (top - k)).card)) = W u N := by
  classical
  dsimp only
  let top : ℤ := u 0 + N
  let L := 2 * N + 1
  let idx (r : ℤ) := (top - r).toNat
  let X := targets u N
  let XA := X.filter (fun t => ∃ i, prior u t i)
  let XB := X.filter (fun t => ¬ ∃ i, prior u t i)
  have hX : XA.card + XB.card = W u N := card_filter_add_card_filter_not (s := X) _
  have descend_range {r : ℤ} (hr : (atHeight u N r).Nonempty) :
      r ≤ top ∧ idx r < L := by
    obtain ⟨i, hi⟩ := hr
    obtain ⟨hiN, hir, _⟩ := descent_spec hi
    have ⟨hl, hh⟩ := height_bounds hu hiN.le
    dsimp [idx, top, L]
    omega
  have hDn {i : ℕ} (hi : i ∈ descents u N) : u i ≤ top ∧ idx (u i) < L := by
    exact descend_range ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
  have hAn {i : ℕ} (hi : i ∈ XA) : u i + 1 ≤ top ∧ idx (u i + 1) < L := by
    have hm : i ∈ typeA u N (u i + 1) := by
      have h := mem_filter.mp hi
      exact mem_filter.mpr ⟨h.1, rfl, h.2⟩
    exact descend_range (card_pos.mp ((card_pos.mpr ⟨i, hm⟩).trans_le
      (chargeA_bound hu (u i + 1))))
  have hBn {i : ℕ} (hi : i ∈ XB) : u i - 1 ≤ top ∧ idx (u i - 1) < L := by
    have hm : i ∈ typeB u N (u i - 1) := by
      have h := mem_filter.mp hi
      exact mem_filter.mpr ⟨h.1, rfl, h.2⟩
    exact descend_range (card_pos.mp ((card_pos.mpr ⟨i, hm⟩).trans_le
      (chargeB_bound hu (u i - 1))))
  have key {r : ℤ} {k : ℕ} (hr : r ≤ top) : idx r = k ↔ r = top - k := by
    dsimp [idx]
    omega
  have sumD : (descents u N).card = ∑ k ∈ range L, (atHeight u N (top - k)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun i => idx (u i))
      (t := range L) (fun _ hi => mem_range.mpr (hDn hi).2)]
    refine sum_congr rfl fun k _ => congrArg card ?_
    ext i
    simp only [atHeight, mem_filter]
    exact and_congr_right fun hi => key (hDn hi).1
  have sumA : XA.card = ∑ k ∈ range L, (typeA u N (top - k)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun i => idx (u i + 1))
      (t := range L) (fun _ hi => mem_range.mpr (hAn hi).2)]
    refine sum_congr rfl fun k _ => congrArg card ?_
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨hi, heq⟩
      have h := mem_filter.mp hi
      exact mem_filter.mpr ⟨h.1, (key (hAn hi).1).mp heq, h.2⟩
    · intro hi
      obtain ⟨ht, heq, hprior⟩ := typeA_spec hi
      have hm : i ∈ XA := mem_filter.mpr ⟨ht, hprior⟩
      exact ⟨hm, (key (hAn hm).1).mpr heq⟩
  have sumB : XB.card = ∑ k ∈ range L, (typeB u N (top - k)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun i => idx (u i - 1))
      (t := range L) (fun _ hi => mem_range.mpr (hBn hi).2)]
    refine sum_congr rfl fun k _ => congrArg card ?_
    ext i
    rw [mem_filter]
    constructor
    · rintro ⟨hi, heq⟩
      have h := mem_filter.mp hi
      exact mem_filter.mpr ⟨h.1, (key (hBn hi).1).mp heq, h.2⟩
    · intro hi
      obtain ⟨ht, heq, hprior⟩ := typeB_spec hi
      have hm : i ∈ XB := mem_filter.mpr ⟨ht, hprior⟩
      exact ⟨hm, (key (hBn hm).1).mpr heq⟩
  exact ⟨sumD.symm, by rw [sum_add_distrib, ← sumA, ← sumB, hX]⟩

/-- Chardine's Problem 9.2 holds with constant three halves. -/
theorem result (u : ℕ → ℤ) (N : ℕ) (hu : Walk u N) : 2 * W u N ≤ 3 * D u N := by
  let top : ℤ := u 0 + N
  let L := 2 * N + 1
  let height (k : ℕ) : ℤ := top - k
  let c : Counts :=
    { n := fun k => (atHeight u N (height k)).card
      a := fun k => (typeA u N (height k)).card
      b := fun k => (typeB u N (height k)).card
      a_le := fun k => chargeA_bound hu (height k)
      b_le := fun k => chargeB_bound hu (height k)
      b_one := fun k => chargeB_one hu (height k)
      support := by
        intro k ha
        have hk : height (k + 2) + 2 = height k := by simp [height]; omega
        exact charge_support hu _ (hk ▸ ha)
      collision := by
        intro k hn hb
        have he : (atHeight u N (height (k + 2))).Nonempty := card_pos.mp (by omega)
        obtain ⟨e, he⟩ := he
        have hc := collision hu _ he hn hb
        have h₁ : height (k + 2) + 1 = height (k + 1) := by simp [height]; omega
        have h₂ : height (k + 2) + 2 = height k := by simp [height]; omega
        rw [h₁, h₂] at hc
        exact hc.trans (card_le_card (filter_subset _ _)) }
  have hzero (k : ℕ) (hk : L ≤ k) : c.n k = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (atHeight u N (height k)).card from hpos)
    obtain ⟨hiN, hir, _⟩ := descent_spec hi
    have hlo := (height_bounds hu hiN.le).1
    dsimp [height, top, L] at hir hk
    omega
  have hcap := c.capacity_bound L (hzero L le_rfl) (hzero (L + 1) (by omega))
  have ⟨hD, hW⟩ := charge_totals hu
  change 2 * (∑ k ∈ range L, ((typeA u N (height k)).card + (typeB u N (height k)).card))
    ≤ 3 * (∑ k ∈ range L, (atHeight u N (height k)).card) at hcap
  simpa only [height, top, L, hD, hW] using hcap

end D5.S3.Combinatorics.Games.ChardineThreeHalves
