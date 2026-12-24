/- GID: D5/S3/Combinatorics/Polycubes/MultiGapFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/MultiGapFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered equal-gap profiles and a count recurrence recover the exact Manhattan fill time. -/
import D5.S3.Combinatorics.Polycubes.BalancedFillProbe
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Polycubes.MultiGapFill

/-- Least score at a prescribed positive-sign count in a balanced gap class. -/
def classCost (a : ℤ) (m low p : ℕ) : ℤ :=
  (2*(p : ℤ)-m)*a + 4*(p-low : ℕ) - 2*(m-low : ℕ)

private def positives {m : ℕ} (s : Fin m → ℤ) : Finset (Fin m) :=
  Finset.univ.filter fun i => s i = 1

private theorem class_score {m low : ℕ} (a : ℤ) (s : Fin m → ℤ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hml : low ≤ m) :
    let high := (positives s).filter fun i => low ≤ i.val
    (∑ i, s i * (a + if low ≤ i.val then 2 else 0)) =
      (2*((positives s).card : ℤ)-m)*a + 4*(high.card : ℤ) - 2*((m-low : ℕ) : ℤ) := by
  have base (S : Finset (Fin m)) :
      (∑ i ∈ S, s i) = 2*((S.filter fun i => s i = 1).card : ℤ)-S.card := by
    have hc := Finset.card_filter_add_card_filter_not (s := S) (fun i => s i = 1)
    rw [show (∑ i ∈ S, s i) = ∑ i ∈ S, if s i = 1 then (1 : ℤ) else -1 by
      apply Finset.sum_congr rfl
      intro i _
      rcases hs i with hi | hi <;> simp [hi]]
    rw [Finset.sum_ite]
    simp [Finset.sum_const]
    omega
  let U : Finset (Fin m) := Finset.univ.filter fun i => low ≤ i.val
  have hU : U.card = m-low := by
    by_cases h : low < m
    · let c : Fin m := ⟨low,h⟩
      have hset : U = Finset.Ici c := by ext i; simp [U,c]; rfl
      rw [hset,Fin.card_Ici]
    · have hno : ∀ i : Fin m, ¬ low ≤ i.val := fun i => by have := i.isLt; omega
      simp [U,hno,show m-low=0 by omega]
  have hpos : (U.filter fun i => s i = 1) = (positives s).filter fun i => low ≤ i.val := by
    ext i
    simp [U, positives, and_comm]
  have ht (i : Fin m) :
      s i * (a + if low ≤ i.val then 2 else 0) = s i * a + if low ≤ i.val then 2*s i else 0 := by
    split <;> ring
  simp_rw [ht]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, base Finset.univ, Finset.sum_ite]
  simp only [Finset.sum_const_zero,add_zero]
  change _ + (∑ i ∈ U, 2*s i) = _
  rw [← Finset.mul_sum, base U, hU, hpos, Finset.card_univ, Fintype.card_fin]
  unfold positives
  ring

private theorem prefix_card {m p : ℕ} (hp : p ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < p)).card = p := by
  by_cases h : p < m
  · let c : Fin m := ⟨p,h⟩
    have hset : (Finset.univ.filter fun i : Fin m => i.val < p) = Finset.Iio c := by
      ext i
      simp
      rfl
    rw [hset, Fin.card_Iio]
  · simp [show p=m by omega]

private theorem class_score_min {m low p : ℕ} (a : ℤ) (hml : low ≤ m) (hp : p ≤ m) :
    let cost := classCost a m low p
    (∀ s : Fin m → ℤ, (∀ i, s i = 1 ∨ s i = -1) → (positives s).card = p →
      cost ≤ ∑ i, s i * (a + if low ≤ i.val then 2 else 0)) ∧
    (∃ s : Fin m → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧ (positives s).card = p ∧
      (∑ i, s i * (a + if low ≤ i.val then 2 else 0)) = cost) := by
  dsimp [classCost]
  constructor
  · intro s hs hc
    rw [class_score a s hs hml, hc]
    have hpart := Finset.card_filter_add_card_filter_not (s := positives s) (fun i => low ≤ i.val)
    have hlow : ((positives s).filter (fun i => ¬ low ≤ i.val)).card ≤ low := by
      refine le_trans (Finset.card_le_card ?_) (prefix_card (m := m) hml).le
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2⟩
    rw [hc] at hpart
    have hhigh : p-low ≤ ((positives s).filter (fun i => low ≤ i.val)).card := by omega
    have hbound : ((p-low : ℕ) : ℤ) ≤ (((positives s).filter (fun i => low ≤ i.val)).card : ℤ) := by exact_mod_cast hhigh
    omega
  · let s : Fin m → ℤ := fun i => if i.val < p then 1 else -1
    have hs (i : Fin m) : s i = 1 ∨ s i = -1 := by unfold s; split <;> simp
    have hc : (positives s).card = p := by
      have hset : positives s = Finset.univ.filter (fun i : Fin m => i.val < p) := by
        ext i
        by_cases h : i.val < p <;> simp [positives,s,h]
      rw [hset, prefix_card hp]
    refine ⟨s,hs,hc,?_⟩
    rw [class_score a s hs hml, hc]
    have hpart := Finset.card_filter_add_card_filter_not (s := positives s) (fun i => low ≤ i.val)
    rw [hc] at hpart
    have hlo : (positives s).filter (fun i => ¬ low ≤ i.val) =
        Finset.univ.filter (fun i : Fin m => i.val < min p low) := by
      ext i
      by_cases h : i.val < p <;> simp [positives,s,h]
    rw [hlo,prefix_card (le_trans (Nat.min_le_left ..) hp)] at hpart
    have hhigh : ((positives s).filter (fun i => low ≤ i.val)).card = p-low := by omega
    rw [hhigh]



section MultiClass

variable {J : Type*} [Fintype J] {m : J → ℕ}

private def signedProbeScore (low : J → ℕ) (a : J → ℤ) (s : (j : J) → Fin (m j) → ℤ) : ℤ :=
  ∑ j, ∑ i, s j i * (a j+if low j ≤ i.val then 2 else 0)

private def signedWeight (w : J → ℤ) (s : (j : J) → Fin (m j) → ℤ) : ℤ :=
  ∑ j, ∑ i, w j * s j i

private def classCosts (low : J → ℕ) (a : J → ℤ) (p : J → ℕ) : ℤ :=
  ∑ j, classCost (a j) (m j) (low j) (p j)

private def classWeights (w : J → ℤ) (p : J → ℕ) : ℤ :=
  ∑ j, w j*(2*(p j : ℤ)-m j)

private theorem class_weights (w : J → ℤ) (s : (j : J) → Fin (m j) → ℤ)
    (hs : ∀ j i, s j i = 1 ∨ s j i = -1) :
    signedWeight w s = classWeights (m := m) w (fun j => (positives (s j)).card) := by
  unfold signedWeight classWeights
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have h := class_score (1 : ℤ) (s j) (hs j) (low := m j) le_rfl
  have hfalse (i : Fin (m j)) : ¬ m j ≤ i.val := Nat.not_le.mpr i.isLt
  simp [hfalse] at h
  rw [h]

private theorem fixed_profile_feasible_costs (w a : J → ℤ) (low p : J → ℕ) (H : ℤ)
    (hlo : ∀ j, low j ≤ m j) (hp : ∀ j, p j ≤ m j) :
    H ≤ classWeights (m := m) w p ↔
      ∃ s : (j : J) → Fin (m j) → ℤ, (∀ j i, s j i = 1 ∨ s j i = -1) ∧
        (∀ j, (positives (s j)).card = p j) ∧ H ≤ signedWeight w s ∧
        signedProbeScore low a s = classCosts (m := m) low a p := by
  classical
  constructor
  · intro hcap
    have hm (j : J) := (class_score_min (a j) (hlo j) (hp j)).2
    choose s hs hsCount hsScore using hm
    refine ⟨s,hs,hsCount,?_,?_⟩
    · simpa only [class_weights w s hs, hsCount] using hcap
    · unfold signedProbeScore classCosts
      exact Finset.sum_congr rfl fun j _ => hsScore j
  · rintro ⟨s,hs,hcount,hcapacity,_⟩
    simpa only [class_weights w s hs,hcount] using hcapacity

private theorem fixed_profile_score_lower (a : J → ℤ) (low : J → ℕ)
    (hlo : ∀ j, low j ≤ m j) (s : (j : J) → Fin (m j) → ℤ)
    (hs : ∀ j i, s j i = 1 ∨ s j i = -1) :
    classCosts (m := m) low a (fun j => (positives (s j)).card) ≤ signedProbeScore low a s := by
  unfold classCosts signedProbeScore
  apply Finset.sum_le_sum
  intro j _
  have hp : (positives (s j)).card ≤ m j := by
    simpa [positives] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin (m j))))
      (fun i => s j i = 1)
  exact (class_score_min (a j) (hlo j) hp).1 (s j) (hs j) rfl

private theorem fixed_profile_minimum_iff (w a : J → ℤ) (low : J → ℕ) (H z : ℤ)
    (hlo : ∀ j, low j ≤ m j) :
    (∀ s : (j : J) → Fin (m j) → ℤ,
      (∀ j i, s j i = 1 ∨ s j i = -1) → H ≤ signedWeight w s →
      z ≤ signedProbeScore low a s) ↔
    (∀ p : J → ℕ, (∀ j, p j ≤ m j) → H ≤ classWeights (m := m) w p →
      z ≤ classCosts (m := m) low a p) := by
  constructor
  · intro lower p hp hcap
    obtain ⟨s, hs, _, hsw, he⟩ := (fixed_profile_feasible_costs w a low p H hlo hp).mp hcap
    exact he ▸ lower s hs hsw
  · intro lower s hs hcap
    have hp (j : J) : (positives (s j)).card ≤ m j := by
      simpa [positives] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin (m j))))
        (fun i => s j i = 1)
    have hc := (class_weights w s hs) ▸ hcap
    exact (lower _ hp hc).trans (fixed_profile_score_lower a low hlo s hs)

end MultiClass


private theorem adjacent_ordered_profile {m : ℕ} (z : Fin m → ℤ) (hz : Monotone z)
    (hpar : ∀ i j, (z i - z j) % 2 = 0) (hgap : ∀ i j, z j ≤ z i + 2) :
    ∃ a : ℤ, ∃ low : ℕ, low ≤ m ∧ (0 < m → 0 < low) ∧
      ∀ i : Fin m, z i = a + if low ≤ i.val then 2 else 0 := by
  classical
  by_cases hm : 0 < m
  · let first : Fin m := ⟨0,hm⟩
    let a := z first
    have endpoint (i : Fin m) : z i = a ∨ z i = a+2 := by
      have h1 := hz (show first ≤ i from Nat.zero_le _)
      have h2 := hgap first i
      have h3 := hpar i first
      change a ≤ z i at h1
      change z i ≤ a+2 at h2
      change (z i-a)%2=0 at h3
      omega
    let high := Finset.univ.filter fun i : Fin m => z i = a+2
    by_cases hh : high.Nonempty
    · let j := high.min' hh
      have hj : j ∈ high := Finset.min'_mem high hh
      have hj' : z j = a+2 := (Finset.mem_filter.mp hj).2
      have hjpos : 0 < j.val := by
        by_contra h
        have hEq : j=first := Fin.ext (by dsimp [first]; omega)
        have : z j = a := by rw [hEq]
        omega
      refine ⟨a,j.val,Nat.le_of_lt j.isLt,fun _ => hjpos,?_⟩
      intro i
      by_cases hji : j.val ≤ i.val
      · rw [ite_eq_left hji]
        have hle := hz (show j ≤ i from hji)
        rcases endpoint i with hi | hi <;> omega
      · rw [ite_eq_right hji,add_zero]
        rcases endpoint i with hi | hi
        · exact hi
        · have hiM : i ∈ high := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
          exact (hji (Finset.min'_le high i hiM)).elim
    · refine ⟨a,m,le_rfl,id,?_⟩
      intro i
      rw [ite_eq_right (Nat.not_le.mpr i.isLt),add_zero]
      rcases endpoint i with hi | hi
      · exact hi
      · exact (hh ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩).elim
  · have hm0 : m = 0 := by omega
    subst m
    exact ⟨0,0,le_rfl,id,fun i => Fin.elim0 i⟩


section Transport

open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.BalancedFillProbe
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime

variable {J : Type*} [Fintype J] {m : J → ℕ} {k r : ℕ}

private theorem sum_classes (b : (Σ j, Fin (m j)) ≃ Fin k) (f : Fin k → ℤ) :
    (∑ j, ∑ i : Fin (m j), f (b ⟨j, i⟩)) = ∑ x, f x := by
  exact (Fintype.sum_sigma (fun x => f (b x))).symm.trans (b.sum_comp f)

private theorem probe_lower_iff (b : (Σ j, Fin (m j)) ≃ Fin k)
    (w : Fin k → ℤ) (g a : J → ℤ) (low : J → ℕ)
    (hw : ∀ j i, w (b ⟨j, i⟩) = g j)
    (hlo : ∀ j, low j ≤ m j) (t : Fin k → Fin (r+1))
    (ht : ∀ j (i : Fin (m j)), centered (t (b ⟨j, i⟩)) = a j + if low j ≤ i.val then 2 else 0)
    (H z : ℤ) (hB : (thresholdSigns w H).Nonempty) :
    z ≤ probeMin (thresholdSigns w H) hB t ↔
    ∀ p : J → ℕ, (∀ j, p j ≤ m j) → H ≤ classWeights (m := m) g p →
      z ≤ classCosts (m := m) low a p := by
  rw [← fixed_profile_minimum_iff g a low H z hlo]
  have weight (s : Fin k → ℤ) :
      signedWeight g (fun j i => s (b ⟨j, i⟩)) = ∑ x, w x * s x := by
    unfold signedWeight
    rw [← sum_classes b (fun x => w x * s x)]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hw]
  have score (s : Fin k → ℤ) :
      signedProbeScore low a (fun j i => s (b ⟨j, i⟩)) = probeDot t s := by
    change (∑ j, ∑ i : Fin (m j), s (b ⟨j, i⟩) *
      (a j + if low j ≤ i.val then 2 else 0)) = ∑ x, s x * centered (t x)
    rw [← sum_classes b (fun x => s x * centered (t x))]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [ht]
  constructor
  · intro hz s hs hcap
    let q (x : Fin k) := s (b.symm x).1 (b.symm x).2
    have hq (j : J) (i : Fin (m j)) : q (b ⟨j, i⟩) = s j i := by
      dsimp only [q]
      rw [Equiv.symm_apply_apply]
    have hqWeight := weight q
    have hqScore := score q
    simp only [hq] at hqWeight hqScore
    have hqMem : q ∈ thresholdSigns w H := by
      apply (mem_thresholdSigns w H q).mpr
      refine ⟨fun x => hs (b.symm x).1 (b.symm x).2, ?_⟩
      rwa [hqWeight] at hcap
    exact hqScore ▸ hz.trans (probeMin_le_dot _ hB t hqMem)
  · intro hz
    obtain ⟨s, hs, he⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ (hB.image (probeDot t)))
    have hm := (mem_thresholdSigns w H s).mp hs
    change probeDot t s = probeMin (thresholdSigns w H) hB t at he
    rw [← he, ← score]
    exact hz _ (fun j i => hm.1 (b ⟨j, i⟩)) ((weight s).symm ▸ hm.2)

/-- Each nonempty class chooses its lowest index and an optional upper level one index above it. -/
def GridProfile {n : ℕ} (m : Fin n → ℕ) (r : ℕ) (a : Fin n → ℤ) (low : Fin n → ℕ) : Prop :=
  (∀ j, 0 < low j ∧ low j ≤ m j ∧
    ∃ t : Fin (r+1), 0 ≤ a j ∧ centered t = a j ∧ (low j < m j → t.val < r)) ∧
  ∀ i j, i < j → a i + (if low i < m i then 2 else 0) ≤ a j

variable {d : ℕ} {left right : Fin d → ℕ}

private theorem grid_class_bounds {n : ℕ} {m : Fin n → ℕ} (e : Fin k ≃ Axis left right)
    (he : Monotone (marginGap left right ∘ e))
    (b : (Σ j, Fin (m j)) ≃ Fin k) (g : Fin n → ℤ) (hgOrder : StrictMono g)
    (hm : ∀ j, 0 < m j) (hb : ∀ j, Monotone fun i : Fin (m j) => b ⟨j, i⟩)
    (hg : ∀ j i, marginGap left right (e (b ⟨j, i⟩)) = g j)
    (D r : ℕ) (hA : (signFamily left right D).Nonempty) (hk : (bilateralAxes left right).card ≤ D)
    (z : ℤ) :
    let H := 2 * (D : ℤ) - baseCapacity left right
    z ≤ gridLevel (signFamily left right D) hA r ↔
      ∃ a low, GridProfile (m := m) r a low ∧
        ∀ p : Fin n → ℕ, (∀ j, p j ≤ m j) → H ≤ classWeights (m := m) g p →
          z ≤ classCosts (m := m) low a p := by
  classical
  let w := marginGap left right ∘ e
  let H := 2 * (D : ℤ) - baseCapacity left right
  let B := thresholdSigns w H
  have hB : B.Nonempty := by
    obtain ⟨s, hs⟩ := hA
    exact ⟨_, alignedSigns_mem e hs⟩
  have coord (t : Axis left right → Fin (r+1)) (x : Fin k) :
      centered (alignProbe e t x) = alignedCoordinate t (e x) :=
    centered_alignIndex (e x) (t (e x))
  change _ ↔ ∃ a low, GridProfile m r a low ∧ _
  constructor
  · intro hz
    obtain ⟨t, hnonneg, hmono, hspan, hmax, _⟩ := balanced_fill_probe e he D r hA hk
    let u := alignProbe e t
    have hclass (j : Fin n) := adjacent_ordered_profile (fun i : Fin (m j) => centered (u (b ⟨j, i⟩)))
      (fun i l hil => by
        change centered (u (b ⟨j, i⟩)) ≤ centered (u (b ⟨j, l⟩))
        rw [coord, coord]
        exact hmono (hb j hil))
      (fun i l => by simp only [centered]; omega)
      (fun i l => by simp only [u, coord]; exact hspan _ _ ((hg j i).trans (hg j l).symm))
    choose a low hlo hloPos ha using hclass
    refine ⟨a, low, ?_, ?_⟩
    · constructor
      · intro j
        let first : Fin (m j) := ⟨0, hm j⟩
        have hp := hloPos j (hm j)
        have hfirst : centered (u (b ⟨j, first⟩)) = a j := by
          simpa [first, Nat.not_le_of_gt hp] using ha j first
        refine ⟨hp, hlo j, u (b ⟨j, first⟩), ?_, hfirst, fun hlt => ?_⟩
        · rw [← hfirst, coord]
          exact hnonneg _
        · let upper : Fin (m j) := ⟨low j, hlt⟩
          have hupper : centered (u (b ⟨j, upper⟩)) = a j + 2 := by
            simpa [upper] using ha j upper
          have hbound := (u (b ⟨j, upper⟩)).isLt
          simp only [centered] at hfirst hupper
          omega
      · intro i j hij
        let first : Fin (m j) := ⟨0, hm j⟩
        let last : Fin (m i) := ⟨m i-1, by have h := hm i; omega⟩
        have hfirst : centered (u (b ⟨j, first⟩)) = a j := by
          simpa [first, Nat.not_le_of_gt (hloPos j (hm j))] using ha j first
        have hlast : centered (u (b ⟨i, last⟩)) =
            a i + (if low i < m i then 2 else 0) := by
          have hif : low i ≤ last.val ↔ low i < m i := by
            change low i ≤ m i-1 ↔ _
            have h := hm i
            omega
          simpa only [hif] using ha i last
        have hbOrder : b ⟨i, last⟩ ≤ b ⟨j, first⟩ := by
          by_contra hn
          have hbad := he (le_of_lt (lt_of_not_ge hn))
          change marginGap left right (e (b ⟨j, first⟩)) ≤
            marginGap left right (e (b ⟨i, last⟩)) at hbad
          rw [hg, hg] at hbad
          exact (not_le_of_gt (hgOrder hij)) hbad
        rw [← hfirst, ← hlast, coord, coord]
        exact hmono hbOrder
    · refine (probe_lower_iff b w g a low hg hlo u ha H z hB).mp ?_
      rwa [← min_aligned e D hA hB t, hmax]
  · rintro ⟨a, low, ⟨hprofile, _⟩, hp⟩
    have hlo (j : Fin n) : low j ≤ m j := (hprofile j).2.1
    choose lower _ hlower hupper using fun j => (hprofile j).2.2
    let t (j : Fin n) (i : Fin (m j)) : Fin (r+1) :=
      if hi : low j ≤ i.val then
        ⟨(lower j).val+1, by
          have hlt := hupper j (hi.trans_lt i.isLt)
          omega⟩
      else lower j
    have ht (j : Fin n) (i : Fin (m j)) :
        centered (t j i) = a j + if low j ≤ i.val then 2 else 0 := by
      unfold t
      split_ifs with hi
      · have he := hlower j
        simp only [centered] at he ⊢
        omega
      · simpa using hlower j
    let u (x : Fin k) : Fin (r+1) := t (b.symm x).1 (b.symm x).2
    have hu (j : Fin n) (i : Fin (m j)) :
        centered (u (b ⟨j, i⟩)) = a j + if low j ≤ i.val then 2 else 0 := by
      unfold u
      rw [Equiv.symm_apply_apply]
      exact ht j i
    have hz := (probe_lower_iff b w g a low hg hlo u hu H z hB).mpr hp
    let v := unalign e u
    have hmin := min_aligned e D hA hB v
    rw [align_unalign] at hmin
    rw [← hmin] at hz
    exact hz.trans (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩))

end Transport

private theorem group_by_gap {k : ℕ} (w : Fin k → ℤ) :
    ∃ n : ℕ, ∃ m : Fin n → ℕ, ∃ b : (Σ j, Fin (m j)) ≃ Fin k, ∃ g : Fin n → ℤ,
      StrictMono g ∧ (∀ j, 0 < m j) ∧
      (∀ j, Monotone fun i : Fin (m j) => b ⟨j, i⟩) ∧
      ∀ j i, w (b ⟨j, i⟩) = g j := by
  classical
  let gaps := Finset.univ.image w
  let sort := gaps.orderIsoOfFin rfl
  let label (x : Fin k) : Fin gaps.card :=
    sort.symm ⟨w x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  let fiber (j : Fin gaps.card) := Finset.univ.filter fun x => label x = j
  let group (j : Fin gaps.card) := (fiber j).orderIsoOfFin rfl
  let coeGroup (j : Fin gaps.card) : (fiber j) ≃ {x // label x = j} :=
    Equiv.subtypeEquivRight (by simp [fiber])
  let b := (Equiv.sigmaCongrRight fun j => (group j).toEquiv.trans (coeGroup j)).trans
    (Equiv.sigmaFiberEquiv label)
  have hb (j : Fin gaps.card) (i : Fin ((fiber j).card)) :
      b ⟨j, i⟩ = (group j i).val := rfl
  refine ⟨gaps.card, fun j => (fiber j).card, b, fun j => (sort j).val,
    fun i j hij => sort.strictMono hij, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (sort j).property
    have hLabel : label x = j := sort.apply_eq_iff_eq.mp (by
      change sort (sort.symm _) = sort j
      rw [sort.apply_symm_apply]
      exact Subtype.ext hx)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLabel⟩⟩
  · intro j i l hil
    change b ⟨j, i⟩ ≤ b ⟨j, l⟩
    rw [hb, hb]
    exact (group j).monotone hil
  · intro j i
    have h := (coeGroup j (group j i)).property
    change label (b ⟨j, i⟩) = j at h
    have hval (x : Fin k) : (sort (label x)).val = w x := by
      simp [label]
    exact (hval (b ⟨j, i⟩)).symm.trans (congrArg (fun j => (sort j).val) h)


structure GapClass where
  weight : ℕ
  size : ℕ
  lowCount : ℕ
  lower : ℤ

private def GapClass.cost (c : GapClass) (p : ℕ) : ℤ :=
  classCost c.lower c.size c.lowCount p

/-- Minimum cost over count choices achieving the remaining capacity, when reachable. -/
def minCost : {n : ℕ} → (Fin n → GapClass) → ℕ → Option ℤ
  | 0, _, t => if t = 0 then some 0 else none
  | n+1, cs, t => ((List.range ((cs 0).size+1)).filterMap fun p =>
      (minCost (fun i : Fin n => cs i.succ) (t-(cs 0).weight*p)).map
        fun z => (cs 0).cost p + z).min?

private def feasibleCounts {n : ℕ} (cs : Fin n → GapClass) (t : ℕ) (p : Fin n → ℕ) : Prop :=
  (∀ j, p j ≤ (cs j).size) ∧ t ≤ ∑ j, (cs j).weight * p j

private def profileCost {n : ℕ} (cs : Fin n → GapClass) (p : Fin n → ℕ) : ℤ :=
  ∑ j, (cs j).cost (p j)

private theorem exists_minCost {n : ℕ} (cs : Fin n → GapClass) (t : ℕ) :
    (minCost cs t).isSome ↔ ∃ p, feasibleCounts cs t p := by
  induction n generalizing t with
  | zero =>
    by_cases ht : t = 0
    · simp [minCost, feasibleCounts, ht]
    · simp [minCost, feasibleCounts, ht]
  | succ n ih =>
    let tail (i : Fin n) := cs i.succ
    have hchoices (p : ℕ) (ps : Fin n → ℕ) :
        feasibleCounts cs t (Fin.cons p ps) ↔
          p ≤ (cs 0).size ∧ feasibleCounts tail (t-(cs 0).weight*p) ps := by
      unfold feasibleCounts
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ, tail]
      rw [Nat.sub_le_iff_le_add, Nat.add_comm (∑ i, (cs i.succ).weight * ps i)]
      tauto
    change (((List.range ((cs 0).size+1)).filterMap fun p =>
      (minCost tail (t-(cs 0).weight*p)).map fun z => (cs 0).cost p + z).min?).isSome ↔ _
    constructor
    · intro h
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨p, hp, hmap⟩ := List.mem_filterMap.mp (List.min?_mem hz)
      have hrec : (minCost tail (t-(cs 0).weight*p)).isSome := by
        cases hchild : minCost tail (t-(cs 0).weight*p) <;> simp_all
      obtain ⟨ps, hps⟩ := (ih _ _).mp hrec
      exact ⟨Fin.cons p ps, (hchoices p ps).mpr
        ⟨Nat.le_of_lt_succ (List.mem_range.mp hp), hps⟩⟩
    · rintro ⟨p, hp⟩
      let ps : Fin n → ℕ := fun i => p i.succ
      have he : Fin.cons (p 0) ps = p := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [ps]
      obtain ⟨h₀, htail⟩ := (hchoices (p 0) ps).mp (he ▸ hp)
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((ih _ _).mpr ⟨ps, htail⟩)
      have hmem : (cs 0).cost (p 0) + z ∈ (List.range ((cs 0).size+1)).filterMap
          (fun q => (minCost tail (t-(cs 0).weight*q)).map fun a => (cs 0).cost q + a) :=
        List.mem_filterMap.mpr ⟨p 0, List.mem_range.mpr (Nat.lt_succ_of_le h₀), by rw [hz]; rfl⟩
      cases hmin : ((List.range ((cs 0).size+1)).filterMap fun q =>
        (minCost tail (t-(cs 0).weight*q)).map fun a => (cs 0).cost q + a).min? with
      | none => simp [List.min?_eq_none_iff.mp hmin] at hmem
      | some a => rfl

private theorem minCost_spec {n : ℕ} (cs : Fin n → GapClass) (t : ℕ)
    {v : ℤ} (hv : minCost cs t = some v) :
    (∃ p, feasibleCounts cs t p ∧ profileCost cs p = v) ∧
      ∀ p, feasibleCounts cs t p → v ≤ profileCost cs p := by
  induction n generalizing t v with
  | zero =>
    have ht : t = 0 := by by_contra h; simp [minCost, h] at hv
    simp [minCost, ht] at hv
    subst v
    simp [profileCost, feasibleCounts, ht]
  | succ n ih =>
    let tail (i : Fin n) := cs i.succ
    have hchoices (p : ℕ) (ps : Fin n → ℕ) :
        feasibleCounts cs t (Fin.cons p ps) ↔
          p ≤ (cs 0).size ∧ feasibleCounts tail (t-(cs 0).weight*p) ps := by
      unfold feasibleCounts
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ, tail]
      rw [Nat.sub_le_iff_le_add, Nat.add_comm (∑ i, (cs i.succ).weight * ps i)]
      tauto
    change ((List.range ((cs 0).size+1)).filterMap fun p =>
      (minCost tail (t-(cs 0).weight*p)).map fun z => (cs 0).cost p + z).min? = some v at hv
    obtain ⟨hmem, hmin⟩ := List.min?_eq_some_iff.mp hv
    constructor
    · obtain ⟨p, hp, hmap⟩ := List.mem_filterMap.mp hmem
      cases hchild : minCost tail (t-(cs 0).weight*p) with
      | none => simp [hchild] at hmap
      | some z =>
        have hscore : (cs 0).cost p + z = v := by simpa [hchild] using hmap
        obtain ⟨ps, hps, hval⟩ := (ih _ _ hchild).1
        refine ⟨Fin.cons p ps, (hchoices p ps).mpr
          ⟨Nat.le_of_lt_succ (List.mem_range.mp hp), hps⟩, ?_⟩
        simpa [profileCost, Fin.sum_univ_succ, ← hval, tail] using hscore
    · intro p hp
      let ps : Fin n → ℕ := fun i => p i.succ
      have he : Fin.cons (p 0) ps = p := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [ps]
      obtain ⟨h₀, htail⟩ := (hchoices (p 0) ps).mp (he ▸ hp)
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((exists_minCost tail _).mpr ⟨ps, htail⟩)
      have hchild := (ih _ _ hz).2 ps htail
      have hle := hmin ((cs 0).cost (p 0) + z) (List.mem_filterMap.mpr
        ⟨p 0, List.mem_range.mpr (Nat.lt_succ_of_le h₀), by rw [hz]; rfl⟩)
      apply hle.trans
      rw [profileCost, Fin.sum_univ_succ]
      exact add_le_add_right hchild _


section Rectangle

open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.BalancedFillProbe
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime

variable {n : ℕ}

/-- Counts record only the positive signs. The possible threshold values are natural. -/
def requiredCapacity (m g : Fin n → ℕ) (H : ℤ) : ℕ :=
  ((H + ∑ j, (g j : ℤ) * m j + 1) / 2).toNat

def profiles (m g : Fin n → ℕ) (a : Fin n → ℤ) (low : Fin n → ℕ) (j : Fin n) : GapClass :=
  ⟨g j, m j, low j, a j⟩

private theorem count_threshold (m g : Fin n → ℕ) (H : ℤ) (p : Fin n → ℕ) :
    requiredCapacity m g H ≤ ∑ j, g j * p j ↔
      H ≤ classWeights (m := m) (fun j => (g j : ℤ)) p := by
  rw [requiredCapacity, Int.toNat_le, Nat.cast_sum]
  push_cast
  have hw : classWeights (m := m) (fun j => (g j : ℤ)) p =
      2 * (∑ j, (g j : ℤ) * p j) - ∑ j, (g j : ℤ) * m j := by
    unfold classWeights
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hw]
  omega

private theorem profile_minCost_bounds (m g : Fin n → ℕ) (H z : ℤ)
    (a : Fin n → ℤ) (low : Fin n → ℕ)
    (hp : ∃ p, (∀ j, p j ≤ m j) ∧ H ≤ classWeights (m := m) (fun j => (g j : ℤ)) p) :
    (∃ v, minCost (profiles m g a low) (requiredCapacity m g H) = some v ∧ z ≤ v) ↔
      ∀ p : Fin n → ℕ, (∀ j, p j ≤ m j) → H ≤ classWeights (m := m) (fun j => (g j : ℤ)) p →
        z ≤ classCosts (m := m) low a p := by
  let cs := profiles m g a low
  let t := requiredCapacity m g H
  have feasible (p : Fin n → ℕ) :
      feasibleCounts cs t p ↔
        (∀ j, p j ≤ m j) ∧ H ≤ classWeights (m := m) (fun j => (g j : ℤ)) p := by
    exact and_congr_right fun _ => count_threshold m g H p
  have cost (p : Fin n → ℕ) : profileCost cs p = classCosts (m := m) low a p := rfl
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
    ((exists_minCost cs t).mpr (by obtain ⟨p, hp⟩ := hp; exact ⟨p, (feasible p).mpr hp⟩))
  obtain ⟨⟨p, hf, hcost⟩, hmin⟩ := minCost_spec cs t hv
  constructor
  · rintro ⟨v', hv', hle⟩ q hq hw
    have heq : v' = v := Option.some.inj (hv'.symm.trans hv)
    rw [heq] at hle
    rw [← cost]
    exact hle.trans (hmin q ((feasible q).mpr ⟨hq, hw⟩))
  · intro h
    exact ⟨v, hv, hcost ▸ cost p ▸ h p ((feasible p).mp hf).1 ((feasible p).mp hf).2⟩

private theorem all_positive_counts {k : ℕ} {m : Fin n → ℕ} (b : (Σ j, Fin (m j)) ≃ Fin k)
    (w : Fin k → ℤ) (g : Fin n → ℕ)
    (hw : ∀ j i, w (b ⟨j, i⟩) = g j)
    (H : ℤ) (hB : (thresholdSigns w H).Nonempty) :
    H ≤ classWeights (m := m) (fun j => (g j : ℤ)) m := by
  obtain ⟨s, hs⟩ := hB
  obtain ⟨hsign, hcap⟩ := (mem_thresholdSigns w H s).mp hs
  change H ≤ ∑ i, w i * s i at hcap
  refine hcap.trans ?_
  rw [← sum_classes b (fun i => w i * s i)]
  unfold classWeights
  apply Finset.sum_le_sum
  intro j _
  have he : (g j : ℤ) * (2*(m j : ℤ)-m j) =
      ∑ i : Fin (m j), (g j : ℤ) := by simp; ring
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  rw [hw]
  nth_rw 2 [← mul_one (g j : ℤ)]
  exact mul_le_mul_of_nonneg_left (by rcases hsign (b ⟨j,i⟩) with h | h <;> omega) (by positivity)

private theorem count_space {n k : ℕ} (m : Fin n → ℕ)
    (b : (Σ j, Fin (m j)) ≃ Fin k) :
    (∏ j, (m j+1)) ≤ 2^k ∧
      ((∃ j, 2 ≤ m j) → (∏ j, (m j+1)) < 2^k) := by
  have hsum : (∑ j, m j) = k := by
    simpa using Fintype.card_congr b
  have hpow : (∏ j, (2 : ℕ)^(m j)) = 2^k := by rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hle (x : ℕ) : x+1 ≤ 2^x := Nat.lt_two_pow_self
  have hlt {x : ℕ} (hx : 2 ≤ x) : x+1 < 2^x := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
    clear hx
    induction a with
    | zero => decide
    | succ a ih =>
      rw [show 2 + (a+1) = (2+a)+1 by omega, pow_succ]
      omega
  rw [← hpow]
  refine ⟨Finset.prod_le_prod fun j _ => hle (m j), ?_⟩
  rintro ⟨j, hj⟩
  exact Finset.prod_lt_prod₀ (fun _ _ => Nat.succ_pos _) (fun i _ => hle (m i))
    ⟨j, Finset.mem_univ _, hlt hj⟩

/-- For each radius, the maximum of the attained class-count recurrence costs is
the full-grid score. The same costs give the exact whole-source fill inequality. -/
theorem multi_gap_fill {d k : ℕ} {left right : Fin d → ℕ} (e : Fin k ≃ Axis left right)
    (he : Monotone (marginGap left right ∘ e)) (D : ℕ)
    (hA : (signFamily left right D).Nonempty) (hk : (bilateralAxes left right).card ≤ D) :
    ∃ n : ℕ, ∃ m g : Fin n → ℕ, ∃ b : (Σ j, Fin (m j)) ≃ Fin k,
      StrictMono g ∧ (∀ j, 0 < m j) ∧ (∀ j, Monotone fun i : Fin (m j) => b ⟨j, i⟩) ∧
      (∀ j i, marginGap left right (e (b ⟨j, i⟩)) = g j) ∧
      ((∏ j, (m j+1)) ≤ 2^k ∧ ((∃ j, 2 ≤ m j) → (∏ j, (m j+1)) < 2^k)) ∧
      let H := 2 * (D : ℤ) - baseCapacity left right
      ∀ r,
        (∀ z : ℤ, z ≤ gridLevel (signFamily left right D) hA r ↔
          ∃ a low v, GridProfile m r a low ∧
            minCost (profiles m g a low) (requiredCapacity m g H) = some v ∧ z ≤ v) ∧
        (∀ tick, AttainableBy left right (r+1) D tick ↔
          ∀ a low v, GridProfile m r a low →
            minCost (profiles m g a low) (requiredCapacity m g H) = some v →
              (2 : ℤ)*(r+1)*D + v ≤ 2*tick+(bilateralAxes left right).card*(r : ℤ)) := by
  classical
  let w := marginGap left right ∘ e
  let H := 2 * (D : ℤ) - baseCapacity left right
  have hB : (thresholdSigns w H).Nonempty := by
    obtain ⟨s, hs⟩ := hA
    exact ⟨_, alignedSigns_mem e hs⟩
  obtain ⟨q, m, b, gz, hgmono, hm, hb, hg⟩ := group_by_gap w
  let g := fun j => (gz j).toNat
  have gcast (j : Fin q) : (g j : ℤ) = gz j := by
    have hg₀ := hg j (⟨0, hm j⟩ : Fin (m j))
    apply Int.toNat_of_nonneg
    rw [← hg₀]
    exact abs_nonneg _
  have hw (j : Fin q) (i : Fin (m j)) : w (b ⟨j, i⟩) = g j := by rw [gcast, hg]
  have hp : ∃ p, (∀ j, p j ≤ m j) ∧ H ≤ classWeights (m := m) (fun j => (g j : ℤ)) p :=
    ⟨m, fun _ => le_rfl, all_positive_counts b w g hw H hB⟩
  have hg' : StrictMono g := by
    intro i j hij
    exact_mod_cast (show (g i : ℤ) < g j by rw [gcast, gcast]; exact hgmono hij)
  refine ⟨q, m, g, b, hg', hm, hb, hw, count_space m b, fun r => ?_⟩
  have bounds (z : ℤ) : z ≤ gridLevel (signFamily left right D) hA r ↔
      ∃ a low v, GridProfile m r a low ∧
        minCost (profiles m g a low) (requiredCapacity m g H) = some v ∧ z ≤ v := by
    have hgrid := grid_class_bounds e he b (fun j => (g j : ℤ)) (fun i j hij => by
      change (g i : ℤ) < (g j : ℤ)
      exact_mod_cast hg' hij) hm hb hw D r hA hk z
    dsimp at hgrid
    rw [hgrid]
    constructor
    · rintro ⟨a, low, hprofile, hp'⟩
      obtain ⟨v, hv, hz⟩ := (profile_minCost_bounds m g H z a low hp).mpr hp'
      exact ⟨a, low, v, hprofile, hv, hz⟩
    · rintro ⟨a, low, v, hprofile, hv, hz⟩
      exact ⟨a, low, hprofile, (profile_minCost_bounds m g H z a low hp).mp ⟨v, hv, hz⟩⟩
  refine ⟨bounds, fun tick => ?_⟩
  rw [exact_timing_inequality left right D r tick hk hA]
  constructor
  · intro ht a low v hprofile hv
    have hle := (bounds v).mpr ⟨a, low, v, hprofile, hv, le_rfl⟩
    omega
  · intro ht
    obtain ⟨a, low, v, hprofile, hv, hmax⟩ := (bounds _).mp le_rfl
    have h := ht a low v hprofile hv
    omega

end Rectangle

end D5.S3.Combinatorics.Polycubes.MultiGapFill
