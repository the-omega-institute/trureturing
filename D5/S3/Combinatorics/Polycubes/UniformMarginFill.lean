/- GID: D5/S3/Combinatorics/Polycubes/UniformMarginFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/UniformMarginFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform margin gaps give the exact parity score, first tick and affine shifts. -/
import D5.S3.Combinatorics.Polycubes.BalancedFillProbe
import Mathlib.Order.Interval.Finset.Fin

open scoped BigOperators
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.BalancedFillProbe (align_unalign unalign)
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.UniformMarginFill

private def positiveCount {k : ℕ} (s : Fin k → ℤ) : ℕ :=
  (Finset.univ.filter fun i => s i = 1).card

private theorem sum_sign {k : ℕ} (s : Fin k → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∑ i, s i) = 2 * (positiveCount s : ℤ) - k := by
  have split := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => s i = 1)
  rw [Finset.card_univ, Fintype.card_fin] at split
  have h : (∑ i, s i) = ∑ i, if s i = 1 then (1 : ℤ) else -1 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases hs i with hi | hi <;> simp [hi]
  rw [h, Finset.sum_ite]
  simp [positiveCount, Finset.sum_const]
  omega

private def prefixDirection {k : ℕ} (q : ℕ) (i : Fin k) : ℤ :=
  if i.val < q then 1 else -1

private theorem prefix_sign {k : ℕ} (q : ℕ) (i : Fin k) :
    prefixDirection q i = 1 ∨ prefixDirection q i = -1 := by
  unfold prefixDirection
  split <;> simp

private theorem prefix_count {k q : ℕ} (hq : q ≤ k) : positiveCount (@prefixDirection k q) = q := by
  by_cases hlt : q < k
  · let bound : Fin k := ⟨q, hlt⟩
    have hset : (Finset.univ.filter fun i => prefixDirection q i = 1) = Finset.Iio bound := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      change prefixDirection q i = 1 ↔ i.val < q
      by_cases hi : i.val < q <;> simp [prefixDirection, hi]
    rw [positiveCount, hset, Fin.card_Iio]
  · have he : ∀ i : Fin k, i.val < q := fun i => by have := i.isLt; omega
    simp [positiveCount, prefixDirection, he, show k = q by omega]

private theorem prefix_upper {k q : ℕ} (hq : q ≤ k) (z : Fin k → ℤ)
    (hz : Monotone z) {p r : ℤ} (hpr : p ≤ r)
    (hbox : ∀ i, p ≤ z i ∧ z i ≤ r) :
    let c : ℤ := 2 * (q : ℤ) - k
    (∑ i, prefixDirection q i * z i) ≤ if 0 ≤ c then c*r else c*p := by
  let m := if h : q < k then z ⟨q,h⟩ else r
  have hm : p ≤ m ∧ m ≤ r := by
    unfold m
    split
    · exact hbox _
    · exact ⟨hpr, le_rfl⟩
  have hterm (i : Fin k) : prefixDirection q i * z i ≤ prefixDirection q i * m := by
    by_cases hi : i.val < q
    · simp [prefixDirection, hi]
      unfold m
      split
      · exact hz (by exact le_of_lt hi)
      · exact (hbox i).2
    · simp [prefixDirection, hi]
      unfold m
      split
      · exact hz (by exact le_of_not_gt hi)
      · have h := i.isLt
        omega
  dsimp
  calc
    (∑ i, prefixDirection q i * z i) ≤ ∑ i, prefixDirection q i * m := Finset.sum_le_sum fun i _ => hterm i
    _ = (2 * (q : ℤ) - k) * m := by
      rw [← Finset.sum_mul, sum_sign _ (prefix_sign q), prefix_count hq]
    _ ≤ _ := by
      split
      · exact mul_le_mul_of_nonneg_left hm.2 ‹_›
      · exact mul_le_mul_of_nonpos_left hm.1 (le_of_not_ge ‹_›)

private theorem threshold_count {k : ℕ} (g H : ℤ) (s : Fin k → ℤ) :
    s ∈ thresholdSigns (fun _ => g) H ↔
      (∀ i, s i = 1 ∨ s i = -1) ∧ H ≤ g * (2 * (positiveCount s : ℤ) - k) := by
  rw [mem_thresholdSigns]
  change (_ ∧ H ≤ ∑ i, g * s i) ↔ _
  rw [← Finset.mul_sum]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨hs, by simpa only [sum_sign s hs] using h⟩
  · rintro ⟨hs, h⟩
    refine ⟨hs, ?_⟩
    rwa [sum_sign s hs]

private theorem constant_lower {k r q : ℕ} (A : Finset (Fin k → ℤ)) (hA : A.Nonempty)
    (hsigns : ∀ s ∈ A, ∀ i, s i = 1 ∨ s i = -1)
    (hcount : ∀ s ∈ A, q ≤ positiveCount s) :
    let c : ℤ := 2 * (q : ℤ) - k
    (if 0 ≤ c then c*r else c*(r%2 : ℕ)) ≤ gridLevel A hA r := by
  classical
  let c : ℤ := 2 * (q : ℤ) - k
  let a : Fin (r+1) :=
    if 0 ≤ c then ⟨r, Nat.lt_succ_self _⟩ else ⟨(r+1)/2, by omega⟩
  let t : Fin k → Fin (r+1) := fun _ => a
  have ha : centered a = if 0 ≤ c then (r : ℤ) else (r%2 : ℕ) := by
    dsimp [a]
    split_ifs with hc
    · change 2*(r : ℤ) - r = r
      ring
    · change 2*(((r+1)/2 : ℕ) : ℤ) - r = ((r%2 : ℕ) : ℤ)
      omega
  rcases Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot t))) with ⟨s, hs, hscore⟩
  change probeDot t s = probeMin A hA t at hscore
  have hdot : probeDot t s = (2 * (positiveCount s : ℤ) - k) * centered a := by
    change (∑ i, s i * centered a) = _
    rw [← Finset.sum_mul, sum_sign s (hsigns s hs)]
  have hle : probeMin A hA t ≤ gridLevel A hA r := by
    exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
  refine le_trans ?_ hle
  rw [← hscore, hdot, ha]
  change (if 0 ≤ c then c * r else c * ((r%2 : ℕ) : ℤ)) ≤ _
  have hcount' : c ≤ 2 * (positiveCount s : ℤ) - k := by have hh := hcount s hs; dsimp [c]; omega
  split_ifs <;> exact mul_le_mul_of_nonneg_right hcount' (by positivity)

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate

private theorem uniform_score {d k : ℕ} {left right : Fin d → ℕ} (e : Fin k ≃ Axis left right)
    (D : ℕ) (g : ℤ) (hg : ∀ i, marginGap left right (e i) = g)
    (hA : (signFamily left right D).Nonempty) (hkD : (bilateralAxes left right).card ≤ D) :
    let H := 2*(D : ℤ)-baseCapacity left right
    ∃ q ≤ k, H ≤ g*(2*(q : ℤ)-k) ∧
      (∀ j ≤ k, H ≤ g*(2*(j : ℤ)-k) → q ≤ j) ∧
      ∀ r : ℕ, gridLevel (signFamily left right D) hA r =
        let c : ℤ := 2*(q : ℤ)-k
        if 0 ≤ c then c*r else c*(r%2 : ℕ) := by
  classical
  let w := marginGap left right ∘ e
  let H := 2*(D : ℤ)-baseCapacity left right
  let B := thresholdSigns w H
  have hw : w = fun _ => g := funext hg
  have hB : B.Nonempty := by
    obtain ⟨s,hs⟩ := hA
    exact ⟨_, alignedSigns_mem e hs⟩
  obtain ⟨s,hs,hmin⟩ := Finset.exists_min_image B positiveCount hB
  have hsThreshold := (threshold_count g H s).mp (by simpa only [B, hw] using hs)
  let q := positiveCount s
  have hq : q ≤ k := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin k))) (fun i => s i = 1)
    simpa [q, positiveCount] using h
  have prefix_feasible (j : ℕ) (hj : j ≤ k) (hcap : H ≤ g*(2*(j : ℤ)-k)) :
      prefixDirection j ∈ B := by
    change prefixDirection j ∈ thresholdSigns w H
    rw [hw, threshold_count, prefix_count hj]
    exact ⟨prefix_sign j, hcap⟩
  have he : Monotone w := by rw [hw]; exact monotone_const
  refine ⟨q, hq, hsThreshold.2, ?_, fun r => le_antisymm ?_ ?_⟩
  · intro j hj hcap
    simpa only [prefix_count hj] using hmin _ (prefix_feasible j hj hcap)
  · have hprefix := prefix_feasible q hq hsThreshold.2
    obtain ⟨t,hpos,hmono,hmax,_⟩ := ordered_fill_probe e he D r hA hkD
    let z := centered ∘ alignProbe e t
    have hcoord (i : Fin k) : z i = alignedCoordinate t (e i) :=
      centered_alignIndex (e i) (t (e i))
    have hz : Monotone z := by
      intro i j hij
      rw [hcoord,hcoord]
      exact hmono hij
    have hbox (i : Fin k) : ((r%2 : ℕ) : ℤ) ≤ z i ∧ z i ≤ r := by
      have hnonneg : 0 ≤ z i := (hcoord i).symm ▸ hpos (e i)
      have ht := (alignProbe e t i).isLt
      change 0 ≤ 2*((alignProbe e t i).val : ℤ)-r at hnonneg
      change _ ≤ 2*((alignProbe e t i).val : ℤ)-r ∧ 2*((alignProbe e t i).val : ℤ)-r ≤ _
      omega
    have hpr : ((r%2 : ℕ) : ℤ) ≤ (r : ℤ) := by omega
    rw [← hmax, min_aligned e D hA hB t]
    refine (probeMin_le_dot B hB (alignProbe e t) hprefix).trans ?_
    exact prefix_upper hq z hz hpr hbox
  · have hgrid : gridLevel B hB r ≤ gridLevel (signFamily left right D) hA r := by
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp
        (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin B hB (r := r))))
      change probeMin B hB u = gridLevel B hB r at hu
      let v := unalign e u
      have hv : alignProbe e v = u := align_unalign e u
      rw [← hu, ← hv, ← min_aligned e D hA hB v]
      exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    exact (constant_lower B hB (fun a ha => ((mem_thresholdSigns w H a).mp ha).1) hmin).trans hgrid

/-- The threshold in ticks at width `r + 1`, written with nonnegative increments. -/
def leastTick (D k q r : ℕ) : ℕ :=
  (if k ≤ 2*q then (D-k+q)*r else (2*D-k)*(r/2) + (D-k+q)*(r%2)) + D

private theorem tick_threshold {D k q r n : ℕ} (hk : k ≤ D) :
    let c : ℤ := 2*(q : ℤ)-k
    2*(r+1)*(D : ℤ) + (if 0 ≤ c then c*r else c*(r%2 : ℕ)) ≤ 2*n+k*(r : ℤ) ↔
      leastTick D k q r ≤ n := by
  dsimp
  unfold leastTick
  have h1 : ((D-k+q : ℕ) : ℤ) = D-k+q := by
    push_cast [Nat.cast_sub hk]
    rfl
  have h2 : ((2*D-k : ℕ) : ℤ) = 2*(D : ℤ)-k := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hr : (r : ℤ) = 2*((r/2 : ℕ) : ℤ) + ((r%2 : ℕ) : ℤ) := by omega
  by_cases hc : k ≤ 2*q
  · have hc' : (0 : ℤ) ≤ 2*(q : ℤ)-k := by omega
    rw [ite_eq_left hc', ite_eq_left hc, ← Int.ofNat_le]
    push_cast [h1]
    constructor <;> intro h <;> linarith only [h]
  · have hc' : ¬ (0 : ℤ) ≤ 2*(q : ℤ)-k := by omega
    rw [ite_eq_right hc', ite_eq_right hc, ← Int.ofNat_le]
    push_cast only [Nat.cast_add, Nat.cast_mul, h1, h2]
    set u : ℤ := ((r/2 : ℕ) : ℤ)
    set parity : ℤ := ((r%2 : ℕ) : ℤ)
    have hparity : (r : ℤ) % 2 = parity := by omega
    rw [hparity, hr]
    constructor <;> intro h <;> linarith only [h]

private theorem tick_affine {D k q s g : ℕ} (hk : k ≤ D) (B : ℕ) :
    (∀ r ≥ B, leastTick D k q (r+s) = leastTick D k q r + g) ↔
      if k ≤ 2*q then g = (D-k+q)*s else
        s%2 = 0 ∧ g = (2*D-k)*(s/2) := by
  let A := D-k+q
  let C := 2*D-k
  have hlin (r : ℕ) (hc : k ≤ 2*q) : leastTick D k q r = A*r+D := by simp [leastTick, hc, A]
  have halt (r : ℕ) (hc : ¬ k ≤ 2*q) : leastTick D k q r = C*(r/2)+A*(r%2)+D := by
    simp [leastTick, hc, A, C]
  by_cases hc : k ≤ 2*q
  · rw [ite_eq_left hc]
    change _ ↔ g = A*s
    constructor
    · intro h
      have hh := h B le_rfl
      rw [hlin _ hc, hlin _ hc, Nat.mul_add] at hh
      omega
    · rintro rfl r _
      rw [hlin _ hc, hlin _ hc, Nat.mul_add]
      omega
  · rw [ite_eq_right hc]
    have heven (r : ℕ) (he : s%2 = 0) :
        leastTick D k q (r+s) = leastTick D k q r + C*(s/2) := by
      have hd : (r+s)/2 = r/2+s/2 := by omega
      have hm : (r+s)%2 = r%2 := by omega
      rw [halt _ hc, halt _ hc, hd, hm, Nat.mul_add]
      omega
    constructor
    · intro h
      have hsEven : s%2 = 0 := by
        by_contra hne
        have he := h (2*B) (by omega)
        have ho := h (2*B+1) (by omega)
        have hse : (2*B+s)/2 = B+s/2 := by omega
        have hso : (2*B+1+s)/2 = B+s/2+1 := by omega
        have hme : (2*B+s)%2 = 1 := by omega
        have hmo : (2*B+1+s)%2 = 0 := by omega
        have hbe : (2*B)/2 = B := by omega
        have hbo : (2*B+1)/2 = B := by omega
        have hbe' : (2*B)%2 = 0 := by omega
        have hbo' : (2*B+1)%2 = 1 := by omega
        rw [halt _ hc, halt _ hc, hse, hme, hbe, hbe'] at he
        rw [halt _ hc, halt _ hc, hso, hmo, hbo, hbo'] at ho
        simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at he ho
        have hgap : 2*A < C := by dsimp [A,C]; omega
        omega
      refine ⟨hsEven, ?_⟩
      have hh := h B le_rfl
      rw [heven B hsEven] at hh
      exact (Nat.add_left_cancel hh).symm
    · rintro ⟨hpar, rfl⟩ r _
      exact heven r hpar

/-- One common absolute margin gap reduces the exact grid score to the least positive
sign count. The count is the least integer from zero through k that meets the scalar capacity
threshold. The least ticks have either a constant increment or a
two-step increment from the first width. -/
theorem uniform_margin_profile {d k : ℕ} {left right : Fin d → ℕ} (e : Fin k ≃ Axis left right)
    (D : ℕ) (g : ℤ) (hg : ∀ i, marginGap left right (e i) = g)
    (hA : (signFamily left right D).Nonempty) (hkD : (bilateralAxes left right).card ≤ D) :
    let H := 2*(D : ℤ)-baseCapacity left right
    ∃ q ≤ k, H ≤ g*(2*(q : ℤ)-k) ∧
      (∀ j ≤ k, H ≤ g*(2*(j : ℤ)-k) → q ≤ j) ∧
      let c : ℤ := 2*(q : ℤ)-k
      (∀ r : ℕ, gridLevel (signFamily left right D) hA r =
        if 0 ≤ c then c*r else c*(r%2 : ℕ)) ∧
      (∀ r n : ℕ, AttainableBy left right (r+1) D n ↔ leastTick D k q r ≤ n) ∧
      ∀ shift onset gain : ℕ,
        (∀ r ≥ onset, leastTick D k q (r+shift) = leastTick D k q r + gain) ↔
          if k ≤ 2*q then gain = (D-k+q)*shift else
            shift%2 = 0 ∧ gain = (2*D-k)*(shift/2) := by
  obtain ⟨q, hq, hcap, hmin, hscore⟩ := uniform_score e D g hg hA hkD
  have hcard : (bilateralAxes left right).card = k := by
    simpa using (Fintype.card_congr e).symm
  have hk : k ≤ D := hcard ▸ hkD
  refine ⟨q, hq, hcap, hmin, hscore, ?_, fun _ onset _ => tick_affine hk onset⟩
  intro r n
  rw [exact_timing_inequality left right D r n hkD hA, hcard, hscore r]
  exact tick_threshold hk

#print axioms uniform_margin_profile

end D5.S3.Combinatorics.Polycubes.UniformMarginFill
