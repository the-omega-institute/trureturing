/- GID: D5/S3/Combinatorics/Polycubes/OrderedFillProbe
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/OrderedFillProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonnegative probes ordered by margin gap attain the exact cooperative fill score. -/
import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

set_option autoImplicit false

open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity

namespace D5.S3.Combinatorics.Polycubes.OrderedFillProbe

open Function
open scoped BigOperators

private def centered {r : ℕ} (t : Fin (r+1)) : ℤ := 2*(t.val : ℤ)-r

private def reflected {r : ℕ} (t : Fin (r+1)) : Fin (r+1) :=
  ⟨r-t.val, by omega⟩

private theorem centered_reflected {r : ℕ} (t : Fin (r+1)) :
    centered (reflected t) = -centered t := by
  unfold centered reflected
  rw [Nat.cast_sub (by omega : t.val ≤ r)]
  ring

private def weighted {d : ℕ} (w s : Fin d → ℤ) : ℤ := ∑ i, w i * s i

private theorem weighted_update {d : ℕ} (w s : Fin d → ℤ) (i : Fin d) (v : ℤ) :
    weighted w (update s i v) = weighted w s + w i * (v - s i) := by
  have hu : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
  unfold weighted
  rw [← Finset.sum_erase_add _ _ hu, ← Finset.sum_erase_add _ (fun j => w j * s j) hu]
  have hs : (∑ j ∈ Finset.univ.erase i, w j * update s i v j) =
      ∑ j ∈ Finset.univ.erase i, w j * s j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hs, update_self]
  ring

private theorem probe_update {d r : ℕ} (t : Fin d → Fin (r+1)) (s : Fin d → ℤ)
    (i : Fin d) (v : Fin (r+1)) :
    probeDot (update t i v) s = probeDot t s + s i * (centered v - centered (t i)) := by
  change weighted s (centered ∘ update t i v) =
    weighted s (centered ∘ t) + s i * (centered v - centered (t i))
  rw [Function.comp_update, weighted_update]
  rfl

private def thresholdSigns {d : ℕ} (w : Fin d → ℤ) (D : ℤ) : Finset (Fin d → ℤ) :=
  (Finset.univ.filter fun s : Fin d → Bool =>
    D ≤ weighted w (fun i => if s i then (1 : ℤ) else -1)).image
    (fun s i => if s i then (1 : ℤ) else -1)

private theorem mem_thresholdSigns {d : ℕ} (w : Fin d → ℤ) (D : ℤ) (s : Fin d → ℤ) :
    s ∈ thresholdSigns w D ↔ (∀ i, s i = 1 ∨ s i = -1) ∧ D ≤ weighted w s := by
  classical
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    exact ⟨fun i => by cases h : b i <;> simp [h], (Finset.mem_filter.mp hb).2⟩
  · intro h
    let b (i : Fin d) : Bool := decide (s i = 1)
    have hb : (fun i => if b i then (1 : ℤ) else -1) = s := by
      funext i
      rcases h.1 i with hi | hi <;> simp [b, hi]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb ▸ h.2⟩, hb⟩

private theorem nonneg_reflect {d r : ℕ} (w : Fin d → ℤ) (D : ℤ)
    (hA : (thresholdSigns w D).Nonempty) (t : Fin d → Fin (r+1)) (i : Fin d)
    (hw : 0 ≤ w i) (ht : centered (t i) < 0) :
    probeMin (thresholdSigns w D) hA t ≤
      probeMin (thresholdSigns w D) hA (update t i (reflected (t i))) := by
  classical
  let A := thresholdSigns w D
  let u := update t i (reflected (t i))
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot u)))
  change probeDot u s = probeMin A hA u at he
  rw [← he]
  have hm := (mem_thresholdSigns w D s).mp hs
  have hu := probe_update t s i (reflected (t i))
  rw [centered_reflected] at hu
  rcases hm.1 i with hi | hi
  · refine (probeMin_le_dot A hA t hs).trans ?_
    change probeDot t s ≤ probeDot (update t i (reflected (t i))) s
    rw [hu, hi]
    omega
  · let q := update s i 1
    have hq : q ∈ A := by
      apply (mem_thresholdSigns w D q).2
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst j
          simp [q]
        · simpa [q, update_of_ne hj] using hm.1 j
      · change D ≤ weighted w (update s i 1)
        rw [weighted_update, hi]
        linarith [hm.2]
    have hComm (v : Fin d → ℤ) : probeDot t v = weighted (fun j => centered (t j)) v := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    have hd : probeDot t q = probeDot u s := by
      rw [hComm q]
      change weighted (fun j => centered (t j)) (update s i 1) =
        probeDot (update t i (reflected (t i))) s
      rw [weighted_update, hu, hComm s, hi]
      ring
    exact (probeMin_le_dot A hA t hq).trans_eq hd

private theorem compose_swap_eq_updates {d : ℕ} {α : Type*} (f : Fin d → α) {i j : Fin d}
    (hij : i ≠ j) :
    f ∘ Equiv.swap i j = update (update f i (f j)) j (f i) := by
  funext k
  by_cases hki : k = i
  · subst k
    simp [hij]
  · by_cases hkj : k = j
    · subst k
      simp
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

private theorem weighted_swap {d : ℕ} (w s : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j) :
    weighted w (s ∘ Equiv.swap i j) = weighted w s + (w j-w i)*(s i-s j) := by
  rw [compose_swap_eq_updates _ hij, weighted_update, weighted_update,
    update_of_ne hij.symm]
  ring

private theorem dot_swap {d r : ℕ} (t : Fin d → Fin (r+1)) (s : Fin d → ℤ) (i j : Fin d) :
    probeDot (t ∘ Equiv.swap i j) s = probeDot t (s ∘ Equiv.swap i j) := by
  change (∑ k, s k * centered (t (Equiv.swap i j k))) =
    ∑ k, s (Equiv.swap i j k) * centered (t k)
  apply Fintype.sum_equiv (Equiv.swap i j)
  intro k
  rw [Equiv.swap_apply_self]

private theorem ordered_swap {d r : ℕ} (w : Fin d → ℤ) (D : ℤ)
    (hA : (thresholdSigns w D).Nonempty) (t : Fin d → Fin (r+1)) {i j : Fin d}
    (hij : i ≠ j) (hw : w i ≤ w j) (ht : centered (t j) ≤ centered (t i)) :
    probeMin (thresholdSigns w D) hA t ≤
      probeMin (thresholdSigns w D) hA (t ∘ Equiv.swap i j) := by
  classical
  let A := thresholdSigns w D
  let u := t ∘ Equiv.swap i j
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot u)))
  change probeDot u s = probeMin A hA u at he
  rw [← he, dot_swap]
  have hm := (mem_thresholdSigns w D s).1 hs
  let q := s ∘ Equiv.swap i j
  have hdot : probeDot t q = probeDot t s +
      (centered (t j)-centered (t i))*(s i-s j) := by
    have hComm (v : Fin d → ℤ) : probeDot t v = weighted (fun j => centered (t j)) v := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    rw [hComm q, hComm s, weighted_swap _ _ hij]
  change probeMin A hA t ≤ probeDot t q
  by_cases hsij : s j ≤ s i
  · have hqw : q ∈ A := by
      apply (mem_thresholdSigns w D q).2
      refine ⟨fun k => hm.1 _, ?_⟩
      change D ≤ weighted w (s ∘ Equiv.swap i j)
      rw [weighted_swap w s hij]
      have hprod : 0 ≤ (w j-w i)*(s i-s j) :=
        mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hsij)
      omega
    exact probeMin_le_dot A hA t hqw
  · refine (probeMin_le_dot A hA t hs).trans ?_
    rw [hdot]
    have hprod : 0 ≤ (centered (t j)-centered (t i))*(s i-s j) :=
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) (by omega)
    omega


private def positionScore {d r : ℕ} (t : Fin d → Fin (r+1)) : ℤ :=
  weighted (fun i => (i.val : ℤ) + 1) (fun i => centered (t i))

private theorem exists_ordered_dominating {d r : ℕ} (w : Fin d → ℤ) (D : ℤ)
    (hA : (thresholdSigns w D).Nonempty) (hw : ∀ i, 0 ≤ w i) (hm : Monotone w)
    (t : Fin d → Fin (r+1)) :
    ∃ u : Fin d → Fin (r+1), (∀ i, 0 ≤ centered (u i)) ∧ Monotone (fun i => centered (u i)) ∧
      probeMin (thresholdSigns w D) hA t ≤ probeMin (thresholdSigns w D) hA u := by
  classical
  let A := thresholdSigns w D
  let good : Finset (Fin d → Fin (r+1)) := Finset.univ.filter (fun u => probeMin A hA t ≤ probeMin A hA u)
  have ht : t ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image good positionScore ⟨t, ht⟩
  have huScore := (Finset.mem_filter.mp hu).2
  refine ⟨u, fun i => ?_, fun i j hij => ?_, huScore⟩
  · by_contra! hi
    let v := update u i (reflected (u i))
    have hvScore := huScore.trans (nonneg_reflect w D hA u i (hw i) hi)
    have hv : v ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvScore⟩
    have hgain : positionScore v = positionScore u +
        ((i.val : ℤ) + 1) * (-centered (u i) - centered (u i)) := by
      change weighted _ (centered ∘ update u i (reflected (u i))) = _
      rw [Function.comp_update, weighted_update, centered_reflected]
      rfl
    have hpos : 0 < ((i.val : ℤ) + 1) * (-centered (u i) - centered (u i)) :=
      mul_pos (by positivity) (by omega)
    have hh := hmax v hv
    omega
  · by_contra! hji
    have hlt : i < j := lt_of_le_of_ne hij (by intro he; subst j; exact lt_irrefl _ hji)
    let v := u ∘ Equiv.swap i j
    have hvScore := huScore.trans (ordered_swap w D hA u hlt.ne (hm hij) hji.le)
    have hv : v ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvScore⟩
    have hgain : positionScore v = positionScore u +
        (((j.val : ℤ) + 1) - ((i.val : ℤ) + 1)) * (centered (u i) - centered (u j)) :=
      weighted_swap (fun k => (k.val : ℤ) + 1) (fun k => centered (u k)) hlt.ne
    have hval : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hlt
    have hpos : 0 < (((j.val : ℤ) + 1) - ((i.val : ℤ) + 1)) *
        (centered (u i) - centered (u j)) :=
      mul_pos (by omega) (sub_pos.mpr hji)
    have hh := hmax v hv
    omega


section Rectangle

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity

variable {d k r : ℕ} {left right : Fin d → ℕ}

/-- Absolute coarse margin difference on a bilateral axis. -/
def marginGap (left right : Fin d → ℕ) (i : Axis left right) : ℤ :=
  |(left i.val : ℤ) - right i.val|

private def orientationFactor (i : Axis left right) : ℤ :=
  if left i.val ≤ right i.val then -1 else 1

/-- The centered score coordinate paired with the sign that selects the larger margin.
It is r minus twice the fine index when the right margin is at least the left margin,
and twice the fine index minus r otherwise. -/
def alignedCoordinate (t : Axis left right → Fin (r+1)) (i : Axis left right) : ℤ :=
  orientationFactor i * centered (t i)

private def alignIndex (i : Axis left right) (a : Fin (r+1)) : Fin (r+1) :=
  if left i.val ≤ right i.val then reflected a else a

private theorem alignIndex_twice (i : Axis left right) (a : Fin (r+1)) :
    alignIndex i (alignIndex i a) = a := by
  by_cases h : left i.val ≤ right i.val
  · simp only [alignIndex, h, ite_true]
    apply Fin.ext
    have ha := a.isLt
    change r - (r - a.val) = a.val
    omega
  · simp [alignIndex, h]

private theorem centered_alignIndex (i : Axis left right) (a : Fin (r+1)) :
    centered (alignIndex i a) = orientationFactor i * centered a := by
  by_cases h : left i.val ≤ right i.val <;>
    simp [alignIndex, orientationFactor, h, centered_reflected]

private def alignedSigns (e : Fin k ≃ Axis left right) (s : Axis left right → ℤ) :
    Fin k → ℤ := fun j => orientationFactor (e j) * s (e j)

private def baseCapacity (left right : Fin d → ℕ) : ℤ :=
  ∑ i, if i ∈ bilateralAxes left right then (left i : ℤ) + right i
       else 2 * (max (left i) (right i) : ℕ)

private theorem aligned_capacity (e : Fin k ≃ Axis left right) (σ : Fin d → Bool) :
    2 * ((∑ i, orientedCapacity left right σ i : ℕ) : ℤ) =
      baseCapacity left right +
        weighted (marginGap left right ∘ e) (alignedSigns e (reversedSign left right σ)) := by
  classical
  let term (i : Fin d) : ℤ :=
    ((left i : ℤ) - right i) * (if σ i then -1 else 1)
  have hterm (i : Axis left right) :
      marginGap left right i * (orientationFactor i * reversedSign left right σ i) =
        term i.val := by
    by_cases h : left i.val ≤ right i.val
    · have hc : (left i.val : ℤ) ≤ (right i.val : ℤ) := by exact_mod_cast h
      rw [marginGap, abs_of_nonpos (sub_nonpos.mpr hc)]
      simp [orientationFactor, reversedSign, term, h]
    · have hc : (right i.val : ℤ) ≤ (left i.val : ℤ) := by exact_mod_cast (le_of_not_ge h)
      rw [marginGap, abs_of_nonneg (sub_nonneg.mpr hc)]
      simp [orientationFactor, reversedSign, term, h]
  have hreindex :
      weighted (marginGap left right ∘ e) (alignedSigns e (reversedSign left right σ)) =
        ∑ i : Axis left right, term i.val :=
    Fintype.sum_equiv e _ _ fun j => hterm (e j)
  have hcoe : (∑ i : Axis left right, term i.val) =
      ∑ i ∈ bilateralAxes left right, term i :=
    Finset.sum_coe_sort _ _
  have hfilter : (∑ i ∈ bilateralAxes left right, term i) =
      ∑ i, if i ∈ bilateralAxes left right then term i else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hreindex, hcoe, hfilter, Nat.cast_sum, Finset.mul_sum,
    baseCapacity, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ bilateralAxes left right
  · cases hσ : σ i <;> simp [orientedCapacity, hi, hσ, term] <;> ring
  · simp [orientedCapacity, hi]

private theorem alignedSigns_mem (e : Fin k ≃ Axis left right) {D : ℕ}
    {s : Axis left right → ℤ} (hs : s ∈ signFamily left right D) :
    alignedSigns e s ∈ thresholdSigns (marginGap left right ∘ e)
      (2 * (D : ℤ) - baseCapacity left right) := by
  obtain ⟨σ, hσ, rfl⟩ := mem_signFamily.mp hs
  apply (mem_thresholdSigns _ _ _).2
  refine ⟨fun i => ?_, ?_⟩
  · unfold alignedSigns orientationFactor reversedSign
    split <;> split <;> decide
  · have hc := aligned_capacity e σ
    have hD : (D : ℤ) ≤ ((∑ i, orientedCapacity left right σ i : ℕ) : ℤ) := by
      exact_mod_cast hσ
    omega

private theorem exists_originalSign (e : Fin k ≃ Axis left right) {D : ℕ}
    {s : Fin k → ℤ} (hs : s ∈ thresholdSigns (marginGap left right ∘ e)
      (2 * (D : ℤ) - baseCapacity left right)) :
    ∃ q ∈ signFamily left right D, alignedSigns e q = s := by
  classical
  have hm := (mem_thresholdSigns _ _ _).1 hs
  let σ (i : Fin d) : Bool :=
    if hi : i ∈ bilateralAxes left right then
      decide (orientationFactor (⟨i, hi⟩ : Axis left right) * s (e.symm ⟨i, hi⟩) = -1)
    else false
  have he : alignedSigns e (reversedSign left right σ) = s := by
    funext i
    have hi := (e i).property
    have hi' : (⟨(e i).val, hi⟩ : Axis left right) = e i := Subtype.eta _ _
    simp only [alignedSigns, reversedSign, σ, hi, dite_true, hi', Equiv.symm_apply_apply]
    by_cases horder : left (e i).val ≤ right (e i).val <;>
      rcases hm.1 i with h | h <;> simp [orientationFactor, horder, h]
  refine ⟨reversedSign left right σ, mem_signFamily.mpr ⟨σ, ?_, rfl⟩, he⟩
  have hc := aligned_capacity e σ
  rw [he] at hc
  have hD : (D : ℤ) ≤ ((∑ i, orientedCapacity left right σ i : ℕ) : ℤ) := by
    omega
  exact_mod_cast hD

private def alignProbe (e : Fin k ≃ Axis left right)
    (t : Axis left right → Fin (r+1)) : Fin k → Fin (r+1) :=
  fun j => alignIndex (e j) (t (e j))

private theorem dot_aligned (e : Fin k ≃ Axis left right)
    (t : Axis left right → Fin (r+1)) (s : Axis left right → ℤ) :
    probeDot (alignProbe e t) (alignedSigns e s) = probeDot t s := by
  apply Fintype.sum_equiv e
  intro j
  change (orientationFactor (e j) * s (e j)) *
    centered (alignIndex (e j) (t (e j))) = s (e j) * centered (t (e j))
  rw [centered_alignIndex]
  unfold orientationFactor
  split <;> ring

private theorem min_aligned (e : Fin k ≃ Axis left right) (D : ℕ)
    (hA : (signFamily left right D).Nonempty)
    (hB : (thresholdSigns (marginGap left right ∘ e) (2 * (D : ℤ) - baseCapacity left right)).Nonempty)
    (t : Axis left right → Fin (r+1)) :
    probeMin (signFamily left right D) hA t = probeMin _ hB (alignProbe e t) := by
  have he : (signFamily left right D).image (probeDot t) =
      (thresholdSigns (marginGap left right ∘ e) (2 * (D : ℤ) - baseCapacity left right)).image
        (probeDot (alignProbe e t)) := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨alignedSigns e s, alignedSigns_mem e hs, dot_aligned e t s⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨q, hq, rfl⟩ := exists_originalSign e hs
      exact ⟨q, hq, (dot_aligned e t q).symm⟩
  have hmin (X Y : Finset ℤ) (hX : X.Nonempty) (hY : Y.Nonempty) (h : X = Y) :
      X.min' hX = Y.min' hY := by subst Y; rfl
  exact hmin _ _ _ _ he

/-- Any fixed ordering of the bilateral axes by increasing margin gap admits an
optimal parity-grid probe with nonnegative, nondecreasing oriented coordinates. -/
theorem ordered_fill_probe (e : Fin k ≃ Axis left right)
    (he : Monotone (marginGap left right ∘ e)) (D r : ℕ)
    (hA : (signFamily left right D).Nonempty) (hk : (bilateralAxes left right).card ≤ D) :
    ∃ t : Axis left right → Fin (r+1),
      (∀ i, 0 ≤ alignedCoordinate t i) ∧ Monotone (alignedCoordinate t ∘ e) ∧
      probeMin (signFamily left right D) hA t = gridLevel (signFamily left right D) hA r ∧
      ∀ n, AttainableBy left right (r+1) D n ↔
        (2 : ℤ)*(r+1)*D + probeMin (signFamily left right D) hA t ≤
          2*n+(bilateralAxes left right).card*(r : ℤ) := by
  classical
  let A := signFamily left right D
  let B := thresholdSigns (marginGap left right ∘ e) (2 * (D : ℤ) - baseCapacity left right)
  have hB : B.Nonempty := by
    obtain ⟨s, hs⟩ := hA
    exact ⟨alignedSigns e s, alignedSigns_mem e hs⟩
  obtain ⟨t, _, hmax⟩ := Finset.mem_image.mp
    (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := r))))
  change probeMin A hA t = gridLevel A hA r at hmax
  obtain ⟨u, hu, hmono, hscore⟩ :=
    exists_ordered_dominating _ _ hB (fun i => abs_nonneg _) he (alignProbe e t)
  let v : Axis left right → Fin (r+1) := fun i => alignIndex i (u (e.symm i))
  have hv : alignProbe e v = u := by
    funext i
    simp [alignProbe, v, alignIndex_twice]
  have hcoord (i : Fin k) : alignedCoordinate v (e i) = centered (u i) := by
    rw [← congrFun hv i]
    exact (centered_alignIndex (e i) (v (e i))).symm
  have hvScore : probeMin A hA v = gridLevel A hA r := by
    refine le_antisymm ?_ ?_
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    rw [← hmax, min_aligned e D hA hB t, min_aligned e D hA hB v, hv]
    exact hscore
  refine ⟨v, fun i => ?_, fun i j hij => ?_, hvScore, fun n => ?_⟩
  · rw [← e.apply_symm_apply i, hcoord]
    exact hu _
  · simp only [Function.comp_apply, hcoord]
    exact hmono hij
  · rw [hvScore]
    exact exact_timing_inequality left right D r n hk hA

#print axioms ordered_fill_probe

end Rectangle

end D5.S3.Combinatorics.Polycubes.OrderedFillProbe
