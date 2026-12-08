/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/Trials
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/Trials
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Constant words recur at arbitrarily late adapted visits of the labelled row law. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.RowLaw
import D5.S3.Quantum.AURICOmega.LabelledQubit.RepeatedRow
import Mathlib.Probability.Martingale.BorelCantelli

namespace D5.S3.Quantum.AURICOmega.LabelledQubit

open MeasureTheory Filter Set
open scoped Topology ProbabilityTheory

noncomputable section

private abbrev Paths := ℕ → Row

private def trialPrefix (n : ℕ) (rows : Paths) : Fin n → Row := fun k ↦ rows k

private theorem measurable_prefix (n : ℕ) : Measurable (trialPrefix n) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private abbrev prefixSpace (n : ℕ) : MeasurableSpace Paths :=
  MeasurableSpace.comap (trialPrefix n) inferInstance

private theorem prefixSpace_mono : Monotone prefixSpace := by
  intro a b hab
  let cut : (Fin b → Row) → (Fin a → Row) := fun v i ↦ v (Fin.castLE hab i)
  exact MeasurableSpace.comap_le_comap_of_eq_comp cut
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hab i)) rfl

private def cylinder (rows : Paths) (n : ℕ) : Set Paths :=
  {ω | ∀ k : Fin n, ω k = rows k}

private theorem measurableSet_cylinder (rows : Paths) (n : ℕ) :
    MeasurableSet[prefixSpace n] (cylinder rows n) :=
  ⟨{trialPrefix n rows}, measurableSet_singleton _, by
    ext ω
    exact ⟨fun h k ↦ congrFun (Set.mem_singleton_iff.mp h) k,
      fun h ↦ Set.mem_singleton_iff.mpr (funext h)⟩⟩

private theorem weight_lower (a b : Row) : (1 / 4 : ℝ) ≤ rowWeight a b := by
  unfold rowWeight
  split <;> norm_num

private theorem cylinder_pos (initial : Row) (rows : Paths) (n : ℕ) :
    0 < (rowLaw initial).real (cylinder rows n) := by
  rw [cylinder, rowLaw_prefix]
  exact Finset.prod_pos fun k _ ↦ (by norm_num : (0 : ℝ) < 1 / 4).trans_le (weight_lower _ _)

/-- A cylinder can be extended by a constant word with a uniform positive fraction
of its mass. -/
private theorem cylinder_word_lower (initial : Row) (rows : Paths) (j : Row) (n m : ℕ) :
    (1 / 4 : ℝ)^m * (rowLaw initial).real (cylinder rows n) ≤
      (rowLaw initial).real (cylinder rows n ∩ {ω | ∀ k : Fin m, ω (n + k) = j}) := by
  let word : Paths := fun k ↦ if k < n then rows k else j
  have hc : cylinder rows n = cylinder word n := by
    ext ω
    simp [cylinder, word]
  have he : cylinder rows n ∩ {ω | ∀ k : Fin m, ω (n + k) = j} =
      cylinder word (n + m) := by
    ext ω
    constructor
    · rintro ⟨hp, hw⟩ k
      by_cases hk : (k : ℕ) < n
      · simpa [word, hk] using hp ⟨k, hk⟩
      · have hl : (k : ℕ) - n < m := by have := k.isLt; omega
        have hs := hw ⟨(k : ℕ) - n, hl⟩
        rw [Nat.add_sub_of_le (Nat.le_of_not_gt hk)] at hs
        simpa [word, hk] using hs
    · intro h
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · simpa [word, k.isLt] using h (Fin.castLE (Nat.le_add_right n m) k)
      · have hk : ¬ n + (k : ℕ) < n := by omega
        simpa [word, hk] using h ⟨n + k, Nat.add_lt_add_left k.isLt n⟩
  rw [he, hc, cylinder, cylinder, rowLaw_prefix, rowLaw_prefix, Finset.prod_range_add, mul_comm]
  apply mul_le_mul_of_nonneg_left _
  · simpa only [cylinder, rowLaw_prefix] using (cylinder_pos initial word n).le
  · simpa using (Finset.prod_le_prod₀ (f := fun _ ↦ (1 / 4 : ℝ))
      (g := fun k ↦ rowWeight (rowBefore initial word (n + k)) (word (n + k)))
      (s := Finset.range m) (fun _ _ ↦ by norm_num) (fun _ _ ↦ weight_lower _ _))

private def success (visit : ∀ n, Set (Fin n → Row))
    (select : ∀ n, (Fin n → Row) → Row) (n m : ℕ) : Set Paths :=
  {ω | trialPrefix n ω ∈ visit n ∧ ∀ k : Fin m, ω (n + k) = select n (trialPrefix n ω)}

private theorem measurableSet_success (visit : ∀ n, Set (Fin n → Row))
    (select : ∀ n, (Fin n → Row) → Row) (n m : ℕ) :
    MeasurableSet[prefixSpace (n + m)] (success visit select n m) :=
  ⟨{p | (fun i ↦ p (Fin.castLE (Nat.le_add_right n m) i)) ∈ visit n ∧
      ∀ k : Fin m, p ⟨n + k, Nat.add_lt_add_left k.isLt n⟩ =
        select n (fun i ↦ p (Fin.castLE (Nat.le_add_right n m) i))},
    MeasurableSet.of_discrete, rfl⟩

/-- Conditional expectation is constant on each finite prefix cylinder,
whose positive mass lets us divide the testing identity by that mass. -/
private theorem condExp_success_lower (initial : Row) (visit : ∀ n, Set (Fin n → Row))
    (select : ∀ n, (Fin n → Row) → Row) (n m : ℕ) (rows : Paths) :
    (trialPrefix n ⁻¹' visit n).indicator (fun _ ↦ (1 / 4 : ℝ)^m) rows ≤
      ((rowLaw initial)[(success visit select n m).indicator (1 : Paths → ℝ) | prefixSpace n])
        rows := by
  let μ := rowLaw initial
  let f := (success visit select n m).indicator (1 : Paths → ℝ)
  let e := μ[f | prefixSpace n]
  let C := cylinder rows n
  have hm : prefixSpace n ≤ (inferInstance : MeasurableSpace Paths) :=
    (measurable_prefix n).comap_le
  have hs : MeasurableSet (success visit select n m) :=
    (measurable_prefix (n + m)).comap_le _ (measurableSet_success visit select n m)
  have hC : MeasurableSet[prefixSpace n] C := measurableSet_cylinder rows n
  have he : MeasurableSet[prefixSpace n] (e ⁻¹' {e rows}) :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton _)
  obtain ⟨s, _, hpre⟩ := MeasurableSpace.measurableSet_comap.mp he
  have hconst : EqOn e (fun _ ↦ e rows) C := by
    intro ω hω
    have hp : trialPrefix n ω = trialPrefix n rows := funext hω
    have hmem : rows ∈ s.preimage (trialPrefix n) := by rw [hpre]; simp
    have hw : ω ∈ s.preimage (trialPrefix n) := by
      change trialPrefix n ω ∈ s
      rw [hp]
      exact hmem
    rw [hpre] at hw
    exact Set.mem_singleton_iff.mp hw
  have htest : μ.real C * e rows = μ.real (C ∩ success visit select n m) := by
    calc
      _ = ∫ ω in C, e ω ∂μ := by
        rw [setIntegral_congr_fun (hm _ hC) hconst, setIntegral_const, smul_eq_mul]
      _ = ∫ ω in C, f ω ∂μ :=
        setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hs) hC
      _ = _ := by
        dsimp only [f]
        rw [setIntegral_indicator hs]
        change (∫ _ in C ∩ success visit select n m, (1 : ℝ) ∂μ) = _
        rw [setIntegral_const, smul_eq_mul, mul_one]
  change _ ≤ e rows
  apply (mul_le_mul_iff_of_pos_left (cylinder_pos initial rows n)).mp
  rw [htest]
  by_cases hv : trialPrefix n rows ∈ visit n
  · have hset : C ∩ success visit select n m =
        C ∩ {ω | ∀ k : Fin m, ω (n + k) = select n (trialPrefix n rows)} := by
      ext ω
      constructor
      · rintro ⟨hω, _, hw⟩
        exact ⟨hω, by rwa [show trialPrefix n ω = trialPrefix n rows from funext hω] at hw⟩
      · rintro ⟨hω, hw⟩
        refine ⟨hω, ?_⟩
        change trialPrefix n ω ∈ visit n ∧ _
        rw [show trialPrefix n ω = trialPrefix n rows from funext hω]
        exact ⟨hv, hw⟩
    rw [hset, Set.indicator_of_mem (show rows ∈ trialPrefix n ⁻¹' visit n from hv), mul_comm]
    exact cylinder_word_lower initial rows _ n m
  · rw [Set.indicator_of_notMem (show rows ∉ trialPrefix n ⁻¹' visit n from hv), mul_zero]
    exact measureReal_nonneg

private theorem ae_success_on_blocks (initial : Row) (visit : ∀ n, Set (Fin n → Row))
    (select : ∀ n, (Fin n → Row) → Row) (m r : ℕ) :
    ∀ᵐ rows ∂rowLaw initial,
      (∃ᶠ k in atTop, trialPrefix (r + m * k) rows ∈ visit (r + m * k)) →
      ∃ᶠ k in atTop, rows ∈ success visit select (r + m * k) m := by
  let time := fun k ↦ r + m * k
  have ht (k : ℕ) : time (k + 1) = time k + m := by simp [time, Nat.mul_succ, Nat.add_assoc]
  let μ := rowLaw initial
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Paths) :=
    ⟨fun k ↦ prefixSpace (time k),
      fun _ _ h ↦ prefixSpace_mono (Nat.add_le_add_left (Nat.mul_le_mul_left m h) r),
      fun k ↦ (measurable_prefix (time k)).comap_le⟩
  let s : ℕ → Set Paths
    | 0 => ∅
    | k + 1 => success visit select (time k) m
  have hs (k : ℕ) : MeasurableSet[ℱ k] (s k) := by
    cases k with
    | zero => exact @MeasurableSet.empty _ (ℱ 0)
    | succ k =>
      change MeasurableSet[prefixSpace (time (k + 1))] (success visit select (time k) m)
      rw [ht]
      exact measurableSet_success visit select (time k) m
  let v : ℕ → Set Paths := fun k ↦ trialPrefix (time k) ⁻¹' visit (time k)
  let p : ℝ := (1 / 4)^m
  have hp : 0 < p := by dsimp [p]; positivity
  filter_upwards [ae_mem_limsup_atTop_iff (ℱ := ℱ) μ hs] with rows hbc hv
  have hv' : rows ∈ limsup v atTop := mem_limsup_iff_frequently_mem.mpr hv
  rw [Set.limsup_eq_tendsto_sum_indicator_atTop hp v] at hv'
  have hdiv : Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      (μ[(s (k + 1)).indicator (1 : Paths → ℝ) | ℱ k]) rows) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Finset.sum_le_sum fun k _ ↦
      condExp_success_lower initial visit select (time k) m rows) hv'
  have hsucc := hbc.mpr hdiv
  rw [← limsup_nat_add s 1] at hsucc
  exact mem_limsup_iff_frequently_mem.mp hsucc

/-- For each prescribed length, almost every row path with arbitrarily late
visits has arbitrarily late visits followed by a constant word of the selected
row. The visit decision and row selection see only the prefix before the word. -/
theorem ae_constant_words_on_visits (initial : Row) (visit : ∀ n, Set (Fin n → Row))
    (select : ∀ n, (Fin n → Row) → Row) (m : ℕ) :
    ∀ᵐ rows ∂rowLaw initial,
      (∃ᶠ n in atTop, (fun k : Fin n ↦ rows k) ∈ visit n) →
      ∃ᶠ n in atTop, (fun k : Fin n ↦ rows k) ∈ visit n ∧
        ∀ k : Fin m, rows (n + k) = select n (fun i : Fin n ↦ rows i) := by
  cases m with
  | zero =>
    exact ae_of_all _ fun rows h ↦ h.mono fun n hn ↦ ⟨hn, fun k ↦ k.elim0⟩
  | succ m =>
    -- Each residue class gives a disjoint sequence of word windows.
    let d := m + 1
    have hd : 0 < d := Nat.succ_pos _
    have hb : ∀ᵐ rows ∂rowLaw initial, ∀ r : Fin d,
        (∃ᶠ k in atTop, trialPrefix (r.val + d * k) rows ∈ visit (r.val + d * k)) →
        ∃ᶠ k in atTop, rows ∈ success visit select (r.val + d * k) d :=
      ae_all_iff.mpr fun r ↦ ae_success_on_blocks initial visit select d r
    filter_upwards [hb] with rows hblocks hvisits
    have hres : ∃ᶠ n in atTop, ∃ r : Fin d,
        n % d = r.val ∧ trialPrefix n rows ∈ visit n :=
      hvisits.mono fun n hn ↦ ⟨⟨n % d, Nat.mod_lt _ hd⟩, rfl, hn⟩
    obtain ⟨r, hr⟩ := frequently_exists.mp hres
    have hblock :
        ∃ᶠ k in atTop, trialPrefix (r.val + d * k) rows ∈ visit (r.val + d * k) := by
      rw [frequently_atTop] at hr ⊢
      intro a
      obtain ⟨n, hn, hrem, hv⟩ := hr (d * a)
      have hdiv : a ≤ n / d := (Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hn)
      have he : r.val + d * (n / d) = n := by rw [← hrem, Nat.mod_add_div]
      exact ⟨n / d, hdiv, by rw [he]; exact hv⟩
    have hsucc := hblocks r hblock
    rw [frequently_atTop] at hsucc ⊢
    intro a
    obtain ⟨k, hk, hs⟩ := hsucc a
    have hle : k ≤ d * k := by simpa using Nat.mul_le_mul_right k hd
    exact ⟨r.val + d * k, by omega, hs⟩

private theorem orbit_congr_prefix {rows other : Paths} (q : Population) {n : ℕ}
    (h : ∀ k : Fin n, rows k = other k) : orbit rows q n = orbit other q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, orbit, (show rows n = other n from h (Fin.last n)), ih (fun k ↦ h k.castSucc)]

private def prefixOrbit (q : Population) {n : ℕ} (p : Fin n → Row) : Population :=
  orbit (fun k ↦ if h : k < n then p ⟨k, h⟩ else 0) q n

private theorem prefixOrbit_eq (q : Population) (rows : Paths) (n : ℕ) :
    prefixOrbit q (trialPrefix n rows) = orbit rows q n :=
  orbit_congr_prefix q fun k ↦ by simp [trialPrefix, k.isLt]

private theorem orbit_add_constant {rows : Paths} (q : Population) (j : Row) (n m : ℕ)
    (h : ∀ k : Fin m, rows (n + k) = j) :
    orbit rows q (n + m) = orbit (fun _ ↦ j) (orbit rows q n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, orbit, orbit, (show rows (n + m) = j from h (Fin.last m)),
      ih (fun k ↦ h k.castSucc)]

private theorem exists_coordinate_ge_third {q : Population} {δ : ℝ}
    (h : δ ≤ radiusSq q) : ∃ j, δ / 3 ≤ q j := by
  by_contra! hall
  rw [radiusSq, Fin.sum_univ_three] at h
  linarith [hall 0, hall 1, hall 2]

/-- A fixed positive squared-radius band visited at arbitrarily late times
forces the almost-sure upper limit to be one on those paths. -/
theorem ae_limsup_radiusSq_eq_one_of_frequent_visits (initial : Row) {q : Population}
    (hq : physical q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ rows ∂rowLaw initial,
      (∃ᶠ n in atTop, δ ≤ radiusSq (orbit rows q n)) →
      limsup (fun n ↦ radiusSq (orbit rows q n)) atTop = 1 := by
  classical
  let visit (n : ℕ) : Set (Fin n → Row) := {p | ∃ j, δ / 3 ≤ prefixOrbit q p j}
  let select (n : ℕ) (p : Fin n → Row) : Row :=
    if h : p ∈ visit n then Classical.choose h else 0
  have hwords := ae_all_iff.mpr (ae_constant_words_on_visits initial visit select)
  filter_upwards [hwords] with rows hword hvisits
  have hphys (n : ℕ) := (orbit_physical_support rows hq n).1
  let R := fun n ↦ radiusSq (orbit rows q n)
  have hupper : ∀ n, R n ≤ 1 := fun n ↦ (hphys n).2
  have hnonneg : ∀ n, 0 ≤ R n := fun n ↦ Finset.sum_nonneg fun i _ ↦ (hphys n).1 i
  have hδ₁ : δ ≤ 1 := by
    obtain ⟨n, hn⟩ := hvisits.exists
    exact hn.trans (hupper n)
  have hvisit : ∃ᶠ n in atTop, trialPrefix n rows ∈ visit n :=
    hvisits.mono fun n hn ↦ by
      change ∃ j, δ / 3 ≤ prefixOrbit q (trialPrefix n rows) j
      rw [prefixOrbit_eq]
      exact exists_coordinate_ge_third hn
  have hnear (m : ℕ) : ∃ᶠ t in atTop, 1 - (1 - δ / 6)^m ≤ R t := by
    have hits := hword m hvisit
    rw [frequently_atTop] at hits ⊢
    intro a
    obtain ⟨n, hn, hv, hw⟩ := hits a
    let j := select n (trialPrefix n rows)
    have hj : δ / 3 ≤ orbit rows q n j := by
      rw [← prefixOrbit_eq]
      change δ / 3 ≤ prefixOrbit q (trialPrefix n rows) (select n (trialPrefix n rows))
      change trialPrefix n rows ∈ visit n at hv
      dsimp only [select]
      rw [dite_eq_left hv]
      exact Classical.choose_spec hv
    have hj₀ := (hphys n).1 j
    have hj₁ : orbit rows q n j ≤ 1 :=
      (Finset.single_le_sum (fun i _ ↦ (hphys n).1 i) (Finset.mem_univ j)).trans (hupper n)
    have hconst := orbit_add_constant q j n m hw
    have hb := (repeat_deficit j (hphys n) m).2
    rw [← hconst] at hb
    have hdeficit : 1 - orbit rows q (n + m) j ≤ (1 - δ / 6)^m := by
      calc
        _ ≤ (1 - orbit rows q n j) * (1 - orbit rows q n j / 2)^m := hb
        _ ≤ (1 - δ / 6)^m := by
          calc
            _ ≤ 1 * (1 - orbit rows q n j / 2)^m :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) _)
            _ ≤ _ := by
              rw [one_mul]
              exact pow_le_pow_left₀ (by linarith) (by linarith) _
    have hcoord : orbit rows q (n + m) j ≤ R (n + m) :=
      Finset.single_le_sum (fun i _ ↦ (hphys (n + m)).1 i) (Finset.mem_univ j)
    exact ⟨n + m, by omega, by linarith⟩
  have hbounded : atTop.IsBoundedUnder (· ≤ ·) R := isBoundedUnder_of ⟨1, hupper⟩
  have hcobounded : atTop.IsCoboundedUnder (· ≤ ·) R :=
    IsCoboundedUnder.of_frequently_ge (Eventually.of_forall hnonneg).frequently
  change limsup R atTop = 1
  refine le_antisymm (limsup_le_of_le hcobounded (Eventually.of_forall hupper)) ?_
  apply le_of_forall_lt
  intro b hb
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 1 - δ / 6 by linarith) (show 1 - δ / 6 < 1 by linarith)
  obtain ⟨m, hm⟩ := ((tendsto_order.mp hlim).2 (1 - b) (by linarith)).exists
  exact (show b < 1 - (1 - δ / 6)^m by linarith).trans_le
    (le_limsup_of_frequently_le (hnear m) hbounded)

end

end D5.S3.Quantum.AURICOmega.LabelledQubit
