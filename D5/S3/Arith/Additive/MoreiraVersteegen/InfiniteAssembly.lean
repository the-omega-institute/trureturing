/- GID: D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Topology.Order.LiminfLimsup]
   utility: none
   digest: Exact epsilon range for the Moreira–Versteegen sumset obstruction. -/

import D5.S3.Arith.Additive.MoreiraVersteegen.FiniteStage
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PNat.Defs
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Moreira–Versteegen, Question 9.3 (#46349)

The assembly uses half-open intervals starting at zero. The source statement
uses positive naturals and counts shifts in the closed interval `[1, N]`.
-/

namespace MoreiraVersteegen.InfiniteAssembly

open Filter
open scoped Topology Pointwise

attribute [local instance] Classical.propDecidable

private noncomputable def countIn (A : Set ℕ) (I : Finset ℕ) : ℕ :=
  (I.filter (fun x => x ∈ A)).card

private noncomputable def intervalDensity (A : Set ℕ) (a n : ℕ) : ℝ :=
  (countIn A (Finset.Ico a (a + n)) : ℝ) / (n : ℝ)

private noncomputable def shiftRatio (C : Set ℕ) (H : ℕ → ℕ) (N : ℕ) : ℝ :=
  (countIn C (Finset.Icc 1 N) : ℝ) / (H N : ℝ)

private noncomputable def floorAt (ε : ℝ) (L j : ℕ) : ℕ :=
  ⌊ε * ((j * L : ℕ) : ℝ)⌋₊

private noncomputable def quota (ε : ℝ) (L j : ℕ) : ℕ :=
  floorAt ε L (j + 1) - floorAt ε L j

private theorem quota_bounds {ε : ℝ} {L : ℕ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hLε : 1 ≤ ε * (L : ℝ)) (j : ℕ) :
    1 ≤ quota ε L j ∧ quota ε L j ≤ L := by
  let x : ℝ := ε * ((j * L : ℕ) : ℝ)
  let y : ℝ := ε * (((j + 1) * L : ℕ) : ℝ)
  have hxy : y = x + ε * (L : ℝ) := by
    dsimp [x, y]
    push_cast
    ring
  have hx : 0 ≤ x := mul_nonneg hε (Nat.cast_nonneg _)
  have hstep : ε * (L : ℝ) ≤ (L : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hε₁ (Nat.cast_nonneg L)
  have hlo : ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le hx]
  have hhi : ⌊y⌋₊ < ⌊x⌋₊ + L + 1 := by
    apply (Nat.floor_lt (show 0 ≤ y by linarith)).2
    push_cast
    linarith [Nat.lt_floor_add_one x]
  change 1 ≤ ⌊y⌋₊ - ⌊x⌋₊ ∧ ⌊y⌋₊ - ⌊x⌋₊ ≤ L
  omega

private theorem choose_parameters {ε : ℝ} (hε : 0 < ε) :
    ∃ L k : ℕ, 2 ≤ L ∧ 0 < k ∧ 1 ≤ ε * (L : ℝ) ∧
      Real.exp 1 * (1 - 1 / (L : ℝ)) ^ k * ((L : ℝ) * (k : ℝ) ^ 2 + 1) ≤ 1 := by
  obtain ⟨l, hl⟩ := exists_nat_gt (1 / ε)
  let L := max 2 l
  have hL : 2 ≤ L := le_max_left _ _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLε : 1 ≤ ε * (L : ℝ) := by
    have hlL : (l : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_max_right 2 l)
    calc
      1 = (1 / ε) * ε := by field_simp [hε.ne']
      _ ≤ (L : ℝ) * ε := mul_le_mul_of_nonneg_right (hl.le.trans hlL) hε.le
      _ = ε * (L : ℝ) := mul_comm _ _
  let q : ℝ := 1 - 1 / (L : ℝ)
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hLpos).2 hLone)
  have hq₁ : q < 1 := sub_lt_self _ (div_pos zero_lt_one hLpos)
  have hquad := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq hq₁
  have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁
  have hlim : Tendsto
      (fun n : ℕ => Real.exp 1 * q ^ n * ((L : ℝ) * (n : ℝ) ^ 2 + 1))
      atTop (𝓝 0) := by
    have hscaled := (((hquad.const_mul (L : ℝ)).add hgeom).const_mul (Real.exp 1))
    have heq :
        (fun n : ℕ => Real.exp 1 * ((L : ℝ) * ((n : ℝ) ^ 2 * q ^ n) + q ^ n)) =
          (fun n : ℕ => Real.exp 1 * q ^ n * ((L : ℝ) * (n : ℝ) ^ 2 + 1)) := by
      funext n
      ring
    rw [← heq]
    simpa only [mul_zero, add_zero] using hscaled
  have hevent : ∀ᶠ n : ℕ in atTop,
      Real.exp 1 * q ^ n * ((L : ℝ) * (n : ℝ) ^ 2 + 1) < 1 :=
    hlim.eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨n, hn⟩ := eventually_atTop.1 hevent
  exact ⟨L, n + 1, hL, Nat.succ_pos _, hLε, (hn (n + 1) (by omega)).le⟩

/-- On stage `m`, decode the first coordinate of `Nat.unpair m`.
A fixed valid code therefore appears at every paired index with that code. -/
private theorem recurring_patterns (k : ℕ) :
    ∃ P : ℕ → Finset ℕ, (∀ m, (P m).card = k) ∧
      ∀ B : Finset ℕ, B.card = k → ∀ n, ∃ m ≥ n, P m = B := by
  let P (m : ℕ) : Finset ℕ :=
    match Encodable.decode (α := Finset ℕ) (Nat.unpair m).1 with
    | none => Finset.range k
    | some B => if B.card = k then B else Finset.range k
  refine ⟨P, ?_, ?_⟩
  · intro m
    dsimp only [P]
    split
    · simp
    · split <;> simp_all
  · intro B hB n
    refine ⟨Nat.pair (Encodable.encode B) n, Nat.right_le_pair _ _, ?_⟩
    simp [P, Nat.unpair_pair, hB]

/-- Endpoints are stored in cell coordinates. The threshold for H is imposed
at the actual test point, the first natural after the stage. -/
private theorem aligned_endpoints {H : ℕ → ℕ} (hH : Tendsto H atTop atTop)
    {L : ℕ} (hL : 0 < L) :
    ∃ s : ℕ → ℕ, s 0 = 0 ∧ StrictMono s ∧
      ∀ m, (m + 1) * (s m * L + 1) ≤ H (s (m + 1) * L) := by
  have step (m a : ℕ) :
      ∃ b > a, (m + 1) * (a * L + 1) ≤ H (b * L) := by
    obtain ⟨T, hT⟩ := eventually_atTop.1
      ((tendsto_atTop.1 hH) ((m + 1) * (a * L + 1)))
    let b := max (a + 1) T
    have hb : b ≤ b * L := by
      simpa using Nat.mul_le_mul_left b (show 1 ≤ L by omega)
    exact ⟨b, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      hT (b * L) ((le_max_right (a + 1) T).trans hb)⟩
  choose nextCell hnext hHnext using step
  let s : ℕ → ℕ := Nat.rec 0 nextCell
  have hs (m : ℕ) : s (m + 1) = nextCell m (s m) := rfl
  refine ⟨s, rfl, strictMono_nat_of_lt_succ (fun m => ?_), fun m => ?_⟩
  · rw [hs]
    exact hnext m (s m)
  · rw [hs]
    exact hHnext m (s m)

private theorem mem_cell_iff_div {L x j : ℕ} (hL : 0 < L) :
    x ∈ cell L j ↔ x / L = j := by
  change x ∈ Finset.Ico (j * L) ((j + 1) * L) ↔ x / L = j
  rw [Finset.mem_Ico, ← Nat.le_div_iff_mul_le hL,
    ← Nat.div_lt_iff_lt_mul hL]
  omega

private theorem stage_cells {L a b : ℕ} (hL : 0 < L) :
    (Finset.Ico a b).biUnion (cell L) = Finset.Ico (a * L) (b * L) := by
  ext x
  simp only [Finset.mem_biUnion, mem_cell_iff_div hL, Finset.mem_Ico]
  rw [← Nat.le_div_iff_mul_le hL, ← Nat.div_lt_iff_lt_mul hL]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj
  · exact fun hx => ⟨x / L, hx, rfl⟩

private theorem index_le_endpoint {s : ℕ → ℕ} (hs : StrictMono s) (i : ℕ) :
    i ≤ s i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hs (Nat.lt_succ_self _)))

private theorem cell_owner {s : ℕ → ℕ} (hs₀ : s 0 = 0) (hs : StrictMono s) (j : ℕ) :
    ∃! m, j ∈ Finset.Ico (s m) (s (m + 1)) := by
  have hex : ∃ n, j < s n :=
    ⟨j + 1, (Nat.lt_succ_self j).trans_le (index_le_endpoint hs (j + 1))⟩
  have hfound := Nat.find_spec hex
  cases heq : Nat.find hex with
  | zero => simp [heq, hs₀] at hfound
  | succ m =>
    refine ⟨m, Finset.mem_Ico.mpr ⟨?_, by simpa only [heq] using hfound⟩, ?_⟩
    · exact Nat.le_of_not_gt (Nat.find_min hex (by omega : m < Nat.find hex))
    · intro l hl
      obtain ⟨hl₁, hl₂⟩ := Finset.mem_Ico.mp hl
      have hml : m + 1 ≤ l + 1 := by
        simpa only [heq] using Nat.find_min' hex hl₂
      by_contra! hne
      have hml' : m + 1 ≤ l := by omega
      exact (not_lt_of_ge ((hs.monotone hml').trans hl₁)) (heq ▸ hfound)

private theorem count_append (A : Set ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    countIn A (Finset.Ico a c) =
      countIn A (Finset.Ico a b) + countIn A (Finset.Ico b c) := by
  classical
  have hsplit :
      (Finset.Ico a c).filter (fun x => x ∈ A) =
        (Finset.Ico a b).filter (fun x => x ∈ A) ∪
          (Finset.Ico b c).filter (fun x => x ∈ A) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    by_cases hx : x ∈ A
    · simp only [hx, and_true]
      omega
    · simp [hx]
  have hdisjoint : Disjoint
      ((Finset.Ico a b).filter (fun x => x ∈ A))
      ((Finset.Ico b c).filter (fun x => x ∈ A)) := by
    apply Finset.disjoint_left.mpr
    intro x hleft hright
    have hxlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hleft).1).2
    have hxge := (Finset.mem_Ico.mp (Finset.mem_filter.mp hright).1).1
    omega
  unfold countIn
  rw [hsplit, Finset.card_union_of_disjoint hdisjoint]

private theorem prefix_quota {D : Set ℕ} {ε : ℝ} {L : ℕ} (hε : 0 ≤ ε)
    (hcells : ∀ j, countIn D (cell L j) = quota ε L j) (j : ℕ) :
    countIn D (Finset.Ico 0 (j * L)) = floorAt ε L j := by
  induction j with
  | zero => simp [countIn, floorAt]
  | succ j ih =>
    have hj : j * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ _)
    rw [count_append D (Nat.zero_le _) hj, ih]
    change floorAt ε L j + countIn D (cell L j) = floorAt ε L (j + 1)
    rw [hcells, quota]
    have hmono : floorAt ε L j ≤ floorAt ε L (j + 1) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hε)
    omega

/-- The count on any interval has error at most `2L + 1`.
This estimate is uniform in the starting point and applies across stages. -/
private theorem uniform_discrepancy {D : Set ℕ} {ε : ℝ} {L : ℕ}
    (hL : 0 < L) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hcells : ∀ j, countIn D (cell L j) = quota ε L j) :
    ∀ a n : ℕ,
      |(countIn Dᶜ (Finset.Ico a (a + n)) : ℝ) - (1 - ε) * (n : ℝ)| ≤
        2 * (L : ℝ) + 1 := by
  have hprefix (x : ℕ) :
      -(L : ℝ) ≤ (countIn D (Finset.Ico 0 x) : ℝ) - ε * (x : ℝ) ∧
        (countIn D (Finset.Ico 0 x) : ℝ) - ε * (x : ℝ) ≤ (L : ℝ) := by
    let j := x / L
    have hbase : j * L ≤ x := Nat.div_mul_le_self _ _
    have hrem : x - j * L < L := by
      have hdiv := Nat.div_add_mod x L
      have hmod := Nat.mod_lt x hL
      dsimp [j]
      rw [Nat.mul_comm (x / L) L]
      omega
    have hcount : countIn D (Finset.Ico (j * L) x) ≤ x - j * L := by
      simpa only [countIn, Nat.card_Ico] using
        (Finset.card_filter_le (s := Finset.Ico (j * L) x) (p := fun y => y ∈ D))
    rw [count_append D (Nat.zero_le _) hbase, prefix_quota hε hcells]
    let r : ℝ := ((x - j * L : ℕ) : ℝ)
    have hr : r + 1 ≤ (L : ℝ) := by
      dsimp [r]
      exact_mod_cast (show x - j * L + 1 ≤ L by omega)
    have hr₀ : 0 ≤ r := Nat.cast_nonneg _
    have hx : (x : ℝ) = ((j * L : ℕ) : ℝ) + r := by
      dsimp [r]
      rw [Nat.cast_sub hbase]
      ring
    have hq : (countIn D (Finset.Ico (j * L) x) : ℝ) ≤ r := by
      dsimp only [r]
      exact_mod_cast hcount
    have hq₀ : (0 : ℝ) ≤ countIn D (Finset.Ico (j * L) x) := Nat.cast_nonneg _
    have hεr₀ := mul_nonneg hε hr₀
    have hεr : ε * r ≤ r := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hε₁ hr₀
    have hf₁ := Nat.floor_le (mul_nonneg hε (Nat.cast_nonneg (j * L)))
    have hf₂ := Nat.lt_floor_add_one (ε * ((j * L : ℕ) : ℝ))
    rw [Nat.cast_add, hx, mul_add]
    simp only [floorAt]
    constructor <;> linarith
  intro a n
  have hsplit := congrArg (fun z : ℕ => (z : ℝ))
    (count_append D (Nat.zero_le a) (Nat.le_add_right a n))
  have htotal : countIn D (Finset.Ico a (a + n)) +
      countIn Dᶜ (Finset.Ico a (a + n)) = n := by
    unfold countIn
    simpa only [Set.mem_compl_iff, Nat.card_Ico, Nat.add_sub_cancel_left] using
      (Finset.card_filter_add_card_filter_not (s := Finset.Ico a (a + n)) (fun x => x ∈ D))
  have htotalR := congrArg (fun z : ℕ => (z : ℝ)) htotal
  have ha := hprefix a
  have hb := hprefix (a + n)
  push_cast at hsplit htotalR hb
  rw [mul_add] at hb
  apply abs_le.2
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private theorem uniform_density_of_discrepancy {A : Set ℕ} {d K : ℝ}
    (h : ∀ a n : ℕ,
      |(countIn A (Finset.Ico a (a + n)) : ℝ) - d * (n : ℝ)| ≤ K) :
    ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ,
      |intervalDensity A a n - d| < δ := by
  intro δ hδ
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (K / δ)
  refine ⟨max 1 n₀, fun n hn a => ?_⟩
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 n₀).trans hn))
  have hlarge : K / δ < (n : ℝ) :=
    hn₀.trans_le (by exact_mod_cast ((le_max_right 1 n₀).trans hn))
  have hK' : K < δ * (n : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hlarge
  unfold intervalDensity
  rw [div_sub' hnpos.ne', mul_comm (n : ℝ) d, abs_div, abs_of_pos hnpos]
  exact (div_lt_iff₀ hnpos).2 ((h a n).trans_lt hK')

/-- A compatible shift lies below the stage start or is within max B
of the right endpoint. The second interval can include the endpoint. -/
private theorem compatible_shift_count {B : Finset ℕ} (hB : B.Nonempty)
    {A C : Set ℕ} (hadd : (B : Set ℕ) + C ⊆ A)
    {t N : ℕ} {D : Finset ℕ} (havoid : ∀ x ∈ D, x ∉ A)
    (hhit : ∀ c : ℕ, B.image (fun b => b + c) ⊆ Finset.Ico t N →
      (D ∩ B.image (fun b => b + c)).Nonempty) :
    countIn C (Finset.Icc 1 N) ≤ t + B.max' hB + 1 := by
  classical
  let M := B.max' hB
  have hsub : (Finset.Icc 1 N).filter (fun c => c ∈ C) ⊆
      Finset.range t ∪ Finset.Icc (N - M) N := by
    intro c hc
    obtain ⟨hcN, hcC⟩ := Finset.mem_filter.mp hc
    have hcN' := (Finset.mem_Icc.mp hcN).2
    by_cases hct : c < t
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hct)
    · apply Finset.mem_union_right
      apply Finset.mem_Icc.mpr
      refine ⟨?_, hcN'⟩
      by_contra! hnear
      have hinside : B.image (fun b => b + c) ⊆ Finset.Ico t N := by
        intro x hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
        have hbM : b ≤ M := B.le_max' b hb
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      obtain ⟨x, hx⟩ := hhit c hinside
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      exact havoid _ (Finset.mem_inter.mp hx).1
        (hadd (Set.mem_add.mpr ⟨b, hb, c, hcC, rfl⟩))
  calc
    countIn C (Finset.Icc 1 N) ≤ (Finset.range t ∪ Finset.Icc (N - M) N).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.range t).card + (Finset.Icc (N - M) N).card :=
      Finset.card_union_le _ _
    _ ≤ t + M + 1 := by simp only [Finset.card_range, Nat.card_Icc]; omega

private theorem liminf_zero_of_cofinally_small {f : ℕ → ℝ}
    (hnonneg : ∀ N, 0 ≤ f N)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ T : ℕ, ∃ N ≥ T, f N < δ) :
    liminf f atTop = 0 := by
  rw [Filter.liminf_eq]
  let S : Set ℝ := {a | ∀ᶠ N in atTop, a ≤ f N}
  change sSup S = 0
  have hzero : (0 : ℝ) ∈ S := Filter.Eventually.of_forall hnonneg
  have hub : (0 : ℝ) ∈ upperBounds S := by
    intro a ha
    by_contra! hapos
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (show ∀ᶠ N in atTop, a ≤ f N from ha)
    obtain ⟨N, hN, hsmallN⟩ := hsmall a hapos T
    exact (not_lt_of_ge (hT N hN)) hsmallN
  exact le_antisymm (csSup_le ⟨0, hzero⟩ hub) (le_csSup ⟨0, hub⟩ hzero)

/-- For each ε in (0,1], choose k before H. For each divergent H a single A
works for every pair of sets B,C with k points in B and B+C contained in A.
The witness has interval densities tending uniformly to 1-ε. -/
private theorem assemble_witness
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ ∀ (H : ℕ → ℕ), Tendsto H atTop atTop →
      ∃ A : Set ℕ,
        (∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ,
          |intervalDensity A a n - (1 - ε)| < δ) ∧
        ∀ B C : Set ℕ, B.ncard = k → B + C ⊆ A → liminf (shiftRatio C H) atTop = 0 := by
  classical
  obtain ⟨L, k, hL, hk, hLε, hcriterion⟩ := choose_parameters hε
  have hLpos : 0 < L := by omega
  refine ⟨k, hk, fun H hH => ?_⟩
  obtain ⟨P, hPcard, hrecurs⟩ := recurring_patterns k
  obtain ⟨s, hs₀, hs, hHstage⟩ := aligned_endpoints hH hLpos
  let J (m : ℕ) := Finset.Ico (s m) (s (m + 1))
  let t (m : ℕ) := s m * L
  have hstage (m : ℕ) : (J m).biUnion (cell L) = Finset.Ico (t m) (t (m + 1)) :=
    stage_cells hLpos
  have hstages (m : ℕ) :=
    MoreiraVersteegen.finite_cell_translates_hit L k hL hk hcriterion (J m) (P m) (hPcard m)
      (quota ε L) (fun j _ => quota_bounds hε.le hε₁ hLε j)
  choose deleted hcontained hquota hhit using hstages
  let D : Set ℕ := {x | ∃ m : ℕ, x ∈ deleted m}
  let A : Set ℕ := Dᶜ
  have hcells (j : ℕ) : countIn D (cell L j) = quota ε L j := by
    obtain ⟨m, hjm, hunique⟩ := cell_owner hs₀ hs j
    have hrecovery :
        (cell L j).filter (fun x => x ∈ D) = deleted m ∩ cell L j := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨hxj, l, hxl⟩
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hcontained l hxl)
        have hij : i = j :=
          ((mem_cell_iff_div hLpos).mp hxi).symm.trans ((mem_cell_iff_div hLpos).mp hxj)
        subst i
        have hlm := hunique l hi
        exact ⟨hlm ▸ hxl, hxj⟩
      · exact fun ⟨hxm, hxj⟩ => ⟨hxj, ⟨m, hxm⟩⟩
    exact (congrArg Finset.card hrecovery).trans (hquota m j hjm)
  have hdiscrepancy := uniform_discrepancy hLpos hε.le hε₁ hcells
  refine ⟨A, uniform_density_of_discrepancy hdiscrepancy, ?_⟩
  intro B C hBk hadd
  have hBfinite : B.Finite := Set.finite_of_ncard_pos (by rwa [hBk])
  let Bf := hBfinite.toFinset
  have hBcoe : (Bf : Set ℕ) = B := hBfinite.coe_toFinset
  have hBcard : Bf.card = k := (Set.ncard_eq_toFinset_card B hBfinite).symm.trans hBk
  have hBne : Bf.Nonempty := Finset.card_pos.1 (by rwa [hBcard])
  let M := Bf.max' hBne
  have haddf : (Bf : Set ℕ) + C ⊆ A := by simpa only [hBcoe] using hadd
  have hatStage (m : ℕ) (hm : P m = Bf) :
      countIn C (Finset.Icc 1 (t (m + 1))) ≤ t m + M + 1 := by
    apply compatible_shift_count hBne haddf (D := deleted m)
    · intro x hx
      exact fun hxA => hxA ⟨m, hx⟩
    · intro c hc
      rw [← hm]
      exact hhit m c (by simpa only [hstage, hm] using hc)
  apply liminf_zero_of_cofinally_small
  · intro N
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro δ hδ T
    obtain ⟨n, hn⟩ := exists_nat_gt (((M : ℝ) + 1) / δ)
    obtain ⟨m, hm, hpattern⟩ := hrecurs Bf hBcard (max T n)
    have htest : m + 1 ≤ t (m + 1) := by
      have hmul : s (m + 1) ≤ s (m + 1) * L := by
        simpa using Nat.mul_le_mul_left (s (m + 1)) (show 1 ≤ L by omega)
      exact (index_le_endpoint hs (m + 1)).trans hmul
    have hmT : T ≤ m := (le_max_left T n).trans hm
    have hmn : n ≤ m := (le_max_right T n).trans hm
    refine ⟨t (m + 1), by omega, ?_⟩
    have hcount :
        (countIn C (Finset.Icc 1 (t (m + 1))) : ℝ) ≤ (t m : ℝ) + (M : ℝ) + 1 := by
      exact_mod_cast hatStage m hpattern
    have hden :
        ((m : ℝ) + 1) * ((t m : ℝ) + 1) ≤ (H (t (m + 1)) : ℝ) := by
      exact_mod_cast hHstage m
    have hHpos : (0 : ℝ) < H (t (m + 1)) :=
      lt_of_lt_of_le (by positivity) hden
    have hsmall : (M : ℝ) + 1 < δ * ((m : ℝ) + 1) := by
      have hnm : (n : ℝ) < (m : ℝ) + 1 := by
        exact_mod_cast (show n < m + 1 by omega)
      have hlt := (div_lt_iff₀ hδ).1 (hn.trans hnm)
      simpa only [mul_comm δ] using hlt
    unfold shiftRatio
    apply (div_lt_iff₀ hHpos).2
    calc
      (countIn C (Finset.Icc 1 (t (m + 1))) : ℝ) ≤ (t m : ℝ) + (M : ℝ) + 1 :=
        hcount
      _ ≤ ((M : ℝ) + 1) * ((t m : ℝ) + 1) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
          (Nat.cast_nonneg (t m))]
      _ < (δ * ((m : ℝ) + 1)) * ((t m : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = δ * (((m : ℝ) + 1) * ((t m : ℝ) + 1)) := mul_assoc _ _ _
      _ ≤ δ * (H (t (m + 1)) : ℝ) := mul_le_mul_of_nonneg_left hden hδ.le

end MoreiraVersteegen.InfiniteAssembly

namespace MoreiraVersteegen

open Filter
open scoped Topology Pointwise

attribute [local instance] Classical.propDecidable

/-- The fraction of the window `[M + 1, M + N]` that belongs to `A`. -/
noncomputable def sourceIntervalDensity (A : Set ℕ) (M N : ℕ+) : ℝ :=
  (((Finset.Icc ((M : ℕ) + 1) ((M : ℕ) + (N : ℕ))).filter
    (fun x => x ∈ A)).card : ℝ) / (N.val : ℝ)

/-- The infimum of the densities of length-`N` windows over positive offsets. -/
noncomputable def sourceWindowInf (A : Set ℕ) (N : ℕ+) : ℝ :=
  sInf (Set.range (fun M : ℕ+ => sourceIntervalDensity A M N))

private theorem window_restrict (A : Set ℕ) (M N : ℕ+) :
    sourceIntervalDensity (A ∩ Set.Ici 1) M N =
      InfiniteAssembly.intervalDensity A ((M : ℕ) + 1) (N : ℕ) := by
  unfold sourceIntervalDensity InfiniteAssembly.intervalDensity InfiniteAssembly.countIn
  apply congrArg (fun window : Finset ℕ => (window.card : ℝ) / (N.val : ℝ))
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, Set.mem_inter_iff, Set.mem_Ici]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hx, _⟩
    exact ⟨⟨hlo, by omega⟩, hx⟩
  · rintro ⟨⟨hlo, hhi⟩, hx⟩
    exact ⟨⟨hlo, by omega⟩, hx, by omega⟩

private theorem source_density_of_uniform {A : Set ℕ} {d : ℝ}
    (huniform : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ a : ℕ,
      |InfiniteAssembly.intervalDensity A a n - d| < δ) :
    Tendsto (sourceWindowInf (A ∩ Set.Ici 1)) atTop (𝓝 d) := by
  have hlimit : Tendsto
      (fun N : ℕ+ => sInf (Set.range (fun M : ℕ+ =>
        sourceIntervalDensity (A ∩ Set.Ici 1) M N))) atTop (𝓝 d) := by
    apply Metric.tendsto_atTop.2
    intro δ hδ
    obtain ⟨n₀, hn₀⟩ := huniform (δ / 2) (by positivity)
    refine ⟨n₀.succPNat, fun N hN => ?_⟩
    have hn : n₀ ≤ (N : ℕ) := (Nat.le_succ n₀).trans hN
    let windows := Set.range (fun M : ℕ+ => sourceIntervalDensity (A ∩ Set.Ici 1) M N)
    have hclose (M : ℕ+) : |sourceIntervalDensity (A ∩ Set.Ici 1) M N - d| < δ / 2 := by
      rw [window_restrict]
      exact hn₀ N hn ((M : ℕ) + 1)
    have hone : sourceIntervalDensity (A ∩ Set.Ici 1) 1 N ∈ windows := ⟨1, rfl⟩
    have hlower : d - δ / 2 ∈ lowerBounds windows := by
      rintro _ ⟨M, rfl⟩
      linarith [(abs_lt.mp (hclose M)).1]
    have hlo := le_csInf (show windows.Nonempty from ⟨_, hone⟩) hlower
    have hhi := csInf_le (show BddBelow windows from ⟨_, hlower⟩) hone
    change dist (sInf windows) d < δ
    rw [Real.dist_eq]
    apply abs_lt.2
    constructor <;> linarith [(abs_lt.mp (hclose 1)).2]
  exact hlimit

private theorem source_window_inf_nonneg (A : Set ℕ) (N : ℕ+) :
    0 ≤ sourceWindowInf A N := by
  unfold sourceWindowInf
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨M, rfl⟩
  unfold sourceIntervalDensity
  positivity

private theorem map_pnat_atTop : map (fun N : ℕ+ => (N : ℕ)) atTop = atTop := by
  exact map_val_atTop_of_Ici_subset (a := 1)
    (s := {n : ℕ | 0 < n}) (fun _ h => h)

private theorem toPNat'_tendsto : Tendsto Nat.toPNat' atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b : ℕ), fun n hn => ?_⟩
  have hnpos : 0 < n := b.2.trans_le hn
  change (b : ℕ) ≤ (Nat.toPNat' n : ℕ)
  simpa [Nat.toPNat'_coe, hnpos] using hn

/-- For `ε > 0`, Question 9.3 admits a single `k` for every divergent `H`
exactly when `ε ≤ 1`. -/
theorem question_9_3 {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ, 0 < k ∧ ∀ (H : ℕ+ → ℕ+), Tendsto H atTop atTop →
      ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧
        Tendsto (sourceWindowInf A) atTop (𝓝 (1 - ε)) ∧
        ∀ B C : Set ℕ, B ⊆ Set.Ici 1 → C ⊆ Set.Ici 1 →
          B.ncard = k → B + C ⊆ A →
          liminf (fun N : ℕ+ =>
            (((Finset.Icc 1 (N : ℕ)).filter (fun x => x ∈ C)).card : ℝ) /
              ((H N).val : ℝ)) atTop = 0) ↔ ε ≤ 1 := by
  constructor
  · rintro ⟨_, _, hWitness⟩
    obtain ⟨A, _, hA, _⟩ := hWitness id tendsto_id
    have hnonneg : 0 ≤ 1 - ε := ge_of_tendsto' hA (source_window_inf_nonneg A)
    linarith
  · intro hε₁
    obtain ⟨k, hk, hassembly⟩ := InfiniteAssembly.assemble_witness hε hε₁
    refine ⟨k, hk, ?_⟩
    intro H hH
    let H₀ (n : ℕ) : ℕ := (H (Nat.toPNat' n) : ℕ)
    have hcoe : Tendsto (fun n : ℕ+ => (n : ℕ)) atTop atTop := map_pnat_atTop.le
    have hH₀ : Tendsto H₀ atTop atTop := hcoe.comp (hH.comp toPNat'_tendsto)
    obtain ⟨A, huniform, hshift⟩ := hassembly H₀ hH₀
    refine ⟨A ∩ Set.Ici 1, Set.inter_subset_right,
      source_density_of_uniform huniform, ?_⟩
    intro B C _ _ hBk hadd
    have hfull := hshift B C hBk (hadd.trans Set.inter_subset_left)
    have hrestrict : (fun N : ℕ+ =>
        (((Finset.Icc 1 (N : ℕ)).filter (fun x => x ∈ C)).card : ℝ) /
          ((H N).val : ℝ)) =
        InfiniteAssembly.shiftRatio C H₀ ∘ (fun N : ℕ+ => (N : ℕ)) := by
      funext N
      have hN : Nat.toPNat' (N : ℕ) = N :=
        Subtype.ext (by simp)
      simp only [Function.comp_apply, InfiniteAssembly.shiftRatio,
        InfiniteAssembly.countIn, H₀, hN]
    rw [hrestrict, Filter.liminf_comp, map_pnat_atTop]
    exact hfull


end MoreiraVersteegen
