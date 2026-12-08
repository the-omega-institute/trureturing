/- GID: D5/S3/Combinatorics/Compositions/BlecherRealRay
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/BlecherRealRay
   mirror-E: none(waiver:symbolic-composition-proof)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.BlecherRealRayCorner, lake/module/D5.S3.Combinatorics.Compositions.BlecherIlluminationLimit]
   utility: none
   digest: The fraction of squares lit by real northwest rays tends to three eighths. -/

import D5.S3.Combinatorics.Compositions.BlecherRealRayCorner
import D5.S3.Combinatorics.Compositions.BlecherIlluminationLimit
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Real boundary illumination and the aggregate cell limit

The two visible boundary points in Section 3 are modeled as distinct real
points. For each occupied unit square this criterion is equivalent to having
a fully visible edge and to having at least two visible corners.
-/

namespace BlecherIllumination

open Filter
open scoped BigOperators Topology

variable {n : ℕ}

/-- Coordinates in this predicate are relative to the square's lower-left corner. -/
def VisibleSquareBoundaryPoint (c : Composition n) (j b : ℕ) (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) ∧
    NwRayVisible c ((j : ℝ) + p.1) ((b : ℝ) + p.2)

/-- The paper's square-cell test uses two distinct visible real boundary points. -/
def RealCellLit (c : Composition n) (j b : ℕ) : Prop :=
  j < c.length ∧ b < height c j ∧
    ∃ p q : ℝ × ℝ, p ≠ q ∧
      VisibleSquareBoundaryPoint c j b p ∧ VisibleSquareBoundaryPoint c j b q

/-- A vertical or horizontal unit edge, including its endpoints, is visible. -/
def HasLitUnitEdge (c : Composition n) (j b : ℕ) : Prop :=
  ∃ a : ℝ, (a = 0 ∨ a = 1) ∧
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, NwRayVisible c ((j : ℝ) + a) ((b : ℝ) + t)) ∨
     (∀ t ∈ Set.Icc (0 : ℝ) 1, NwRayVisible c ((j : ℝ) + t) ((b : ℝ) + a)))

private theorem nwRayVisible_in_column_iff (c : Composition n) {j : ℕ}
    (hj : j < c.length) {u y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hy : 0 ≤ y) :
    NwRayVisible c ((j : ℝ) + u) y ↔
      (∀ i < j, ((skewHeight c i + 1 : ℕ) : ℝ) ≤ (j : ℝ) + u + y) ∧
        (u = 0 ∨ (height c j : ℝ) ≤ y) := by
  rw [nwRayVisible_iff_column_clearance c hy]
  constructor
  · intro h
    constructor
    · intro i hi
      have hRight : (i : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (show i + 1 ≤ j from hi)
      rcases h i (hi.trans hj) (by linarith only [hRight, hu0]) with hcut | htop
      · exact hcut
      · simp only [skewHeight, Nat.cast_add, Nat.cast_one]
        linarith only [hRight, htop, hu0]
    · by_cases hu : u = 0
      · exact Or.inl hu
      · have hpos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
        apply Or.inr
        rcases h j hj (by linarith only [hpos]) with hcut | htop
        · simp only [skewHeight, Nat.cast_add, Nat.cast_one] at hcut
          linarith only [hcut, hu1]
        · exact htop
  · rintro ⟨hprior, hcur⟩ i _ hix
    by_cases hij : i < j
    · exact Or.inl (hprior i hij)
    · have hiReal : (i : ℝ) < (j : ℝ) + 1 := by linarith only [hix, hu1]
      have hiNat : i < j + 1 := by exact_mod_cast hiReal
      have heq : i = j := by omega
      subst i
      rcases hcur with hzero | htop
      · exfalso
        linarith only [hix, hzero]
      · exact Or.inr htop

private theorem cornerLit_of_intercept_lt_succ (c : Composition n) {j b : ℕ} {s : ℝ}
    (h : ∀ i < j, ((skewHeight c i + 1 : ℕ) : ℝ) ≤ s)
    (hs : s < (j : ℝ) + (b : ℝ) + 1) :
    CornerLit c j b := by
  apply (cornerLit_iff_predecessor_cutoff c j b).mpr
  intro i hi
  have hReal : ((skewHeight c i + 1 : ℕ) : ℝ) < ((j + b + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (h i hi).trans_lt hs
  have hNat : skewHeight c i + 1 < j + b + 1 := by exact_mod_cast hReal
  omega

private theorem visible_point_of_not_cellLit (c : Composition n) {j b : ℕ}
    (hj : j < c.length) (hb : b < height c j) (hDark : ¬ CellLit c j b)
    {p : ℝ × ℝ} (hp : VisibleSquareBoundaryPoint c j b p) :
    (p = (0, 1) ∧ CornerLit c j (b + 1)) ∨
      (p = (1, 1) ∧ ¬ CornerLit c j (b + 1)) := by
  rcases p with ⟨u, v⟩
  rcases hp with ⟨hu0, hu1, hv0, hv1, _, hVisible⟩
  have hy : 0 ≤ (b : ℝ) + v := add_nonneg (Nat.cast_nonneg b) hv0
  obtain ⟨hprior, hcur⟩ := (nwRayVisible_in_column_iff c hj hu0 hu1 hy).mp hVisible
  by_cases hu : u = 0
  · have hv : v = 1 := by
      by_contra hv
      have hvLt : v < 1 := lt_of_le_of_ne hv1 hv
      have hCorner : CornerLit c j b :=
        cornerLit_of_intercept_lt_succ c hprior (by linarith only [hu, hvLt])
      exact hDark ⟨hb, Or.inl hCorner⟩
    have hCorner : CornerLit c j (b + 1) := by
      apply (nwRayVisible_iff_cornerLit c j (b + 1) hj.le).mp
      simpa only [hu, hv, add_zero, Nat.cast_add, Nat.cast_one] using hVisible
    exact Or.inl ⟨Prod.ext hu hv, hCorner⟩
  · have hTop := hcur.resolve_left hu
    have hNext : (b : ℝ) + 1 ≤ (height c j : ℝ) := by
      exact_mod_cast (show b + 1 ≤ height c j from hb)
    have hv : v = 1 := by linarith only [hTop, hNext, hv1]
    have hHeight : b + 1 = height c j := by
      have hReal : (b : ℝ) + 1 = (height c j : ℝ) := by
        linarith only [hTop, hNext, hv]
      exact_mod_cast hReal
    have hNoUpperLeft : ¬ CornerLit c j (b + 1) := fun h =>
      hDark ⟨hb, Or.inr ⟨hHeight, h⟩⟩
    have huEq : u = 1 := by
      by_contra huEq
      have huLt : u < 1 := lt_of_le_of_ne hu1 huEq
      apply hNoUpperLeft
      apply cornerLit_of_intercept_lt_succ c hprior
      simp only [Nat.cast_add, Nat.cast_one]
      linarith only [huLt, hv]
    exact Or.inr ⟨Prod.ext huEq hv, hNoUpperLeft⟩

private theorem cellLit_imp_hasLitUnitEdge (c : Composition n) {j b : ℕ}
    (hj : j < c.length) (h : CellLit c j b) : HasLitUnitEdge c j b := by
  rcases h.2 with hl | ⟨hHeight, hl⟩
  · refine ⟨0, Or.inl rfl, Or.inl ?_⟩
    intro t ht
    have hy : 0 ≤ (b : ℝ) + t := add_nonneg (Nat.cast_nonneg b) ht.1
    refine (nwRayVisible_in_column_iff c hj le_rfl zero_le_one hy).mpr
      ⟨?_, Or.inl rfl⟩
    intro i hi
    have hcut := (cornerLit_iff_predecessor_cutoff c j b).mp hl i hi
    have hReal : ((skewHeight c i + 1 : ℕ) : ℝ) ≤ (j : ℝ) + (b : ℝ) := by
      exact_mod_cast hcut
    linarith only [hReal, ht.1]
  · refine ⟨1, Or.inr rfl, Or.inr ?_⟩
    intro t ht
    have hy : 0 ≤ (b : ℝ) + 1 := add_nonneg (Nat.cast_nonneg b) zero_le_one
    have hTop : (b : ℝ) + 1 = (height c j : ℝ) := by exact_mod_cast hHeight
    refine (nwRayVisible_in_column_iff c hj ht.1 ht.2 hy).mpr ⟨?_, Or.inr hTop.ge⟩
    intro i hi
    have hcut := (cornerLit_iff_predecessor_cutoff c j (b + 1)).mp hl i hi
    have hReal : ((skewHeight c i + 1 : ℕ) : ℝ) ≤ (j : ℝ) + ((b : ℝ) + 1) := by
      exact_mod_cast hcut
    linarith only [hReal, ht.1]

private theorem hasLitUnitEdge_imp_realCellLit (c : Composition n) {j b : ℕ}
    (hj : j < c.length) (hb : b < height c j) (h : HasLitUnitEdge c j b) :
    RealCellLit c j b := by
  obtain ⟨a, ha, hedge⟩ := h
  have ha0 : 0 ≤ a := by rcases ha with rfl | rfl <;> norm_num
  have ha1 : a ≤ 1 := by rcases ha with rfl | rfl <;> norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases hedge with hver | hhor
  · refine ⟨hj, hb, (a, 0), (a, 1), fun heq => zero_ne_one (congrArg Prod.snd heq), ?_, ?_⟩
    · exact ⟨ha0, ha1, h0.1, h0.2, Or.inr (Or.inr (Or.inl rfl)), hver 0 h0⟩
    · exact ⟨ha0, ha1, h1.1, h1.2, Or.inr (Or.inr (Or.inr rfl)), hver 1 h1⟩
  · refine ⟨hj, hb, (0, a), (1, a), fun heq => zero_ne_one (congrArg Prod.fst heq), ?_, ?_⟩
    · exact ⟨h0.1, h0.2, ha0, ha1, Or.inl rfl, hhor 0 h0⟩
    · exact ⟨h1.1, h1.2, ha0, ha1, Or.inr (Or.inl rfl), hhor 1 h1⟩

/-- The paper's real boundary test agrees with the arithmetic cell predicate. -/
theorem realCellLit_iff_cellLit (c : Composition n) {j b : ℕ}
    (hj : j < c.length) (hb : b < height c j) :
    RealCellLit c j b ↔ CellLit c j b := by
  constructor
  · rintro ⟨_, _, p, q, hpq, hp, hq⟩
    by_contra h
    rcases visible_point_of_not_cellLit c hj hb h hp with ⟨hpEq, hpLit⟩ | ⟨hpEq, hpDark⟩ <;>
      rcases visible_point_of_not_cellLit c hj hb h hq with ⟨hqEq, hqLit⟩ | ⟨hqEq, hqDark⟩
    · exact hpq (hpEq.trans hqEq.symm)
    · exact hqDark hpLit
    · exact hpDark hqLit
    · exact hpq (hpEq.trans hqEq.symm)
  · intro h
    exact hasLitUnitEdge_imp_realCellLit c hj hb (cellLit_imp_hasLitUnitEdge c hj h)

theorem realCellLit_iff_hasLitUnitEdge (c : Composition n) {j b : ℕ}
    (hj : j < c.length) (hb : b < height c j) :
    RealCellLit c j b ↔ HasLitUnitEdge c j b :=
  ⟨fun h => cellLit_imp_hasLitUnitEdge c hj ((realCellLit_iff_cellLit c hj hb).mp h),
    hasLitUnitEdge_imp_realCellLit c hj hb⟩

open scoped Classical in
/-- Count the real-visible corners of a unit square. -/
noncomputable def visibleCornerCount (c : Composition n) (j b : ℕ) : ℕ :=
  (if NwRayVisible c (j : ℝ) (b : ℝ) then 1 else 0) +
    (if NwRayVisible c (j : ℝ) ((b + 1 : ℕ) : ℝ) then 1 else 0) +
    (if NwRayVisible c ((j + 1 : ℕ) : ℝ) (b : ℝ) then 1 else 0) +
    (if NwRayVisible c ((j + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) then 1 else 0)

open scoped Classical in
theorem realCellLit_iff_two_visible_corners (c : Composition n) {j b : ℕ}
    (hj : j < c.length) (hb : b < height c j) :
    RealCellLit c j b ↔ 2 ≤ visibleCornerCount c j b := by
  have indicator {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
      (if p then (1 : ℕ) else 0) = (if q then 1 else 0) := by
    by_cases hp : p
    · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
    · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]
  rw [realCellLit_iff_cellLit c hj hb, cellLit_iff_two_corners c hb, visibleCornerCount,
    indicator (nwRayVisible_iff_cornerLit c j b hj.le),
    indicator (nwRayVisible_iff_cornerLit c j (b + 1) hj.le),
    indicator (nwRayVisible_iff_cornerLit c (j + 1) b hj),
    indicator (nwRayVisible_iff_cornerLit c (j + 1) (b + 1) hj)]

/-- The filter uses the real boundary predicate at each occupied square. -/
noncomputable def realLitCellBottoms (c : Composition n) (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (height c j)).filter (RealCellLit c j)

private theorem realLitCellBottoms_eq_litCellBottoms (c : Composition n)
    {j : ℕ} (hj : j < c.length) :
    realLitCellBottoms c j = litCellBottoms c j := by
  classical
  unfold realLitCellBottoms litCellBottoms
  apply Finset.filter_congr
  intro b hb
  exact realCellLit_iff_cellLit c hj (Finset.mem_range.mp hb)

/-- Total lit cells at the original composition weight, the exponent of the paper's `q`. -/
noncomputable def totalRealCells (n : ℕ) : ℕ :=
  ∑ c : Composition n, ∑ j ∈ Finset.range c.length, (realLitCellBottoms c j).card

theorem totalRealCells_eq_totalCells (n : ℕ) : totalRealCells n = totalCells n := by
  unfold totalRealCells totalCells cellCount
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro j hj
  rw [realLitCellBottoms_eq_litCellBottoms c (Finset.mem_range.mp hj)]

/-- The coefficient of `q ^ n` uses physical squares in compositions of weight `n`. -/
noncomputable def realCellSeries : PowerSeries ℕ := PowerSeries.mk totalRealCells

theorem realCellSeries_coeff (n : ℕ) :
    PowerSeries.coeff n realCellSeries = totalCells n := by
  rw [realCellSeries, PowerSeries.coeff_mk, totalRealCells_eq_totalCells]

/-- Number of composition–square pairs at the original weight. -/
noncomputable def totalBargraphCells (n : ℕ) : ℕ :=
  ∑ c : Composition n, ∑ j ∈ Finset.range c.length, (Finset.range (height c j)).card

theorem totalBargraphCells_eq (n : ℕ) : totalBargraphCells n = n * 2 ^ (n - 1) := by
  have hweight (c : Composition n) :
      (∑ j ∈ Finset.range c.length, (Finset.range (height c j)).card) = n := by
    simp only [Finset.card_range]
    rw [← Fin.sum_univ_eq_sum_range (height c) c.length]
    calc
      _ = ∑ j, c.blocksFun j := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [Composition.blocksFun, List.get_eq_getElem] using height_eq_getElem c j.isLt
      _ = n := c.sum_blocksFun
  unfold totalBargraphCells
  rw [Finset.sum_const_nat (fun c _ => hweight c), Finset.card_univ, composition_card, Nat.mul_comm]

/-- The real quotients agree at every weight, with physical proportions at positive weight. -/
private theorem totalRealCells_proportion_eq (n : ℕ) :
    (totalRealCells n : ℝ) / (totalBargraphCells n : ℝ) =
      (totalCells n : ℝ) / (n * 2 ^ (n - 1)) := by
  rw [totalRealCells_eq_totalCells, totalBargraphCells_eq]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Conjecture 32 for real northwest rays and the single-point grazing rule. -/
theorem totalRealCells_proportion_tendsto :
    Tendsto (fun n : ℕ => (totalRealCells n : ℝ) / (totalBargraphCells n : ℝ))
      atTop (𝓝 (3 / 8 : ℝ)) := by
  simpa only [totalRealCells_proportion_eq] using totalCells_normalized_tendsto

end BlecherIllumination
