/- GID: D5/S3/Geometry/Polygons/Roldan/Lattice
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Whole triangles, convex pieces and area counts in a triangular-lattice hexagon. -/

import D5.S3.Geometry.Polygons.Roldan.DefectBounds
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Intervals

/-! Whole triangles, convex pieces and area counts in a triangular-lattice hexagon. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.Lattice

open _root_.D5.S3.Geometry.Polygons.Roldan.Defect

abbrev Plane := ℝ × ℝ

/-- The axial coordinates use Euclidean basis vectors at 60 degrees.
The third cube coordinate is minus their sum. -/
def normSq (p : Plane) : ℝ := p.1^2 + p.1*p.2 + p.2^2

structure Bounds where
  xlo : ℤ
  xhi : ℤ
  ylo : ℤ
  yhi : ℤ
  slo : ℤ
  shi : ℤ
  deriving DecidableEq

def between {α : Type*} [LE α] (lo hi v : α) : Prop := lo ≤ v ∧ v ≤ hi

def Bounds.region (b : Bounds) : Set Plane :=
  {p | between (b.xlo : ℝ) b.xhi p.1 ∧
       between (b.ylo : ℝ) b.yhi p.2 ∧
       between (b.slo : ℝ) b.shi (p.1 + p.2)}

def Bounds.strict (b : Bounds) : Set Plane :=
  {p | (b.xlo : ℝ) < p.1 ∧ p.1 < b.xhi ∧
       (b.ylo : ℝ) < p.2 ∧ p.2 < b.yhi ∧
       (b.slo : ℝ) < p.1 + p.2 ∧ p.1 + p.2 < b.shi}

theorem Bounds.convex (b : Bounds) : Convex ℝ b.region := by
  intro p hp q hq a c ha hc hac
  simp only [Bounds.region, Set.mem_ofPred_eq, between] at hp hq ⊢
  change (_ ≤ a*p.1+c*q.1 ∧ a*p.1+c*q.1 ≤ _) ∧
    (_ ≤ a*p.2+c*q.2 ∧ a*p.2+c*q.2 ≤ _) ∧
    (_ ≤ (a*p.1+c*q.1)+(a*p.2+c*q.2) ∧ (a*p.1+c*q.1)+(a*p.2+c*q.2) ≤ _)
  rcases hp with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩
  rcases hq with ⟨⟨j₁,j₂⟩,⟨j₃,j₄⟩,j₅,j₆⟩
  exact ⟨⟨by nlinarith [congrArg (fun t : ℝ => t * (b.xlo : ℝ)) hac, mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left j₁ hc],
           by nlinarith [congrArg (fun t : ℝ => t * (b.xhi : ℝ)) hac, mul_le_mul_of_nonneg_left h₂ ha, mul_le_mul_of_nonneg_left j₂ hc]⟩,
         ⟨by nlinarith [congrArg (fun t : ℝ => t * (b.ylo : ℝ)) hac, mul_le_mul_of_nonneg_left h₃ ha, mul_le_mul_of_nonneg_left j₃ hc],
           by nlinarith [congrArg (fun t : ℝ => t * (b.yhi : ℝ)) hac, mul_le_mul_of_nonneg_left h₄ ha, mul_le_mul_of_nonneg_left j₄ hc]⟩,
           by nlinarith [congrArg (fun t : ℝ => t * (b.slo : ℝ)) hac, mul_le_mul_of_nonneg_left h₅ ha, mul_le_mul_of_nonneg_left j₅ hc],
           by nlinarith [congrArg (fun t : ℝ => t * (b.shi : ℝ)) hac, mul_le_mul_of_nonneg_left h₆ ha, mul_le_mul_of_nonneg_left j₆ hc]⟩

theorem Bounds.closed (b : Bounds) : IsClosed b.region :=
  ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const)).inter
  (((isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_const)).inter
  ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))

theorem Bounds.strict_open (b : Bounds) : IsOpen b.strict :=
  (isOpen_lt continuous_const continuous_fst).inter
  ((isOpen_lt continuous_fst continuous_const).inter
  ((isOpen_lt continuous_const continuous_snd).inter
  ((isOpen_lt continuous_snd continuous_const).inter
  ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
    (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)))))

private theorem Bounds.strict_subset (b : Bounds) : b.strict ⊆ b.region := by
  rintro p ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact ⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩,h₅.le,h₆.le⟩

/-- The two triangles in the axial unit parallelogram based at (x,y). -/
structure Cell where
  x : ℤ
  y : ℤ
  upper : Bool
  deriving DecidableEq

def Cell.bit (c : Cell) : ℤ := if c.upper then 1 else 0

def Cell.bounds (c : Cell) : Bounds :=
  ⟨c.x, c.x+1, c.y, c.y+1, c.x+c.y+c.bit, c.x+c.y+c.bit+1⟩

def Cell.region (c : Cell) : Set Plane := c.bounds.region

noncomputable def Cell.center (c : Cell) : Plane :=
  let t : ℝ := ((c.bit : ℝ) + 1) / 3
  ((c.x : ℝ) + t, (c.y : ℝ) + t)

def Bounds.whole (b : Bounds) (c : Cell) : Prop :=
  b.xlo ≤ c.x ∧ c.x+1 ≤ b.xhi ∧ b.ylo ≤ c.y ∧ c.y+1 ≤ b.yhi ∧
  b.slo ≤ c.x+c.y+c.bit ∧ c.x+c.y+c.bit+1 ≤ b.shi

instance (b : Bounds) (c : Cell) : Decidable (b.whole c) := by
  unfold Bounds.whole
  infer_instance

theorem Cell.center_strict (c : Cell) : c.center ∈ c.bounds.strict := by
  rcases c with ⟨x,y,_|_⟩ <;>
    simp only [Cell.center, Cell.bounds, Cell.bit, Bool.false_eq_true, ↓reduceIte,
      Bounds.strict, Set.mem_ofPred_eq, Int.cast_add, Int.cast_zero, Int.cast_one] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem whole_interval {l u i : ℤ} {r : ℝ} (hl : (l : ℝ) < r) (hu : r < u)
    (hr₁ : (i : ℝ) ≤ r) (hr₂ : r ≤ (i : ℝ)+1) :
    l ≤ i ∧ i+1 ≤ u := by
  constructor
  · by_contra! h
    have j : ((i+1 : ℤ) : ℝ) ≤ l := by exact_mod_cast (show i+1 ≤ l by omega)
    push_cast at j
    linarith
  · by_contra! h
    have j : (u : ℝ) ≤ i := by exact_mod_cast (show u ≤ i by omega)
    linarith

theorem Bounds.whole_of_strict_mem (b : Bounds) (c : Cell) {p : Plane}
    (hp : p ∈ b.strict) (hc : p ∈ c.region) : b.whole c := by
  rcases hp with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  rcases hc with ⟨⟨j₁,j₂⟩,⟨j₃,j₄⟩,j₅,j₆⟩
  change ((c.x+1 : ℤ) : ℝ) ≥ p.1 at j₂
  change ((c.y+1 : ℤ) : ℝ) ≥ p.2 at j₄
  push_cast at j₂ j₄
  change ((c.x+c.y+c.bit+1 : ℤ) : ℝ) ≥ p.1+p.2 at j₆
  change ((c.x+c.y+c.bit : ℤ) : ℝ) ≤ p.1+p.2 at j₅
  rw [Int.cast_add] at j₆
  rw [Int.cast_one] at j₆
  exact ⟨(whole_interval h₁ h₂ j₁ j₂).1, (whole_interval h₁ h₂ j₁ j₂).2,
    (whole_interval h₃ h₄ j₃ j₄).1, (whole_interval h₃ h₄ j₃ j₄).2,
    (whole_interval h₅ h₆ j₅ j₆).1, (whole_interval h₅ h₆ j₅ j₆).2⟩

theorem Bounds.whole_subset (b : Bounds) (c : Cell) (h : b.whole c) :
    c.region ⊆ b.region := by
  intro p hp
  simp only [Bounds.whole] at h
  change (c.bounds.region : Set Plane) p at hp
  simp only [Bounds.region, Set.mem_ofPred_eq, between, Cell.bounds] at hp ⊢
  push_cast at hp
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  rcases hp with ⟨⟨j₁,j₂⟩,⟨j₃,j₄⟩,j₅,j₆⟩
  exact ⟨⟨le_trans (by exact_mod_cast h₁) j₁, le_trans j₂ (by exact_mod_cast h₂)⟩,
    ⟨le_trans (by exact_mod_cast h₃) j₃, le_trans j₄ (by exact_mod_cast h₄)⟩,
    le_trans (by exact_mod_cast h₅) j₅, le_trans j₆ (by exact_mod_cast h₆)⟩

theorem Bounds.whole_iff_center (b : Bounds) (c : Cell) :
    b.whole c ↔ c.center ∈ b.strict := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    have hc := c.center_strict
    simp only [Bounds.strict, Set.mem_ofPred_eq, Cell.bounds] at hc ⊢
    exact ⟨lt_of_le_of_lt (by exact_mod_cast h₁) hc.1,
      lt_of_lt_of_le hc.2.1 (by exact_mod_cast h₂),
      lt_of_le_of_lt (by exact_mod_cast h₃) hc.2.2.1,
      lt_of_lt_of_le hc.2.2.2.1 (by exact_mod_cast h₄),
      lt_of_le_of_lt (by exact_mod_cast h₅) hc.2.2.2.2.1,
      lt_of_lt_of_le hc.2.2.2.2.2 (by exact_mod_cast h₆)⟩
  · intro h
    exact b.whole_of_strict_mem c h (c.bounds.strict_subset c.center_strict)

private theorem whole_interval_of_interior {l u i : ℤ} {r : ℝ}
    (hl : (l : ℝ) ≤ r) (hu : r ≤ u) (hr₁ : (i : ℝ) < r) (hr₂ : r < (i : ℝ)+1) :
    l ≤ i ∧ i+1 ≤ u := by
  constructor
  · by_contra! h
    have j : ((i+1 : ℤ) : ℝ) ≤ l := by exact_mod_cast (show i+1 ≤ l by omega)
    push_cast at j
    linarith
  · by_contra! h
    have j : (u : ℝ) ≤ i := by exact_mod_cast (show u ≤ i by omega)
    linarith

theorem Bounds.whole_of_cell_interior (b : Bounds) (c : Cell) {p : Plane}
    (hp : p ∈ b.region) (hc : p ∈ c.bounds.strict) : b.whole c := by
  rcases hp with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩
  rcases hc with ⟨j₁,j₂,j₃,j₄,j₅,j₆⟩
  change p.1 < ((c.x+1 : ℤ) : ℝ) at j₂
  change p.2 < ((c.y+1 : ℤ) : ℝ) at j₄
  change p.1+p.2 < ((c.x+c.y+c.bit+1 : ℤ) : ℝ) at j₆
  push_cast at j₂ j₄
  rw [Int.cast_add, Int.cast_one] at j₆
  exact ⟨(whole_interval_of_interior h₁ h₂ j₁ j₂).1,
    (whole_interval_of_interior h₁ h₂ j₁ j₂).2,
    (whole_interval_of_interior h₃ h₄ j₃ j₄).1,
    (whole_interval_of_interior h₃ h₄ j₃ j₄).2,
    (whole_interval_of_interior h₅ h₆ j₅ j₆).1,
    (whole_interval_of_interior h₅ h₆ j₅ j₆).2⟩

theorem Bounds.whole_iff_subset (b : Bounds) (c : Cell) :
    b.whole c ↔ c.region ⊆ b.region := by
  constructor
  · exact b.whole_subset c
  · intro h
    exact b.whole_of_cell_interior c (h (c.bounds.strict_subset c.center_strict)) c.center_strict

private theorem Bounds.disjoint_cell_interior {b : Bounds} {c : Cell} (h : ¬ b.whole c) :
    Disjoint b.region c.bounds.strict := by
  rw [Set.disjoint_left]
  exact fun _ hp hc => h (b.whole_of_cell_interior c hp hc)

private theorem cell_cover (p : Plane) : ∃ c : Cell, p ∈ c.region := by
  let x := ⌊p.1⌋
  let y := ⌊p.2⌋
  have hx₁ : (x : ℝ) ≤ p.1 := Int.floor_le _
  have hy₁ : (y : ℝ) ≤ p.2 := Int.floor_le _
  have hx₂ : p.1 < (x : ℝ) + 1 := Int.lt_floor_add_one _
  have hy₂ : p.2 < (y : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases h : p.1 + p.2 ≤ (x : ℝ) + y + 1
  · refine ⟨⟨x,y,false⟩, ?_⟩
    change p ∈ (Cell.bounds ⟨x,y,false⟩).region
    simp [Bounds.region, between, Cell.bounds, Cell.bit, hx₁, hx₂.le, hy₁, hy₂.le, h]
    linarith
  · refine ⟨⟨x,y,true⟩, ?_⟩
    change p ∈ (Cell.bounds ⟨x,y,true⟩).region
    simp [Bounds.region, between, Cell.bounds, Cell.bit, hx₁, hx₂.le, hy₁, hy₂.le]
    exact ⟨by linarith, by linarith⟩

private theorem cell_strict_disjoint {c d : Cell} (h : c ≠ d) :
    Disjoint c.bounds.strict d.bounds.strict := by
  rw [Set.disjoint_left]
  intro p hp hq
  apply h
  rcases c with ⟨x,y,u⟩
  rcases d with ⟨x',y',v⟩
  simp only [Bounds.strict, Set.mem_ofPred_eq, Cell.bounds, Int.cast_add, Int.cast_one] at hp hq
  have hx : x = x' := by
    have h₁ : (x : ℝ) < (x' : ℝ)+1 := lt_trans hp.1 hq.2.1
    have h₂ : (x' : ℝ) < (x : ℝ)+1 := lt_trans hq.1 hp.2.1
    have j₁ : x < x' + 1 := by exact_mod_cast h₁
    have j₂ : x' < x + 1 := by exact_mod_cast h₂
    omega
  have hy : y = y' := by
    have h₁ : (y : ℝ) < (y' : ℝ)+1 := lt_trans hp.2.2.1 hq.2.2.2.1
    have h₂ : (y' : ℝ) < (y : ℝ)+1 := lt_trans hq.2.2.1 hp.2.2.2.1
    have j₁ : y < y' + 1 := by exact_mod_cast h₁
    have j₂ : y' < y + 1 := by exact_mod_cast h₂
    omega
  subst x'
  subst y'
  cases u <;> cases v <;> simp [Cell.bit] at hp hq ⊢ <;> linarith [hp.2.2.2.2.1,
    hp.2.2.2.2.2, hq.2.2.2.2.1, hq.2.2.2.2.2]

def Bounds.cells (b : Bounds) : Finset Cell :=
  (((Finset.Ico b.xlo b.xhi).product (Finset.Ico b.ylo b.yhi)).product Finset.univ
    |>.map ⟨fun z : (ℤ × ℤ) × Bool => ⟨z.1.1,z.1.2,z.2⟩, by
      rintro ⟨⟨x,y⟩,u⟩ ⟨⟨x',y'⟩,v⟩ h
      cases h
      rfl⟩).filter b.whole

@[simp] theorem Bounds.mem_cells (b : Bounds) (c : Cell) : c ∈ b.cells ↔ b.whole c := by
  rcases c with ⟨x,y,u⟩
  simp only [Bounds.cells, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨Finset.mem_map.mpr ⟨((x,y),u), ?_, rfl⟩, h⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, Finset.mem_univ _⟩
    simp only [Finset.mem_Ico]
    exact
      And.intro (And.intro h.1 (show x < b.xhi by have hx : x+1 ≤ b.xhi := h.2.1; omega))
        (And.intro h.2.2.1 (show y < b.yhi by have hy : y+1 ≤ b.yhi := h.2.2.2.1; omega))

def realization (s : Finset Cell) : Set Plane := ⋃ c ∈ s, c.region

theorem Bounds.realization_cells (b : Bounds) (h : b.strict.Nonempty) :
    realization b.cells = b.region := by
  have hsub : realization b.cells ⊆ b.region := by
    simp only [realization, Set.iUnion_subset_iff]
    exact fun c hc => b.whole_subset c ((b.mem_cells c).mp hc)
  have hclosed : IsClosed (realization b.cells) :=
    b.cells.finite_toSet.isClosed_biUnion fun c _ => c.bounds.closed
  have hcover : b.strict ⊆ realization b.cells := by
    intro p hp
    obtain ⟨c,hc⟩ := cell_cover p
    exact Set.mem_iUnion.2 ⟨c, Set.mem_iUnion.2 ⟨(b.mem_cells c).2
      (b.whole_of_strict_mem c hp hc), hc⟩⟩
  have hcl : closure b.strict = b.region := by
    -- The midpoint with a strict point satisfies every strict inequality.
    apply le_antisymm (closure_minimal (b.strict_subset) b.closed)
    intro p hp
    obtain ⟨q,hq⟩ := h
    have hseg : openSegment ℝ q p ⊆ b.strict := by
      rintro z ⟨a,c,ha,hc,hac,rfl⟩
      rcases hq with ⟨j₁,j₂,j₃,j₄,j₅,j₆⟩
      rcases hp with ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩
      change (_ < a*q.1+c*p.1) ∧ (a*q.1+c*p.1 < _) ∧
        (_ < a*q.2+c*p.2) ∧ (a*q.2+c*p.2 < _) ∧
        (_ < (a*q.1+c*p.1)+(a*q.2+c*p.2)) ∧ ((a*q.1+c*p.1)+(a*q.2+c*p.2) < _)
      exact ⟨by nlinarith [congrArg (fun t : ℝ => t * (b.xlo : ℝ)) hac, mul_lt_mul_of_pos_left j₁ ha, mul_le_mul_of_nonneg_left h₁ hc.le],
        by nlinarith [congrArg (fun t : ℝ => t * (b.xhi : ℝ)) hac, mul_lt_mul_of_pos_left j₂ ha, mul_le_mul_of_nonneg_left h₂ hc.le],
        by nlinarith [congrArg (fun t : ℝ => t * (b.ylo : ℝ)) hac, mul_lt_mul_of_pos_left j₃ ha, mul_le_mul_of_nonneg_left h₃ hc.le],
        by nlinarith [congrArg (fun t : ℝ => t * (b.yhi : ℝ)) hac, mul_lt_mul_of_pos_left j₄ ha, mul_le_mul_of_nonneg_left h₄ hc.le],
        by nlinarith [congrArg (fun t : ℝ => t * (b.slo : ℝ)) hac, mul_lt_mul_of_pos_left j₅ ha, mul_le_mul_of_nonneg_left h₅ hc.le],
        by nlinarith [congrArg (fun t : ℝ => t * (b.shi : ℝ)) hac, mul_lt_mul_of_pos_left j₆ ha, mul_le_mul_of_nonneg_left h₆ hc.le]⟩
    exact closure_mono hseg (segment_subset_closure_openSegment (right_mem_segment ℝ q p))
  exact le_antisymm hsub (hcl ▸ closure_minimal hcover hclosed)

/-- Index the two orientations in each strip by consecutive integers. -/
private def Cell.stripIndex (c : Cell) : ℤ := 2*c.y+c.bit

private def Cell.ofStrip (x j : ℤ) : Cell := ⟨x,j/2, j % 2 == 1⟩

private theorem Cell.bit_bounds (c : Cell) : 0 ≤ c.bit ∧ c.bit ≤ 1 := by
  rcases c with ⟨x,y,_|_⟩ <;> norm_num [Cell.bit]

@[simp] theorem Cell.ofStrip_index (c : Cell) : Cell.ofStrip c.x c.stripIndex = c := by
  rcases c with ⟨x,y,u⟩
  cases u
  · simp [Cell.ofStrip, Cell.stripIndex, Cell.bit]
  · simp [Cell.ofStrip, Cell.stripIndex, Cell.bit]
    omega

@[simp] theorem Cell.stripIndex_ofStrip (x j : ℤ) :
    (Cell.ofStrip x j).stripIndex = j := by
  by_cases h : j % 2 = 1
  · simp [Cell.ofStrip, Cell.stripIndex, Cell.bit, h]
    omega
  · simp [Cell.ofStrip, Cell.stripIndex, Cell.bit, h]
    omega

def Bounds.stripLo (b : Bounds) (x : ℤ) : ℤ := max (2*b.ylo) (2*(b.slo-x)-1)
def Bounds.stripHi (b : Bounds) (x : ℤ) : ℤ := min (2*b.yhi) (2*(b.shi-x)-1)

private theorem Bounds.whole_iff_strip (b : Bounds) (c : Cell) :
    b.whole c ↔ (c.x ∈ Finset.Ico b.xlo b.xhi ∧
      c.stripIndex ∈ Finset.Ico (b.stripLo c.x) (b.stripHi c.x)) := by
  have hb := c.bit_bounds
  simp only [Bounds.whole, Finset.mem_Ico, Bounds.stripLo, Bounds.stripHi, Cell.stripIndex,
    max_le_iff, lt_min_iff]
  omega

def Bounds.area (b : Bounds) : ℤ := b.cells.card

theorem Bounds.area_strips (b : Bounds) :
    b.area = ∑ x ∈ Finset.Ico b.xlo b.xhi,
      ((Finset.Ico (b.stripLo x) (b.stripHi x)).card : ℤ) := by
  let slices := (Finset.Ico b.xlo b.xhi).sigma
    fun x => Finset.Ico (b.stripLo x) (b.stripHi x)
  have hcard : b.cells.card = slices.card := by
    refine Finset.card_bij' (fun c _ => ⟨c.x,c.stripIndex⟩) (fun z _ => Cell.ofStrip z.1 z.2) ?_ ?_ ?_ ?_
    · intro c hc
      simpa only [slices, Finset.mem_sigma] using (b.whole_iff_strip c).mp ((b.mem_cells c).mp hc)
    · rintro ⟨x,j⟩ hz
      rw [Bounds.mem_cells, Bounds.whole_iff_strip, Cell.stripIndex_ofStrip]
      change (x ∈ Finset.Ico b.xlo b.xhi) ∧ (j ∈ Finset.Ico (b.stripLo x) (b.stripHi x))
      simpa only [slices, Finset.mem_sigma] using hz
    · intro c _
      exact c.ofStrip_index
    · rintro ⟨x,j⟩ _
      simp only [Cell.stripIndex_ofStrip]
      rfl
  rw [Bounds.area, hcard]
  simp only [slices, Finset.card_sigma, Nat.cast_sum]

def Bounds.swap (b : Bounds) : Bounds := ⟨b.ylo,b.yhi,b.xlo,b.xhi,b.slo,b.shi⟩
def Cell.swap (c : Cell) : Cell := ⟨c.y,c.x,c.upper⟩

private theorem Bounds.area_swap (b : Bounds) : b.swap.area = b.area := by
  unfold Bounds.area
  apply congrArg (fun k : ℕ => (k : ℤ))
  refine Finset.card_bij' (fun c _ => c.swap) (fun c _ => c.swap) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Bounds.mem_cells, Bounds.whole, Bounds.swap, Cell.swap, Cell.bit] at hc ⊢
    omega
  · intro c hc
    simp only [Bounds.mem_cells, Bounds.whole, Bounds.swap, Cell.swap, Cell.bit] at hc ⊢
    omega
  · intro c _
    rfl
  · intro c _
    rfl

def Bounds.reflect (b : Bounds) : Bounds :=
  ⟨-b.xhi,-b.xlo,-b.yhi,-b.ylo,-b.shi,-b.slo⟩

def Cell.reflect (c : Cell) : Cell := ⟨-c.x-1,-c.y-1,!c.upper⟩

theorem Bounds.area_reflect (b : Bounds) : b.reflect.area = b.area := by
  unfold Bounds.area
  apply congrArg (fun k : ℕ => (k : ℤ))
  refine Finset.card_bij' (fun c _ => c.reflect) (fun c _ => c.reflect) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,_|_⟩ hc <;>
      simp [Bounds.mem_cells, Bounds.whole, Bounds.reflect, Cell.reflect, Cell.bit] at hc ⊢ <;> omega
  · rintro ⟨x,y,_|_⟩ hc <;>
      simp [Bounds.mem_cells, Bounds.whole, Bounds.reflect, Cell.reflect, Cell.bit] at hc ⊢ <;> omega
  · rintro ⟨x,y,_|_⟩ _ <;> simp [Cell.reflect]
  · rintro ⟨x,y,_|_⟩ _ <;> simp [Cell.reflect]

def hex (n : ℤ) : Bounds := ⟨-n,n,-n,n,-n,n⟩
def top (n m : ℤ) : Bounds := {hex n with ylo := n-m}
private def bottom (n m : ℤ) : Bounds := {hex n with yhi := m-n}
def middle (n m r : ℤ) : Bounds := {hex n with ylo := r-n, yhi := n-m}
def left (n m w : ℤ) : Bounds := {hex n with yhi := n-m, xhi := w}
def right (n m w : ℤ) : Bounds := {hex n with yhi := n-m, xlo := w}

private theorem split_sum (f : ℤ → ℤ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ i ∈ Finset.Ico a c, f i) =
    (∑ i ∈ Finset.Ico a b, f i) + ∑ i ∈ Finset.Ico b c, f i := by
  rw [← Finset.sum_union]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_Ico]
    omega
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_Ico] at hi hj
    omega

private theorem sum_difference (f : ℤ → ℤ) (a : ℤ) (k : ℕ) :
    (∑ i ∈ Finset.Ico a (a+k), (f (i+1)-f i)) = f (a+k)-f a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, split_sum _ (b := a+k) (by omega) (by omega), ih]
    have he : Finset.Ico (a+k) (a+k+1) = {a+k} := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [he, Finset.sum_singleton]
    ring

private theorem sum_difference_of_le (f : ℤ → ℤ) {a b : ℤ} (h : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (f (i+1)-f i)) = f b-f a := by
  have he : a + ((b-a).toNat : ℤ) = b := by omega
  simpa only [he] using sum_difference f a (b-a).toNat

private theorem sum_strip_hex_positive {a b n : ℤ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ n) :
    (∑ x ∈ Finset.Ico a b, ((Finset.Ico ((hex n).stripLo x) ((hex n).stripHi x)).card : ℤ))
      = (4*n*b-b^2)-(4*n*a-a^2) := by
  rw [← sum_difference_of_le (fun x => 4*n*x-x^2) hab]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_Ico.mp hx
  simp only [hex, Bounds.stripLo, Bounds.stripHi]
  rw [max_eq_left (by omega), min_eq_right (by omega),
    Int.card_Ico_of_le _ _ (show 2 * -n ≤ 2 * (n-x)-1 by omega)]
  ring

private theorem sum_strip_hex_negative {a b n : ℤ} (hab : a ≤ b) (ha : -n ≤ a) (hb : b ≤ 0) :
    (∑ x ∈ Finset.Ico a b, ((Finset.Ico ((hex n).stripLo x) ((hex n).stripHi x)).card : ℤ))
      = (4*n*b+b^2)-(4*n*a+a^2) := by
  rw [← sum_difference_of_le (fun x => 4*n*x+x^2) hab]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.mem_Ico.mp hx
  simp only [hex, Bounds.stripLo, Bounds.stripHi]
  rw [max_eq_right (by omega), min_eq_left (by omega),
    Int.card_Ico_of_le _ _ (show 2 * (-n-x)-1 ≤ 2*n by omega)]
  ring

theorem hex_area {n : ℤ} (hn : 0 ≤ n) : (hex n).area = 6*n^2 := by
  rw [Bounds.area_strips]
  change (∑ x ∈ Finset.Ico (-n) n, _) = _
  rw [split_sum _ (b := 0) (by omega) hn,
    sum_strip_hex_negative (by omega) (by omega) le_rfl,
    sum_strip_hex_positive hn le_rfl le_rfl]
  ring

theorem top_area_cells {n m : ℤ} (hm : 0 ≤ m) (hmn : m ≤ n) :
    (top n m).area = areaInTriangles (topTrapezoid n m) := by
  rw [← Bounds.area_swap, Bounds.area_strips, Defect.top_area]
  change (∑ x ∈ Finset.Ico (n-m) n,
    ((Finset.Ico ((hex n).stripLo x) ((hex n).stripHi x)).card : ℤ)) = _
  rw [sum_strip_hex_positive (by omega) (by omega) le_rfl]
  ring

private theorem bottom_area_cells {n m : ℤ} (hm : 0 ≤ m) (hmn : m ≤ n) :
    (bottom n m).area = (n+m)^2-n^2 := by
  rw [← Bounds.area_reflect]
  have he : (bottom n m).reflect = top n m := by
    simp [Bounds.reflect, bottom, top, hex]
  rw [he, top_area_cells hm hmn, Defect.top_area]

private theorem right_area_cells {n m w : ℤ} (hm : 0 ≤ w) (hwm : w ≤ m) (hmn : m ≤ n) :
    (right n m w).area = areaInTriangles (rightAtNonnegative n m w) := by
  rw [Bounds.area_strips, right_area_nonnegative]
  change (∑ x ∈ Finset.Ico w n, _) = _
  rw [split_sum _ (b := m) hwm hmn]
  have hlo : (∑ x ∈ Finset.Ico w m,
      ((Finset.Ico ((right n m w).stripLo x) ((right n m w).stripHi x)).card : ℤ)) =
      (m-w)*(2*(2*n-m)) := by
    rw [show (m-w)*(2*(2*n-m)) = m*(2*(2*n-m))-w*(2*(2*n-m)) by ring,
      ← sum_difference_of_le (fun x => x*(2*(2*n-m))) hwm]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_Ico.mp hx
    simp only [right, hex, Bounds.stripLo, Bounds.stripHi]
    rw [max_eq_left (by omega), min_eq_left (by omega),
      Int.card_Ico_of_le _ _ (show 2 * -n ≤ 2 * (n-m) by omega)]
    ring
  have hhi : (∑ x ∈ Finset.Ico m n,
      ((Finset.Ico ((right n m w).stripLo x) ((right n m w).stripHi x)).card : ℤ)) =
      (4*n*n-n^2)-(4*n*m-m^2) := by
    rw [← sum_difference_of_le (fun x => 4*n*x-x^2) hmn]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := Finset.mem_Ico.mp hx
    simp only [right, hex, Bounds.stripLo, Bounds.stripHi]
    rw [max_eq_left (by omega), min_eq_right (by omega),
    Int.card_Ico_of_le _ _ (show 2 * -n ≤ 2 * (n-x)-1 by omega)]
    ring
  rw [hlo, hhi]
  ring

structure Pieces where
  first : Finset Cell
  second : Finset Cell
  third : Finset Cell

def Pieces.Partitions (p : Pieces) (n : ℤ) : Prop :=
  p.first ∪ p.second ∪ p.third = (hex n).cells ∧
  Disjoint p.first p.second ∧ Disjoint p.first p.third ∧ Disjoint p.second p.third ∧
  p.first.Nonempty ∧ p.second.Nonempty ∧ p.third.Nonempty ∧
  Convex ℝ (realization p.first) ∧ Convex ℝ (realization p.second) ∧
  Convex ℝ (realization p.third)

def doubledDefect (p : Pieces) : ℤ := 2 * spread p.first.card p.second.card p.third.card

def pieces (a b c : Bounds) : Pieces := ⟨a.cells,b.cells,c.cells⟩

private theorem Bounds.convex_cells (b : Bounds) {c : Cell} (h : b.whole c) :
    b.cells.Nonempty ∧ Convex ℝ (realization b.cells) :=
  ⟨⟨c,(b.mem_cells c).mpr h⟩,
    b.realization_cells ⟨c.center,(b.whole_iff_center c).mp h⟩ ▸ b.convex⟩

theorem Pieces.card_sum {p : Pieces} {n : ℤ} (h : p.Partitions n) :
    (p.first.card : ℤ) + p.second.card + p.third.card = (hex n).area := by
  have hu : Disjoint (p.first ∪ p.second) p.third := Finset.disjoint_union_left.mpr ⟨h.2.2.1,h.2.2.2.1⟩
  have he := congrArg Finset.card h.1
  rw [Finset.card_union_of_disjoint hu, Finset.card_union_of_disjoint h.2.1] at he
  unfold Bounds.area
  exact_mod_cast he

private def parallel (n m r : ℤ) : Pieces := pieces (top n m) (bottom n r) (middle n m r)

private theorem parallel_partitions {n m r : ℤ} (hm : 0 < m) (hmn : m < n)
    (hr : 0 < r) (hrn : r < n) : (parallel n m r).Partitions n := by
  have ht := (top n m).convex_cells (c := ⟨0,n-m,false⟩) (by
    simp [top, hex, Bounds.whole, Cell.bit]; omega)
  have hb := (bottom n r).convex_cells (c := ⟨0,r-n-1,true⟩) (by
    simp [bottom, hex, Bounds.whole, Cell.bit]; omega)
  have hc := (middle n m r).convex_cells (c := ⟨0,0,false⟩) (by
    simp [middle, hex, Bounds.whole, Cell.bit]; omega)
  refine ⟨?_,?_,?_,?_,ht.1,hb.1,hc.1,ht.2,hb.2,hc.2⟩
  · ext c
    simp only [parallel, pieces, Finset.mem_union, Bounds.mem_cells,
      Bounds.whole, hex, top, bottom, middle]
    omega
  all_goals
    rw [Finset.disjoint_left]
    intro c
    simp only [parallel, pieces, Bounds.mem_cells, Bounds.whole, hex, top, bottom, middle]
    omega

private theorem parallel_defect {n m r : ℤ} (hm : 0 < m) (hmn : m < n)
    (hr : 0 < r) (hrn : r < n) :
    doubledDefect (parallel n m r) = fullDefect n (n+m) (n+r) := by
  have hs := Pieces.card_sum (parallel_partitions hm hmn hr hrn)
  rw [hex_area (by omega)] at hs
  change (top n m).area + (bottom n r).area + (middle n m r).area = _ at hs
  change 2 * spread (top n m).area (bottom n r).area (middle n m r).area = _
  rw [top_area_cells hm.le hmn.le, Defect.top_area, bottom_area_cells hr.le hrn.le] at hs ⊢
  simp only [fullDefect, deviation, spread]
  omega

def tCut (n m w : ℤ) : Pieces := pieces (top n m) (right n m w) (left n m w)

private theorem tCut_partitions {n m w : ℤ} (hm : 0 < m) (hmn : m < n)
    (hw : 0 ≤ w) (hwm : w < m) : (tCut n m w).Partitions n := by
  have ht := (top n m).convex_cells (c := ⟨0,n-m,false⟩) (by
    simp [top, hex, Bounds.whole, Cell.bit]; omega)
  have hb := (right n m w).convex_cells (c := ⟨w,0,false⟩) (by
    simp [right, hex, Bounds.whole, Cell.bit]; omega)
  have hc := (left n m w).convex_cells (c := ⟨-1,0,false⟩) (by
    simp [left, hex, Bounds.whole, Cell.bit]; omega)
  refine ⟨?_,?_,?_,?_,ht.1,hb.1,hc.1,ht.2,hb.2,hc.2⟩
  · ext c
    simp only [tCut, pieces, Finset.mem_union, Bounds.mem_cells,
      Bounds.whole, hex, top, right, left]
    omega
  all_goals
    rw [Finset.disjoint_left]
    intro c
    simp only [tCut, pieces, Bounds.mem_cells, Bounds.whole, hex, top, right, left]
    omega

private theorem tCut_best_defect {n m : ℤ} (hm : 0 < m) (hmn : m < n) :
    doubledDefect (tCut n m (bestOffset m)) = tDefect n (n+m) := by
  let w := bestOffset m
  obtain ⟨hw,hwm,_⟩ := offset_spec hm
  have hs := Pieces.card_sum (tCut_partitions hm hmn hw hwm)
  rw [hex_area (by omega)] at hs
  change (top n m).area + (right n m w).area + (left n m w).area = _ at hs
  change 2 * spread (top n m).area (right n m w).area (left n m w).area = _
  rw [top_area_cells hm.le hmn.le, right_area_cells hw hwm.le hmn.le] at hs ⊢
  have h := short_t_defect_attained hm hmn
  dsimp only at h
  unfold spread at h ⊢
  omega

/-- Squared Euclidean distance in the axial basis. Congruence allows all
Euclidean motions, including reflection and motions that do not preserve the lattice. -/
def Congruent (s t : Set Plane) : Prop :=
  ∃ f : Plane ≃ Plane, f '' s = t ∧ ∀ p q, normSq (f p - f q) = normSq (p-q)

def MaxSpan (s : Set Plane) (v : ℝ) : Prop :=
  (∀ p ∈ s, ∀ q ∈ s, normSq (p-q) ≤ v) ∧ ∃ p ∈ s, ∃ q ∈ s, normSq (p-q) = v

theorem MaxSpan.eq_of_congruent {s t : Set Plane} {v w : ℝ}
    (hs : MaxSpan s v) (ht : MaxSpan t w) (h : Congruent s t) : v = w := by
  obtain ⟨f,himg,hd⟩ := h
  obtain ⟨p,hp,q,hq,he⟩ := hs.2
  obtain ⟨r,hr,z,hz,hf⟩ := ht.2
  have fp : f p ∈ t := himg ▸ Set.mem_image_of_mem f hp
  have fq : f q ∈ t := himg ▸ Set.mem_image_of_mem f hq
  have hr' : r ∈ f '' s := himg.symm ▸ hr
  have hz' : z ∈ f '' s := himg.symm ▸ hz
  obtain ⟨r',hr',rfl⟩ := hr'
  obtain ⟨z',hz',rfl⟩ := hz'
  have h₁ := ht.1 (f p) fp (f q) fq
  have h₂ := hs.1 r' hr' z' hz'
  rw [hd, he] at h₁
  rw [hd] at hf
  linarith

private theorem top_maxSpan {n m : ℤ} (hm : 0 < m) (hmn : m < n) :
    MaxSpan (top n m).region (((n:ℝ)+m)^2) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmn' : (m:ℝ) < n := by exact_mod_cast hmn
  constructor
  · intro p hp q hq
    simp only [top, hex, Bounds.region, between, Set.mem_ofPred_eq, Int.cast_neg,
      Int.cast_sub] at hp hq
    let d : ℝ := |p.2-q.2|
    let u : ℝ := p.1-q.1+(p.2-q.2)/2
    have hd : 0 ≤ d := abs_nonneg _
    have hd' : d ≤ m := by
      dsimp [d]
      rw [abs_le]
      exact ⟨by linarith [hp.2.1.1,hq.2.1.2], by linarith [hp.2.1.2,hq.2.1.1]⟩
    have hsum : 2*((n:ℝ)-m)+d ≤ p.2+q.2 := by
      dsimp [d]
      rw [abs_eq_max_neg, add_max, max_le_iff]
      exact ⟨by linarith [hq.2.1.1], by linarith [hp.2.1.1]⟩
    have hu : |u| ≤ (n:ℝ)+m-d/2 := by
      dsimp [u]
      rw [abs_le]
      exact ⟨by linarith [hp.1.1,hq.2.2.2], by linarith [hq.1.1,hp.2.2.2]⟩
    -- Compare the squared horizontal and vertical components.
    have hu' : u^2 ≤ ((n:ℝ)+m-d/2)^2 := by
      apply (sq_le_sq).mpr
      rwa [abs_of_nonneg (show 0 ≤ (n:ℝ)+m-d/2 by linarith)]
    have he : d^2 = (p.2-q.2)^2 := sq_abs _
    have hh := mul_nonneg hd (show 0 ≤ (n:ℝ)+m-d by linarith)
    simp only [normSq, Prod.fst_sub, Prod.snd_sub]
    dsimp [u] at hu'
    nlinarith
  · refine ⟨((-n:ℝ), (n:ℝ)-m), ?_, ((m:ℝ), (n:ℝ)-m), ?_, ?_⟩
    · simp [top, hex, Bounds.region, between] ; (repeat' constructor) <;> linarith
    · simp [top, hex, Bounds.region, between] ; (repeat' constructor) <;> linarith
    · simp [normSq]
      ring

private theorem bottom_maxSpan {n m : ℤ} (hm : 0 < m) (hmn : m < n) :
    MaxSpan (bottom n m).region (((n:ℝ)+m)^2) := by
  have flip (p : Plane) : p ∈ (bottom n m).region ↔ -p ∈ (top n m).region := by
    simp [top, bottom, hex, Bounds.region, between]
    constructor <;> rintro ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ <;>
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have hflip (p q : Plane) : normSq (-p - -q) = normSq (p-q) := by
    simp [normSq]
    ring
  obtain ⟨hu,p,hp,q,hq,he⟩ := top_maxSpan hm hmn
  constructor
  · intro a ha b hb
    rw [← hflip]
    exact hu (-a) ((flip a).mp ha) (-b) ((flip b).mp hb)
  · refine ⟨-p, (flip (-p)).mpr (by simpa), -q, (flip (-q)).mpr (by simpa), ?_⟩
    rwa [hflip]

private theorem middle_maxSpan {n m r : ℤ} (hm : 0 < m) (hmn : m < n)
    (hr : 0 < r) (hrn : r < n) : MaxSpan (middle n m r).region (4*(n:ℝ)^2) := by
  have hn : (0:ℝ) ≤ n := by exact_mod_cast (show 0 ≤ n by omega)
  have hm' : (m:ℝ) < n := by exact_mod_cast hmn
  have hr' : (r:ℝ) < n := by exact_mod_cast hrn
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hr₀ : (0:ℝ) < r := by exact_mod_cast hr
  constructor
  · intro p hp q hq
    simp only [middle, hex, Bounds.region, between, Set.mem_ofPred_eq, Int.cast_neg,
      Int.cast_sub] at hp hq
    let a : ℝ := p.1-q.1
    let b : ℝ := p.2-q.2
    have ha : |a| ≤ 2*(n:ℝ) := abs_le.mpr ⟨by linarith [hp.1.1,hq.1.2],
      by linarith [hp.1.2,hq.1.1]⟩
    have hb : |b| ≤ 2*(n:ℝ) := abs_le.mpr ⟨by linarith [hp.2.1.1,hq.2.1.2],
      by linarith [hp.2.1.2,hq.2.1.1]⟩
    have hab : |a+b| ≤ 2*(n:ℝ) := abs_le.mpr ⟨by linarith [hp.2.2.1,hq.2.2.2],
      by linarith [hp.2.2.2,hq.2.2.1]⟩
    have sq (x : ℝ) (hx : |x| ≤ 2*(n:ℝ)) : x^2 ≤ (2*(n:ℝ))^2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith : 0 ≤ 2*(n:ℝ))])
    change a^2+a*b+b^2 ≤ _
    rcases le_total 0 a with ha' | ha' <;> rcases le_total 0 b with hb' | hb'
    · nlinarith [sq _ hab, mul_nonneg ha' hb']
    · rcases le_total a (-b) with h | h
      · nlinarith [sq _ hb, mul_nonpos_of_nonneg_of_nonpos ha' (show a+b ≤ 0 by linarith)]
      · nlinarith [sq _ ha, mul_nonpos_of_nonpos_of_nonneg hb' (show 0 ≤ a+b by linarith)]
    · rcases le_total b (-a) with h | h
      · nlinarith [sq _ ha, mul_nonpos_of_nonneg_of_nonpos hb' (show a+b ≤ 0 by linarith)]
      · nlinarith [sq _ hb, mul_nonpos_of_nonpos_of_nonneg ha' (show 0 ≤ a+b by linarith)]
    · nlinarith [sq _ hab, mul_nonneg_of_nonpos_of_nonpos ha' hb']
  · refine ⟨((n:ℝ),0), ?_, ((-n:ℝ),0), ?_, ?_⟩
    · simp [middle, hex, Bounds.region, between] ; (repeat' constructor) <;> linarith
    · simp [middle, hex, Bounds.region, between] ; (repeat' constructor) <;> linarith
    · simp [normSq]
      ring

def Pieces.Noncongruent (p : Pieces) : Prop :=
  ¬ Congruent (realization p.first) (realization p.second) ∧
  ¬ Congruent (realization p.first) (realization p.third) ∧
  ¬ Congruent (realization p.second) (realization p.third)

def Attainable (n d : ℤ) : Prop :=
  ∃ p : Pieces, p.Partitions n ∧ p.Noncongruent ∧ doubledDefect p = d

private theorem Bounds.realization_of_cell (b : Bounds) (c : Cell) (hc : b.whole c) :
    realization b.cells = b.region :=
  b.realization_cells ⟨c.center, (b.whole_iff_center c).mp hc⟩

theorem Pieces.realization_cover {p : Pieces} {n : ℤ} (hn : 0 < n)
    (hp : p.Partitions n) :
    realization p.first ∪ realization p.second ∪ realization p.third = (hex n).region := by
  have hh := (hex n).realization_of_cell ⟨0,0,false⟩ (by
    simp [hex, Bounds.whole, Cell.bit]; omega)
  rw [← hh, ← hp.1]
  ext z
  simp only [Set.mem_union, realization, Set.mem_iUnion, Finset.mem_union, exists_prop]
  constructor
  · rintro ((⟨c,hc,hz⟩ | ⟨c,hc,hz⟩) | ⟨c,hc,hz⟩)
    · exact ⟨c,Or.inl (Or.inl hc),hz⟩
    · exact ⟨c,Or.inl (Or.inr hc),hz⟩
    · exact ⟨c,Or.inr hc,hz⟩
  · rintro ⟨c,(hc | hc) | hc,hz⟩
    · exact Or.inl (Or.inl ⟨c,hc,hz⟩)
    · exact Or.inl (Or.inr ⟨c,hc,hz⟩)
    · exact Or.inr ⟨c,hc,hz⟩

private theorem parallel_noncongruent {n m r : ℤ} (hm : 0 < m) (hmr : m < r) (hrn : r < n) :
    (parallel n m r).Noncongruent := by
  have hmn : m < n := by omega
  have hr : 0 < r := by omega
  have ht := (top n m).realization_of_cell ⟨0,n-m,false⟩ (by
    simp [top, hex, Bounds.whole, Cell.bit]; omega)
  have hb := (bottom n r).realization_of_cell ⟨0,r-n-1,true⟩ (by
    simp [bottom, hex, Bounds.whole, Cell.bit]; omega)
  have hc := (middle n m r).realization_of_cell ⟨0,0,false⟩ (by
    simp [middle, hex, Bounds.whole, Cell.bit]; omega)
  have hTop := top_maxSpan hm hmn
  have hBot := bottom_maxSpan hr hrn
  have hMid := middle_maxSpan hm hmn hr hrn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmr' : (m:ℝ) < r := by exact_mod_cast hmr
  have hrn' : (r:ℝ) < n := by exact_mod_cast hrn
  change ¬ Congruent (realization (top n m).cells) (realization (bottom n r).cells) ∧
    ¬ Congruent (realization (top n m).cells) (realization (middle n m r).cells) ∧
    ¬ Congruent (realization (bottom n r).cells) (realization (middle n m r).cells)
  rw [ht,hb,hc]
  have hlt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a^2 < b^2 :=
    (sq_lt_sq₀ ha (ha.trans hab.le)).mpr hab
  have h₁ := hlt (show 0 ≤ (n:ℝ)+m by linarith) (show (n:ℝ)+m < (n:ℝ)+r by linarith)
  have h₂ := hlt (show 0 ≤ (n:ℝ)+r by linarith) (show (n:ℝ)+r < 2*(n:ℝ) by linarith)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have he := hTop.eq_of_congruent hBot h
    linarith
  · have he := hTop.eq_of_congruent hMid h
    nlinarith
  · have he := hBot.eq_of_congruent hMid h
    nlinarith

private theorem parallel_witness {n x y : ℤ} (hx : n < x) (hxy : x < y) (hy : y < 2*n) :
    Attainable n (fullDefect n x y) := by
  have hp := parallel_partitions (show 0 < x-n by omega) (show x-n < n by omega)
    (show 0 < y-n by omega) (show y-n < n by omega)
  have hnc := parallel_noncongruent (show 0 < x-n by omega)
    (show x-n < y-n by omega) (show y-n < n by omega)
  have hd := parallel_defect (show 0 < x-n by omega) (show x-n < n by omega)
    (show 0 < y-n by omega) (show y-n < n by omega)
  rw [show n+(x-n) = x by omega, show n+(y-n) = y by omega] at hd
  exact ⟨parallel n (x-n) (y-n),hp,hnc,hd⟩

private theorem parallel_floor_witness {n k : ℤ} (hn : 4 ≤ n) (hk : 0 ≤ k)
    (hl : k^2 ≤ 3*n^2) (hu : 3*n^2 < (k+1)^2) :
    Attainable n (fullDefect n k (k+1)) := by
  obtain ⟨_,hkn,_,hs⟩ := floor_range (by omega) hk hl hu
  exact parallel_witness hkn (by omega) (hs.mpr hn)
private theorem minimum_from_remaining_geometry {n k : ℤ}
    (hn : 2 ≤ n) (hk : 0 ≤ k) (hl : k^2 ≤ 3*n^2) (hu : 3*n^2 < (k+1)^2)
    (classification : ∀ d, Attainable n d →
      3*n^2 ≤ d ∨ 2*(12*n-5) ≤ d ∨
      (∃ x, n < x ∧ x < 2*n ∧ tDefect n x ≤ d) ∨
      (∃ x y, n < x ∧ x < y ∧ y < 2*n ∧ d = fullDefect n x y))
    (tNoncongruent : ∀ m, 0 < m → m < n → (tCut n m (bestOffset m)).Noncongruent) :
    Attainable n (candidate n k) ∧ ∀ d, Attainable n d → candidate n k ≤ d := by
  apply minimum_of_classification (Attainable n) hn hk hl hu classification ?_
    (fun h => parallel_floor_witness h hk hl hu)
  intro x hx hxx
  let m := x-n
  have hm : 0 < m := by dsimp [m]; omega
  have hmn : m < n := by dsimp [m]; omega
  obtain ⟨hw,hwm,_⟩ := offset_spec hm
  have hd := tCut_best_defect hm hmn
  rw [show n+m = x by dsimp [m]; omega] at hd
  exact ⟨tCut n m (bestOffset m),tCut_partitions hm hmn hw hwm,tNoncongruent m hm hmn,hd⟩

/-- The axial Gram form is ordinary squared distance after a change of coordinates. -/
noncomputable def cartesian (p : Plane) : Plane :=
  (p.1+p.2/2, Real.sqrt 3/2*p.2)

private theorem cartesian_distance_sq (p q : Plane) :
    (cartesian p - cartesian q).1^2 + (cartesian p - cartesian q).2^2 = normSq (p-q) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  simp only [cartesian, normSq, Prod.fst_sub, Prod.snd_sub]
  ring_nf
  rw [h]
  ring
theorem minimum_at_source_floor (n : ℕ) (hn : 2 ≤ n)
    (classification : ∀ d, Attainable n d →
      3*(n:ℤ)^2 ≤ d ∨ 2*(12*(n:ℤ)-5) ≤ d ∨
      (∃ x : ℤ, (n:ℤ) < x ∧ x < 2*n ∧ tDefect n x ≤ d) ∨
      (∃ x y : ℤ, (n:ℤ) < x ∧ x < y ∧ y < 2*n ∧ d = fullDefect n x y))
    (tNoncongruent : ∀ m : ℤ, 0 < m → m < n → (tCut n m (bestOffset m)).Noncongruent) :
    let k : ℤ := (⌊(n : ℝ) * Real.sqrt 3⌋₊ : ℕ)
    Attainable n (candidate n k) ∧ ∀ d, Attainable n d → candidate n k ≤ d := by
  dsimp only
  rw [source_floor]
  obtain ⟨hk,hl,hu⟩ := nat_sqrt_bracket n
  exact minimum_from_remaining_geometry (by exact_mod_cast hn) hk hl hu classification tNoncongruent

end D5.S3.Geometry.Polygons.Roldan.Lattice
