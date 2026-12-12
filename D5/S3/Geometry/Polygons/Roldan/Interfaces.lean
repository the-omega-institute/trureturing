/- GID: D5/S3/Geometry/Polygons/Roldan/Interfaces
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Lattice interfaces and the two-chord and Y partition forms. -/

import D5.S3.Geometry.Polygons.Roldan.Lattice

/-! Lattice interfaces and the two-chord and Y partition forms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.Interfaces

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice

/-- Integer levels of these three coordinates are the lines of the triangular lattice. -/
inductive Axis where
  | x | y | sum
  deriving DecidableEq

def Axis.coord : Axis → Plane → ℝ
  | .x, p => p.1
  | .y, p => p.2
  | .sum, p => p.1 + p.2

def Axis.lo : Axis → Cell → ℤ
  | .x, c => c.x
  | .y, c => c.y
  | .sum, c => c.x + c.y + c.bit

def Axis.line (a : Axis) (k : ℤ) : Set Plane := {p | a.coord p = k}

def Axis.lower (a : Axis) (k : ℤ) : Set Plane := {p | a.coord p ≤ k}

def Axis.upper (a : Axis) (k : ℤ) : Set Plane := {p | (k : ℝ) ≤ a.coord p}

def latticePoint (x y : ℤ) : Plane := (x, y)

def IsLatticePoint (p : Plane) : Prop := ∃ x y : ℤ, p = latticePoint x y

def piece (p : Pieces) (i : Fin 3) : Set Plane :=
  realization (![p.first, p.second, p.third] i)

/-- The first cut takes one side of a lattice line. The second cut clips
    both sides of another lattice line to the remainder. -/
def TwoChordForm (n : ℤ) (p : Pieces) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (a b : Axis) (k l : ℤ) (upperFirst : Bool),
    let H := (hex n).region
    let near := if upperFirst then a.upper k else a.lower k
    let far := if upperFirst then a.lower k else a.upper k
    piece p (σ 0) = H ∩ near ∧
    piece p (σ 1) = H ∩ far ∩ b.lower l ∧
    piece p (σ 2) = H ∩ far ∩ b.upper l

/-- The class-A cones have boundary rays in the directions 0°, 120°, 240°.
    Reversing all six inequalities gives the opposite class. -/
def YForm (n : ℤ) (p : Pieces) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (x y : ℤ) (opposite : Bool),
    latticePoint x y ∈ (hex n).strict ∧
    let H := (hex n).region
    let lower := if opposite then Axis.upper else Axis.lower
    let upper := if opposite then Axis.lower else Axis.upper
    piece p (σ 0) = H ∩ upper .y y ∩ upper .sum (x + y) ∧
    piece p (σ 1) = H ∩ lower .x x ∩ lower .sum (x + y) ∧
    piece p (σ 2) = H ∩ upper .x x ∩ lower .y y

/-- Theorem 1 of arXiv:2612.12915v1 as a target proposition on whole-cell
    partitions. The three closed pieces may share boundary points. -/
def ExhaustiveClassification : Prop :=
  ∀ (n : ℤ) (p : Pieces), 0 < n → p.Partitions n → TwoChordForm n p ∨ YForm n p

private theorem mem_realization {s : Finset Cell} {p : Plane} :
    p ∈ realization s ↔ ∃ c ∈ s, p ∈ c.region := by
  simp only [realization, Set.mem_iUnion, exists_prop]

private theorem cell_mem_coord {c : Cell} {p : Plane} (hp : p ∈ c.region)
    (a : Axis) : (a.lo c : ℝ) ≤ a.coord p ∧ a.coord p ≤ (a.lo c : ℝ) + 1 := by
  rcases hp with ⟨hx, hy, hs⟩
  cases a
  · exact ⟨hx.1, by simpa [Axis.lo, Axis.coord, Cell.bounds] using hx.2⟩
  · exact ⟨hy.1, by simpa [Axis.lo, Axis.coord, Cell.bounds] using hy.2⟩
  · exact ⟨hs.1, by simpa [Axis.lo, Axis.coord, Cell.bounds] using hs.2⟩

private theorem cell_strict_of_coords {c : Cell} {p : Plane}
    (h : ∀ a : Axis, (a.lo c : ℝ) < a.coord p ∧ a.coord p < (a.lo c : ℝ) + 1) :
    p ∈ c.bounds.strict := by
  have hx := h .x
  have hy := h .y
  have hs := h .sum
  simp only [Axis.lo, Axis.coord] at hx hy hs
  simpa only [Bounds.strict, Set.mem_ofPred_eq, Cell.bounds, Int.cast_add, Int.cast_one]
    using And.intro hx.1 (And.intro hx.2 (And.intro hy.1 (And.intro hy.2 hs)))

private theorem lo_distinguishes {c d : Cell} (h : ∀ a : Axis, a.lo c = a.lo d) : c = d := by
  have hx := h .x
  have hy := h .y
  have hs := h .sum
  rcases c with ⟨x,y,u⟩
  rcases d with ⟨x',y',v⟩
  change x = x' at hx
  change y = y' at hy
  subst x'
  subst y'
  cases u <;> cases v <;> simp_all [Axis.lo, Cell.bit]

private theorem latticePoint_of_two_levels {p : Plane} {a b : Axis} (hab : a ≠ b)
    {k l : ℤ} (ha : p ∈ a.line k) (hb : p ∈ b.line l) : IsLatticePoint p := by
  rcases p with ⟨x,y⟩
  cases a <;> cases b <;> simp_all [Axis.line, Axis.coord]
  · exact ⟨k, l, rfl⟩
  · exact ⟨k, l-k, Prod.ext rfl (by simp [latticePoint]; linarith)⟩
  · exact ⟨l, k, rfl⟩
  · exact ⟨l-k, k, Prod.ext (by simp [latticePoint]; linarith) rfl⟩
  · exact ⟨l, k-l, Prod.ext rfl (by simp [latticePoint]; linarith)⟩
  · exact ⟨k-l, l, Prod.ext (by simp [latticePoint]; linarith) rfl⟩

private theorem consecutive_of_overlap {i j : ℤ} {r : ℝ} (hij : i < j)
    (hi : r ≤ (i : ℝ) + 1) (hj : (j : ℝ) ≤ r) : j = i + 1 ∧ r = j := by
  have h : j ≤ i + 1 := by exact_mod_cast hj.trans hi
  have he : j = i + 1 := by omega
  exact ⟨he, le_antisymm (by simpa [he] using hi) hj⟩

private theorem cell_overlap {c d : Cell} (hne : c ≠ d) {p : Plane}
    (hc : p ∈ c.region) (hd : p ∈ d.region) :
    ∃ a : Axis, (a.lo d = a.lo c + 1 ∧ p ∈ a.line (a.lo d)) ∨
      (a.lo c = a.lo d + 1 ∧ p ∈ a.line (a.lo c)) := by
  have h : ∃ a : Axis, a.lo c ≠ a.lo d := by
    by_contra! he
    exact hne (lo_distinguishes he)
  obtain ⟨a, ha⟩ := h
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · exact ⟨a, Or.inl (consecutive_of_overlap hlt (cell_mem_coord hc a).2
      (cell_mem_coord hd a).1)⟩
  · exact ⟨a, Or.inr (consecutive_of_overlap hgt (cell_mem_coord hd a).2
      (cell_mem_coord hc a).1)⟩

private theorem cell_interior_exclusive {s t : Finset Cell} (hst : Disjoint s t)
    {c : Cell} (hc : c ∈ s) : Disjoint c.bounds.strict (realization t) := by
  rw [Set.disjoint_left]
  intro p hp ht
  obtain ⟨d, hd, hpd⟩ := mem_realization.mp ht
  have hcd : c ≠ d := fun he => (Finset.disjoint_left.mp hst hc) (he ▸ hd)
  have hwhole := d.bounds.whole_of_cell_interior c hpd hp
  exact hcd (lo_distinguishes (by
    intro a
    cases a <;> simp_all [Bounds.whole, Axis.lo, Cell.bounds] <;> omega))

private theorem Axis.continuous_coord (a : Axis) : Continuous a.coord := by
  cases a
  · exact continuous_fst
  · exact continuous_snd
  · exact continuous_fst.add continuous_snd

private theorem Axis.coord_combo (a : Axis) (u v : ℝ) (p q : Plane) :
    a.coord (u • p + v • q) = u * a.coord p + v * a.coord q := by
  cases a <;> simp [Axis.coord, smul_eq_mul]
  ring

private def Axis.openBand (a : Axis) (c : Cell) : Set Plane :=
  {p | (a.lo c : ℝ) < a.coord p ∧ a.coord p < (a.lo c : ℝ) + 1}

private theorem Axis.open_openBand (a : Axis) (c : Cell) : IsOpen (a.openBand c) :=
  (isOpen_lt continuous_const a.continuous_coord).inter
    (isOpen_lt a.continuous_coord continuous_const)

private def Axis.otherBands (a : Axis) (c : Cell) : Set Plane :=
  match a with
  | .x => Axis.y.openBand c ∩ Axis.sum.openBand c
  | .y => Axis.x.openBand c ∩ Axis.sum.openBand c
  | .sum => Axis.x.openBand c ∩ Axis.y.openBand c

private theorem Axis.mem_otherBands {a : Axis} {c : Cell} {p : Plane} :
    p ∈ a.otherBands c ↔ ∀ b : Axis, b ≠ a → p ∈ b.openBand c := by
  cases a <;> constructor
  all_goals
    first
    | rintro ⟨h₁, h₂⟩ b hb
      cases b <;> first | exact h₁ | exact h₂ | exact (hb rfl).elim
    | intro h
      exact ⟨h _ (by decide), h _ (by decide)⟩

private theorem Axis.open_otherBands (a : Axis) (c : Cell) : IsOpen (a.otherBands c) := by
  cases a <;> exact (Axis.open_openBand _ _).inter (Axis.open_openBand _ _)

private theorem otherBands_of_nonvertex {a : Axis} {c : Cell} {p : Plane} {k : ℤ}
    (h : p ∈ c.region) (hp : p ∈ a.line k) (hn : ¬ IsLatticePoint p) :
    p ∈ a.otherBands c := by
  apply Axis.mem_otherBands.mpr
  intro b hb
  obtain ⟨hlo, hhi⟩ := cell_mem_coord h b
  have hnlo : a ≠ b := Ne.symm hb
  refine ⟨lt_of_le_of_ne hlo (fun he => hn (latticePoint_of_two_levels hnlo hp he.symm)),
    lt_of_le_of_ne hhi ?_⟩
  intro he
  exact hn (latticePoint_of_two_levels hnlo hp (l := b.lo c + 1)
    (by simpa [Axis.line] using he))

private theorem exists_openSegment_in_open {U : Set Plane} (hU : IsOpen U)
    {p q : Plane} (hp : p ∈ U) : ∃ z ∈ openSegment ℝ p q, z ∈ U := by
  have hcl := segment_subset_closure_openSegment (left_mem_segment ℝ p q)
  obtain ⟨z, hzU, hz⟩ := (mem_closure_iff.mp hcl) U hU hp
  exact ⟨z, hz, hzU⟩

/-- A convex piece meeting the relative interior of a cell edge from
    another piece must stay in the outward half-plane of that edge. -/
private theorem opposite_halfPlane {s t : Finset Cell} (hst : Disjoint s t)
    (ht : Convex ℝ (realization t)) {c : Cell} (hc : c ∈ s)
    {a : Axis} {p : Plane} (hp : p ∈ realization t) (hb : p ∈ a.otherBands c)
    (upperFace : Bool)
    (he : a.coord p = if upperFace then (a.lo c : ℝ) + 1 else (a.lo c : ℝ)) :
    realization t ⊆
      if upperFace then a.upper (a.lo c + 1) else a.lower (a.lo c) := by
  intro q hq
  by_contra hside
  have enter (U : Set Plane) (hU : IsOpen U) (hpU : p ∈ U)
      (hband : ∀ z ∈ U, ∀ (u v : ℝ), 0 < v → u + v = 1 → z = u • p + v • q →
        z ∈ a.openBand c) : False := by
    obtain ⟨z, hz, hUz⟩ := exists_openSegment_in_open
      ((a.open_otherBands c).inter hU) (show p ∈ a.otherBands c ∩ U from ⟨hb, hpU⟩)
    have hzt := ht.openSegment_subset hp hq hz
    obtain ⟨u, v, _, hv, huv, rfl⟩ := hz
    apply Set.disjoint_left.mp (cell_interior_exclusive hst hc) _ hzt
    apply cell_strict_of_coords
    intro b
    by_cases hba : b = a
    · subst b
      exact hband _ hUz.2 u v hv huv rfl
    · exact Axis.mem_otherBands.mp hUz.1 b hba
  cases upperFace
  · simp only [Bool.false_eq_true, ↓reduceIte] at he hside
    change ¬ a.coord q ≤ (a.lo c : ℝ) at hside
    apply enter {z | a.coord z < (a.lo c : ℝ) + 1}
      (isOpen_lt a.continuous_coord continuous_const)
      (show a.coord p < (a.lo c : ℝ) + 1 by linarith)
    intro z hz u v hv huv h
    refine ⟨?_, hz⟩
    rw [h, a.coord_combo, he]
    nlinarith [mul_pos hv (sub_pos.mpr (lt_of_not_ge hside)),
      congrArg (fun w : ℝ => w * (a.lo c : ℝ)) huv]
  · simp only [↓reduceIte] at he hside
    change ¬ ((a.lo c + 1 : ℤ) : ℝ) ≤ a.coord q at hside
    push_cast at hside
    apply enter {z | (a.lo c : ℝ) < a.coord z}
      (isOpen_lt continuous_const a.continuous_coord)
      (show (a.lo c : ℝ) < a.coord p by linarith)
    intro z hz u v hv huv h
    refine ⟨hz, ?_⟩
    rw [h, a.coord_combo, he]
    nlinarith [mul_pos hv (sub_pos.mpr (lt_of_not_ge hside)),
      congrArg (fun w : ℝ => w * ((a.lo c : ℝ) + 1)) huv]

/-- Any common point away from the lattice vertices lies in the relative
    interior of a common cell edge. Its lattice line separates the pieces. -/
theorem separatingLine_of_nonvertex {s t : Finset Cell} (hst : Disjoint s t)
    (hs : Convex ℝ (realization s)) (ht : Convex ℝ (realization t)) {p : Plane}
    (hp : p ∈ realization s ∩ realization t) (hn : ¬ IsLatticePoint p) :
    ∃ (a : Axis) (k : ℤ), p ∈ a.line k ∧
      ((realization s ⊆ a.lower k ∧ realization t ⊆ a.upper k) ∨
       (realization s ⊆ a.upper k ∧ realization t ⊆ a.lower k)) := by
  obtain ⟨c, hc, hpc⟩ := mem_realization.mp hp.1
  obtain ⟨d, hd, hpd⟩ := mem_realization.mp hp.2
  have hcd : c ≠ d := fun he => (Finset.disjoint_left.mp hst hc) (he ▸ hd)
  obtain ⟨a, h | h⟩ := cell_overlap hcd hpc hpd
  · obtain ⟨he, hline⟩ := h
    have h₁ := opposite_halfPlane hst ht hc hp.2
      (otherBands_of_nonvertex hpc hline hn) true
      (by simpa [Axis.line, he] using hline)
    have h₂ := opposite_halfPlane hst.symm hs hd hp.1
      (otherBands_of_nonvertex hpd hline hn) false hline
    exact ⟨a, a.lo d, hline, Or.inl ⟨h₂, by simpa only [↓reduceIte, he] using h₁⟩⟩
  · obtain ⟨he, hline⟩ := h
    have h₁ := opposite_halfPlane hst ht hc hp.2
      (otherBands_of_nonvertex hpc hline hn) false hline
    have h₂ := opposite_halfPlane hst.symm hs hd hp.1
      (otherBands_of_nonvertex hpd hline hn) true
      (by simpa [Axis.line, he] using hline)
    exact ⟨a, a.lo c, hline, Or.inr ⟨by simpa only [↓reduceIte, he] using h₂, h₁⟩⟩

private theorem realization_compact (s : Finset Cell) : IsCompact (realization s) := by
  apply s.finite_toSet.isCompact_biUnion
  intro c _
  have hbox : IsCompact (Set.Icc (c.x : ℝ) (c.x + 1) ×ˢ Set.Icc (c.y : ℝ) (c.y + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  apply hbox.of_isClosed_subset c.bounds.closed
  intro p hp
  exact ⟨cell_mem_coord hp .x, cell_mem_coord hp .y⟩

private def Axis.along : Axis → Axis
  | .x => .y
  | .y | .sum => .x

private def Axis.onLine (a : Axis) (k : ℤ) (u : ℝ) : Plane :=
  match a with
  | .x => (k, u)
  | .y => (u, k)
  | .sum => (u, (k : ℝ) - u)

private theorem Axis.continuous_onLine (a : Axis) (k : ℤ) : Continuous (a.onLine k) := by
  cases a
  · exact continuous_const.prodMk continuous_id
  · exact continuous_id.prodMk continuous_const
  · exact continuous_id.prodMk (continuous_const.sub continuous_id)

private theorem Axis.onLine_mem (a : Axis) (k : ℤ) (u : ℝ) :
    a.onLine k u ∈ a.line k := by
  cases a <;> simp [Axis.onLine, Axis.line, Axis.coord]

private theorem Axis.along_onLine (a : Axis) (k : ℤ) (u : ℝ) :
    a.along.coord (a.onLine k u) = u := by
  cases a <;> rfl

private theorem Axis.onLine_along {a : Axis} {k : ℤ} {p : Plane} (hp : p ∈ a.line k) :
    a.onLine k (a.along.coord p) = p := by
  rcases p with ⟨x,y⟩
  cases a <;> simp_all [Axis.line, Axis.along, Axis.coord, Axis.onLine]
  linarith

private theorem cell_mem_on_same_line {a : Axis} {k : ℤ} {c : Cell} {p q : Plane}
    (hp : p ∈ c.region) (hp' : p ∈ a.line k) (hq : q ∈ a.line k) (hb : q ∈ a.otherBands c) :
    q ∈ c.region := by
  have hcoord (b : Axis) : (b.lo c : ℝ) ≤ b.coord q ∧ b.coord q ≤ (b.lo c : ℝ) + 1 := by
    by_cases he : b = a
    · subst b
      have eq : a.coord q = a.coord p := hq.trans hp'.symm
      rw [eq]
      exact cell_mem_coord hp a
    · obtain ⟨hl, hu⟩ := Axis.mem_otherBands.mp hb b he
      exact ⟨hl.le, hu.le⟩
  have hx := hcoord .x
  have hy := hcoord .y
  have hs := hcoord .sum
  simpa only [Axis.lo, Axis.coord, Cell.region, Cell.bounds, Bounds.region, between,
    Set.mem_ofPred_eq, Int.cast_add, Int.cast_one] using And.intro hx (And.intro hy hs)

private theorem along_interior_of_nonvertex {s t : Finset Cell} {a : Axis} {k : ℤ} {p : Plane}
    (hp : p ∈ realization s ∩ realization t) (hline : p ∈ a.line k)
    (hn : ¬ IsLatticePoint p) :
    a.along.coord p ∈ interior (a.along.coord '' (realization s ∩ realization t)) := by
  obtain ⟨c, hc, hpc⟩ := mem_realization.mp hp.1
  obtain ⟨d, hd, hpd⟩ := mem_realization.mp hp.2
  let U := a.onLine k ⁻¹' (a.otherBands c ∩ a.otherBands d)
  have hU : IsOpen U :=
    ((a.open_otherBands c).inter (a.open_otherBands d)).preimage (a.continuous_onLine k)
  have hUp : a.along.coord p ∈ U := by
    change a.onLine k (a.along.coord p) ∈ a.otherBands c ∩ a.otherBands d
    rw [a.onLine_along hline]
    exact ⟨otherBands_of_nonvertex hpc hline hn, otherBands_of_nonvertex hpd hline hn⟩
  apply mem_interior.mpr
  refine ⟨U, ?_, hU, hUp⟩
  intro z hz
  have hz' : a.onLine k z ∈ a.otherBands c ∩ a.otherBands d := hz
  refine ⟨a.onLine k z, ⟨mem_realization.mpr ⟨c, hc, ?_⟩,
    mem_realization.mpr ⟨d, hd, ?_⟩⟩, a.along_onLine k z⟩
  · exact cell_mem_on_same_line hpc hline (a.onLine_mem k z) hz'.1
  · exact cell_mem_on_same_line hpd hline (a.onLine_mem k z) hz'.2

private theorem integer_image_subsingleton {S : Set Plane} (hS : Convex ℝ S)
    (hpts : ∀ p ∈ S, IsLatticePoint p) (a : Axis) : (a.coord '' S).Subsingleton := by
  have hi : ∀ r ∈ a.coord '' S, ∃ j : ℤ, r = j := by
    rintro r ⟨p, hp, rfl⟩
    obtain ⟨x, y, rfl⟩ := hpts p hp
    cases a
    · exact ⟨x, rfl⟩
    · exact ⟨y, rfl⟩
    · exact ⟨x+y, by simp [Axis.coord, latticePoint]⟩
  have hconn := (hS.isPreconnected.image _ a.continuous_coord.continuousOn).ordConnected
  have no_lt : ∀ r ∈ a.coord '' S, ∀ z ∈ a.coord '' S, ¬ r < z := by
    intro r hr z hz hlt
    obtain ⟨i, rfl⟩ := hi r hr
    obtain ⟨j, rfl⟩ := hi z hz
    have hij : i < j := by exact_mod_cast hlt
    have hij' : ((i+1 : ℤ) : ℝ) ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    push_cast at hij'
    obtain ⟨k, hk⟩ := hi ((i : ℝ) + 1/2) (hconn.out hr hz ⟨by linarith, by linarith⟩)
    have hk₁ : i < k := by exact_mod_cast (show (i : ℝ) < k by linarith)
    have hk₂ : k < i+1 := by exact_mod_cast (show (k : ℝ) < (i : ℝ)+1 by linarith)
    omega
  intro r hr z hz
  exact le_antisymm (le_of_not_gt (no_lt z hz r hr)) (le_of_not_gt (no_lt r hr z hz))

private theorem lattice_convex_subsingleton {S : Set Plane} (hS : Convex ℝ S)
    (hpts : ∀ p ∈ S, IsLatticePoint p) : S.Subsingleton := by
  intro p hp q hq
  exact Prod.ext (integer_image_subsingleton hS hpts .x ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩)
    (integer_image_subsingleton hS hpts .y ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩)

private theorem exists_along_sides {V : Set ℝ} {u : ℝ} (hu : u ∈ interior V) :
    (∃ l ∈ V, l < u) ∧ ∃ r ∈ V, u < r := by
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hu)
  exact ⟨⟨(l+u)/2, hsub ⟨by linarith, by linarith⟩, by linarith⟩,
    (r+u)/2, hsub ⟨by linarith, by linarith⟩, by linarith⟩

/-- Roldán, arXiv:2612.12915v1, Lemma 2.1. A positive-length interface
    has lattice endpoints and its line supports the pieces on opposite sides. -/
theorem flat_interface {s t : Finset Cell} (hst : Disjoint s t)
    (hs : Convex ℝ (realization s)) (ht : Convex ℝ (realization t)) :
    let S := realization s ∩ realization t
    S = ∅ ∨ (∃ p : Plane, IsLatticePoint p ∧ S = {p}) ∨
      ∃ (a : Axis) (k : ℤ) (p q : Plane),
        p ≠ q ∧ IsLatticePoint p ∧ IsLatticePoint q ∧
        p ∈ a.line k ∧ q ∈ a.line k ∧ S = segment ℝ p q ∧
        ((realization s ⊆ a.lower k ∧ realization t ⊆ a.upper k) ∨
         (realization s ⊆ a.upper k ∧ realization t ⊆ a.lower k)) := by
  let S := realization s ∩ realization t
  have hcv : Convex ℝ S := hs.inter ht
  by_cases hnon : ∃ z ∈ S, ¬ IsLatticePoint z
  · right; right
    obtain ⟨z, hz, hzn⟩ := hnon
    obtain ⟨a, k, hzk, hsep⟩ := separatingLine_of_nonvertex hst hs ht hz hzn
    have hline : S ⊆ a.line k := by
      intro w hw
      rcases hsep with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact le_antisymm (h₁ hw.1) (h₂ hw.2)
      · exact le_antisymm (h₂ hw.2) (h₁ hw.1)
    let f := a.along.coord
    have hfc : Continuous f := a.along.continuous_coord
    have hc : IsCompact S := (realization_compact s).inter (realization_compact t)
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ⟨z, hz⟩ hfc.continuousOn
    obtain ⟨q, hq, hmax⟩ := hc.exists_isMaxOn ⟨z, hz⟩ hfc.continuousOn
    have hpv : IsLatticePoint p := by
      by_contra h
      obtain ⟨u, ⟨w, hw, rfl⟩, hlu⟩ :=
        (exists_along_sides (along_interior_of_nonvertex hp (hline hp) h)).1
      exact (not_lt_of_ge (hmin hw)) hlu
    have hqv : IsLatticePoint q := by
      by_contra h
      obtain ⟨u, ⟨w, hw, rfl⟩, hru⟩ :=
        (exists_along_sides (along_interior_of_nonvertex hq (hline hq) h)).2
      exact (not_lt_of_ge (hmax hw)) hru
    have hpq : p ≠ q := by
      obtain ⟨u, ⟨w, hw, rfl⟩, hlt⟩ :=
        (exists_along_sides (along_interior_of_nonvertex hz hzk hzn)).1
      intro he
      have h₁ := hmin hw
      have h₂ := hmax hz
      rw [← he] at h₂
      exact (not_lt_of_ge (h₂.trans h₁)) hlt
    refine ⟨a, k, p, q, hpq, hpv, hqv, hline hp, hline hq, ?_, hsep⟩
    apply Set.Subset.antisymm _ (hcv.segment_subset hp hq)
    intro w hw
    have hpq' : f p ≤ f q := hmin hq
    have hm : f w ∈ segment ℝ (f p) (f q) := by
      rw [segment_eq_Icc hpq']
      exact ⟨hmin hw, hmax hw⟩
    obtain ⟨u, v, hu, hv, huv, hfw⟩ := hm
    refine ⟨u, v, hu, hv, huv, ?_⟩
    have hcombo : u • p + v • q ∈ S := hcv hp hq hu hv huv
    have hfeq : f (u • p + v • q) = f w := by
      change a.along.coord (u • p + v • q) = f w
      rw [a.along.coord_combo]
      exact hfw
    exact (a.onLine_along (hline hcombo)).symm.trans
      ((congrArg (a.onLine k) hfeq).trans (a.onLine_along (hline hw)))
  · have hlattice : ∀ p ∈ S, IsLatticePoint p := by
      intro p hp
      by_contra h
      exact hnon ⟨p, hp, h⟩
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp⟩ := hS
      have hsingle := lattice_convex_subsingleton hcv hlattice
      exact Or.inr (Or.inl ⟨p, hlattice p hp, Set.Subset.antisymm
        (fun _ hq => Set.mem_singleton_iff.mpr (hsingle hq hp))
        (Set.singleton_subset_iff.mpr hp)⟩)
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hS)

private theorem same_axis_of_nonvertex {p : Plane} (hn : ¬ IsLatticePoint p)
    {a b : Axis} {k l : ℤ} (ha : p ∈ a.line k) (hb : p ∈ b.line l) : a = b := by
  by_contra h
  exact hn (latticePoint_of_two_levels h ha hb)

private theorem unique_other_cell {c d e : Cell} {p : Plane}
    (hc : p ∈ c.region) (hd : p ∈ d.region) (he : p ∈ e.region)
    (hcd : c ≠ d) (hce : c ≠ e) (hn : ¬ IsLatticePoint p) : d = e := by
  obtain ⟨a, ha⟩ := cell_overlap hcd hc hd
  obtain ⟨b, hb⟩ := cell_overlap hce hc he
  have hline (i : Axis) (j : Cell)
      (h : (i.lo j = i.lo c + 1 ∧ p ∈ i.line (i.lo j)) ∨
        (i.lo c = i.lo j + 1 ∧ p ∈ i.line (i.lo c))) :
      ∃ k : ℤ, p ∈ i.line k ∧
        ((i.lo j = i.lo c + 1 ∧ k = i.lo j) ∨
         (i.lo c = i.lo j + 1 ∧ k = i.lo c)) := by
    rcases h with ⟨hlo, hmem⟩ | ⟨hlo, hmem⟩
    · exact ⟨i.lo j, hmem, Or.inl ⟨hlo, rfl⟩⟩
    · exact ⟨i.lo c, hmem, Or.inr ⟨hlo, rfl⟩⟩
  obtain ⟨k, hk, hdlo⟩ := hline a d ha
  obtain ⟨l, hl, helo⟩ := hline b e hb
  have hab := same_axis_of_nonvertex hn hk hl
  subst b
  have hkl : k = l := by
    have hh : (k : ℝ) = l := hk.symm.trans hl
    exact_mod_cast hh
  apply lo_distinguishes
  intro j
  by_cases hj : j = a
  · subst j
    rcases hdlo with h | h <;> rcases helo with h' | h' <;> omega
  · by_contra hne
    have hd' := cell_mem_coord hd j
    have he' := cell_mem_coord he j
    have hl' : ∃ m : ℤ, p ∈ j.line m := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨j.lo e, (consecutive_of_overlap h hd'.2 he'.1).2⟩
      · exact ⟨j.lo d, (consecutive_of_overlap h he'.2 hd'.1).2⟩
    obtain ⟨m, hm⟩ := hl'
    exact hj (same_axis_of_nonvertex hn hm hk)

/-- The common intersection of three pairwise cell-disjoint convex pieces
    is empty or a single lattice vertex. This includes boundary junctions. -/
theorem triple_interface {s t u : Finset Cell} (hst : Disjoint s t)
    (hsu : Disjoint s u) (htu : Disjoint t u)
    (hs : Convex ℝ (realization s)) (ht : Convex ℝ (realization t))
    (hu : Convex ℝ (realization u)) :
    let S := realization s ∩ realization t ∩ realization u
    S = ∅ ∨ ∃ p : Plane, IsLatticePoint p ∧ S = {p} := by
  let S := realization s ∩ realization t ∩ realization u
  have hlattice (p : Plane) (hp : p ∈ S) : IsLatticePoint p := by
    obtain ⟨c, hc, hpc⟩ := mem_realization.mp hp.1.1
    obtain ⟨d, hd, hpd⟩ := mem_realization.mp hp.1.2
    obtain ⟨e, he, hpe⟩ := mem_realization.mp hp.2
    by_contra hn
    have hcd : c ≠ d := fun eq => Finset.disjoint_left.mp hst hc (eq ▸ hd)
    have hce : c ≠ e := fun eq => Finset.disjoint_left.mp hsu hc (eq ▸ he)
    have hde := unique_other_cell hpc hpd hpe hcd hce hn
    exact Finset.disjoint_left.mp htu hd (hde ▸ he)
  by_cases h : S.Nonempty
  · obtain ⟨p, hp⟩ := h
    have hsingle := lattice_convex_subsingleton ((hs.inter ht).inter hu) hlattice
    exact Or.inr ⟨p, hlattice p hp, Set.Subset.antisymm
      (fun _ hq => Set.mem_singleton_iff.mpr (hsingle hq hp))
      (Set.singleton_subset_iff.mpr hp)⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp h)

private theorem line_in_interface_of_open_cover {U S T : Set Plane} {a : Axis} {k : ℤ}
    (hU : IsOpen U) (hcover : U ⊆ S ∪ T) (hS : IsClosed S) (hT : IsClosed T)
    (hs : S ⊆ a.lower k) (ht : T ⊆ a.upper k) : U ∩ a.line k ⊆ S ∩ T := by
  intro p ⟨hpU, hp⟩
  have approach (P : Set Plane) (hP : IsClosed P) (q : Plane)
      (hnear : ∀ z ∈ openSegment ℝ p q, z ∈ U → z ∈ P) : p ∈ P := by
    rw [← hP.closure_eq, mem_closure_iff]
    intro V hV hpV
    obtain ⟨z, hz, hzU, hzV⟩ := exists_openSegment_in_open
      (hU.inter hV) (show p ∈ U ∩ V from ⟨hpU, hpV⟩)
    exact ⟨z, hzV, hnear z hz hzU⟩
  have coord (j : ℤ) : a.coord (a.onLine j 0) = j := a.onLine_mem j 0
  change a.coord p = (k : ℝ) at hp
  constructor
  · apply approach S hS (a.onLine (k-1) 0)
    rintro z ⟨u, v, _, hv, huv, rfl⟩ hz
    rcases hcover hz with h | h
    · exact h
    · have hge : (k : ℝ) ≤ a.coord (u • p + v • a.onLine (k-1) 0) := ht h
      rw [a.coord_combo, hp, coord] at hge
      push_cast at hge
      nlinarith [congrArg (fun w : ℝ => w * (k : ℝ)) huv]
  · apply approach T hT (a.onLine (k+1) 0)
    rintro z ⟨u, v, _, hv, huv, rfl⟩ hz
    rcases hcover hz with h | h
    · have hle : a.coord (u • p + v • a.onLine (k+1) 0) ≤ (k : ℝ) := hs h
      rw [a.coord_combo, hp, coord] at hle
      push_cast at hle
      nlinarith [congrArg (fun w : ℝ => w * (k : ℝ)) huv]
    · exact h

/-- An interface segment can end in the strict interior of the hexagon only
    at the third piece. The statement applies to either endpoint by symmetry. -/
theorem interior_interface_endpoint {n : ℤ} {s t u : Finset Cell}
    (hcover : realization s ∪ realization t ∪ realization u = (hex n).region)
    {a : Axis} {k : ℤ} {p q : Plane} (hp : p ∈ (hex n).strict)
    (hpLine : p ∈ a.line k)
    (hseg : realization s ∩ realization t = segment ℝ p q)
    (hsep : (realization s ⊆ a.lower k ∧ realization t ⊆ a.upper k) ∨
      (realization s ⊆ a.upper k ∧ realization t ⊆ a.lower k)) :
    p ∈ realization u := by
  by_contra hpu
  let U := (hex n).strict \ realization u
  have hU : IsOpen U := (hex n).strict_open.sdiff (realization_compact u).isClosed
  have hsub : U ⊆ realization s ∪ realization t := by
    rintro z ⟨hz, hzu⟩
    rcases hz with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
    have hz' : z ∈ (hex n).region := ⟨⟨h₁.le, h₂.le⟩, ⟨h₃.le, h₄.le⟩, h₅.le, h₆.le⟩
    rw [← hcover] at hz'
    exact hz'.resolve_right hzu
  have hline : U ∩ a.line k ⊆ realization s ∩ realization t := by
    have hs := (realization_compact s).isClosed
    have ht := (realization_compact t).isClosed
    rcases hsep with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact line_in_interface_of_open_cover hU hsub hs ht h₁ h₂
    · rw [Set.inter_comm (realization s) (realization t)]
      exact line_in_interface_of_open_cover hU (by simpa only [Set.union_comm] using hsub)
        ht hs h₂ h₁
  let f := a.along.coord
  have hf : f p ∈ interior (f '' segment ℝ p q) := by
    apply mem_interior.mpr
    refine ⟨a.onLine k ⁻¹' U, ?_, hU.preimage (a.continuous_onLine k), ?_⟩
    · intro w hw
      refine ⟨a.onLine k w, ?_, a.along_onLine k w⟩
      rw [← hseg]
      exact hline ⟨hw, a.onLine_mem k w⟩
    · change a.onLine k (a.along.coord p) ∈ U
      rw [a.onLine_along hpLine]
      exact ⟨hp, hpu⟩
  obtain ⟨⟨l, ⟨z, hz, rfl⟩, hlt⟩, ⟨r, ⟨w, hw, rfl⟩, hgt⟩⟩ := exists_along_sides hf
  rcases le_total (f p) (f q) with hpq | hqp
  · obtain ⟨b, c, _, hc, hbc, rfl⟩ := hz
    change a.along.coord (b • p + c • q) < f p at hlt
    rw [a.along.coord_combo] at hlt
    exact (not_lt_of_ge (show f p ≤ b * f p + c * f q by
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hpq), congrArg (fun v : ℝ => v * f p) hbc])) hlt
  · obtain ⟨b, c, _, hc, hbc, rfl⟩ := hw
    change f p < a.along.coord (b • p + c • q) at hgt
    rw [a.along.coord_combo] at hgt
    exact (not_lt_of_ge (show b * f p + c * f q ≤ f p by
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hqp), congrArg (fun v : ℝ => v * f p) hbc])) hgt

end D5.S3.Geometry.Polygons.Roldan.Interfaces
