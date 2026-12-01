/- GID: D5/S3/Geometry/Polygons/MehrdadThinRing
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/MehrdadThinRing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Concave neighborhood counts and endpoint bounds for a zonotope ring. -/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Prod

/-! The radius-n neighborhood count of a thin lattice ring on a separated horizontal slice. -/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open scoped BigOperators Pointwise

namespace MehrdadCheck

/- The following interval lemmas are shared with the exact worker's row replay. -/

private theorem shell_split {outerLeft outerRight innerLeft innerRight x : Int}
    (hl : outerLeft ≤ innerLeft) (hr : innerRight ≤ outerRight)
    (hi : innerLeft ≤ innerRight) :
    (outerLeft ≤ x ∧ x ≤ outerRight ∧ ¬ (innerLeft ≤ x ∧ x ≤ innerRight)) ↔
      (outerLeft ≤ x ∧ x ≤ innerLeft - 1) ∨
      (innerRight + 1 ≤ x ∧ x ≤ outerRight) := by
  omega

private def tent (l r n x : Int) : Int :=
  min (2 * n + 1) (min (r - l + 1) (min (x + n - l + 1) (r - x + n + 1)))

private theorem window_overlap {l r n x : Int}
    (hn : 0 ≤ n) (hlr : l ≤ r) (hl : l - n - 1 ≤ x) (hr : x ≤ r + n + 1) :
    max 0 (min r (x + n) - max l (x - n) + 1) = tent l r n x := by
  unfold tent
  omega

end MehrdadCheck

namespace MehrdadThinRing

/-- The primitive unoriented directions in the Chebyshev radius. -/
def directions (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) n) ×ˢ Finset.Icc (-(n : ℤ)) n).filter fun d =>
    (0 < d.1 ∨ 0 < d.2) ∧ d.1.natAbs.Coprime d.2.natAbs

private def generator (n : ℕ) (d : ℤ × ℤ) : ℤ × ℤ :=
  (n / max d.1.natAbs d.2.natAbs : ℕ) • d

/-- The coordinatewise inclusion of the integer lattice in the real plane. -/
def embed (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

/-- The geometric zonotope, translated by the negative coordinate minima of its segments. -/
def hull (n : ℕ) : Set (ℝ × ℝ) :=
  let ds := directions n
  let offset := ∑ d ∈ ds,
    (min 0 (generator n d).1, min 0 (generator n d).2)
  {embed (-offset)} + ∑ d ∈ ds, segment ℝ 0 (embed (generator n d))

private theorem hull_convex (n : ℕ) : Convex ℝ (hull n) := by
  unfold hull
  apply (convex_singleton _).add
  exact convex_sum _ fun d _ => convex_segment _ _

/-- The closed lattice box with the center included. -/
def box (n : ℕ) (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (p.1 - n) (p.1 + n) ×ˢ Finset.Icc (p.2 - n) (p.2 + n)

private theorem mem_box {n : ℕ} {p u : ℤ × ℤ} :
    u ∈ box n p ↔
      (p.1 - n ≤ u.1 ∧ u.1 ≤ p.1 + n) ∧ (p.2 - n ≤ u.2 ∧ u.2 ≤ p.2 + n) := by
  simp [box]

/-- Integer erosion by a closed lattice box. -/
def erosion (K : Set (ℝ × ℝ)) (k : ℕ) : Set (ℤ × ℤ) :=
  {p | ∀ q ∈ box k p, embed q ∈ K}

/-- Lattice points of the hull whose radius-n+1 box meets the complement. -/
def ring (K : Set (ℝ × ℝ)) (n : ℕ) : Set (ℤ × ℤ) :=
  {p | embed p ∈ K ∧ p ∉ erosion K (n + 1)}

/-- The closed neighborhood of a center intersected with the thin ring. -/
noncomputable def neighbors (K : Set (ℝ × ℝ)) (n : ℕ) (p : ℤ × ℤ) :
    Finset (ℤ × ℤ) := by
  classical
  exact (box n p).filter (· ∈ ring K n)

private theorem mem_neighbors {K : Set (ℝ × ℝ)} {n : ℕ} {p q : ℤ × ℤ} :
    q ∈ neighbors K n p ↔ q ∈ box n p ∧ q ∈ ring K n := by
  classical
  simp [neighbors]

private theorem horizontal_mem {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {a b c x : ℝ} (ha : (a, c) ∈ K) (hb : (b, c) ∈ K) (hx : x ∈ Set.Icc a b) :
    (x, c) ∈ K := by
  apply hK.segment_subset ha hb
  rw [← Prod.image_mk_segment_left, segment_eq_Icc (hx.1.trans hx.2)]
  exact ⟨x, hx, rfl⟩

private theorem vertical_mem {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {a b c y : ℝ} (ha : (c, a) ∈ K) (hb : (c, b) ∈ K) (hy : y ∈ Set.Icc a b) :
    (c, y) ∈ K := by
  apply hK.segment_subset ha hb
  rw [← Prod.image_mk_segment_right, segment_eq_Icc (hy.1.trans hy.2)]
  exact ⟨y, hy, rfl⟩

private theorem erosion_of_corners {K : Set (ℝ × ℝ)} (hK : Convex ℝ K)
    {k : ℕ} {x y : ℤ}
    (h₁ : embed (x - k, y - k) ∈ K) (h₂ : embed (x + k, y - k) ∈ K)
    (h₃ : embed (x - k, y + k) ∈ K) (h₄ : embed (x + k, y + k) ∈ K) :
    (x, y) ∈ erosion K k := by
  intro q hq
  obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := mem_box.mp hq
  change (↑q.1, ↑q.2) ∈ K
  apply vertical_mem hK
      (horizontal_mem hK h₁ h₂ ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩)
      (horizontal_mem hK h₃ h₄ ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩)
  exact ⟨by exact_mod_cast hb, by exact_mod_cast ht⟩

/-- Left endpoint of the candidate eroded row, with erosion radius one larger than the window. -/
def innerLeft (n : ℕ) (L : ℤ → ℤ) (v : ℤ) : ℤ :=
  max (L (v - (n + 1 : ℕ))) (L (v + (n + 1 : ℕ))) + (n + 1 : ℕ)

/-- Local geometric data for the full horizontal center interval. The hull rows extend far
enough to include the corners of every erosion test in the neighborhood. -/
structure Slice (K : Set (ℝ × ℝ)) (n : ℕ) (W y : ℤ) (L : ℤ → ℤ) : Prop where
  convex : Convex ℝ K
  hullRow : ∀ u v : ℤ, y - (2 * n + 1 : ℕ) ≤ v → v ≤ y + (2 * n + 1 : ℕ) →
    (embed (u, v) ∈ K ↔ L v ≤ u ∧ u ≤ W - L v)
  innerNonempty : ∀ v ∈ Finset.Icc (y - n) (y + n), 2 * innerLeft n L v ≤ W
  leftDrift : ∀ v ∈ Finset.Icc (y - n) (y + n), L v ≤ L y + n + 1
  innerDrift : ∀ v ∈ Finset.Icc (y - n) (y + n),
    innerLeft n L y ≤ innerLeft n L v + n + 1
  separation : ∀ v ∈ Finset.Icc (y - n) (y + n),
    innerLeft n L y - 1 + n + innerLeft n L v ≤ W

variable {K : Set (ℝ × ℝ)} {n : ℕ} {W y : ℤ} {L : ℤ → ℤ}

private theorem center_row_mem : y ∈ Finset.Icc (y - n) (y + n) := by
  simp only [Finset.mem_Icc]
  omega

private theorem erosion_row (s : Slice K n W y L)
    {v : ℤ} (hv : v ∈ Finset.Icc (y - n) (y + n)) (u : ℤ) :
    (u, v) ∈ erosion K (n + 1) ↔
      innerLeft n L v ≤ u ∧ u ≤ W - innerLeft n L v := by
  let k : ℕ := n + 1
  have hb := Finset.mem_Icc.mp hv
  have row (t : ℤ) (ht : v - k ≤ t ∧ t ≤ v + k) (z : ℤ) :=
    s.hullRow z t (by dsimp [k] at *; omega) (by dsimp [k] at *; omega)
  have hbox (z t : ℤ) (hz : u - k ≤ z ∧ z ≤ u + k) (ht : v - k ≤ t ∧ t ≤ v + k) :
      (z, t) ∈ box k (u, v) := mem_box.mpr ⟨hz, ht⟩
  change (u, v) ∈ erosion K k ↔ _
  unfold innerLeft
  constructor
  · intro he
    have h₁ := (row (v - k) (by omega) (u - k)).mp (he _ (hbox _ _ (by omega) (by omega)))
    have h₂ := (row (v - k) (by omega) (u + k)).mp (he _ (hbox _ _ (by omega) (by omega)))
    have h₃ := (row (v + k) (by omega) (u - k)).mp (he _ (hbox _ _ (by omega) (by omega)))
    have h₄ := (row (v + k) (by omega) (u + k)).mp (he _ (hbox _ _ (by omega) (by omega)))
    change max (L (v - k)) (L (v + k)) + k ≤ u ∧
      u ≤ W - (max (L (v - k)) (L (v + k)) + k)
    omega
  · intro he
    change max (L (v - k)) (L (v + k)) + k ≤ u ∧
      u ≤ W - (max (L (v - k)) (L (v + k)) + k) at he
    exact erosion_of_corners s.convex
      ((row (v - k) (by omega) (u - k)).mpr (by omega))
      ((row (v - k) (by omega) (u + k)).mpr (by omega))
      ((row (v + k) (by omega) (u - k)).mpr (by omega))
      ((row (v + k) (by omega) (u + k)).mpr (by omega))

private theorem inner_nested (s : Slice K n W y L)
    {v : ℤ} (hv : v ∈ Finset.Icc (y - n) (y + n)) :
    L v + (n + 1 : ℕ) ≤ innerLeft n L v := by
  have h := s.innerNonempty v hv
  have hr := Finset.mem_Icc.mp hv
  have he := (erosion_row s hv (innerLeft n L v)).mpr ⟨le_rfl, by omega⟩
  have hm : (innerLeft n L v - (n + 1 : ℕ), v) ∈ box (n + 1) (innerLeft n L v, v) :=
    mem_box.mpr ⟨⟨le_rfl, by omega⟩, by omega⟩
  have hl := ((s.hullRow _ _ (by omega) (by omega)).mp (he _ hm)).1
  omega

private theorem ring_row (s : Slice K n W y L) {v : ℤ}
    (hv : v ∈ Finset.Icc (y - n) (y + n)) (u : ℤ) :
    (u, v) ∈ ring K n ↔
      (L v ≤ u ∧ u ≤ innerLeft n L v - 1) ∨
      (W - innerLeft n L v + 1 ≤ u ∧ u ≤ W - L v) := by
  have hr := Finset.mem_Icc.mp hv
  have hn := inner_nested s hv
  have hi := s.innerNonempty v hv
  change (embed (u, v) ∈ K ∧ (u, v) ∉ erosion K (n + 1)) ↔ _
  rw [s.hullRow _ _ (by omega) (by omega), erosion_row s hv]
  simpa only [and_assoc] using MehrdadCheck.shell_split (outerLeft := L v) (outerRight := W - L v)
    (innerLeft := innerLeft n L v) (innerRight := W - innerLeft n L v) (x := u)
    (by omega) (by omega) (by omega)

/-- In the representative sector, the diagonal caps the horizontal center interval at
`min y (innerLeft n L y - 1)`. A diagonal support inequality also bounds its row from below. -/
theorem diagonal_truncation (s : Slice K n W y L) {h x : ℤ}
    (hsupport : ∀ u v : ℤ, embed (u, v) ∈ K → h ≤ u + v)
    (hy : 2 * y ≤ W) :
    ((x, y) ∈ ring K n ∧ x ≤ y) ↔
      L y ≤ x ∧ x ≤ min y (innerLeft n L y - 1) ∧ h ≤ 2 * y := by
  have hi := s.innerNonempty y center_row_mem
  rw [ring_row s center_row_mem]
  constructor
  · rintro ⟨hl | hr, hxy⟩
    · have hm := (s.hullRow x y (by omega) (by omega)).mpr ⟨hl.1, by omega⟩
      have hd := hsupport _ _ hm
      omega
    · omega
  · intro hx
    exact ⟨Or.inl ⟨hx.1, (le_min_iff.mp hx.2.1).2⟩, (le_min_iff.mp hx.2.1).1⟩

private def rowProfile (l r : ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  min (2 * (n : ℝ) + 1) (min ((r : ℝ) - l + 1)
    (min (x + n - l + 1) ((r : ℝ) - x + n + 1)))

private theorem affine_concave (m b : ℝ) :
    ConcaveOn ℝ Set.univ (fun x : ℝ => m * x + b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c _ _ hac
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun t : ℝ => b * t) hac]

/-- The sum of the untruncated left-row overlaps, extended to real center coordinates. -/
def overlapProfile (n : ℕ) (L : ℤ → ℤ) (y : ℤ) (x : ℝ) : ℝ :=
  ∑ v ∈ Finset.Icc (y - n) (y + n), rowProfile (L v) (innerLeft n L v - 1) n x

private theorem rowProfile_concave (l r : ℤ) (n : ℕ) :
    ConcaveOn ℝ Set.univ (rowProfile l r n) := by
  apply (concaveOn_const _ convex_univ).inf
  apply (concaveOn_const _ convex_univ).inf
  have hp : ConcaveOn ℝ Set.univ (fun x : ℝ => x + n - l + 1) := by
    convert affine_concave 1 ((n : ℝ) - l + 1) using 1
    ext x
    ring
  have hm : ConcaveOn ℝ Set.univ (fun x : ℝ => (r : ℝ) - x + n + 1) := by
    convert affine_concave (-1) ((r : ℝ) + n + 1) using 1
    ext x
    ring
  exact hp.inf hm

private theorem rowProfile_eq_card {l r x : ℤ} {n : ℕ} (hlr : l ≤ r)
    (hl : l - n - 1 ≤ x) (hr : x ≤ r + n + 1) :
    rowProfile l r n x =
      ((Finset.Icc (max l (x - n)) (min r (x + n))).card : ℝ) := by
  have h₁ : max l (x - n) ≤ min r (x + n) + 1 := by omega
  have hc := Int.card_Icc_of_le _ _ h₁
  have hw := MehrdadCheck.window_overlap (n := (n : ℤ)) (by omega) hlr hl hr
  unfold MehrdadCheck.tent at hw
  rw [max_eq_right (by omega : 0 ≤ min r (x + n) - max l (x - n) + 1)] at hw
  unfold rowProfile
  exact_mod_cast (hw.symm.trans (by rw [hc]; omega))

private theorem fiber_eq (s : Slice K n W y L) {x v : ℤ}
    (hB : x ≤ innerLeft n L y - 1)
    (hv : v ∈ Finset.Icc (y - n) (y + n)) :
    (neighbors K n (x, y)).filter (fun p => p.2 = v) =
      (Finset.Icc (max (L v) (x - n)) (min (innerLeft n L v - 1) (x + n))).map
        ⟨fun a => (a, v), fun _ _ h => congrArg Prod.fst h⟩ := by
  have hv' := Finset.mem_Icc.mp hv
  have hsep := s.separation v hv
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, mem_neighbors, mem_box, Finset.mem_map,
    Finset.mem_Icc]
  change
    (((x - n ≤ a ∧ a ≤ x + n) ∧ (y - n ≤ b ∧ b ≤ y + n)) ∧
      (a, b) ∈ ring K n) ∧ b = v ↔
      ∃ c, (max (L v) (x - n) ≤ c ∧ c ≤ min (innerLeft n L v - 1) (x + n)) ∧
        (c, v) = (a, b)
  constructor
  · intro h
    obtain ⟨hq, hbv⟩ := h
    obtain ⟨hcoords, hring⟩ := hq
    obtain ⟨⟨ha, hb⟩, _⟩ := hcoords
    subst b
    rcases (ring_row s hv a).mp hring with hl | hr
    · exact ⟨a, ⟨max_le hl.1 ha, le_min hl.2 hb⟩, rfl⟩
    · omega
  · rintro ⟨c, hc, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hl := max_le_iff.mp hc.1
    have hr := le_min_iff.mp hc.2
    exact ⟨⟨⟨⟨hl.2, hr.2⟩, hv'⟩, (ring_row s hv c).mpr (Or.inl ⟨hl.1, hr.1⟩)⟩, rfl⟩

/-- The count extends to a concave real function on the full horizontal interval, including
centers beyond the diagonal. Each summand is the overlap with one neighboring left ring row. -/
theorem overlap_count_concave (s : Slice K n W y L) :
    ConcaveOn ℝ Set.univ (overlapProfile n L y) ∧
      ∀ x : ℤ, L y ≤ x → x ≤ innerLeft n L y - 1 →
        overlapProfile n L y x = ((neighbors K n (x, y)).card : ℝ) := by
  let rows := Finset.Icc (y - n) (y + n)
  refine ⟨?_, ?_⟩
  · have sumConcave (vs : Finset ℤ) :
        ConcaveOn ℝ Set.univ
          (fun x => ∑ v ∈ vs, rowProfile (L v) (innerLeft n L v - 1) n x) := by
      induction vs using Finset.induction_on with
      | empty => simpa using concaveOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))
      | insert v vs hv ih =>
        simp only [Finset.sum_insert hv]
        exact (rowProfile_concave (L v) (innerLeft n L v - 1) n).add ih
    exact sumConcave rows
  · intro x hA hB
    have hcard : (neighbors K n (x, y)).card =
        ∑ v ∈ rows, ((neighbors K n (x, y)).filter (fun p => p.2 = v)).card :=
      Finset.card_eq_sum_card_fiberwise (f := Prod.snd) fun _ hp => by
        exact Finset.mem_Icc.mpr (mem_box.mp (mem_neighbors.mp hp).1).2
    rw [overlapProfile, hcard, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [fiber_eq s hB hv, Finset.card_map]
    have hn := inner_nested s hv
    have hl := s.leftDrift v hv
    have hr := s.innerDrift v hv
    exact rowProfile_eq_card (by omega) (by omega) (by omega)

/-- The full, untruncated endpoints bound every count in their interval. -/
theorem endpoint_lower_bound (s : Slice K n W y L) {x : ℤ}
    (hA : L y ≤ x) (hB : x ≤ innerLeft n L y - 1) :
    min (neighbors K n (L y, y)).card (neighbors K n (innerLeft n L y - 1, y)).card ≤
      (neighbors K n (x, y)).card := by
  obtain ⟨hc, hF⟩ := overlap_count_concave s
  have hx : (x : ℝ) ∈ segment ℝ (↑(L y) : ℝ) (↑(innerLeft n L y - 1) : ℝ) := by
    rw [segment_eq_Icc (by exact_mod_cast hA.trans hB)]
    exact ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩
  have h := hc.ge_on_segment (Set.mem_univ _) (Set.mem_univ _) hx
  rw [hF _ le_rfl (hA.trans hB), hF _ (hA.trans hB) le_rfl, hF _ hA hB] at h
  exact_mod_cast h


/-- The lattice hull points in the closed neighborhood of a center. -/
noncomputable def hullNeighbors (K : Set (ℝ × ℝ)) (n : ℕ) (p : ℤ × ℤ) :
    Finset (ℤ × ℤ) := by
  classical
  exact (box n p).filter fun q => embed q ∈ K

private theorem left_endpoint_count (s : Slice K n W y L) :
    neighbors K n (L y, y) = hullNeighbors K n (L y, y) := by
  classical
  have hout : embed (L y - 1, y) ∉ K := by
    intro h
    have hm := (s.hullRow (L y - 1) y (by omega) (by omega)).mp h
    omega
  ext q
  rw [mem_neighbors]
  simp only [hullNeighbors, Finset.mem_filter]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hq, hK⟩
    refine ⟨hq, hK, fun he => hout (he _ ?_)⟩
    obtain ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩ := mem_box.mp hq
    apply mem_box.mpr
    dsimp at *
    omega

private def reflect (p q : ℤ × ℤ) : ℤ × ℤ :=
  (2 * p.1 - q.1, 2 * p.2 - q.2)

private theorem reflect_twice (p q : ℤ × ℤ) : reflect p (reflect p q) = q := by
  apply Prod.ext <;> dsimp [reflect] <;> omega

private theorem reflect_mem_box {n : ℕ} {p q : ℤ × ℤ} (hq : q ∈ box n p) :
    reflect p q ∈ box n p := by
  have h := mem_box.mp hq
  apply mem_box.mpr
  dsimp [reflect]
  omega

private theorem midpoint_reflect (p q : ℤ × ℤ) :
    (1 / 2 : ℝ) • embed q + (1 / 2 : ℝ) • embed (reflect p q) = embed p := by
  apply Prod.ext <;>
    simp [embed, reflect, smul_eq_mul] <;> ring

private theorem half_box_count (hK : Convex ℝ K) {p : ℤ × ℤ}
    (hp : p ∈ ring K n) (hbox : ∀ q ∈ box n p, embed q ∈ K) :
    2 * n * n + 2 * n + 1 ≤ (neighbors K n p).card := by
  classical
  let S := neighbors K n p
  let flip : (ℤ × ℤ) ↪ (ℤ × ℤ) :=
    ⟨reflect p, fun _ _ h => (reflect_twice p _).symm.trans
      ((congrArg (reflect p) h).trans (reflect_twice p _))⟩
  have hcover : box n p ⊆ S ∪ S.map flip := by
    intro q hq
    have hqr := reflect_mem_box hq
    rw [Finset.mem_union]
    by_cases ht : q ∈ S
    · exact Or.inl ht
    · right
      apply Finset.mem_map.mpr
      refine ⟨reflect p q, mem_neighbors.mpr ⟨hqr, hbox _ hqr, ?_⟩, reflect_twice p q⟩
      intro her
      have heq : q ∈ erosion K (n + 1) := by
        by_contra h
        exact ht (mem_neighbors.mpr ⟨hq, hbox _ hq, h⟩)
      have hep : p ∈ erosion K (n + 1) := by
        intro u hu
        have h₁ : u + q - p ∈ box (n + 1) q := by
          have h := mem_box.mp hu
          apply mem_box.mpr
          simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
          omega
        have h₂ : reflect u (u + q - p) ∈ box (n + 1) (reflect p q) := by
          have h := mem_box.mp hu
          apply mem_box.mpr
          simp only [reflect, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
          omega
        rw [← midpoint_reflect u (u + q - p)]
        exact hK (heq _ h₁) (her _ h₂) (by norm_num) (by norm_num) (by norm_num)
      exact hp.2 hep
  have hcenter : p ∈ S := mem_neighbors.mpr ⟨mem_box.mpr (by omega), hp⟩
  have hflip : flip p = p := by
    change reflect p p = p
    apply Prod.ext <;> dsimp [reflect] <;> omega
  have hboth : 1 ≤ (S ∩ S.map flip).card :=
    Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr
      ⟨hcenter, Finset.mem_map.mpr ⟨p, hcenter, hflip⟩⟩⟩
  have hsum := Finset.card_union_add_card_inter S (S.map flip)
  rw [Finset.card_map] at hsum
  have hcard := Finset.card_le_card hcover
  have intervalCard (a : ℤ) : (Finset.Icc (a - n) (a + n)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  have hsize : (box n p).card + 1 = 2 * (2 * n * n + 2 * n + 1) := by
    rw [box, Finset.card_product, intervalCard, intervalCard]
    ring
  change 2 * n * n + 2 * n + 1 ≤ S.card
  omega

private theorem right_endpoint_count (s : Slice K n W y L) :
    2 * n * n + 2 * n + 1 ≤ (neighbors K n (innerLeft n L y - 1, y)).card := by
  have hn := inner_nested s center_row_mem
  have hi := s.innerNonempty y center_row_mem
  have hE := (erosion_row s center_row_mem (innerLeft n L y)).mpr ⟨le_rfl, by omega⟩
  have hB := (ring_row s center_row_mem (innerLeft n L y - 1)).mpr
    (Or.inl ⟨by omega, le_rfl⟩)
  apply half_box_count s.convex hB
  intro q hq
  have h := mem_box.mp hq
  exact hE _ (mem_box.mpr (by dsimp at *; omega))

/-- The canonical ring has the core lower bound on every slice satisfying the row
inequalities and the lattice hull count at the left endpoint. -/
theorem sector_core {n : ℕ} {W y h x : ℤ} {L : ℤ → ℤ}
    (hrow : ∀ u v : ℤ, y - (2 * n + 1 : ℕ) ≤ v → v ≤ y + (2 * n + 1 : ℕ) →
      (embed (u, v) ∈ hull n ↔ L v ≤ u ∧ u ≤ W - L v))
    (hinner : ∀ v ∈ Finset.Icc (y - n) (y + n), 2 * innerLeft n L v ≤ W)
    (hleft : ∀ v ∈ Finset.Icc (y - n) (y + n), L v ≤ L y + n + 1)
    (hdrift : ∀ v ∈ Finset.Icc (y - n) (y + n),
      innerLeft n L y ≤ innerLeft n L v + n + 1)
    (hsep : ∀ v ∈ Finset.Icc (y - n) (y + n),
      innerLeft n L y - 1 + n + innerLeft n L v ≤ W)
    (hullCount : 2 * n * n + 2 * n + 1 ≤ (hullNeighbors (hull n) n (L y, y)).card)
    (hsupport : ∀ u v : ℤ, embed (u, v) ∈ hull n → h ≤ u + v)
    (hy : 2 * y ≤ W) (hxy : x ≤ y) (hp : (x, y) ∈ ring (hull n) n) :
    2 * n * n + 2 * n + 1 ≤ (neighbors (hull n) n (x, y)).card := by
  let s : Slice (hull n) n W y L := ⟨hull_convex n, hrow, hinner, hleft, hdrift, hsep⟩
  have hx := (diagonal_truncation s hsupport hy).mp ⟨hp, hxy⟩
  have hmin := endpoint_lower_bound s hx.1 ((le_min_iff.mp hx.2.1).2)
  exact (le_min (by rwa [left_endpoint_count s]) (right_endpoint_count s)).trans hmin

end MehrdadThinRing
