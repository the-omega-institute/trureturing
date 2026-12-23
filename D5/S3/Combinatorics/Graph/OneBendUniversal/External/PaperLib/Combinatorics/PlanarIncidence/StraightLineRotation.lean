/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/PlanarIncidence/StraightLineRotation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/PlanarIncidence/StraightLineRotation
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/PlanarIncidence/StraightLineRotation.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.RotationMap
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Straight-Line Planar Drawings and Geometric Counterclockwise Rotation Schemes

This module defines straight-line planar drawings of simple graphs in the complex plane `ℂ`,
constructs the canonical counterclockwise angular `RotationScheme` induced by a straight-line
planar drawing of a finite graph, and establishes its cyclic angular characterization,
edge-deletion compatibility, and degree-4 crossing alternation under standard Lean axioms.

## Main definitions

* `SimpleGraph.IsStraightLinePlanarDrawing`: a drawing `pos : V → ℂ` of `G` with injective
  vertex positions, no vertex in the open segment of any edge, and disjoint open segments for
  distinct edges.
* `SimpleGraph.geomCCWRotationScheme`: the counterclockwise angular rotation system on a finite
  simple graph with a straight-line planar drawing.

## Main results

* `SimpleGraph.geomCCWRotationScheme_rot_characterization`: no neighbor ray lies strictly
  counterclockwise between a dart and its image under `rot`.
* `SimpleGraph.geomCCWRotationScheme_deleteEdgeDart`: compatibility of the geometric rotation
  scheme with edge deletion.
* `SimpleGraph.geomCCWRotationScheme_crossing_four`: cyclic alternation at a degree-4 vertex
  formed by two transversely crossing straight-line segments.
-/

universe u

namespace SimpleGraph

public section

/-- A straight-line planar drawing of a simple graph `G` in `ℂ`: vertices map injectively to
points, no vertex lies on the open segment of any edge, and distinct edges have disjoint open
segments. -/
def IsStraightLinePlanarDrawing {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) : Prop :=
  Function.Injective pos ∧
    (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
      Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos u') (pos v')))

/-- Characterization of `IsStraightLinePlanarDrawing`. -/
@[simp]
theorem isStraightLinePlanarDrawing_iff {V : Type u} (G : SimpleGraph V) (pos : V → ℂ) :
    G.IsStraightLinePlanarDrawing pos ↔
      Function.Injective pos ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∀ w : V, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
        (∀ ⦃u v u' v' : V⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
          Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos u') (pos v'))) := by
  rfl

/-- Passing to a subgraph preserves straight-line planarity. -/
theorem IsStraightLinePlanarDrawing.mono {V : Type u} {H G : SimpleGraph V} {pos : V → ℂ}
    (hle : H ≤ G) (hP : G.IsStraightLinePlanarDrawing pos) :
    H.IsStraightLinePlanarDrawing pos :=
  ⟨hP.1, fun _ _ huv ↦ hP.2.1 (hle huv), fun _ _ _ _ huv huv' hne ↦
    hP.2.2 (hle huv) (hle huv') hne⟩

/-! ### Angular injectivity and cyclic successor on finite sets -/

private lemma finite_dart {V : Type u} [Finite V] (G : SimpleGraph V) : Finite G.Dart :=
  Finite.of_injective (fun d : G.Dart ↦ d.toProd)
    (fun d₁ d₂ h ↦ by cases d₁; cases d₂; cases h; rfl)

private lemma set_finite_exists_min_image {α : Type*} {S : Set α} (hfin : S.Finite)
    (φ : α → ℝ) (hne : S.Nonempty) : ∃ y ∈ S, ∀ z ∈ S, φ y ≤ φ z := by
  classical
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨y, hy, hymin⟩ := hfin.toFinset.exists_min_image φ hne'
  exact ⟨y, hfin.mem_toFinset.mp hy, fun z hz ↦ hymin z (hfin.mem_toFinset.mpr hz)⟩

private lemma pos_sub_ne_zero {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) {u v : V} (huv : G.Adj u v) :
    pos v - pos u ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ huv.ne (hP.1 h).symm)

private lemma mem_openSegment_of_arg_eq_of_norm_lt {a b c : ℂ}
    (hb : b - a ≠ 0) (hc : c - a ≠ 0)
    (harg : Complex.arg (b - a) = Complex.arg (c - a)) (hlt : ‖b - a‖ < ‖c - a‖) :
    b ∈ openSegment ℝ a c := by
  set z₁ : ℂ := b - a
  set z₂ : ℂ := c - a
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr hb
  have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr hc
  have hscale : (‖z₂‖ : ℂ) * z₁ = (‖z₁‖ : ℂ) * z₂ := by
    calc
      (‖z₂‖ : ℂ) * z₁
          = (‖z₂‖ : ℂ) * ((‖z₁‖ : ℂ) * Complex.exp ((Complex.arg z₁ : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I z₁]
      _ = (‖z₁‖ : ℂ) * ((‖z₂‖ : ℂ) * Complex.exp ((Complex.arg z₂ : ℂ) * Complex.I)) := by
        rw [harg]; ring
      _ = (‖z₁‖ : ℂ) * z₂ := by rw [Complex.norm_mul_exp_arg_mul_I z₂]
  refine ⟨1 - ‖z₁‖ / ‖z₂‖, ‖z₁‖ / ‖z₂‖, ?_, div_pos hn₁ hn₂, by ring, ?_⟩
  · rw [sub_pos, div_lt_one hn₂]; exact hlt
  · simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
    have hnz : (‖z₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₂.ne'
    have hz₁_eq : z₁ = ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * z₂ := by
      field_simp [hnz]
      linear_combination hscale
    calc
      (1 - (‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * a + ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * c
          = a + ((‖z₁‖ : ℂ) / (‖z₂‖ : ℂ)) * z₂ := by simp only [z₂]; ring
      _ = a + z₁ := by rw [← hz₁_eq]
      _ = b := by simp only [z₁]; ring

private lemma arg_injOn_neighbor {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (u : V) :
    Set.InjOn (fun w : V ↦ Complex.arg (pos w - pos u)) {w : V | G.Adj u w} := by
  intro w₁ hw₁ w₂ hw₂ harg
  dsimp only at harg
  by_contra hne
  have hz₁ : pos w₁ - pos u ≠ 0 := pos_sub_ne_zero hP hw₁
  have hz₂ : pos w₂ - pos u ≠ 0 := pos_sub_ne_zero hP hw₂
  have hn_ne : ‖pos w₁ - pos u‖ ≠ ‖pos w₂ - pos u‖ := by
    intro heq
    have hzeq : pos w₁ - pos u = pos w₂ - pos u := by
      rw [← Complex.norm_mul_exp_arg_mul_I (pos w₁ - pos u),
        ← Complex.norm_mul_exp_arg_mul_I (pos w₂ - pos u), heq, harg]
    exact hne (hP.1 (sub_left_inj.mp hzeq))
  rcases lt_or_gt_of_ne hn_ne with hlt | hgt
  · exact hP.2.1 hw₂ w₁ (mem_openSegment_of_arg_eq_of_norm_lt hz₁ hz₂ harg hlt)
  · exact hP.2.1 hw₁ w₂ (mem_openSegment_of_arg_eq_of_norm_lt hz₂ hz₁ harg.symm hgt)

/-- `IsCycNext S φ x y` asserts that `y` is the immediate cyclic successor of `x` in `S`
with respect to the strictly ordered real key `φ`. -/
private def IsCycNext {α : Type*} (S : Set α) (φ : α → ℝ) (x y : α) : Prop :=
  y ∈ S ∧
    ((∃ z ∈ S, φ x < φ z) → φ x < φ y ∧ ∀ z ∈ S, φ x < φ z → φ y ≤ φ z) ∧
    ((∀ z ∈ S, φ z ≤ φ x) → ∀ z ∈ S, φ y ≤ φ z)

private lemma existsUnique_isCycNext {α : Type*} {S : Set α} (hfin : S.Finite)
    {φ : α → ℝ} (hinj : Set.InjOn φ S) {x : α} (hx : x ∈ S) :
    ∃! y : α, IsCycNext S φ x y := by
  have hex : ∃ y, IsCycNext S φ x y := by
    by_cases hab : ∃ z ∈ S, φ x < φ z
    · set T : Set α := {z ∈ S | φ x < φ z}
      have hTfin : T.Finite := hfin.subset (fun z hz ↦ hz.1)
      have hTne : T.Nonempty := by obtain ⟨z, hzS, hxz⟩ := hab; exact ⟨z, hzS, hxz⟩
      obtain ⟨y, hyT, hymin⟩ := set_finite_exists_min_image hTfin φ hTne
      refine ⟨y, hyT.1, fun _ ↦ ⟨hyT.2, fun z hzS hxz ↦ hymin z ⟨hzS, hxz⟩⟩, fun hall ↦ ?_⟩
      obtain ⟨z, hzS, hxz⟩ := hab
      exact absurd (hall z hzS) (not_le_of_gt hxz)
    · have hall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
      obtain ⟨y, hyS, hymin⟩ := set_finite_exists_min_image hfin φ ⟨x, hx⟩
      exact ⟨y, hyS, fun h ↦ absurd h hab, fun _ z hzS ↦ hymin z hzS⟩
  obtain ⟨y, hy⟩ := hex
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  apply hinj hy'.1 hy.1
  by_cases hab : ∃ z ∈ S, φ x < φ z
  · have h1 := hy.2.1 hab
    have h2 := hy'.2.1 hab
    exact le_antisymm (h2.2 y hy.1 h1.1) (h1.2 y' hy'.1 h2.1)
  · have hall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
      le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
    exact le_antisymm (hy'.2.2 hall y hy.1) (hy.2.2 hall y' hy'.1)

private lemma isCycNext_neg_of_isCycNext {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y : α} (hx : x ∈ S) (hxy : IsCycNext S φ x y) :
    IsCycNext S (fun z ↦ -φ z) y x := by
  refine ⟨hx, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hxab : ∃ z ∈ S, φ x < φ z
    · obtain ⟨hxy_lt, hmin⟩ := hxy.2.1 hxab
      refine ⟨neg_lt_neg hxy_lt, fun z hzS hzy ↦ ?_⟩
      have hzy' : φ z < φ y := neg_lt_neg_iff.mp hzy
      have hzx : φ z ≤ φ x := by
        by_contra hlt
        exact not_le_of_gt hzy' (hmin z hzS (lt_of_not_ge hlt))
      exact neg_le_neg hzx
    · have hxall : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hxab ⟨z, hzS, hlt⟩)
      have hymin : ∀ z ∈ S, φ y ≤ φ z := hxy.2.2 hxall
      obtain ⟨z, hzS, hzy⟩ := hab
      exact absurd (hymin z hzS) (not_le_of_gt (neg_lt_neg_iff.mp hzy))
  · have hymin : ∀ z ∈ S, φ y ≤ φ z := fun z hzS ↦ neg_le_neg_iff.mp (hall z hzS)
    by_cases hxab : ∃ z ∈ S, φ x < φ z
    · exact absurd (hymin x hx) (not_le_of_gt (hxy.2.1 hxab).1)
    · intro z hzS
      exact neg_le_neg (le_of_not_gt (fun hlt ↦ hxab ⟨z, hzS, hlt⟩))

private lemma isCycNext_neg_iff {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    IsCycNext S φ x y ↔ IsCycNext S (fun z ↦ -φ z) y x :=
  ⟨isCycNext_neg_of_isCycNext hx, fun h ↦ by simpa [neg_neg] using isCycNext_neg_of_isCycNext hy h⟩

private lemma isCycNext_diff_of_ne {α : Type*} {S : Set α} {φ : α → ℝ}
    {x y x₀ : α} (hxy : IsCycNext S φ x y) (hy : y ≠ x₀) :
    IsCycNext (S \ {x₀}) φ x y := by
  refine ⟨⟨hxy.1, hy⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨w, ⟨hwS, _⟩, hxw⟩ := hab
    obtain ⟨hxy_lt, hmin⟩ := hxy.2.1 ⟨w, hwS, hxw⟩
    exact ⟨hxy_lt, fun z hz hxz ↦ hmin z hz.1 hxz⟩
  · by_cases hab : ∃ z ∈ S, φ x < φ z
    · exact absurd (hall y ⟨hxy.1, hy⟩) (not_le_of_gt (hxy.2.1 hab).1)
    · have hallS : ∀ z ∈ S, φ z ≤ φ x := fun z hzS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨z, hzS, hlt⟩)
      intro z hz
      exact hxy.2.2 hallS z hz.1

private lemma isCycNext_diff_of_eq {α : Type*} {S : Set α} {φ : α → ℝ} (hinj : Set.InjOn φ S)
    {x x₀ z : α} (hx : x ∈ S) (hxne : x ≠ x₀)
    (h1 : IsCycNext S φ x x₀) (h2 : IsCycNext S φ x₀ z) :
    IsCycNext (S \ {x₀}) φ x z := by
  have hzne : z ≠ x₀ := by
    intro hzeq
    subst hzeq
    by_cases hab : ∃ w ∈ S, φ z < φ w
    · exact lt_irrefl _ (h2.2.1 hab).1
    · have hmax : ∀ w ∈ S, φ w ≤ φ z := fun w hwS ↦
        le_of_not_gt (fun hlt ↦ hab ⟨w, hwS, hlt⟩)
      exact hxne (hinj hx h2.1 (le_antisymm (hmax x hx) (h2.2.2 hmax x hx)))
  refine ⟨⟨h2.1, hzne⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨w, ⟨hwS, hwne⟩, hxw⟩ := hab
    obtain ⟨hxx₀, hmin₁⟩ := h1.2.1 ⟨w, hwS, hxw⟩
    have hx₀w : φ x₀ < φ w :=
      lt_of_le_of_ne (hmin₁ w hwS hxw) (fun heq ↦ hwne (hinj h1.1 hwS heq).symm)
    obtain ⟨hx₀z, hmin₂⟩ := h2.2.1 ⟨w, hwS, hx₀w⟩
    refine ⟨hxx₀.trans hx₀z, fun u hu hxu ↦ ?_⟩
    have hx₀u : φ x₀ < φ u :=
      lt_of_le_of_ne (hmin₁ u hu.1 hxu) (fun heq ↦ hu.2 (hinj h1.1 hu.1 heq).symm)
    exact hmin₂ u hu.1 hx₀u
  · by_cases hxx₀ : φ x < φ x₀
    · have hx₀max : ∀ w ∈ S, φ w ≤ φ x₀ := by
        intro w hwS
        by_cases hwx₀ : w = x₀
        · rw [hwx₀]
        · exact (hall w ⟨hwS, hwx₀⟩).trans hxx₀.le
      intro w hw
      exact h2.2.2 hx₀max w hw.1
    · have hxmax : ∀ w ∈ S, φ w ≤ φ x := by
        intro w hwS
        by_cases hwx₀ : w = x₀
        · rw [hwx₀]; exact le_of_not_gt hxx₀
        · exact hall w ⟨hwS, hwx₀⟩
      have hx₀min : ∀ w ∈ S, φ x₀ ≤ φ w := h1.2.2 hxmax
      have hx₀lt : φ x₀ < φ x :=
        lt_of_le_of_ne (hx₀min x hx) (fun heq ↦ hxne (hinj h1.1 hx heq).symm)
      obtain ⟨_, hmin₂⟩ := h2.2.1 ⟨x, hx, hx₀lt⟩
      intro w hw
      have hx₀w : φ x₀ < φ w :=
        lt_of_le_of_ne (hx₀min w hw.1) (fun heq ↦ hw.2 (hinj h1.1 hw.1 heq).symm)
      exact hmin₂ w hw.1 hx₀w

private noncomputable def dartArg {V : Type u} {G : SimpleGraph V}
    (pos : V → ℂ) (d : G.Dart) : ℝ :=
  Complex.arg (pos d.snd - pos d.fst)

private lemma dartArg_injOn_out {V : Type u} {G : SimpleGraph V} {pos : V → ℂ}
    (hP : G.IsStraightLinePlanarDrawing pos) (v : V) :
    Set.InjOn (dartArg pos) {d : G.Dart | d.fst = v} := by
  intro d₁ hd₁ d₂ hd₂ harg
  have hd₁' : d₁.fst = v := hd₁
  have hd₂' : d₂.fst = v := hd₂
  have hw₁ : G.Adj v d₁.snd := hd₁' ▸ d₁.adj
  have hw₂ : G.Adj v d₂.snd := hd₂' ▸ d₂.adj
  have harg' : Complex.arg (pos d₁.snd - pos v) = Complex.arg (pos d₂.snd - pos v) := by
    simpa [dartArg, hd₁', hd₂'] using harg
  have hsnd : d₁.snd = d₂.snd := arg_injOn_neighbor hP v hw₁ hw₂ harg'
  ext
  · exact hd₁'.trans hd₂'.symm
  · exact hsnd

private lemma existsUnique_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ∃! d' : G.Dart, IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg pos) d d' := by
  have : Finite G.Dart := finite_dart G
  exact existsUnique_isCycNext (Set.toFinite _) (dartArg_injOn_out hP d.fst) rfl

private noncomputable def dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) : G.Dart :=
  (existsUnique_dartCycNext hP d).choose

private lemma isCycNext_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg pos) d (dartCycNext pos hP d) :=
  (existsUnique_dartCycNext hP d).choose_spec.1

private lemma dartCycNext_eq_of_isCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos)
    {d d' : G.Dart} (h : IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg pos) d d') :
    dartCycNext pos hP d = d' :=
  ((existsUnique_dartCycNext hP d).choose_spec.2 d' h).symm

private lemma dartCycPrev_existsUnique {V : Type u} [Finite V]
    {G : SimpleGraph V} {pos : V → ℂ} (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    ∃! d' : G.Dart, IsCycNext {e : G.Dart | e.fst = d.fst} (fun e ↦ -dartArg pos e) d d' := by
  have : Finite G.Dart := finite_dart G
  refine existsUnique_isCycNext (Set.toFinite _) ?_ rfl
  intro e₁ he₁ e₂ he₂ heq
  exact dartArg_injOn_out hP d.fst he₁ he₂ (neg_inj.mp heq)

private noncomputable def dartCycPrev {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) : G.Dart :=
  (dartCycPrev_existsUnique hP d).choose

private lemma dartCycPrev_dartCycNext {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    dartCycPrev pos hP (dartCycNext pos hP d) = d := by
  have hnext := isCycNext_dartCycNext pos hP d
  have hfst : (dartCycNext pos hP d).fst = d.fst := hnext.1
  have hprev : IsCycNext {e : G.Dart | e.fst = (dartCycNext pos hP d).fst}
      (fun e ↦ -dartArg pos e) (dartCycNext pos hP d) d := by
    rw [hfst]
    exact isCycNext_neg_of_isCycNext rfl hnext
  exact ((dartCycPrev_existsUnique hP (dartCycNext pos hP d)).choose_spec.2 d hprev).symm

private lemma dartCycNext_dartCycPrev {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    (d : G.Dart) :
    dartCycNext pos hP (dartCycPrev pos hP d) = d := by
  have hprev := (dartCycPrev_existsUnique hP d).choose_spec.1
  have hfst : (dartCycPrev pos hP d).fst = d.fst := hprev.1
  have hnext : IsCycNext {e : G.Dart | e.fst = (dartCycPrev pos hP d).fst}
      (dartArg pos) (dartCycPrev pos hP d) d := by
    rw [hfst]
    exact (isCycNext_neg_iff hprev.1 rfl).mpr hprev
  exact dartCycNext_eq_of_isCycNext hP hnext

private noncomputable def dartCycPerm {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    Equiv.Perm G.Dart where
  toFun := dartCycNext pos hP
  invFun := dartCycPrev pos hP
  left_inv := dartCycPrev_dartCycNext pos hP
  right_inv := dartCycNext_dartCycPrev pos hP

private lemma dartCycPerm_sameCycle {V : Type u} [Finite V]
    {G : SimpleGraph V} (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos)
    {d₁ d₂ : G.Dart} (hfst : d₁.fst = d₂.fst) :
    (dartCycPerm pos hP).SameCycle d₁ d₂ := by
  classical
  have : Finite G.Dart := finite_dart G
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  set v : V := d₁.fst
  set S : Set G.Dart := {e : G.Dart | e.fst = v}
  obtain ⟨m, hmS, hmmin⟩ := set_finite_exists_min_image (Set.toFinite S) (dartArg pos) ⟨d₁, rfl⟩
  have hreach : ∀ k : ℕ, ∀ w : G.Dart, w.fst = v →
      (Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg pos e < dartArg pos w)).card = k →
      (dartCycPerm pos hP).SameCycle m w := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro w hw hcard
      by_cases hwm : w = m
      · rw [hwm]
      · set w' : G.Dart := (dartCycPerm pos hP).symm w
        have hw'fst : w'.fst = v :=
          (dartCycPrev_existsUnique hP w).choose_spec.1.1.trans hw
        have hw'next : IsCycNext S (dartArg pos) w' w := by
          have h1 := isCycNext_dartCycNext pos hP w'
          have h2 : dartCycNext pos hP w' = w := (dartCycPerm pos hP).apply_symm_apply w
          simpa [S, h2, hw'fst] using h1
        have hneg : IsCycNext S (fun e ↦ -dartArg pos e) w w' :=
          isCycNext_neg_of_isCycNext hw'fst hw'next
        have hm_lt : dartArg pos m < dartArg pos w :=
          lt_of_le_of_ne (hmmin w hw) (fun heq ↦ hwm (dartArg_injOn_out hP v hw hmS heq.symm))
        have hw'_lt : dartArg pos w' < dartArg pos w :=
          neg_lt_neg_iff.mp (hneg.2.1 ⟨m, hmS, neg_lt_neg hm_lt⟩).1
        have hss : Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg pos e < dartArg pos w')
            ⊂ Finset.univ.filter (fun e : G.Dart ↦ e.fst = v ∧ dartArg pos e < dartArg pos w) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact ⟨he.1, he.2.trans hw'_lt⟩
          · have hmem : w' ∈ Finset.univ.filter
                (fun e : G.Dart ↦ e.fst = v ∧ dartArg pos e < dartArg pos w) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw'fst, hw'_lt⟩
            rw [← heq] at hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact lt_irrefl _ hmem.2
        have hsc' := ih _ (hcard ▸ Finset.card_lt_card hss) w' hw'fst rfl
        have hstep : (dartCycPerm pos hP).SameCycle w' w :=
          ⟨1, by rw [zpow_one]; exact (dartCycPerm pos hP).apply_symm_apply w⟩
        exact hsc'.trans hstep
  exact (hreach _ d₁ rfl rfl).symm.trans (hreach _ d₂ hfst.symm rfl)

/-- The canonical counterclockwise angular rotation scheme induced by a straight-line planar
drawing `pos : V → ℂ` of a finite simple graph `G`. -/
noncomputable def geomCCWRotationScheme {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) :
    G.RotationScheme where
  rot := dartCycPerm pos hP
  fst_rot d := (isCycNext_dartCycNext pos hP d).1
  sameCycle_of_fst_eq hfst := dartCycPerm_sameCycle pos hP hfst

/-- Cyclic angular characterization of `geomCCWRotationScheme`: no neighbor ray lies strictly
counterclockwise between a dart and its image under `rot`. -/
theorem geomCCWRotationScheme_rot_characterization {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) (d : G.Dart) :
    let d' := (geomCCWRotationScheme G pos hP).rot d
    (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst) →
      ∀ w : V, G.Adj d.fst w →
        ¬ (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos w - pos d.fst) ∧
           Complex.arg (pos w - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst))) ∧
    (Complex.arg (pos d'.snd - pos d.fst) ≤ Complex.arg (pos d.snd - pos d.fst) →
      ∀ w : V, G.Adj d.fst w →
        ¬ (Complex.arg (pos d.snd - pos d.fst) < Complex.arg (pos w - pos d.fst) ∨
           Complex.arg (pos w - pos d.fst) < Complex.arg (pos d'.snd - pos d.fst))) := by
  intro d'
  have hcyc : IsCycNext {e : G.Dart | e.fst = d.fst} (dartArg pos) d d' :=
    isCycNext_dartCycNext pos hP d
  have hfst' : d'.fst = d.fst := hcyc.1
  constructor
  · intro hlt w hw ⟨h1, h2⟩
    let dw : G.Dart := ⟨(d.fst, w), hw⟩
    have hle := (hcyc.2.1 ⟨dw, rfl, h1⟩).2 dw rfl h1
    exact not_le_of_gt h2 (by simpa [dartArg, hfst', dw] using hle)
  · intro hle w hw hor
    let dw : G.Dart := ⟨(d.fst, w), hw⟩
    have hno : ¬ ∃ z ∈ {e : G.Dart | e.fst = d.fst}, dartArg pos d < dartArg pos z := by
      intro hab
      exact not_le_of_gt (by simpa [dartArg, hfst'] using (hcyc.2.1 hab).1) hle
    have hall : ∀ z ∈ {e : G.Dart | e.fst = d.fst}, dartArg pos z ≤ dartArg pos d := fun z hz ↦
      le_of_not_gt (fun hgt ↦ hno ⟨z, hz, hgt⟩)
    rcases hor with hgt | hlt
    · exact not_le_of_gt hgt (by simpa [dartArg, dw] using hall dw rfl)
    · exact not_le_of_gt hlt (by simpa [dartArg, hfst', dw] using hcyc.2.2 hall dw rfl)

/-- Deleting an edge from the geometric counterclockwise rotation scheme yields the geometric
counterclockwise rotation scheme of the edge-deleted subgraph. -/
theorem geomCCWRotationScheme_deleteEdgeDart {V : Type u} [Finite V]
    (G : SimpleGraph V) (pos : V → ℂ) (hP : G.IsStraightLinePlanarDrawing pos) (d₁ : G.Dart) :
    (geomCCWRotationScheme G pos hP).deleteEdgeDart d₁ =
      geomCCWRotationScheme (G.deleteEdges {d₁.edge}) pos
        (hP.mono (SimpleGraph.deleteEdges_le {d₁.edge})) := by
  classical
  have : Finite G.Dart := finite_dart G
  let R := geomCCWRotationScheme G pos hP
  let H := G.deleteEdges {d₁.edge}
  let hPH := hP.mono (SimpleGraph.deleteEdges_le {d₁.edge} : H ≤ G)
  let RH := geomCCWRotationScheme H pos hPH
  let e := deleteEdgeDartEquiv G d₁.edge
  apply RotationScheme.ext
  ext1 d
  suffices h : (e ((R.deleteEdgeDart d₁).rot d)).1 = (e (RH.rot d)).1 by
    exact e.injective (Subtype.ext h)
  have hLHS : (e ((R.deleteEdgeDart d₁).rot d)).1 = deleteEdgeAmbientRot R d₁ (e d).1 := by
    change (e (e.symm ⟨deleteEdgeAmbientRot R d₁ (e d).1, _⟩)).1 = _
    rw [Equiv.apply_symm_apply]
  rw [hLHS]
  set x : G.Dart := (e d).1
  set y : G.Dart := (e (RH.rot d)).1
  have hxne : x.edge ≠ d₁.edge := (e d).2
  have hx_ne₁ : x ≠ d₁ := fun heq ↦ hxne (by simp [heq])
  have hx_ne₂ : x ≠ d₁.symm := fun heq ↦ hxne (by simp [heq])
  have hRH : IsCycNext {z : H.Dart | z.fst = d.fst} (dartArg pos) d (RH.rot d) :=
    isCycNext_dartCycNext pos hPH d
  have hxfst : x.fst = d.fst := deleteEdgeDartEquiv_fst G d₁.edge d
  have hyfst : y.fst = x.fst :=
    (deleteEdgeDartEquiv_fst G d₁.edge (RH.rot d)).trans (hRH.1.trans hxfst.symm)
  have harg_e : ∀ z : H.Dart, dartArg pos (e z).1 = dartArg pos z := fun z ↦ by
    simp [dartArg, e, deleteEdgeDartEquiv_fst, deleteEdgeDartEquiv_snd]
  have hmem_iff : ∀ z : G.Dart,
      (z.fst = x.fst ∧ z.edge ≠ d₁.edge) ↔ ∃ w : H.Dart, w.fst = d.fst ∧ (e w).1 = z := by
    intro z
    constructor
    · rintro ⟨hzf, hze⟩
      refine ⟨e.symm ⟨z, hze⟩, ?_, by simp⟩
      simpa [hxfst] using (deleteEdgeDartEquiv_fst G d₁.edge (e.symm ⟨z, hze⟩)).symm.trans hzf
    · rintro ⟨w, hwf, rfl⟩
      exact ⟨(deleteEdgeDartEquiv_fst G d₁.edge w).trans (hwf.trans hxfst.symm), (e w).2⟩
  have hy_cyc : IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg pos) x y := by
    refine ⟨⟨hyfst, (e (RH.rot d)).2⟩, fun hab ↦ ?_, fun hall ↦ ?_⟩
    · obtain ⟨z, hz, hxz⟩ := hab
      obtain ⟨w, hwf, rfl⟩ := (hmem_iff z).mp hz
      obtain ⟨hltH, hminH⟩ := hRH.2.1 ⟨w, hwf, by simpa [x, harg_e] using hxz⟩
      refine ⟨by simpa [x, y, harg_e] using hltH, fun u hu hxu ↦ ?_⟩
      obtain ⟨w', hw'f, rfl⟩ := (hmem_iff u).mp hu
      simpa [y, harg_e] using hminH w' hw'f (by simpa [x, harg_e] using hxu)
    · have hallH : ∀ w ∈ {w : H.Dart | w.fst = d.fst}, dartArg pos w ≤ dartArg pos d := by
        intro w hwf
        simpa [x, harg_e] using hall (e w).1 ((hmem_iff (e w).1).mpr ⟨w, hwf, rfl⟩)
      intro u hu
      obtain ⟨w', hw'f, rfl⟩ := (hmem_iff u).mp hu
      simpa [y, harg_e] using hRH.2.2 hallH w' hw'f
  have hr_cyc : IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg pos) x
      (deleteEdgeAmbientRot R d₁ x) := by
    have hstep1 : (Equiv.swap d₁ (R.rot d₁) * R.rot) x =
        if R.rot x = d₁ then R.rot d₁ else R.rot x := by
      change Equiv.swap d₁ (R.rot d₁) (R.rot x) = _
      split_ifs with h
      · rw [h, Equiv.swap_apply_left]
      · exact Equiv.swap_apply_of_ne_of_ne h (fun heq ↦ hx_ne₁ (R.rot.injective heq))
    have hx_amb : deleteEdgeAmbientRot R d₁ x =
        if R.rot x = d₁ then R.rot d₁
        else if R.rot x = d₁.symm then R.rot d₁.symm
        else R.rot x := by
      change Equiv.swap d₁.symm (R.rot d₁.symm) ((Equiv.swap d₁ (R.rot d₁) * R.rot) x) = _
      by_cases h1 : R.rot x = d₁
      · rw [hstep1, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ d₁.fst_ne_snd ((R.fst_rot d₁).symm.trans (congrArg (fun d ↦ d.fst) h)))
          (fun h ↦ d₁.symm_ne (R.rot.injective h).symm)
      · rw [hstep1, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        split_ifs with h2
        · rw [h2, Equiv.swap_apply_left]
        · exact Equiv.swap_apply_of_ne_of_ne h2 (fun heq ↦ hx_ne₂ (R.rot.injective heq))
    rw [hx_amb]
    have hskip : ∀ {x₀ : G.Dart}, x₀.fst = x.fst → x ≠ x₀ →
        {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} =
          {z : G.Dart | z.fst = x.fst} \ {x₀} →
        IsCycNext {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} (dartArg pos) x
          (if R.rot x = x₀ then R.rot x₀ else R.rot x) := by
      intro x₀ hx₀f hne hset
      rw [hset]
      split_ifs with h
      · exact isCycNext_diff_of_eq (dartArg_injOn_out hP x.fst) rfl hne
          (by rw [← h]; exact isCycNext_dartCycNext pos hP x)
          (by rw [← hx₀f]; exact isCycNext_dartCycNext pos hP x₀)
      · exact isCycNext_diff_of_ne (isCycNext_dartCycNext pos hP x) h
    by_cases hxf1 : x.fst = d₁.fst
    · have hne2 : R.rot x ≠ d₁.symm := fun heq ↦
        d₁.fst_ne_snd (hxf1.symm.trans ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq)))
      simp only [hne2, ↓reduceIte]
      refine hskip hxf1.symm hx_ne₁ ?_
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        ne_eq, dart_edge_eq_iff, not_or]
      exact ⟨fun ⟨hzf, h1, _⟩ ↦ ⟨hzf, h1⟩, fun ⟨hzf, h1⟩ ↦ ⟨hzf, h1, fun heq ↦
        d₁.fst_ne_snd (hxf1.symm.trans (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)))⟩⟩
    · by_cases hxf2 : x.fst = d₁.snd
      · have hne1 : R.rot x ≠ d₁ := fun heq ↦
          hxf1 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        simp only [hne1, ↓reduceIte]
        refine hskip hxf2.symm hx_ne₂ ?_
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
          ne_eq, dart_edge_eq_iff, not_or]
        exact ⟨fun ⟨hzf, _, h2⟩ ↦ ⟨hzf, h2⟩, fun ⟨hzf, h2⟩ ↦ ⟨hzf, fun heq ↦
          hxf1 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)), h2⟩⟩
      · have hne1 : R.rot x ≠ d₁ := fun heq ↦
          hxf1 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        have hne2 : R.rot x ≠ d₁.symm := fun heq ↦
          hxf2 ((R.fst_rot x).symm.trans (congrArg (fun d ↦ d.fst) heq))
        simp only [hne1, hne2, ↓reduceIte]
        have hset : {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} =
            {z : G.Dart | z.fst = x.fst} := by
          ext z
          simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp, ne_eq, dart_edge_eq_iff, not_or]
          intro hzf
          exact ⟨fun heq ↦ hxf1 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq)),
            fun heq ↦ hxf2 (hzf.symm.trans (congrArg (fun d ↦ d.fst) heq))⟩
        rw [hset]
        exact isCycNext_dartCycNext pos hP x
  have hinj : Set.InjOn (dartArg pos) {z : G.Dart | z.fst = x.fst ∧ z.edge ≠ d₁.edge} :=
    (dartArg_injOn_out hP x.fst).mono (fun _ hz ↦ hz.1)
  exact (existsUnique_isCycNext (Set.toFinite _) hinj ⟨rfl, hxne⟩).unique hr_cyc hy_cyc

/-! ### Degree-4 straight-line crossing lemma -/

end

end SimpleGraph
