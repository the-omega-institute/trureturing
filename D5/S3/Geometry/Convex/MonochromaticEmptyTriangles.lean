/- GID: D5/S3/Geometry/Convex/MonochromaticEmptyTriangles
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/MonochromaticEmptyTriangles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull, mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: none
   digest: A two-color planar point cloud in general position has at least n to the five-fourths over 96 empty monochromatic triangles for n at least 65536. -/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic
public import Mathlib.Data.List.Sort
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
The planar counting argument is from Aichholzer, Fabila-Monroy,
Flores-Peñaloza, Hackl, Huemer and Urrutia, CCCG 2008, Theorem 4.
The implementation adapts AlyciaBHZ's CC BY 4.0 reduction
(https://creativecommons.org/licenses/by/4.0/; Lean4Human 9C5D issue 2)
and the four geometry and counting modules by chronoai-shining
(Lean4Human 9C5D issue 3, code revision 7b8ea0e374ef162b0c4e493da68cd4ce5a60ed9e,
Apache-2.0).
-/

/- Layer counting for the argument of Aichholzer et al., CCCG 2008, Theorem 4. -/
namespace Layers

private abbrev Pt := ℝ × ℝ
private abbrev Cloud := Finset Pt
private abbrev Paint := Pt → Bool

private def General (X : Cloud) : Prop :=
  ∀ T : Cloud, T ⊆ X → T.card = 3 → ¬ Collinear ℝ (T : Set Pt)

private def Clean (X Y : Cloud) : Prop :=
  ∀ p ∈ X, p ∈ convexHull ℝ (Y : Set Pt) → p ∈ Y

private def pool (X : Cloud) (f : Paint) (Y : Cloud) : Set Cloud :=
  {T | T ⊆ Y ∧ T.card = 3 ∧ (∃ b : Bool, ∀ x ∈ T, f x = b) ∧
    (X : Set Pt) ∩ convexHull ℝ (T : Set Pt) = (T : Set Pt)}

private noncomputable def count (X : Cloud) (f : Paint) (Y : Cloud) : ℝ :=
  (pool X f Y).ncard

private def layer (X : Cloud) (f : Paint) (Y Z : Cloud) : Set Cloud :=
  {T ∈ pool X f Y | ¬ T ⊆ Z}

private noncomputable def mass (Y : Cloud) (f : Paint) (b : Bool) : ℝ :=
  (Y.filter fun p => f p = b).card

private theorem lift_empty {X Y T : Cloud} (hy : Y ⊆ X) (hc : Clean X Y)
    (he : (Y : Set Pt) ∩ convexHull ℝ (T : Set Pt) = (T : Set Pt)) :
    (X : Set Pt) ∩ convexHull ℝ (T : Set Pt) = (T : Set Pt) := by
  ext p
  constructor
  · intro hp
    have hty : (T : Set Pt) ⊆ (Y : Set Pt) :=
      fun q hq => ((Set.ext_iff.mp he q).mpr hq).1
    exact (Set.ext_iff.mp he p).mp ⟨hc p hp.1 (convexHull_mono hty hp.2),hp.2⟩
  · intro hp
    have h := (Set.ext_iff.mp he p).mpr hp
    exact ⟨hy h.1,h.2⟩

private theorem finite_pool (X : Cloud) (f : Paint) (Y : Cloud) : (pool X f Y).Finite :=
  Y.powerset.finite_toSet.subset fun _ h => Finset.mem_powerset.mpr h.1

private theorem mono {X Y Z : Cloud} {f : Paint} (hz : Z ⊆ Y) : pool X f Z ⊆ pool X f Y :=
  fun _ h => ⟨Finset.Subset.trans h.1 hz, h.2⟩

private theorem split_count (X : Cloud) (f : Paint) {Y Z : Cloud} (hz : Z ⊆ Y) :
    count X f Y = count X f Z + (layer X f Y Z).ncard := by
  have hu : pool X f Y = pool X f Z ∪ layer X f Y Z := by
    ext T
    constructor
    · intro h
      by_cases hT : T ⊆ Z
      · exact Or.inl ⟨hT,h.2⟩
      · exact Or.inr ⟨h,hT⟩
    · rintro (h|h)
      · exact mono hz h
      · exact h.1
  have hd : Disjoint (pool X f Z) (layer X f Y Z) :=
    Set.disjoint_left.mpr fun _ h g => g.2 h.1
  have hf : (layer X f Y Z).Finite := (finite_pool X f Y).subset (fun _ h => h.1)
  unfold count
  rw [hu, Set.ncard_union_eq hd (finite_pool X f Z) hf, Nat.cast_add]

/-- The local discrepancy bound applied in a convexly isolated subset. -/
private def Discrepancy (X : Cloud) (f : Paint) : Prop :=
  ∀ Y : Cloud, Y ⊆ X → Clean X Y → ∀ b : Bool,
    mass Y f b * (mass Y f b - mass Y f (!b) - 2) ≤ 3 * count X f Y

/-- U retains the majority hull. Z removes its extreme points.
Only the counts and the two isolation conditions are needed. -/
private def OrderStep (X : Cloud) (f : Paint) : Prop :=
  ∀ Y : Cloud, Y ⊆ X → Clean X Y → 6 ≤ Y.card →
    ∃ (b : Bool) (U Z : Cloud), U ⊆ Y ∧ Z ⊆ U ∧ Z.card < Y.card ∧
      Clean X U ∧ Clean X Z ∧ (Y.card : ℝ) ≤ 2 * mass U f b ∧
      mass Z f (!b) = mass U f (!b) ∧
      Real.sqrt (mass Z f b) - 2 ≤ ((layer X f Y Z).ncard : ℝ)

private theorem mass_sum (Z : Cloud) (f : Paint) (b : Bool) :
    mass Z f b + mass Z f (!b) = Z.card := by
  unfold mass
  have eq : (Z.filter fun x => f x = (!b)) = (Z.filter fun x => ¬ f x = b) := by
    ext x
    cases b <;> cases h : f x <;> simp [h]
  rw [eq, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]

private theorem gain {n t y r u z c d : ℝ}
    (ht : 16 ≤ t) (hn : n = t^4) (hy : n/2 < y) (hy' : y ≤ n)
    (hr : y ≤ 2*r) (hz : 0 ≤ z)
    (ha : r*(r-u-2) ≤ 3*c) (hb : u*(u-z-2) ≤ 3*c)
    (hs : Real.sqrt z - 2 ≤ c-d) (hi : t*(u+z-n/2) ≤ 48*d) :
    t*(y-n/2) ≤ 48*c := by
  have ht0 : 0 ≤ t := by linarith
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have ht2 : 16*t ≤ t^2 := by nlinarith
  have ht3 : 16*t^2 ≤ t^3 := by nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have ht4 : 16*t^3 ≤ n := by
    rw [hn]
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t^3 by positivity)]
  have bound (p q : ℝ) (hp : n/8 ≤ p) (hq : t ≤ p-q)
      (hm : p*(p-q-2) ≤ 3*c) : t*(y-n/2) ≤ 48*c := by
    have hh : n/8*(t/2) ≤ p*(p-q-2) :=
      mul_le_mul hp (by linarith) (by linarith) (by linarith)
    nlinarith only [hh, hm, mul_le_mul_of_nonneg_left
      (show y-n/2 ≤ n by linarith) ht0]
  by_cases h : t ≤ r-u
  · exact bound r u (by linarith) h ha
  by_cases j : t ≤ u-z
  · exact bound u z (by linarith) j hb
  have low : t^2/4 ≤ Real.sqrt z := by
    have hsq : (t^2/4)^2 ≤ z := by
      rw [show (t^2/4)^2 = n/16 by rw [hn]; ring]
      linarith
    exact (Real.le_sqrt (by positivity) hz).mpr hsq
  have cost := mul_le_mul_of_nonneg_left (show y-(u+z) ≤ 3*t by linarith) ht0
  nlinarith only [cost, low, hs, hi, ht2, ht]

private theorem potential {X : Cloud} {f : Paint} (hd : Discrepancy X f) (ho : OrderStep X f)
    (t : ℝ) (ht : 16 ≤ t) (hn : (X.card : ℝ) = t^4) (Y : Cloud)
    (hy : Y ⊆ X) (hc : Clean X Y) :
    t*((Y.card : ℝ) - X.card/2) ≤ 48*count X f Y := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    have ht0 : 0 ≤ t := by linarith
    by_cases h : (X.card : ℝ)/2 < Y.card
    · have hsize : 6 ≤ Y.card := by
        have h16 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) ht 4
        have h6 : (6 : ℝ) ≤ Y.card := by linarith
        exact_mod_cast h6
      obtain ⟨b,U,Z,hu,hz,hlt,hcu,hcz,hr,hu',hs⟩ := ho Y hy hc hsize
      have hzy := Finset.Subset.trans hz hu
      have hux := Finset.Subset.trans hu hy
      have hzx := Finset.Subset.trans hz hux
      have hsub : Z ⊂ Y := Finset.ssubset_iff_subset_ne.mpr
        ⟨hzy, fun he => (Nat.ne_of_lt hlt) (congrArg Finset.card he)⟩
      have hi := ih Z hsub hzx hcz
      have m (V : Cloud) (hv : V ⊆ Y) : count X f V ≤ count X f Y := by
        unfold count
        exact_mod_cast Set.ncard_le_ncard (mono hv) (finite_pool X f Y)
      have ha := (hd U hux hcu b).trans (mul_le_mul_of_nonneg_left (m U hu) (by norm_num))
      have hb := (hd Z hzx hcz (!b)).trans (mul_le_mul_of_nonneg_left (m Z hzy) (by norm_num))
      rw [hu', Bool.not_not] at hb
      have hn' := mass_sum Z f b
      rw [hu', add_comm] at hn'
      have hz0 : 0 ≤ mass Z f b := by unfold mass; positivity
      exact gain (d := count X f Z) ht hn h (by exact_mod_cast Finset.card_le_card hy)
        hr hz0 ha hb (by rw [split_count X f hzy]; linarith) (by rwa [hn'])
    · have h0 : 0 ≤ count X f Y := by unfold count; positivity
      exact (mul_nonpos_of_nonneg_of_nonpos ht0 (sub_nonpos.mpr (le_of_not_gt h))).trans
        (by positivity)


end Layers

namespace Layers

open Set

/-- The majority-color subcloud of a convexly isolated set. -/
private noncomputable def colorClass (Y : Cloud) (f : Paint) (b : Bool) : Cloud :=
  Y.filter fun p => f p = b

/-- Keep the points inside the convex hull of the selected color class. -/
private noncomputable def inColorHull (Y : Cloud) (f : Paint) (b : Bool) : Cloud :=
  open Classical in
  Y.filter fun p => p ∈ convexHull ℝ (colorClass Y f b : Set Pt)

/-- Delete the extreme points of the selected hull. -/
private noncomputable def peelColorHull (Y : Cloud) (f : Paint) (b : Bool) : Cloud :=
  open Classical in
  (inColorHull Y f b).filter
    fun p => p ∉ (convexHull ℝ (colorClass Y f b : Set Pt)).extremePoints ℝ

private theorem clean_inColorHull {X Y : Cloud} (hY : Clean X Y) (f : Paint) (b : Bool) :
    Clean X (inColorHull Y f b) := by
  classical
  let R := colorClass Y f b
  let K := convexHull ℝ (R : Set Pt)
  have hUY : inColorHull Y f b ⊆ Y := Finset.filter_subset _ _
  have hUK : (inColorHull Y f b : Set Pt) ⊆ K := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  intro x hxX hxK
  have hxY := hY x hxX (convexHull_mono (Finset.coe_subset.mpr hUY) hxK)
  exact Finset.mem_filter.mpr ⟨hxY, convexHull_min hUK (convex_convexHull ℝ _) hxK⟩

private theorem clean_peelColorHull {X Y : Cloud} (hY : Clean X Y) (f : Paint) (b : Bool) :
    Clean X (peelColorHull Y f b) := by
  classical
  let U := inColorHull Y f b
  let Z := peelColorHull Y f b
  let K := convexHull ℝ (colorClass Y f b : Set Pt)
  have hZU : Z ⊆ U := Finset.filter_subset _ _
  have hZK : (Z : Set Pt) ⊆ K := by
    intro x hx
    exact (Finset.mem_filter.mp (hZU hx)).2
  intro x hxX hx
  have hxU := clean_inColorHull hY f b x hxX (convexHull_mono (Finset.coe_subset.mpr hZU) hx)
  apply Finset.mem_filter.mpr
  refine ⟨hxU, fun he => ?_⟩
  have hout := ((convex_convexHull ℝ (colorClass Y f b : Set Pt)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp he).2
  apply hout
  apply convexHull_mono _ hx
  intro p hp
  refine ⟨hZK hp, fun hpx => ?_⟩
  subst p
  exact (Finset.mem_filter.mp hp).2 he

private theorem colorClass_inColorHull (Y : Cloud) (f : Paint) (b : Bool) :
    colorClass (inColorHull Y f b) f b = colorClass Y f b := by
  classical
  ext x
  change x ∈ (inColorHull Y f b).filter (fun p => f p = b) ↔ x ∈ Y.filter (fun p => f p = b)
  rw [Finset.mem_filter, Finset.mem_filter]
  have hu : x ∈ inColorHull Y f b ↔ x ∈ Y ∧ x ∈ convexHull ℝ (colorClass Y f b : Set Pt) :=
    Finset.mem_filter
  rw [hu]
  constructor
  · rintro ⟨⟨hxY, _⟩, hf⟩
    exact ⟨hxY, hf⟩
  · intro h
    exact ⟨⟨h.1, subset_convexHull ℝ _ (Finset.mem_filter.mpr h)⟩, h.2⟩

private theorem peelColorHull_keeps_other_color (Y : Cloud) (f : Paint) (b : Bool) :
    colorClass (peelColorHull Y f b) f (!b) = colorClass (inColorHull Y f b) f (!b) := by
  classical
  ext x
  change x ∈ (peelColorHull Y f b).filter (fun p => f p = !b) ↔
    x ∈ (inColorHull Y f b).filter (fun p => f p = !b)
  rw [Finset.mem_filter, Finset.mem_filter]
  have hz : x ∈ peelColorHull Y f b ↔ x ∈ inColorHull Y f b ∧
      x ∉ (convexHull ℝ (colorClass Y f b : Set Pt)).extremePoints ℝ := Finset.mem_filter
  rw [hz]
  constructor
  · rintro ⟨⟨hxU, _⟩, hxB⟩
    exact ⟨hxU, hxB⟩
  · rintro ⟨hxU, hxB⟩
    refine ⟨⟨hxU, fun he => ?_⟩, hxB⟩
    have hxR := extremePoints_convexHull_subset he
    have hxB' := (Finset.mem_filter.mp hxR).2
    cases b <;> simp_all

private theorem peelColorHull_card_lt {Y : Cloud} {f : Paint} {b : Bool}
    (hR : (colorClass Y f b).Nonempty) : (peelColorHull Y f b).card < Y.card := by
  classical
  let R := colorClass Y f b
  let U := inColorHull Y f b
  let Z := peelColorHull Y f b
  let K := convexHull ℝ (R : Set Pt)
  have hUY : U ⊆ Y := Finset.filter_subset _ _
  have hZU : Z ⊆ U := Finset.filter_subset _ _
  have hK : IsCompact K := Set.Finite.isCompact_convexHull (𝕜 := ℝ) R.finite_toSet
  obtain ⟨x, hx⟩ := hK.extremePoints_nonempty
    ((show (R : Set Pt).Nonempty from hR).mono (subset_convexHull ℝ (R : Set Pt)))
  have hxR : x ∈ R := extremePoints_convexHull_subset hx
  have hxU : x ∈ U := Finset.mem_filter.mpr
    ⟨Finset.filter_subset _ _ hxR, extremePoints_subset hx⟩
  have hxZ : x ∉ Z := fun hz => (Finset.mem_filter.mp hz).2 hx
  exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hZU, fun h => hxZ (h.symm ▸ hxU)⟩)).trans_le (Finset.card_le_card hUY)

/-- The majority-hull and peeling construction supplies all size and isolation
conditions in `OrderStep`. The estimate for the triangles lost in this step is separate. -/
private theorem majority_hull_peeling {X Y : Cloud} (hY : Clean X Y) (f : Paint)
    (hn : 0 < Y.card) :
    ∃ (b : Bool) (U Z : Cloud), U ⊆ Y ∧ Z ⊆ U ∧ Z.card < Y.card ∧
      Clean X U ∧ Clean X Z ∧ (Y.card : ℝ) ≤ 2 * mass U f b ∧
      mass Z f (!b) = mass U f (!b) ∧
      U = inColorHull Y f b ∧ Z = peelColorHull Y f b := by
  classical
  have hb : ∃ b : Bool, (Y.card : ℝ) ≤ 2 * mass Y f b := by
    by_cases h : (Y.card : ℝ) ≤ 2 * mass Y f true
    · exact ⟨true, h⟩
    · have hs := mass_sum Y f true
      exact ⟨false, by change (Y.card : ℝ) ≤ 2 * mass Y f (!true); linarith⟩
  obtain ⟨b, hb⟩ := hb
  have hR : (colorClass Y f b).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have hzero : mass Y f b = 0 := by
      change ((colorClass Y f b).card : ℝ) = 0
      exact_mod_cast Nat.eq_zero_of_le_zero h
    have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hn
    linarith
  refine ⟨b, inColorHull Y f b, peelColorHull Y f b, Finset.filter_subset _ _,
    Finset.filter_subset _ _, peelColorHull_card_lt hR, clean_inColorHull hY f b,
    clean_peelColorHull hY f b, ?_, ?_, rfl, rfl⟩
  · change (Y.card : ℝ) ≤ 2 * ((colorClass (inColorHull Y f b) f b).card : ℝ)
    rwa [colorClass_inColorHull]
  · change ((colorClass (peelColorHull Y f b) f (!b)).card : ℝ) =
      ((colorClass (inColorHull Y f b) f (!b)).card : ℝ)
    rw [peelColorHull_keeps_other_color]


end Layers

namespace Layers

open Set

private theorem third_point_not_on_segment {X : Cloud} (hX : General X) {a b p : Pt}
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X)
    (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b) :
    p ∉ segment ℝ a b := by
  classical
  intro hseg
  let T : Cloud := {p, a, b}
  have hsub : T ⊆ X := by simpa [T, Finset.insert_subset_iff] using And.intro hp (And.intro ha hb)
  have hcard : T.card = 3 := by simp [T, hpa, hpb, hab]
  apply hX T hsub hcard
  have hspan : p ∈ affineSpan ℝ ({a, b} : Set Pt) :=
    convexHull_subset_affineSpan _ (segment_subset_convexHull (by simp) (by simp) hseg)
  simpa [T, collinear_insert_iff_of_mem_affineSpan hspan] using collinear_pair ℝ a b

/-- Intersections contained in triangle edges do not contain an opposite-color
point of the original general-position cloud. -/
private theorem opposite_color_not_on_red_edge {X Y : Cloud} (hX : General X) (hY : Y ⊆ X)
    {f : Paint} {b : Bool} {p a a' : Pt}
    (hp : p ∈ colorClass Y f (!b)) (ha : a ∈ colorClass Y f b)
    (ha' : a' ∈ colorClass Y f b) : p ∉ segment ℝ a a' := by
  classical
  have hcolor (x : Pt) (hx : x ∈ colorClass Y f b) : p ≠ x := by
    intro he
    subst x
    have hn : f p = !b := (Finset.mem_filter.mp hp).2
    have hh : f p = b := (Finset.mem_filter.mp hx).2
    cases b <;> simp_all
  by_cases he : a = a'
  · subst a'
    simpa using hcolor a ha
  · exact third_point_not_on_segment hX (hY ((Finset.mem_filter.mp ha).1))
      (hY ((Finset.mem_filter.mp ha').1)) (hY ((Finset.mem_filter.mp hp).1))
      he (hcolor a ha) (hcolor a' ha')


end Layers

namespace Layers

open Set Classical

/-- A triangle of one color whose closed hull contains no other point of that color. -/
private def RedEmpty (Y : Cloud) (f : Paint) (b : Bool) (T : Cloud) : Prop :=
  T.card = 3 ∧ (colorClass Y f b : Set Pt) ∩
    convexHull ℝ (T : Set Pt) = (T : Set Pt)

/-- A collection of red-empty triangles in which a blue point can block at most one. -/
private structure RedTriangles (Y : Cloud) (f : Paint) (b : Bool) where
  triangles : Finset Cloud
  valid : ∀ T ∈ triangles, RedEmpty Y f b T
  exclusive : ∀ p ∈ colorClass Y f (!b), ∀ T ∈ triangles, ∀ U ∈ triangles,
    p ∈ convexHull ℝ (T : Set Pt) →
      p ∈ convexHull ℝ (U : Set Pt) → T = U

/-- A partial triangulation provides the blocker condition when its intersections are
contained in edges of its triangles. -/
private def RedTriangles.of_edge_intersections {X Y : Cloud} {f : Paint} {b : Bool}
    (hX : General X) (hY : Y ⊆ X) (triangles : Finset Cloud)
    (hvalid : ∀ T ∈ triangles, RedEmpty Y f b T)
    (hedge : ∀ T ∈ triangles, ∀ U ∈ triangles, T ≠ U → ∀ p,
      p ∈ convexHull ℝ (T : Set Pt) → p ∈ convexHull ℝ (U : Set Pt) →
        ∃ a ∈ T, ∃ a' ∈ T, p ∈ segment ℝ a a') :
    RedTriangles Y f b where
  triangles := triangles
  valid := hvalid
  exclusive := by
    intro p hp T hT U hU hpT hpU
    by_contra hne
    obtain ⟨a, ha, a', ha', hseg⟩ := hedge T hT U hU hne p hpT hpU
    have hred := (hvalid T hT).2
    exact opposite_color_not_on_red_edge hX hY hp ((Set.ext_iff.mp hred a).mpr ha).1
      ((Set.ext_iff.mp hred a').mpr ha').1 hseg

private theorem RedTriangles.surviving_count {X Y : Cloud} {f : Paint} {b : Bool}
    (hYX : Y ⊆ X) (hclean : Clean X Y) (family : RedTriangles Y f b) :
    (family.triangles.card : ℝ) - mass Y f (!b) ≤
      ((family.triangles.filter fun T => T ∈ pool X f Y).card : ℝ) := by
  classical
  let blue := colorClass Y f (!b)
  let good := family.triangles.filter (fun T => T ∈ pool X f Y)
  let bad := family.triangles.filter (fun T => T ∉ pool X f Y)
  have hblocked (T : Cloud) (hT : T ∈ bad) :
      ∃ p ∈ blue, p ∈ convexHull ℝ (T : Set Pt) := by
    obtain ⟨hT, hbad⟩ := Finset.mem_filter.mp hT
    obtain ⟨hsize, hred⟩ := family.valid T hT
    by_contra! hnone
    have hTY : (T : Set Pt) ⊆ (Y : Set Pt) := by
      rw [← hred]
      exact inter_subset_left.trans (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have hmono : ∃ c : Bool, ∀ x ∈ T, f x = c := by
      refine ⟨b, fun x hx => ?_⟩
      exact (Finset.mem_filter.mp ((Set.ext_iff.mp hred x).mpr hx).1).2
    have hempty : (Y : Set Pt) ∩ convexHull ℝ (T : Set Pt) = (T : Set Pt) := by
      ext p
      constructor
      · rintro ⟨hpY, hpH⟩
        have hpb : f p = b := by
          by_contra h
          have flip_of_ne : ∀ a b : Bool, a ≠ b → a = !b := by decide
          have hb' := flip_of_ne (f p) b h
          exact hnone p (Finset.mem_filter.mpr ⟨hpY, hb'⟩) hpH
        exact (Set.ext_iff.mp hred p).mp ⟨Finset.mem_filter.mpr ⟨hpY, hpb⟩, hpH⟩
      · intro hp
        exact ⟨hTY hp, subset_convexHull ℝ _ hp⟩
    exact hbad ⟨Finset.coe_subset.mp hTY, hsize, hmono, lift_empty hYX hclean hempty⟩
  choose! blocked hb using hblocked
  have hbc : bad.card ≤ blue.card := by
    apply Finset.card_le_card_of_injOn blocked
    · intro T hT
      exact (hb T hT).1
    · intro T hT U hU he
      refine family.exclusive (blocked T) (hb T hT).1
        T (Finset.mem_filter.mp hT).1 U (Finset.mem_filter.mp hU).1 (hb T hT).2 ?_
      rw [he]
      exact (hb U hU).2
  have hcards : good.card + bad.card = family.triangles.card :=
    Finset.card_filter_add_card_filter_not _
  change (family.triangles.card : ℝ) - blue.card ≤ good.card
  have hle : family.triangles.card ≤ good.card + blue.card := by omega
  have hle' : (family.triangles.card : ℝ) ≤ good.card + blue.card := by exact_mod_cast hle
  linarith

/-- The geometric input for Lemma 3. A red fan at a vertex consists of red-empty triangles
through that vertex. The exclusivity condition records that an opposite-color point can block
at most one triangle in that fan. -/
private structure AnchoredFans (Y : Cloud) (f : Paint) (b : Bool) where
  triangles : Pt → Finset Cloud
  size : ∀ r ∈ colorClass Y f b, (colorClass Y f b).card ≤ (triangles r).card + 2
  anchored : ∀ r ∈ colorClass Y f b, ∀ T ∈ triangles r,
    r ∈ T ∧ T.card = 3 ∧ (colorClass Y f b : Set Pt) ∩
      convexHull ℝ (T : Set Pt) = (T : Set Pt)
  exclusive : ∀ r ∈ colorClass Y f b, ∀ p ∈ colorClass Y f (!b),
    ∀ T ∈ triangles r, ∀ U ∈ triangles r,
      p ∈ convexHull ℝ (T : Set Pt) →
        p ∈ convexHull ℝ (U : Set Pt) → T = U

private theorem discrepancy_of_anchored_fans {X Y : Cloud} {f : Paint} {b : Bool}
    (hYX : Y ⊆ X) (hclean : Clean X Y) (fans : AnchoredFans Y f b) :
    mass Y f b * (mass Y f b - mass Y f (!b) - 2) ≤ 3 * count X f Y := by
  classical
  let red := colorClass Y f b
  let blue := colorClass Y f (!b)
  let good (r : Pt) := (fans.triangles r).filter (fun T => T ∈ pool X f Y)
  let all := Y.powerset.filter (fun T => T ∈ pool X f Y)
  have hall : (all : Set Cloud) = pool X f Y := by
    ext T
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h.1, h⟩⟩
  have hAllCard : (all.card : ℝ) = count X f Y := by
    rw [count, ← hall, Set.ncard_coe_finset]
  have hgood (r : Pt) (hr : r ∈ red) :
      (red.card : ℝ) - blue.card - 2 ≤ (good r).card := by
    let family : RedTriangles Y f b :=
      ⟨fans.triangles r, fun T hT => (fans.anchored r hr T hT).2, fans.exclusive r hr⟩
    have h := family.surviving_count hYX hclean
    change ((fans.triangles r).card : ℝ) - blue.card ≤ (good r).card at h
    have hsize : (red.card : ℝ) ≤ (fans.triangles r).card + 2 := by
      exact_mod_cast fans.size r hr
    linarith
  let incidence := all.sigma fun T => T
  let selected := red.sigma good
  have hinj : selected.card ≤ incidence.card := by
    let swap (s : Sigma (fun _ : Pt => Cloud)) : Sigma (fun _ : Cloud => Pt) :=
      ⟨s.2, s.1⟩
    apply Finset.card_le_card_of_injOn swap
    · intro s hs
      obtain ⟨hr, hT⟩ := Finset.mem_sigma.mp hs
      obtain ⟨hF, hP⟩ := Finset.mem_filter.mp hT
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1, hP⟩, ?_⟩
      exact (fans.anchored s.1 hr s.2 hF).1
    · rintro ⟨r, T⟩ _ ⟨r', T'⟩ _ h
      have ht := congrArg Sigma.fst h
      have hr := congrArg (fun s : Sigma (fun _ : Cloud => Pt) => s.2) h
      change T = T' at ht
      change r = r' at hr
      subst T'
      subst r'
      rfl
  have hInc : incidence.card = 3 * all.card := by
    change (all.sigma fun T => T).card = _
    rw [Finset.card_sigma]
    have hsize (T : Cloud) (hT : T ∈ all) : T.card = 3 :=
      (Finset.mem_filter.mp hT).2.2.1
    calc
      _ = ∑ _ ∈ all, (3 : ℕ) := Finset.sum_congr rfl hsize
      _ = _ := by simp [mul_comm]
  have hsums : ∑ r ∈ red, ((good r).card : ℝ) ≤ 3 * (all.card : ℝ) := by
    rw [hInc] at hinj
    change (red.sigma good).card ≤ _ at hinj
    rw [Finset.card_sigma] at hinj
    exact_mod_cast hinj
  have hd : ∑ _ ∈ red, ((red.card : ℝ) - blue.card - 2) ≤
      ∑ r ∈ red, ((good r).card : ℝ) := Finset.sum_le_sum hgood
  have hh := hd.trans hsums
  rw [hAllCard] at hh
  simp only [Finset.sum_const, nsmul_eq_mul] at hh
  exact hh


end Layers

namespace Layers

open Set

/-- The triangles used for the Order Lemma are empty in the selected color class
and incident to an extreme point. The opposite-color blockers are counted separately. -/
private def HullIncidentFamilies (X : Cloud) (f : Paint) : Prop :=
  ∀ Y : Cloud, Y ⊆ X → Clean X Y → 6 ≤ Y.card →
    ∀ b : Bool, (Y.card : ℝ) ≤ 2 * mass (inColorHull Y f b) f b →
      ∃ family : RedTriangles (inColorHull Y f b) f b,
        mass (inColorHull Y f b) f b + Real.sqrt (mass (peelColorHull Y f b) f b) - 2
          ≤ (family.triangles.card : ℝ) ∧
        ∀ T ∈ family.triangles, ∃ p ∈ T,
          p ∈ (convexHull ℝ (colorClass Y f b : Set Pt)).extremePoints ℝ

private theorem orderStep_of_hull_incident_families {X : Cloud} {f : Paint}
    (hgeom : HullIncidentFamilies X f) : OrderStep X f := by
  classical
  intro Y hYX hclean hY
  obtain ⟨b, U, Z, hUY, hZU, hZ, hUc, hZc, hmaj, hother, rfl, rfl⟩ :=
    majority_hull_peeling hclean f (by omega)
  obtain ⟨family, hsize, hincident⟩ := hgeom Y hYX hclean hY b hmaj
  let U := inColorHull Y f b
  let Z := peelColorHull Y f b
  let good := family.triangles.filter fun T => T ∈ pool X f U
  have hgood : (good : Set Cloud) ⊆ layer X f Y Z := by
    intro T hT
    obtain ⟨hT, hTP⟩ := Finset.mem_filter.mp hT
    obtain ⟨p, hp, he⟩ := hincident T hT
    exact ⟨mono hUY hTP, fun hTZ => (Finset.mem_filter.mp (hTZ hp)).2 he⟩
  have hfinite : (layer X f Y Z).Finite := (finite_pool X f Y).subset fun _ h => h.1
  have hn : (good.card : ℝ) ≤ ((layer X f Y Z).ncard : ℝ) := by
    exact_mod_cast (show good.card ≤ (layer X f Y Z).ncard by
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hgood hfinite)
  have hs := family.surviving_count (hUY.trans hYX) hUc
  have hmass := mass_sum U f b
  have hUYcard : (U.card : ℝ) ≤ Y.card := by exact_mod_cast Finset.card_le_card hUY
  change (Y.card : ℝ) ≤ 2 * mass U f b at hmaj
  change mass U f b + Real.sqrt (mass Z f b) - 2 ≤ (family.triangles.card : ℝ) at hsize
  change (family.triangles.card : ℝ) - mass U f (!b) ≤ (good.card : ℝ) at hs
  refine ⟨b, U, Z, hUY, hZU, hZ, hUc, hZc, hmaj, hother, ?_⟩
  linarith


end Layers

namespace SlopeFan

private abbrev Pt := ℝ × ℝ

private noncomputable def slope (o p : Pt) : ℝ := (p.2 - o.2) / (p.1 - o.1)

private def wedge (o : Pt) (lo hi : ℝ) : Set Pt :=
  {p | 0 ≤ p.1 - o.1 ∧ lo * (p.1 - o.1) ≤ p.2 - o.2 ∧ p.2 - o.2 ≤ hi * (p.1 - o.1)}

private theorem convex_wedge (o : Pt) (lo hi : ℝ) : Convex ℝ (wedge o lo hi) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hx₁, hx₂⟩ := hx
  obtain ⟨hy₀, hy₁, hy₂⟩ := hy
  have h₁ : (a • x + b • y).1 - o.1 = a * (x.1 - o.1) + b * (y.1 - o.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination o.1 * hab
  have h₂ : (a • x + b • y).2 - o.2 = a * (x.2 - o.2) + b * (y.2 - o.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination o.2 * hab
  change 0 ≤ (a • x + b • y).1 - o.1 ∧
    lo * ((a • x + b • y).1 - o.1) ≤ (a • x + b • y).2 - o.2 ∧
    (a • x + b • y).2 - o.2 ≤ hi * ((a • x + b • y).1 - o.1)
  rw [h₁, h₂]
  refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀), ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb]

private theorem triangle_in_wedge {o u v : Pt}
    (hu : o.1 < u.1) (hv : o.1 < v.1) (horder : slope o u ≤ slope o v) :
    convexHull ℝ ({o, u, v} : Set Pt) ⊆ wedge o (slope o u) (slope o v) := by
  apply convexHull_min _ (convex_wedge o _ _)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h
  · subst p
    change 0 ≤ o.1 - o.1 ∧ slope o u * (o.1 - o.1) ≤ o.2 - o.2 ∧
      o.2 - o.2 ≤ slope o v * (o.1 - o.1)
    simp
  · subst p
    have hu' := sub_pos.mpr hu
    have hslide : slope o u * (u.1 - o.1) = u.2 - o.2 :=
      div_mul_cancel₀ _ hu'.ne'
    exact ⟨hu'.le, hslide.le, hslide ▸ mul_le_mul_of_nonneg_right horder hu'.le⟩
  · subst p
    have hv' := sub_pos.mpr hv
    have hslide : slope o v * (v.1 - o.1) = v.2 - o.2 :=
      div_mul_cancel₀ _ hv'.ne'
    exact ⟨hv'.le, hslide ▸ mul_le_mul_of_nonneg_right horder hv'.le, hslide.ge⟩

private theorem slope_in_wedge {o p : Pt} {lo hi : ℝ} (hp : p ∈ wedge o lo hi) (hp₀ : p ≠ o) :
    o.1 < p.1 ∧ lo ≤ slope o p ∧ slope o p ≤ hi := by
  obtain ⟨h₀, h₁, h₂⟩ := hp
  have hp₁ : 0 < p.1 - o.1 := by
    by_contra! h
    have hz : p.1 - o.1 = 0 := le_antisymm h h₀
    rw [hz, mul_zero] at h₁ h₂
    exact hp₀ (Prod.ext (sub_eq_zero.mp hz) (sub_eq_zero.mp (le_antisymm h₂ h₁)))
  exact ⟨sub_pos.mp hp₁, (le_div_iff₀ hp₁).mpr h₁, (div_le_iff₀ hp₁).mpr h₂⟩

private theorem consecutive_triangle_empty {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : o.1 < u.1) (hv : o.1 < v.1) (horder : slope o u ≤ slope o v)
    (hgap : ∀ p ∈ X, o.1 < p.1 → slope o u ≤ slope o p → slope o p ≤ slope o v →
      p = u ∨ p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  apply le_antisymm
  · intro p hp
    by_cases hpo : p = o
    · simp [hpo]
    · obtain ⟨hra, hlow, hhigh⟩ := slope_in_wedge (triangle_in_wedge hu hv horder hp.2) hpo
      rcases hgap p hp.1 hra hlow hhigh with rfl | rfl <;> simp
  · apply Set.subset_inter _ (subset_convexHull ℝ _)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem intersection_slopes {o u v w z p : Pt}
    (hu : o.1 < u.1) (hv : o.1 < v.1) (hw : o.1 < w.1) (hz : o.1 < z.1)
    (huv : slope o u ≤ slope o v) (hwz : slope o w ≤ slope o z)
    (hsep : slope o v ≤ slope o w)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, w, z} : Set Pt)) (hp₀ : p ≠ o) :
    o.1 < p.1 ∧ slope o p = slope o v ∧ slope o p = slope o w := by
  obtain ⟨hpos, _, hhigh⟩ := slope_in_wedge (triangle_in_wedge hu hv huv hp₁) hp₀
  obtain ⟨_, hlow, _⟩ := slope_in_wedge (triangle_in_wedge hw hz hwz hp₂) hp₀
  exact ⟨hpos, le_antisymm hhigh (hsep.trans hlow), le_antisymm (hhigh.trans hsep) hlow⟩

private theorem point_on_ray_of_slope_eq {o p v : Pt} (hp : o.1 < p.1) (hv : o.1 < v.1)
    (hs : slope o p = slope o v) :
    p = o + ((p.1 - o.1) / (v.1 - o.1)) • (v - o) := by
  have hp' : 0 < p.1 - o.1 := sub_pos.mpr hp
  have hv' : 0 < v.1 - o.1 := sub_pos.mpr hv
  have hcross := (div_eq_div_iff hp'.ne' hv'.ne').mp hs
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    rw [div_mul_cancel₀ _ hv'.ne']
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    nlinarith


private theorem shared_slope_collinear {o p v : Pt} (hp : o.1 < p.1) (hv : o.1 < v.1)
    (hs : slope o p = slope o v) : Collinear ℝ ({o, v, p} : Set Pt) := by
  apply (collinear_iff_of_mem (p₀ := o) (by simp : o ∈ ({o, v, p} : Set Pt))).2
  refine ⟨v - o, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · subst x
    exact ⟨0, by simp⟩
  · subst x
    refine ⟨1, ?_⟩
    change v = (1 : ℝ) • (v - o) + o
    simp
  · subst x
    refine ⟨(p.1 - o.1) / (v.1 - o.1), ?_⟩
    change p = ((p.1 - o.1) / (v.1 - o.1)) • (v - o) + o
    rw [add_comm]
    exact point_on_ray_of_slope_eq hp hv hs

private theorem intersection_collinear {o u v w z p : Pt}
    (hu : o.1 < u.1) (hv : o.1 < v.1) (hw : o.1 < w.1) (hz : o.1 < z.1)
    (huv : slope o u ≤ slope o v) (hwz : slope o w ≤ slope o z)
    (hsep : slope o v ≤ slope o w)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, w, z} : Set Pt)) (hp₀ : p ≠ o) :
    Collinear ℝ ({o, v, p} : Set Pt) := by
  obtain ⟨hp, hs, _⟩ := intersection_slopes hu hv hw hz huv hwz hsep hp₁ hp₂ hp₀
  exact shared_slope_collinear hp hv hs

private theorem exists_generic_axis (X : Finset Pt) (o : Pt) :
    ∃ a : ℝ, ∀ p ∈ X, p ≠ o → (p.1 - o.1) + a * (p.2 - o.2) ≠ 0 := by
  let bound (p : Pt) : ℝ := |(p.1 - o.1) / (p.2 - o.2)|
  let a := 1 + ∑ p ∈ X, bound p
  refine ⟨a, ?_⟩
  intro p hp hne he
  by_cases hv : p.2 - o.2 = 0
  · rw [hv, mul_zero, add_zero] at he
    exact hne (Prod.ext (sub_eq_zero.mp he) (sub_eq_zero.mp hv))
  · have ha : bound p < a := by
      have hb : bound p ≤ ∑ x ∈ X, bound x :=
        Finset.single_le_sum (fun x _ => abs_nonneg _) hp
      dsimp [a]
      linarith
    have hroot : a = -(p.1 - o.1) / (p.2 - o.2) := by
      apply (eq_div_iff hv).2
      linarith
    have ha₀ : 0 < a := (abs_nonneg _).trans_lt ha
    have hcontra := congrArg abs hroot
    rw [abs_of_pos ha₀, neg_div, abs_neg] at hcontra
    exact ha.ne hcontra.symm

end SlopeFan

namespace SlopeFan

private theorem one_cross_side {lMin lMax rMin rMax : ℝ}
    (hl : lMin ≤ lMax) (hr : rMin ≤ rMax) (hne : lMin ≠ rMax) :
    lMin < rMax ∨ rMin < lMax := by
  by_contra! h
  exact hne (le_antisymm (hl.trans (h.2.trans hr)) h.1)

private def upperWedge (o : Pt) (lo hi : ℝ) : Set Pt :=
  {p | lo * (p.1 - o.1) ≤ p.2 - o.2 ∧ hi * (p.1 - o.1) ≤ p.2 - o.2}

private theorem convex_upperWedge (o : Pt) (lo hi : ℝ) : Convex ℝ (upperWedge o lo hi) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  have h₁ : (a • x + b • y).1 - o.1 = a * (x.1 - o.1) + b * (y.1 - o.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination o.1 * hab
  have h₂ : (a • x + b • y).2 - o.2 = a * (x.2 - o.2) + b * (y.2 - o.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination o.2 * hab
  change lo * ((a • x + b • y).1 - o.1) ≤ (a • x + b • y).2 - o.2 ∧
    hi * ((a • x + b • y).1 - o.1) ≤ (a • x + b • y).2 - o.2
  rw [h₁, h₂]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx₀ ha, mul_le_mul_of_nonneg_left hy₀ hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hb]

private theorem cross_triangle_in_wedge {o u v : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o v ≤ slope o u) :
    convexHull ℝ ({o, u, v} : Set Pt) ⊆ upperWedge o (slope o v) (slope o u) := by
  apply convexHull_min _ (convex_upperWedge o _ _)
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h
  · subst p
    change slope o v * (o.1 - o.1) ≤ o.2 - o.2 ∧ slope o u * (o.1 - o.1) ≤ o.2 - o.2
    simp
  · subst p
    have hu' := sub_pos.mpr hu
    have hline : slope o u * (u.1 - o.1) = u.2 - o.2 := div_mul_cancel₀ _ hu'.ne'
    exact ⟨hline ▸ mul_le_mul_of_nonneg_right horder hu'.le, hline.le⟩
  · subst p
    have hv' := sub_neg.mpr hv
    have hline : slope o v * (v.1 - o.1) = v.2 - o.2 := div_mul_cancel₀ _ hv'.ne
    exact ⟨hline.le, hline ▸ mul_le_mul_of_nonpos_right horder hv'.le⟩

private theorem cross_triangle_empty {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o v ≤ slope o u)
    (haxis : ∀ p ∈ X, p ≠ o → p.1 ≠ o.1)
    (hmax : ∀ p ∈ X, o.1 < p.1 → slope o u ≤ slope o p → p = u)
    (hmin : ∀ p ∈ X, p.1 < o.1 → slope o p ≤ slope o v → p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  apply le_antisymm
  · intro p hp
    by_cases hpo : p = o
    · simp [hpo]
    have hwed := cross_triangle_in_wedge hu hv horder hp.2
    obtain ⟨hle, hge⟩ := hwed
    by_cases hright : o.1 < p.1
    · have h := hmax p hp.1 hright ((le_div_iff₀ (sub_pos.mpr hright)).mpr hge)
      simp [h]
    · have hleft := lt_of_le_of_ne (le_of_not_gt hright) (haxis p hp.1 hpo)
      have h := hmin p hp.1 hleft ((div_le_iff_of_neg (sub_neg.mpr hleft)).mpr hle)
      simp [h]
  · apply Set.subset_inter _ (subset_convexHull ℝ _)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem cross_right_intersection {o u v a b p : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o v ≤ slope o u)
    (ha : o.1 < a.1) (hb : o.1 < b.1) (hab : slope o a ≤ slope o b)
    (hmax : slope o b ≤ slope o u)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, a, b} : Set Pt)) (hp₀ : p ≠ o) :
    Collinear ℝ ({o, u, p} : Set Pt) := by
  obtain ⟨hpos, _, hhi⟩ := slope_in_wedge (triangle_in_wedge ha hb hab hp₂) hp₀
  have hwed := cross_triangle_in_wedge hu hv horder hp₁
  have hlo := (le_div_iff₀ (sub_pos.mpr hpos)).mpr hwed.2
  exact shared_slope_collinear hpos hu (le_antisymm (hhi.trans hmax) hlo)

end SlopeFan

namespace SlopeFan

private def flipX : Pt →ₗ[ℝ] Pt where
  toFun p := (-p.1, p.2)
  map_add' p q := by
    ext <;> simp [add_comm]
  map_smul' c p := by
    ext <;> simp [mul_neg]

private def flipY : Pt →ₗ[ℝ] Pt where
  toFun p := (p.1, -p.2)
  map_add' p q := by
    ext <;> simp [add_comm]
  map_smul' c p := by
    ext <;> simp [mul_neg]

private def shear (a : ℝ) : Pt →ₗ[ℝ] Pt where
  toFun p := (p.1 + a * p.2, p.2)
  map_add' p q := by
    ext
    · simp [mul_add]
      ring
    · rfl
  map_smul' c p := by
    ext
    · simp
      ring
    · rfl

@[simp] private theorem flipX_apply (p : Pt) : flipX p = (-p.1, p.2) := rfl
@[simp] private theorem flipY_apply (p : Pt) : flipY p = (p.1, -p.2) := rfl
@[simp] private theorem shear_apply (a : ℝ) (p : Pt) : shear a p = (p.1 + a * p.2, p.2) := rfl

@[simp] private theorem flipX_twice (p : Pt) : flipX (flipX p) = p := by simp
@[simp] private theorem flipY_twice (p : Pt) : flipY (flipY p) = p := by simp

@[simp] private theorem shear_undo (a : ℝ) (p : Pt) : shear (-a) (shear a p) = p := by
  ext <;> simp

private theorem flipX_injective : Function.Injective flipX :=
  Function.LeftInverse.injective flipX_twice

private theorem flipY_injective : Function.Injective flipY :=
  Function.LeftInverse.injective flipY_twice

private theorem shear_injective (a : ℝ) : Function.Injective (shear a) :=
  Function.LeftInverse.injective (shear_undo a)

@[simp] private theorem slope_flipX (o p : Pt) : slope (flipX o) (flipX p) = -slope o p := by
  change (p.2 - o.2) / (-p.1 - -o.1) = -((p.2 - o.2) / (p.1 - o.1))
  rw [show -p.1 - -o.1 = -(p.1 - o.1) by ring, div_neg]

@[simp] private theorem slope_flipY (o p : Pt) : slope (flipY o) (flipY p) = -slope o p := by
  change (-p.2 - -o.2) / (p.1 - o.1) = -((p.2 - o.2) / (p.1 - o.1))
  rw [show -p.2 - -o.2 = -(p.2 - o.2) by ring, neg_div]

private theorem triangle_mem_map (f : Pt →ₗ[ℝ] Pt) {o u v p : Pt}
    (hp : p ∈ convexHull ℝ ({o, u, v} : Set Pt)) :
    f p ∈ convexHull ℝ ({f o, f u, f v} : Set Pt) := by
  have hm : f p ∈ f '' convexHull ℝ ({o, u, v} : Set Pt) := ⟨p, hp, rfl⟩
  simpa [f.image_convexHull, Set.image_insert_eq] using hm

private theorem collinear_triple_map (f : Pt →ₗ[ℝ] Pt) {o v p : Pt}
    (h : Collinear ℝ ({o, v, p} : Set Pt)) :
    Collinear ℝ ({f o, f v, f p} : Set Pt) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h ⊢
  obtain ⟨base, direction, h⟩ := h
  refine ⟨f base, f direction, ?_⟩
  intro x hx
  have him : f '' ({o, v, p} : Set Pt) = ({f o, f v, f p} : Set Pt) := by
    simp [Set.image_insert_eq]
  rw [← him] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨t, ht⟩ := h y hy
  change y = t • direction + base at ht
  refine ⟨t, ?_⟩
  change f y = t • f direction + f base
  rw [ht, map_add, map_smul]


private theorem shared_slope_collinear_of_ne {o p v : Pt} (hp : p.1 ≠ o.1) (hv : v.1 ≠ o.1)
    (hs : slope o p = slope o v) : Collinear ℝ ({o, v, p} : Set Pt) := by
  have hp' := sub_ne_zero.mpr hp
  have hv' := sub_ne_zero.mpr hv
  have hcross := (div_eq_div_iff hp' hv').mp hs
  apply (collinear_iff_of_mem (p₀ := o) (by simp : o ∈ ({o, v, p} : Set Pt))).2
  refine ⟨v - o, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h | h | h
  · subst x
    exact ⟨0, by simp⟩
  · subst x
    refine ⟨1, ?_⟩
    change v = (1 : ℝ) • (v - o) + o
    simp
  · subst x
    refine ⟨(p.1 - o.1) / (v.1 - o.1), ?_⟩
    change p = ((p.1 - o.1) / (v.1 - o.1)) • (v - o) + o
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rw [div_mul_cancel₀ _ hv']
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      nlinarith

private theorem left_triangle_slopes {o u v p : Pt}
    (hu : u.1 < o.1) (hv : v.1 < o.1) (horder : slope o u ≤ slope o v)
    (hp : p ∈ convexHull ℝ ({o, u, v} : Set Pt)) (hne : p ≠ o) :
    p.1 < o.1 ∧ slope o u ≤ slope o p ∧ slope o p ≤ slope o v := by
  have hp' := triangle_mem_map flipX hp
  rw [Set.pair_comm (flipX u) (flipX v)] at hp'
  have hvr : (flipX o).1 < (flipX v).1 := by simpa using neg_lt_neg hv
  have hur : (flipX o).1 < (flipX u).1 := by simpa using neg_lt_neg hu
  have hs : slope (flipX o) (flipX v) ≤ slope (flipX o) (flipX u) := by
    simpa only [slope_flipX, neg_le_neg_iff] using horder
  obtain ⟨hx, hlo, hhi⟩ := slope_in_wedge (triangle_in_wedge hvr hur hs hp')
    (fun he => hne (flipX_injective he))
  refine ⟨?_, ?_, ?_⟩
  · simpa using hx
  · simpa only [slope_flipX, neg_le_neg_iff] using hhi
  · simpa only [slope_flipX, neg_le_neg_iff] using hlo

private theorem left_consecutive_empty {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : u.1 < o.1) (hv : v.1 < o.1) (horder : slope o u ≤ slope o v)
    (hgap : ∀ p ∈ X, p.1 < o.1 → slope o u ≤ slope o p → slope o p ≤ slope o v →
      p = u ∨ p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  apply le_antisymm
  · intro p hp
    by_cases hpo : p = o
    · simp [hpo]
    · obtain ⟨hleft, hlow, hhigh⟩ := left_triangle_slopes hu hv horder hp.2 hpo
      rcases hgap p hp.1 hleft hlow hhigh with rfl | rfl <;> simp
  · apply Set.subset_inter _ (subset_convexHull ℝ _)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem cross_left_intersection {o u v a b p : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o v ≤ slope o u)
    (ha : a.1 < o.1) (hb : b.1 < o.1) (hab : slope o a ≤ slope o b)
    (hmin : slope o v ≤ slope o a)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, a, b} : Set Pt)) (hp₀ : p ≠ o) :
    Collinear ℝ ({o, v, p} : Set Pt) := by
  obtain ⟨hpos, hlo, _⟩ := left_triangle_slopes ha hb hab hp₂ hp₀
  have hwed := cross_triangle_in_wedge hu hv horder hp₁
  have hhi := (div_le_iff_of_neg (sub_neg.mpr hpos)).mpr hwed.1
  exact shared_slope_collinear_of_ne hpos.ne hv.ne (le_antisymm hhi (hmin.trans hlo))

end SlopeFan

namespace SlopeFan

private def GeneralCloud (X : Finset Pt) : Prop :=
  ∀ ⦃o v p : Pt⦄, o ∈ X → v ∈ X → p ∈ X →
    o ≠ v → o ≠ p → v ≠ p → ¬ Collinear ℝ ({o, v, p} : Set Pt)

private def onSide (right : Bool) (o p : Pt) : Prop := if right then o.1 < p.1 else p.1 < o.1

private theorem onSide_ne {right : Bool} {o p : Pt} (h : onSide right o p) : p ≠ o := by
  rintro rfl
  cases right <;> simp [onSide] at h

private theorem onSide_x_ne {right : Bool} {o p : Pt} (h : onSide right o p) : p.1 ≠ o.1 := by
  cases right
  · exact (show p.1 < o.1 from h).ne
  · exact (show o.1 < p.1 from h).ne'

private theorem side_triangle_slopes {right : Bool} {o u v p : Pt}
    (hu : onSide right o u) (hv : onSide right o v) (horder : slope o u ≤ slope o v)
    (hp : p ∈ convexHull ℝ ({o, u, v} : Set Pt)) (hne : p ≠ o) :
    onSide right o p ∧ slope o u ≤ slope o p ∧ slope o p ≤ slope o v := by
  cases right
  · exact left_triangle_slopes hu hv horder hp hne
  · exact slope_in_wedge (triangle_in_wedge hu hv horder hp) hne

private theorem side_consecutive_empty {right : Bool} {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : onSide right o u) (hv : onSide right o v) (horder : slope o u ≤ slope o v)
    (hgap : ∀ p ∈ X, onSide right o p → slope o u ≤ slope o p → slope o p ≤ slope o v →
      p = u ∨ p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  cases right
  · exact left_consecutive_empty hoX huX hvX hu hv horder hgap
  · exact consecutive_triangle_empty hoX huX hvX hu hv horder hgap

private theorem opposite_sides {o p : Pt} (hr : onSide true o p) (hl : onSide false o p) : False :=
  lt_asymm (show o.1 < p.1 from hr) hl

private noncomputable def tri (o u v : Pt) : Finset Pt := by
  classical
  exact {o, u, v}

@[simp] private theorem coe_tri (o u v : Pt) : (tri o u v : Set Pt) = {o, u, v} := by
  classical
  simp [tri]

private theorem tri_card {o u v : Pt} (hou : o ≠ u) (hov : o ≠ v) (huv : u ≠ v) :
    (tri o u v).card = 3 := by
  classical
  simp [tri, Finset.card_insert_of_notMem, hou, hov, huv]

private def before {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨i, by omega⟩
private def after {m : ℕ} (i : Fin (m - 1)) : Fin m := ⟨(i : ℕ) + 1, by omega⟩

@[simp] private theorem before_val {m : ℕ} (i : Fin (m - 1)) : (before i : ℕ) = i := rfl
@[simp] private theorem after_val {m : ℕ} (i : Fin (m - 1)) : (after i : ℕ) = (i : ℕ) + 1 := rfl

private def TriValid (R : Finset Pt) (o : Pt) (T : Finset Pt) : Prop :=
  o ∈ T ∧ T.card = 3 ∧ (R : Set Pt) ∩ convexHull ℝ (T : Set Pt) = (T : Set Pt)

private structure OrderedSide (R : Finset Pt) (o : Pt) (right : Bool) where
  length : ℕ
  point : Fin length → Pt
  member : ∀ j, point j ∈ R
  side : ∀ j, onSide right o (point j)
  order : StrictMono fun j => slope o (point j)
  covers : ∀ p ∈ R, onSide right o p → ∃ j, point j = p

namespace OrderedSide

variable {R : Finset Pt} {o : Pt} {right : Bool} (S : OrderedSide R o right)

private theorem point_injective : Function.Injective S.point := by
  intro i j hij
  exact S.order.injective (congrArg (slope o) hij)

private theorem endpoints_order (i : Fin (S.length - 1)) :
    slope o (S.point (before i)) < slope o (S.point (after i)) :=
  S.order (by change (i : ℕ) < (i : ℕ) + 1; omega)

private theorem no_gap (i : Fin (S.length - 1)) {p : Pt} (hp : p ∈ R) (hs : onSide right o p)
    (hl : slope o (S.point (before i)) ≤ slope o p)
    (hh : slope o p ≤ slope o (S.point (after i))) :
    p = S.point (before i) ∨ p = S.point (after i) := by
  obtain ⟨j, rfl⟩ := S.covers p hp hs
  have hj₀ := S.order.le_iff_le.mp hl
  have hj₁ := S.order.le_iff_le.mp hh
  have hj : (j : ℕ) = (i : ℕ) ∨ (j : ℕ) = (i : ℕ) + 1 := by
    change (i : ℕ) ≤ (j : ℕ) at hj₀
    change (j : ℕ) ≤ (i : ℕ) + 1 at hj₁
    omega
  rcases hj with h | h
  · exact Or.inl (congrArg S.point (Fin.ext h))
  · exact Or.inr (congrArg S.point (Fin.ext h))

private noncomputable def triangle (i : Fin (S.length - 1)) : Finset Pt :=
  tri o (S.point (before i)) (S.point (after i))

private theorem triangle_valid (ho : o ∈ R) (i : Fin (S.length - 1)) : TriValid R o (S.triangle i) := by
  classical
  refine ⟨by simp [triangle, tri], ?_, ?_⟩
  · exact tri_card (onSide_ne (S.side _)).symm (onSide_ne (S.side _)).symm
      (fun he => (S.endpoints_order i).ne (congrArg (slope o) he))
  · simp only [triangle, coe_tri]
    exact side_consecutive_empty ho (S.member _) (S.member _) (S.side _) (S.side _)
      (S.endpoints_order i).le (fun p hp hs hl hh => S.no_gap i hp hs hl hh)

private theorem triangle_ne_of_lt {i j : Fin (S.length - 1)} (hij : i < j) :
    S.triangle i ≠ S.triangle j := by
  classical
  intro he
  have hp : S.point (before i) ∈ S.triangle i := by simp [triangle, tri]
  rw [he] at hp
  simp only [triangle, tri, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · exact onSide_ne (S.side _) hp
  · have hlt : before i < before j := hij
    exact (S.order hlt).ne (congrArg (slope o) hp)
  · have hlt : before i < after j := by
      change (i : ℕ) < (j : ℕ) + 1
      exact Nat.lt_succ_of_lt hij
    exact (S.order hlt).ne (congrArg (slope o) hp)

private theorem triangle_injective : Function.Injective S.triangle := by
  intro i j h
  rcases lt_trichotomy i j with h₀ | h₁ | h₂
  · exact False.elim (S.triangle_ne_of_lt h₀ h)
  · exact h₁
  · exact False.elim (S.triangle_ne_of_lt h₂ h.symm)

private noncomputable def triangles : Finset (Finset Pt) :=
  Finset.univ.map ⟨S.triangle, S.triangle_injective⟩

private theorem mem_triangles {T : Finset Pt} : T ∈ S.triangles ↔ ∃ i, S.triangle i = T := by
  classical
  simp [triangles]

@[simp] private theorem triangles_card : S.triangles.card = S.length - 1 := by
  simp [triangles]

private theorem triangle_side {i : Fin (S.length - 1)} {p : Pt}
    (hp : p ∈ convexHull ℝ (S.triangle i : Set Pt)) (hne : p ≠ o) :
    onSide right o p := by
  simp only [triangle, coe_tri] at hp
  exact (side_triangle_slopes (S.side _) (S.side _) (S.endpoints_order i).le hp hne).1

private theorem no_overlap_of_lt {X : Finset Pt} (hX : GeneralCloud X) (hR : R ⊆ X)
    (ho : o ∈ R) {p : Pt} (hp : p ∈ X) (hpR : p ∉ R) {i j : Fin (S.length - 1)}
    (hij : i < j) (hpi : p ∈ convexHull ℝ (S.triangle i : Set Pt))
    (hpj : p ∈ convexHull ℝ (S.triangle j : Set Pt)) : False := by
  simp only [triangle, coe_tri] at hpi hpj
  have hpo : p ≠ o := fun h => hpR (h.symm ▸ ho)
  obtain ⟨hs, _, hhi⟩ :=
    side_triangle_slopes (S.side _) (S.side _) (S.endpoints_order i).le hpi hpo
  obtain ⟨_, hlo, _⟩ :=
    side_triangle_slopes (S.side _) (S.side _) (S.endpoints_order j).le hpj hpo
  have hseq : after i ≤ before j := Nat.succ_le_of_lt hij
  have hcol := shared_slope_collinear_of_ne (onSide_x_ne hs) (onSide_x_ne (S.side (after i)))
    (le_antisymm hhi ((S.order.monotone hseq).trans hlo))
  exact hX (hR ho) (hR (S.member _)) hp (onSide_ne (S.side _)).symm hpo.symm
    (fun h => hpR (h ▸ S.member _)) hcol

private theorem triangles_exclusive {X : Finset Pt} (hX : GeneralCloud X) (hR : R ⊆ X)
    (ho : o ∈ R) {p : Pt} (hp : p ∈ X) (hpR : p ∉ R) {T U : Finset Pt}
    (hT : T ∈ S.triangles) (hU : U ∈ S.triangles)
    (hpT : p ∈ convexHull ℝ (T : Set Pt)) (hpU : p ∈ convexHull ℝ (U : Set Pt)) :
    T = U := by
  obtain ⟨i, rfl⟩ := S.mem_triangles.mp hT
  obtain ⟨j, rfl⟩ := S.mem_triangles.mp hU
  rcases lt_trichotomy i j with hl | rfl | hr
  · exact False.elim (S.no_overlap_of_lt hX hR ho hp hpR hl hpT hpU)
  · rfl
  · exact False.elim (S.no_overlap_of_lt hX hR ho hp hpR hr hpU hpT)

end OrderedSide

end SlopeFan

namespace SlopeFan

private noncomputable def half (R : Finset Pt) (o : Pt) (right : Bool) : Finset Pt := by
  classical
  exact R.filter (onSide right o)

@[simp] private theorem mem_half {R : Finset Pt} {o p : Pt} {right : Bool} :
    p ∈ half R o right ↔ p ∈ R ∧ onSide right o p := by
  classical
  exact Finset.mem_filter

private noncomputable def sortedHalf (R : Finset Pt) (o : Pt) (right : Bool) : List Pt := by
  classical
  exact (half R o right).toList.mergeSort (fun p v => decide (slope o p ≤ slope o v))

@[simp] private theorem mem_sortedHalf {R : Finset Pt} {o p : Pt} {right : Bool} :
    p ∈ sortedHalf R o right ↔ p ∈ R ∧ onSide right o p := by
  classical
  simp [sortedHalf]

@[simp] private theorem sortedHalf_length (R : Finset Pt) (o : Pt) (right : Bool) :
    (sortedHalf R o right).length = (half R o right).card := by
  classical
  simp [sortedHalf]

private theorem sortedHalf_nodup (R : Finset Pt) (o : Pt) (right : Bool) :
    (sortedHalf R o right).Nodup := by
  classical
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact Finset.nodup_toList _

private theorem sortedHalf_weakOrder (R : Finset Pt) (o : Pt) (right : Bool) :
    (sortedHalf R o right).Pairwise (fun p v => slope o p ≤ slope o v) := by
  classical
  unfold sortedHalf
  have h := List.pairwise_mergeSort (le := fun p v : Pt => decide (slope o p ≤ slope o v))
    (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by simp [le_total]) (half R o right).toList
  simpa only [decide_eq_true_eq] using h

private noncomputable def orderedHalf {X R : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (ho : o ∈ R) (right : Bool) :
    OrderedSide R o right where
  length := (sortedHalf R o right).length
  point := (sortedHalf R o right).get
  member j := (mem_sortedHalf.mp (List.get_mem _ j)).1
  side j := (mem_sortedHalf.mp (List.get_mem _ j)).2
  order := by
    intro i j hij
    have hle := List.pairwise_iff_get.mp (sortedHalf_weakOrder R o right) i j hij
    apply lt_of_le_of_ne hle
    intro he
    let f := (sortedHalf R o right).get
    have hi := mem_sortedHalf.mp (List.get_mem (sortedHalf R o right) i)
    have hj := mem_sortedHalf.mp (List.get_mem (sortedHalf R o right) j)
    have hneq : f i ≠ f j :=
      fun h => hij.ne ((List.nodup_iff_injective_get.mp (sortedHalf_nodup R o right)) h)
    exact hX (hR ho) (hR hj.1) (hR hi.1) (onSide_ne hj.2).symm (onSide_ne hi.2).symm hneq.symm
      (shared_slope_collinear_of_ne (onSide_x_ne hi.2) (onSide_x_ne hj.2) he)
  covers p hp hs := List.mem_iff_get.mp (mem_sortedHalf.mpr ⟨hp, hs⟩)

@[simp] private theorem orderedHalf_length {X R : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (ho : o ∈ R) (right : Bool) :
    (orderedHalf hX hR ho right).length = (half R o right).card :=
  sortedHalf_length R o right

private theorem half_card_sum {R : Finset Pt} {o : Pt} (ho : o ∈ R)
    (haxis : ∀ p ∈ R, p ≠ o → p.1 ≠ o.1) :
    (half R o true).card + (half R o false).card = R.card - 1 := by
  classical
  have hdisj : Disjoint (half R o true) (half R o false) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => opposite_sides (mem_half.mp h₁).2 (mem_half.mp h₂).2
  have hUnion : half R o true ∪ half R o false = R.erase o := by
    ext p
    simp only [Finset.mem_union, mem_half, Finset.mem_erase]
    constructor
    · rintro (⟨hp, hside⟩ | ⟨hp, hside⟩)
      · exact ⟨onSide_ne hside, hp⟩
      · exact ⟨onSide_ne hside, hp⟩
    · rintro ⟨hne, hp⟩
      rcases lt_or_gt_of_ne (haxis p hp hne) with hl | hr
      · exact Or.inr ⟨hp, hl⟩
      · exact Or.inl ⟨hp, hr⟩
  rw [← Finset.card_union_of_disjoint hdisj, hUnion, Finset.card_erase_of_mem ho]

namespace OrderedSide

variable {R : Finset Pt} {o : Pt} {right : Bool} (S : OrderedSide R o right)

private def first (h : 0 < S.length) : Fin S.length := ⟨0, h⟩
private def last (h : 0 < S.length) : Fin S.length := ⟨S.length - 1, by omega⟩

private theorem first_le (h : 0 < S.length) (j : Fin S.length) :
    slope o (S.point (S.first h)) ≤ slope o (S.point j) :=
  S.order.monotone (Nat.zero_le _)

private theorem le_last (h : 0 < S.length) (j : Fin S.length) :
    slope o (S.point j) ≤ slope o (S.point (S.last h)) :=
  S.order.monotone (by change (j : ℕ) ≤ S.length - 1; omega)

private theorem eq_first_of_le (h : 0 < S.length) {p : Pt} (hp : p ∈ R)
    (hside : onSide right o p) (hle : slope o p ≤ slope o (S.point (S.first h))) :
    p = S.point (S.first h) := by
  obtain ⟨j, rfl⟩ := S.covers p hp hside
  have he := S.order.injective (le_antisymm hle (S.first_le h j))
  rw [he]

private theorem eq_last_of_le (h : 0 < S.length) {p : Pt} (hp : p ∈ R)
    (hside : onSide right o p) (hle : slope o (S.point (S.last h)) ≤ slope o p) :
    p = S.point (S.last h) := by
  obtain ⟨j, rfl⟩ := S.covers p hp hside
  have he := S.order.injective (le_antisymm (S.le_last h j) hle)
  rw [he]

end OrderedSide

end SlopeFan

namespace SlopeFan

private theorem lower_triangle_wedge {o u v p : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o u ≤ slope o v)
    (hp : p ∈ convexHull ℝ ({o, u, v} : Set Pt)) :
    p.2 - o.2 ≤ slope o u * (p.1 - o.1) ∧ p.2 - o.2 ≤ slope o v * (p.1 - o.1) := by
  have hu' : (flipY o).1 < (flipY u).1 := hu
  have hv' : (flipY v).1 < (flipY o).1 := hv
  have horder' : slope (flipY o) (flipY v) ≤ slope (flipY o) (flipY u) := by
    simpa only [slope_flipY, neg_le_neg_iff]
  obtain ⟨h₁, h₂⟩ := cross_triangle_in_wedge hu' hv' horder' (triangle_mem_map flipY hp)
  rw [slope_flipY] at h₁ h₂
  change -(slope o v) * (p.1 - o.1) ≤ -p.2 - -o.2 at h₁
  change -(slope o u) * (p.1 - o.1) ≤ -p.2 - -o.2 at h₂
  rw [neg_mul] at h₁ h₂
  constructor <;> linarith

private theorem lower_triangle_empty {X : Set Pt} {o u v : Pt}
    (hoX : o ∈ X) (huX : u ∈ X) (hvX : v ∈ X)
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o u ≤ slope o v)
    (haxis : ∀ p ∈ X, p ≠ o → p.1 ≠ o.1)
    (hmin : ∀ p ∈ X, o.1 < p.1 → slope o p ≤ slope o u → p = u)
    (hmax : ∀ p ∈ X, p.1 < o.1 → slope o v ≤ slope o p → p = v) :
    X ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt) := by
  apply le_antisymm
  · intro p hp
    by_cases hpo : p = o
    · simp [hpo]
    obtain ⟨hge, hle⟩ := lower_triangle_wedge hu hv horder hp.2
    by_cases hright : o.1 < p.1
    · have he := hmin p hp.1 hright ((div_le_iff₀ (sub_pos.mpr hright)).mpr hge)
      simp [he]
    · have hleft := lt_of_le_of_ne (le_of_not_gt hright) (haxis p hp.1 hpo)
      have he := hmax p hp.1 hleft ((le_div_iff_of_neg (sub_neg.mpr hleft)).mpr hle)
      simp [he]
  · apply Set.subset_inter _ (subset_convexHull ℝ _)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption

private theorem lower_right_intersection {o u v a b p : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o u ≤ slope o v)
    (ha : o.1 < a.1) (hb : o.1 < b.1) (hab : slope o a ≤ slope o b)
    (hmin : slope o u ≤ slope o a)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, a, b} : Set Pt)) (hp₀ : p ≠ o) :
    Collinear ℝ ({o, u, p} : Set Pt) := by
  obtain ⟨hpos, hlo, _⟩ := slope_in_wedge (triangle_in_wedge ha hb hab hp₂) hp₀
  have hhi := (div_le_iff₀ (sub_pos.mpr hpos)).2 (lower_triangle_wedge hu hv horder hp₁).1
  exact shared_slope_collinear hpos hu (le_antisymm hhi (hmin.trans hlo))

private theorem lower_left_intersection {o u v a b p : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1) (horder : slope o u ≤ slope o v)
    (ha : a.1 < o.1) (hb : b.1 < o.1) (hab : slope o a ≤ slope o b)
    (hmax : slope o b ≤ slope o v)
    (hp₁ : p ∈ convexHull ℝ ({o, u, v} : Set Pt))
    (hp₂ : p ∈ convexHull ℝ ({o, a, b} : Set Pt)) (hp₀ : p ≠ o) :
    Collinear ℝ ({o, v, p} : Set Pt) := by
  obtain ⟨hpos, _, hhi⟩ := left_triangle_slopes ha hb hab hp₂ hp₀
  have hlo := (le_div_iff_of_neg (sub_neg.mpr hpos)).2 (lower_triangle_wedge hu hv horder hp₁).2
  exact shared_slope_collinear_of_ne hpos.ne hv.ne (le_antisymm (hhi.trans hmax) hlo)

end SlopeFan

namespace SlopeFan

private structure FanAt (X R : Finset Pt) (o : Pt) where
  triangles : Finset (Finset Pt)
  size : R.card ≤ triangles.card + 2
  valid : ∀ T ∈ triangles, TriValid R o T
  exclusive : ∀ p ∈ X, p ∉ R → ∀ T ∈ triangles, ∀ U ∈ triangles,
    p ∈ convexHull ℝ (T : Set Pt) → p ∈ convexHull ℝ (U : Set Pt) → T = U

private structure Bridge {R : Finset Pt} {o : Pt}
    (S : OrderedSide R o true) (L : OrderedSide R o false) where
  u : Pt
  v : Pt
  uR : u ∈ R
  vR : v ∈ R
  hu : o.1 < u.1
  hv : v.1 < o.1
  valid : TriValid R o (tri o u v)
  meetRight : ∀ (i : Fin (S.length - 1)) {p : Pt}, p ≠ o →
    p ∈ convexHull ℝ ({o, u, v} : Set Pt) → p ∈ convexHull ℝ (S.triangle i : Set Pt) →
    Collinear ℝ ({o, u, p} : Set Pt)
  meetLeft : ∀ (i : Fin (L.length - 1)) {p : Pt}, p ≠ o →
    p ∈ convexHull ℝ ({o, u, v} : Set Pt) → p ∈ convexHull ℝ (L.triangle i : Set Pt) →
    Collinear ℝ ({o, v, p} : Set Pt)

private theorem bridge_valid {R : Finset Pt} {o u v : Pt}
    (hu : o.1 < u.1) (hv : v.1 < o.1)
    (hempty : (R : Set Pt) ∩ convexHull ℝ ({o, u, v} : Set Pt) = ({o, u, v} : Set Pt)) :
    TriValid R o (tri o u v) := by
  classical
  refine ⟨by simp [tri], tri_card
    ((onSide_ne (right := true) hu).symm) ((onSide_ne (right := false) hv).symm)
    (fun he => (hv.trans hu).ne' (congrArg Prod.fst he)), ?_⟩
  simpa only [coe_tri] using hempty

private theorem exists_bridge {X R : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (ho : o ∈ R)
    (haxis : ∀ p ∈ R, p ≠ o → p.1 ≠ o.1)
    (S : OrderedSide R o true) (L : OrderedSide R o false)
    (hs : 0 < S.length) (hl : 0 < L.length) : Nonempty (Bridge S L) := by
  let u₀ := S.point (S.first hs)
  let u₁ := S.point (S.last hs)
  let v₀ := L.point (L.first hl)
  let v₁ := L.point (L.last hl)
  have hsu₀ : o.1 < u₀.1 := S.side _
  have hsu₁ : o.1 < u₁.1 := S.side _
  have hsv₀ : v₀.1 < o.1 := L.side _
  have hsv₁ : v₁.1 < o.1 := L.side _
  have hne : slope o v₀ ≠ slope o u₁ := by
    intro he
    exact hX (hR ho) (hR (S.member _)) (hR (L.member _))
      ((onSide_ne (right := true) hsu₁).symm) ((onSide_ne (right := false) hsv₀).symm)
      (fun e => (hsv₀.trans hsu₁).ne' (congrArg Prod.fst e))
      (shared_slope_collinear_of_ne hsv₀.ne hsu₁.ne' he)
  rcases one_cross_side (L.first_le hl (L.last hl)) (S.first_le hs (S.last hs)) hne with htop | hbot
  · refine ⟨⟨u₁, v₀, S.member _, L.member _, hsu₁, hsv₀, ?_, ?_, ?_⟩⟩
    · exact bridge_valid hsu₁ hsv₀ (cross_triangle_empty ho (S.member _) (L.member _)
        hsu₁ hsv₀ htop.le haxis
        (fun p hp hp₁ hh => S.eq_last_of_le hs hp hp₁ hh)
        (fun p hp hp₁ hh => L.eq_first_of_le hl hp hp₁ hh))
    · intro i p hp₀ hp₁ hp₂
      simp only [OrderedSide.triangle, coe_tri] at hp₂
      exact cross_right_intersection hsu₁ hsv₀ htop.le (S.side _) (S.side _)
        (S.endpoints_order i).le (S.le_last hs _) hp₁ hp₂ hp₀
    · intro i p hp₀ hp₁ hp₂
      simp only [OrderedSide.triangle, coe_tri] at hp₂
      exact cross_left_intersection hsu₁ hsv₀ htop.le (L.side _) (L.side _)
        (L.endpoints_order i).le (L.first_le hl _) hp₁ hp₂ hp₀
  · refine ⟨⟨u₀, v₁, S.member _, L.member _, hsu₀, hsv₁, ?_, ?_, ?_⟩⟩
    · exact bridge_valid hsu₀ hsv₁ (lower_triangle_empty ho (S.member _) (L.member _)
        hsu₀ hsv₁ hbot.le haxis
        (fun p hp hp₁ hh => S.eq_first_of_le hs hp hp₁ hh)
        (fun p hp hp₁ hh => L.eq_last_of_le hl hp hp₁ hh))
    · intro i p hp₀ hp₁ hp₂
      simp only [OrderedSide.triangle, coe_tri] at hp₂
      exact lower_right_intersection hsu₀ hsv₁ hbot.le (S.side _) (S.side _)
        (S.endpoints_order i).le (S.first_le hs _) hp₁ hp₂ hp₀
    · intro i p hp₀ hp₁ hp₂
      simp only [OrderedSide.triangle, coe_tri] at hp₂
      exact lower_left_intersection hsu₀ hsv₁ hbot.le (L.side _) (L.side _)
        (L.endpoints_order i).le (L.le_last hl _) hp₁ hp₂ hp₀

private theorem triangle_vertex_mem {o u v : Pt} :
    u ∈ convexHull ℝ (tri o u v : Set Pt) := by
  apply subset_convexHull ℝ _
  simp

private theorem triangle_end_mem {o u v : Pt} :
    v ∈ convexHull ℝ (tri o u v : Set Pt) := by
  apply subset_convexHull ℝ _
  simp

private theorem sides_disjoint {R : Finset Pt} {o : Pt}
    (S : OrderedSide R o true) (L : OrderedSide R o false) :
    Disjoint S.triangles L.triangles := by
  apply Finset.disjoint_left.mpr
  intro T hT hU
  obtain ⟨i, rfl⟩ := S.mem_triangles.mp hT
  obtain ⟨j, hj⟩ := L.mem_triangles.mp hU
  have hp : S.point (before i) ∈ convexHull ℝ (S.triangle i : Set Pt) := triangle_vertex_mem
  have hl : onSide false o (S.point (before i)) :=
    L.triangle_side (hj ▸ hp : S.point (before i) ∈ convexHull ℝ (L.triangle j : Set Pt))
      (onSide_ne (S.side _))
  exact opposite_sides (S.side _) hl

private theorem base_exclusive {X R : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (ho : o ∈ R)
    (S : OrderedSide R o true) (L : OrderedSide R o false)
    {p : Pt} (hp : p ∈ X) (hpR : p ∉ R) {T U : Finset Pt}
    (hT : T ∈ S.triangles ∪ L.triangles) (hU : U ∈ S.triangles ∪ L.triangles)
    (hpT : p ∈ convexHull ℝ (T : Set Pt)) (hpU : p ∈ convexHull ℝ (U : Set Pt)) :
    T = U := by
  classical
  have hpo : p ≠ o := fun h => hpR (h.symm ▸ ho)
  rcases Finset.mem_union.mp hT with hT | hT <;> rcases Finset.mem_union.mp hU with hU | hU
  · exact S.triangles_exclusive hX hR ho hp hpR hT hU hpT hpU
  · obtain ⟨i, rfl⟩ := S.mem_triangles.mp hT
    obtain ⟨j, rfl⟩ := L.mem_triangles.mp hU
    exact False.elim (opposite_sides (S.triangle_side hpT hpo) (L.triangle_side hpU hpo))
  · obtain ⟨i, rfl⟩ := L.mem_triangles.mp hT
    obtain ⟨j, rfl⟩ := S.mem_triangles.mp hU
    exact False.elim (opposite_sides (S.triangle_side hpU hpo) (L.triangle_side hpT hpo))
  · exact L.triangles_exclusive hX hR ho hp hpR hT hU hpT hpU

private theorem bridge_new {R : Finset Pt} {o : Pt}
    {S : OrderedSide R o true} {L : OrderedSide R o false} (B : Bridge S L) :
    tri o B.u B.v ∉ S.triangles ∪ L.triangles := by
  classical
  intro h
  rcases Finset.mem_union.mp h with hr | hl
  · obtain ⟨i, hi⟩ := S.mem_triangles.mp hr
    have hleft : B.v ∈ convexHull ℝ (S.triangle i : Set Pt) := hi.symm ▸ triangle_end_mem
    exact opposite_sides (S.triangle_side hleft (onSide_ne (right := false) B.hv)) B.hv
  · obtain ⟨i, hi⟩ := L.mem_triangles.mp hl
    have hright : B.u ∈ convexHull ℝ (L.triangle i : Set Pt) := hi.symm ▸ triangle_vertex_mem
    exact opposite_sides B.hu (L.triangle_side hright (onSide_ne (right := true) B.hu))

private theorem bridge_no_overlap {X R : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (ho : o ∈ R)
    {S : OrderedSide R o true} {L : OrderedSide R o false} (B : Bridge S L)
    {p : Pt} (hp : p ∈ X) (hpR : p ∉ R) {T : Finset Pt} (hT : T ∈ S.triangles ∪ L.triangles)
    (hpB : p ∈ convexHull ℝ (tri o B.u B.v : Set Pt))
    (hpT : p ∈ convexHull ℝ (T : Set Pt)) : False := by
  classical
  rw [coe_tri] at hpB
  have hpo : p ≠ o := fun h => hpR (h.symm ▸ ho)
  rcases Finset.mem_union.mp hT with hT | hT
  · obtain ⟨i, rfl⟩ := S.mem_triangles.mp hT
    exact hX (hR ho) (hR B.uR) hp (onSide_ne (right := true) B.hu).symm hpo.symm (fun he => hpR (he ▸ B.uR))
      (B.meetRight i hpo hpB hpT)
  · obtain ⟨i, rfl⟩ := L.mem_triangles.mp hT
    exact hX (hR ho) (hR B.vR) hp (onSide_ne (right := false) B.hv).symm hpo.symm (fun he => hpR (he ▸ B.vR))
      (B.meetLeft i hpo hpB hpT)

private theorem normalized_fan_exists {X R : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (ho : o ∈ R)
    (haxis : ∀ p ∈ R, p ≠ o → p.1 ≠ o.1) : Nonempty (FanAt X R o) := by
  classical
  let S := orderedHalf hX hR ho true
  let L := orderedHalf hX hR ho false
  let base := S.triangles ∪ L.triangles
  have hsum : S.length + L.length = R.card - 1 :=
    (orderedHalf_length hX hR ho true).symm ▸
      (orderedHalf_length hX hR ho false).symm ▸ half_card_sum ho haxis
  have hbase : base.card = S.length - 1 + (L.length - 1) := by
    rw [show base = S.triangles ∪ L.triangles from rfl, Finset.card_union_of_disjoint (sides_disjoint S L)]
    simp
  have hvalid : ∀ T ∈ base, TriValid R o T := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT | hT
    · obtain ⟨i, rfl⟩ := S.mem_triangles.mp hT
      exact S.triangle_valid ho i
    · obtain ⟨i, rfl⟩ := L.mem_triangles.mp hT
      exact L.triangle_valid ho i
  have hex := @base_exclusive X R o hX hR ho S L
  have hRpos := Finset.card_pos.mpr ⟨o, ho⟩
  by_cases hsize : 0 < S.length ∧ 0 < L.length
  · obtain ⟨B⟩ := exists_bridge hX hR ho haxis S L hsize.1 hsize.2
    let Tcross := tri o B.u B.v
    have hnew : Tcross ∉ base := bridge_new B
    refine ⟨⟨insert Tcross base, ?_, ?_, ?_⟩⟩
    · rw [Finset.card_insert_of_notMem hnew, hbase]
      omega
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | ht
      · exact B.valid
      · exact hvalid T ht
    · intro p hp hpR T hT U hU hpT hpU
      rcases Finset.mem_insert.mp hT with rfl | hT <;> rcases Finset.mem_insert.mp hU with rfl | hU
      · rfl
      · exact False.elim (bridge_no_overlap hX hR ho B hp hpR hU hpT hpU)
      · exact False.elim (bridge_no_overlap hX hR ho B hp hpR hT hpU hpT)
      · exact hex hp hpR hT hU hpT hpU
  · refine ⟨⟨base, ?_, hvalid, ?_⟩⟩
    · rw [hbase]
      omega
    · intro p hp hpR T hT U hU hpT hpU
      exact hex hp hpR hT hU hpT hpU

end SlopeFan

namespace SlopeFan

private theorem general_image {X : Finset Pt} (hX : GeneralCloud X) (f g : Pt →ₗ[ℝ] Pt)
    (hinv : Function.LeftInverse g f) : GeneralCloud (X.image f) := by
  classical
  intro o v p ho hv hp hov hop hvp hcol
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ho
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
  apply hX ha hb hc (fun h => hov (congrArg f h)) (fun h => hop (congrArg f h))
    (fun h => hvp (congrArg f h))
  have h := collinear_triple_map g hcol
  rwa [hinv a, hinv b, hinv c] at h

private theorem triangle_valid_image {R T : Finset Pt} {o : Pt} (f : Pt →ₗ[ℝ] Pt)
    (hf : Function.Injective f) (hT : TriValid R o T) :
    TriValid (R.image f) (f o) (T.image f) := by
  classical
  obtain ⟨ho, hcard, hempty⟩ := hT
  refine ⟨Finset.mem_image.mpr ⟨o, ho, rfl⟩,
    (Finset.card_image_of_injective T hf).trans hcard, ?_⟩
  rw [Finset.coe_image, Finset.coe_image, ← f.image_convexHull]
  rw [← (show Set.InjOn f Set.univ from hf.injOn).image_inter
    (Set.subset_univ _) (Set.subset_univ _), hempty]

private theorem finset_image_injective (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    Function.Injective (fun Y : Finset Pt => Y.image f) := by
  classical
  intro A B he
  have hs (U V : Finset Pt) (hUV : U.image f = V.image f) : U ⊆ V := by
    intro x hx
    have hx' : f x ∈ U.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [hUV] at hx'
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx'
    exact hf hxy ▸ hy
  exact Finset.Subset.antisymm (hs A B he) (hs B A he.symm)

private theorem mem_hull_of_mem_image_hull {T : Finset Pt} {p : Pt}
    (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f)
    (hp : f p ∈ convexHull ℝ (T.image f : Set Pt)) : p ∈ convexHull ℝ (T : Set Pt) := by
  classical
  rw [Finset.coe_image, ← f.image_convexHull] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  exact hf hpq ▸ hq

private noncomputable def FanAt.map {X R : Finset Pt} {o : Pt} (F : FanAt X R o)
    (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) : FanAt (X.image f) (R.image f) (f o) := by
  classical
  let transport := fun T : Finset Pt => T.image f
  refine ⟨F.triangles.image transport, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective R hf,
      Finset.card_image_of_injective F.triangles (finset_image_injective f hf)]
    exact F.size
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hT
    exact triangle_valid_image f hf (F.valid U hU)
  · intro p hp hpR T hT U hU hpT hpU
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hU
    have hqR : q ∉ R := fun h => hpR (Finset.mem_image.mpr ⟨q, h, rfl⟩)
    exact congrArg transport
      (F.exclusive q hq hqR A hA B hB
        (mem_hull_of_mem_image_hull f hf hpT) (mem_hull_of_mem_image_hull f hf hpU))

private theorem anchored_fan_exists {X R : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (ho : o ∈ R) : Nonempty (FanAt X R o) := by
  classical
  obtain ⟨a, haxis⟩ := exists_generic_axis X o
  let f := shear a
  let g := shear (-a)
  have hinv : Function.LeftInverse g f := shear_undo a
  have hg : Function.Injective g := shear_injective (-a)
  have hsubset : R.image f ⊆ X.image f := Finset.image_mono f hR
  have hom : f o ∈ R.image f := Finset.mem_image.mpr ⟨o, ho, rfl⟩
  have haxis' : ∀ p ∈ R.image f, p ≠ f o → p.1 ≠ (f o).1 := by
    intro p hp hne he
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    have hro : r ≠ o := fun h => hne (congrArg f h)
    apply haxis r (hR hr) hro
    change r.1 + a * r.2 = o.1 + a * o.2 at he
    linarith
  obtain ⟨F⟩ := normalized_fan_exists (general_image hX f g hinv) hsubset hom haxis'
  have hmap (S : Finset Pt) : (S.image f).image g = S := by
    rw [Finset.image_image, show g ∘ f = id from funext hinv, Finset.image_id]
  have hF := F.map g hg
  rw [hmap X, hmap R, hinv o] at hF
  exact ⟨hF⟩

end SlopeFan

namespace Layers

/-- The published reduction's general-position predicate gives the ordered
three-point form used by the fan construction. -/
private theorem generalCloud_of_general {X : Cloud} (hX : General X) : SlopeFan.GeneralCloud X := by
  classical
  intro o v p ho hv hp hov hop hvp
  have hsubset : SlopeFan.tri o v p ⊆ X := by
    intro q hq
    simp only [SlopeFan.tri, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  simpa only [SlopeFan.coe_tri] using
    hX (SlopeFan.tri o v p) hsubset (SlopeFan.tri_card hov hop hvp)

private theorem anchoredFans_exists {X Y : Cloud} (hX : General X) (hYX : Y ⊆ X)
    (f : Paint) (b : Bool) : Nonempty (AnchoredFans Y f b) := by
  classical
  let R := colorClass Y f b
  have hR : R ⊆ X := (Finset.filter_subset _ _).trans hYX
  let F (o : Pt) (ho : o ∈ R) := Classical.choice
    (SlopeFan.anchored_fan_exists (generalCloud_of_general hX) hR ho)
  let triangles (o : Pt) := if ho : o ∈ R then (F o ho).triangles else ∅
  have htri (o : Pt) (ho : o ∈ R) : triangles o = (F o ho).triangles := dite_eq_left ho
  refine ⟨⟨triangles, ?_, ?_, ?_⟩⟩
  · intro o ho
    rw [htri o ho]
    exact (F o ho).size
  · intro o ho T hT
    have hmem : T ∈ (F o ho).triangles := by rwa [htri o ho] at hT
    exact (F o ho).valid T hmem
  · intro o ho p hp T hT U hU hpT hpU
    have hp' := Finset.mem_filter.mp hp
    have hpR : p ∉ R := by
      intro he
      have hb := (Finset.mem_filter.mp he).2.symm.trans hp'.2
      cases b <;> simp at hb
    have ht : T ∈ (F o ho).triangles := by rwa [htri o ho] at hT
    have hu : U ∈ (F o ho).triangles := by rwa [htri o ho] at hU
    exact (F o ho).exclusive p (hYX hp'.1) hpR T ht U hu hpT hpU

private theorem discrepancy_unconditional {X Y : Cloud} {f : Paint} {b : Bool}
    (hX : General X) (hYX : Y ⊆ X) (hclean : Clean X Y) :
    mass Y f b * (mass Y f b - mass Y f (!b) - 2) ≤ 3 * count X f Y := by
  obtain ⟨fans⟩ := anchoredFans_exists hX hYX f b
  exact discrepancy_of_anchored_fans hYX hclean fans


end Layers

namespace SlopeFan

private structure CellCover (X R B : Finset Pt) (A : Set Pt) where
  cells : Finset (Finset Pt)
  vertices : ∀ C ∈ cells, C ⊆ B
  card_three : ∀ C ∈ cells, C.card = 3
  incident : ∀ C ∈ cells, ∃ a ∈ C, a ∈ A
  covers : ∀ p ∈ R, p ∉ B → ∃ C ∈ cells, p ∈ convexHull ℝ (C : Set Pt)
  separate : ∀ C ∈ cells, ∀ D ∈ cells, C ≠ D → ∀ p ∈ X,
    p ∈ convexHull ℝ (C : Set Pt) → p ∈ convexHull ℝ (D : Set Pt) → p ∈ C ∧ p ∈ D

private structure CellRefinement (X R : Finset Pt) (A : Set Pt) (n : ℕ) where
  triangles : Finset (Finset Pt)
  size : n ≤ triangles.card
  valid : ∀ T ∈ triangles, T.card = 3 ∧
    (R : Set Pt) ∩ convexHull ℝ (T : Set Pt) = (T : Set Pt)
  incident : ∀ T ∈ triangles, ∃ a ∈ T, a ∈ A
  exclusive : ∀ p ∈ X, p ∉ R → ∀ T ∈ triangles, ∀ U ∈ triangles,
    p ∈ convexHull ℝ (T : Set Pt) → p ∈ convexHull ℝ (U : Set Pt) → T = U

private noncomputable def cellPoints (R C : Finset Pt) : Finset Pt := by
  classical
  exact R.filter fun p => p ∈ convexHull ℝ (C : Set Pt)

@[simp] private theorem mem_cellPoints {R C : Finset Pt} {p : Pt} :
    p ∈ cellPoints R C ↔ p ∈ R ∧ p ∈ convexHull ℝ (C : Set Pt) := by
  classical
  exact Finset.mem_filter

private theorem cellCover_refinement {X R B : Finset Pt} {A : Set Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (hB : B ⊆ R) (D : CellCover X R B A) :
    Nonempty (CellRefinement X R A (D.cells.card + (R \ B).card)) := by
  classical
  let anchor (C : Finset Pt) (hc : C ∈ D.cells) := Classical.choose (D.incident C hc)
  have ha (C : Finset Pt) (hc : C ∈ D.cells) :
      anchor C hc ∈ C ∧ anchor C hc ∈ A := Classical.choose_spec (D.incident C hc)
  have hsub (C : Finset Pt) (hc : C ∈ D.cells) : C ⊆ cellPoints R C := by
    intro p hp
    exact mem_cellPoints.2 ⟨hB (D.vertices C hc hp), subset_convexHull ℝ _ hp⟩
  let F (C : Finset Pt) (hc : C ∈ D.cells) :=
    Classical.choice (anchored_fan_exists hX
      (fun p hp => hR (mem_cellPoints.mp hp).1) (hsub C hc (ha C hc).1))
  let fine (C : Finset Pt) : Finset (Finset Pt) :=
    if hc : C ∈ D.cells then (F C hc).triangles else ∅
  have hfine (C : Finset Pt) (hc : C ∈ D.cells) : fine C = (F C hc).triangles := dite_eq_left hc
  have hval (C : Finset Pt) (hc : C ∈ D.cells) (T : Finset Pt) (hT : T ∈ fine C) :
      TriValid (cellPoints R C) (anchor C hc) T := by
    rw [hfine C hc] at hT
    exact (F C hc).valid T hT
  have hvertices (C : Finset Pt) (hc : C ∈ D.cells) (T : Finset Pt) (hT : T ∈ fine C) :
      T ⊆ cellPoints R C := by
    intro p hp
    have hmem : p ∈ (T : Set Pt) := hp
    rw [← (hval C hc T hT).2.2] at hmem
    exact hmem.1
  have hhull (C : Finset Pt) (hc : C ∈ D.cells) (T : Finset Pt) (hT : T ∈ fine C) :
      convexHull ℝ (T : Set Pt) ⊆ convexHull ℝ (C : Set Pt) :=
    convexHull_min (fun _ hp => (mem_cellPoints.mp (hvertices C hc T hT hp)).2)
      (convex_convexHull ℝ _)
  have hdisj : (D.cells : Set (Finset Pt)).PairwiseDisjoint fine := by
    intro C hc E he hne
    apply Finset.disjoint_left.mpr
    intro T hTC hTE
    have hTsubC : T ⊆ C := by
      intro p hp
      have hpC := mem_cellPoints.mp (hvertices C hc T hTC hp)
      have hpE := mem_cellPoints.mp (hvertices E he T hTE hp)
      exact (D.separate C hc E he hne p (hR hpC.1) hpC.2 hpE.2).1
    have hTsubE : T ⊆ E := by
      intro p hp
      have hpC := mem_cellPoints.mp (hvertices C hc T hTC hp)
      have hpE := mem_cellPoints.mp (hvertices E he T hTE hp)
      exact (D.separate C hc E he hne p (hR hpC.1) hpC.2 hpE.2).2
    have hCard := (hval C hc T hTC).2.1
    have heqC := Finset.eq_of_subset_of_card_le hTsubC (by rw [D.card_three C hc, hCard])
    have heqE := Finset.eq_of_subset_of_card_le hTsubE (by rw [D.card_three E he, hCard])
    exact hne (heqC.symm.trans heqE)
  let inner (C : Finset Pt) := cellPoints R C \ C
  have hlocal (C : Finset Pt) (hc : C ∈ D.cells) :
      (inner C).card + 1 ≤ (fine C).card := by
    have hcount := Finset.card_sdiff_add_card_eq_card (hsub C hc)
    rw [D.card_three C hc] at hcount
    have hF := (F C hc).size
    rw [hfine C hc]
    change (inner C).card + 3 = (cellPoints R C).card at hcount
    omega
  have hcover : R \ B ⊆ D.cells.biUnion inner := by
    intro p hp
    obtain ⟨hpR, hpB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨C, hc, hpC⟩ := D.covers p hpR hpB
    exact Finset.mem_biUnion.2 ⟨C, hc,
      Finset.mem_sdiff.2 ⟨mem_cellPoints.2 ⟨hpR, hpC⟩, fun h => hpB (D.vertices C hc h)⟩⟩
  have hsum : (R \ B).card ≤ ∑ C ∈ D.cells, (inner C).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  refine ⟨⟨D.cells.biUnion fine, ?_, ?_, ?_, ?_⟩⟩
  · rw [Finset.card_biUnion hdisj]
    have hlocal_sum := Finset.sum_le_sum (s := D.cells) hlocal
    rw [Finset.sum_add_distrib] at hlocal_sum
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at hlocal_sum
    omega
  · intro T hT
    obtain ⟨C, hc, hTC⟩ := Finset.mem_biUnion.mp hT
    have hv := hval C hc T hTC
    refine ⟨hv.2.1, ?_⟩
    apply le_antisymm
    · intro p hp
      rw [← hv.2.2]
      exact ⟨mem_cellPoints.2 ⟨hp.1, hhull C hc T hTC hp.2⟩, hp.2⟩
    · intro p hp
      exact ⟨(mem_cellPoints.mp (hvertices C hc T hTC hp)).1, subset_convexHull ℝ _ hp⟩
  · intro T hT
    obtain ⟨C, hc, hTC⟩ := Finset.mem_biUnion.mp hT
    exact ⟨anchor C hc, (hval C hc T hTC).1, (ha C hc).2⟩
  · intro p hp hpR T hT U hU hpT hpU
    obtain ⟨C, hc, hTC⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨E, he, hUE⟩ := Finset.mem_biUnion.mp hU
    by_cases hce : C = E
    · subst E
      rw [hfine C hc] at hTC hUE
      exact (F C hc).exclusive p hp (fun h => hpR (mem_cellPoints.mp h).1) T hTC U hUE hpT hpU
    · exact False.elim (hpR (hB (D.vertices C hc (D.separate C hc E he hce p hp
        (hhull C hc T hTC hpT) (hhull E he U hUE hpU)).1)))

end SlopeFan

namespace OrderTriangle

private structure InteriorWeights where
  weight : Fin 3 → ℝ
  pos : ∀ j, 0 < weight j
  total : ∑ j, weight j = 1

private def relation (edge : Fin 3) (p q : InteriorWeights) : Prop :=
  ∀ j, p.weight edge / p.weight j ≤ q.weight edge / q.weight j

private theorem relation_refl (edge : Fin 3) (p : InteriorWeights) : relation edge p p :=
  fun _ => le_rfl

private theorem relation_trans {edge : Fin 3} {p q r : InteriorWeights}
    (hpq : relation edge p q) (hqr : relation edge q r) : relation edge p r :=
  fun j => (hpq j).trans (hqr j)

private theorem weights_eq_of_proportional {p q : InteriorWeights} {c : ℝ}
    (h : ∀ j, p.weight j = c * q.weight j) : p = q := by
  have hs : (∑ j, p.weight j) = c * (∑ j, q.weight j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => h j)
  rw [p.total, q.total, mul_one] at hs
  have hw : p.weight = q.weight := by
    funext j
    simp [h j, ← hs]
  cases p
  cases q
  simp_all

private theorem relation_iff_min {edge : Fin 3} {p q : InteriorWeights} :
    relation edge p q ↔ ∀ j, p.weight edge / q.weight edge ≤ p.weight j / q.weight j := by
  unfold relation
  constructor
  · intro h j
    rw [div_le_div_iff₀ (q.pos edge) (q.pos j)]
    simpa only [mul_comm (q.weight edge) (p.weight j)] using (div_le_div_iff₀ (p.pos j) (q.pos j)).mp (h j)
  · intro h j
    rw [div_le_div_iff₀ (p.pos j) (q.pos j)]
    simpa only [mul_comm (q.weight edge) (p.weight j)] using (div_le_div_iff₀ (q.pos edge) (q.pos j)).mp (h j)

private theorem relation_iff_max {edge : Fin 3} {p q : InteriorWeights} :
    relation edge q p ↔ ∀ j, p.weight j / q.weight j ≤ p.weight edge / q.weight edge := by
  unfold relation
  constructor
  · intro h j
    rw [div_le_div_iff₀ (q.pos j) (q.pos edge)]
    simpa only [mul_comm (q.weight edge) (p.weight j)] using (div_le_div_iff₀ (q.pos j) (p.pos j)).mp (h j)
  · intro h j
    rw [div_le_div_iff₀ (q.pos j) (p.pos j)]
    simpa only [mul_comm (q.weight edge) (p.weight j)] using (div_le_div_iff₀ (q.pos j) (q.pos edge)).mp (h j)

private theorem relation_antisymm {edge : Fin 3} {p q : InteriorWeights}
    (hpq : relation edge p q) (hqp : relation edge q p) : p = q := by
  have hl := relation_iff_min.mp hpq
  have hh := relation_iff_max.mp hqp
  apply weights_eq_of_proportional (c := p.weight edge / q.weight edge)
  intro j
  exact (div_eq_iff (q.pos j).ne').mp (le_antisymm (hh j) (hl j))

private def Comparable (edge : Fin 3) (p q : InteriorWeights) : Prop :=
  relation edge p q ∨ relation edge q p

private theorem two_comparable_edges {p q : InteriorWeights} (hne : p ≠ q) :
    ∃ i j : Fin 3, i ≠ j ∧ Comparable i p q ∧ Comparable j p q := by
  let r (j : Fin 3) := p.weight j / q.weight j
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hmin : relation i p q := relation_iff_min.mpr fun k => hi k (Finset.mem_univ k)
  have hmax : relation j q p := relation_iff_max.mpr fun k => hj k (Finset.mem_univ k)
  refine ⟨i, j, ?_, Or.inl hmin, Or.inr hmax⟩
  rintro rfl
  exact hne (relation_antisymm hmin hmax)

private theorem comparable_of_incomparable {p q : InteriorWeights} (hne : p ≠ q)
    {edge other : Fin 3} (hnot : ¬ Comparable edge p q) (hother : other ≠ edge) :
    Comparable other p q := by
  obtain ⟨i, j, hij, hi, hj⟩ := two_comparable_edges hne
  have hei : edge ≠ i := fun h => hnot (h.symm ▸ hi)
  have hej : edge ≠ j := fun h => hnot (h.symm ▸ hj)
  have hcases : other = i ∨ other = j := by
    by_contra! h
    have h₁ : (other : ℕ) ≠ edge := fun he => hother (Fin.ext he)
    have h₂ : (other : ℕ) ≠ i := fun he => h.1 (Fin.ext he)
    have h₃ : (other : ℕ) ≠ j := fun he => h.2 (Fin.ext he)
    have h₄ : (edge : ℕ) ≠ i := fun he => hei (Fin.ext he)
    have h₅ : (edge : ℕ) ≠ j := fun he => hej (Fin.ext he)
    have h₆ : (i : ℕ) ≠ j := fun he => hij (Fin.ext he)
    omega
  rcases hcases with rfl | rfl
  · exact hi
  · exact hj

private theorem edge_coefficients {edge : Fin 3} {p q : InteriorWeights} (h : relation edge p q) :
    ∃ t : ℝ, ∃ r : Fin 3 → ℝ, 0 ≤ t ∧ (∀ j, 0 ≤ r j) ∧ r edge = 0 ∧
      t + (∑ j, r j) = 1 ∧ ∀ j, p.weight j = t * q.weight j + r j := by
  let t := p.weight edge / q.weight edge
  let r (j : Fin 3) := p.weight j - t * q.weight j
  have hmin := relation_iff_min.mp h
  refine ⟨t, r, (div_pos (p.pos edge) (q.pos edge)).le,
    fun j => sub_nonneg.mpr ((le_div_iff₀ (q.pos j)).mp (hmin j)), ?_, ?_, ?_⟩
  · dsimp [r, t]
    rw [div_mul_cancel₀ _ (q.pos edge).ne', sub_self]
  · simp [r, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total, q.total]
  · intro j
    dsimp [r]
    ring

private def oppositeEdge (vertices : Fin 3 → ℝ × ℝ) (edge : Fin 3) : Set (ℝ × ℝ) :=
  vertices '' {j | j ≠ edge}

private def location (vertices : Fin 3 → ℝ × ℝ) (p : InteriorWeights) : ℝ × ℝ :=
  ∑ j, p.weight j • vertices j

private theorem location_mem_edge_triangle (vertices : Fin 3 → ℝ × ℝ) {edge : Fin 3}
    {p q : InteriorWeights} (h : relation edge p q) :
    location vertices p ∈ convexHull ℝ (insert (location vertices q) (oppositeEdge vertices edge)) := by
  classical
  obtain ⟨t, r, ht, hr, hzero, hsum, hp⟩ := edge_coefficients h
  let w : Option (Fin 3) → ℝ := Option.elim' t r
  let z : Option (Fin 3) → ℝ × ℝ :=
    Option.elim' (location vertices q) (fun j => if j = edge then location vertices q else vertices j)
  apply mem_convexHull_of_exists_fintype w z
  · intro i
    cases i with
    | none => exact ht
    | some j => exact hr j
  · rw [Fintype.sum_option]
    exact hsum
  · intro i
    cases i with
    | none => exact Set.mem_insert _ _
    | some j =>
      by_cases hj : j = edge
      · simp [z, hj]
      · have hm : vertices j ∈ oppositeEdge vertices edge := ⟨j, hj, rfl⟩
        exact Set.mem_insert_of_mem _ (by simpa [z, hj] using hm)
  · rw [Fintype.sum_option]
    change t • location vertices q +
      (∑ j, r j • (if j = edge then location vertices q else vertices j)) = location vertices p
    have hres : (∑ j, r j • (if j = edge then location vertices q else vertices j)) =
        ∑ j, r j • vertices j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = edge
      · subst j
        simp [hzero]
      · simp [hj]
    rw [hres]
    unfold location
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp j, add_smul, mul_smul]

end OrderTriangle

namespace OrderTriangle

private noncomputable def endChains (S : Finset InteriorWeights) (edge : Fin 3) (p : InteriorWeights) :
    Finset (Finset InteriorWeights) := by
  classical
  exact S.powerset.filter (fun C => p ∈ C ∧ (∀ q ∈ C, relation edge q p) ∧
    IsChain (relation edge) (C : Set InteriorWeights))

@[simp] private theorem mem_endChains {S : Finset InteriorWeights} {edge : Fin 3}
    {p : InteriorWeights} {C : Finset InteriorWeights} :
    C ∈ endChains S edge p ↔ C ⊆ S ∧ p ∈ C ∧ (∀ q ∈ C, relation edge q p) ∧
      IsChain (relation edge) (C : Set InteriorWeights) := by
  classical
  simp [endChains]

private noncomputable def rank (S : Finset InteriorWeights) (edge : Fin 3) (p : InteriorWeights) : ℕ :=
  (endChains S edge p).sup Finset.card

private theorem singleton_endChain {S : Finset InteriorWeights} {edge : Fin 3}
    {p : InteriorWeights} (hp : p ∈ S) :
    {p} ∈ endChains S edge p := by
  classical
  refine mem_endChains.mpr ⟨Finset.singleton_subset_iff.mpr hp, by simp, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact relation_refl edge p
  · simp

private theorem rank_pos {S : Finset InteriorWeights} {edge : Fin 3} {p : InteriorWeights}
    (hp : p ∈ S) : 0 < rank S edge p := by
  classical
  have h : ({p} : Finset InteriorWeights).card ≤ rank S edge p :=
    Finset.le_sup (f := Finset.card) (singleton_endChain hp)
  rw [Finset.card_singleton] at h
  exact h

private theorem exists_rank_chain {S : Finset InteriorWeights} {edge : Fin 3} {p : InteriorWeights}
    (hp : p ∈ S) : ∃ C ∈ endChains S edge p, C.card = rank S edge p := by
  classical
  obtain ⟨C, hC, h⟩ :=
    (endChains S edge p).exists_mem_eq_sup ⟨{p}, singleton_endChain hp⟩ Finset.card
  exact ⟨C, hC, h.symm⟩

private theorem rank_strict {S : Finset InteriorWeights} {edge : Fin 3} {p q : InteriorWeights}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (hpq : relation edge p q) :
    rank S edge p < rank S edge q := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_rank_chain (edge := edge) hp
  obtain ⟨hCS, _, hrel, hchain⟩ := mem_endChains.mp hC
  have hnot : q ∉ C := fun h => hne (relation_antisymm hpq (hrel q h))
  have hrel' : ∀ z ∈ insert q C, relation edge z q := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      exact relation_refl edge q
    · exact relation_trans (hrel z hz) hpq
  have hC' : insert q C ∈ endChains S edge q := by
    refine mem_endChains.mpr ⟨Finset.insert_subset_iff.mpr ⟨hq, hCS⟩,
      Finset.mem_insert_self _ _, hrel', ?_⟩
    rw [Finset.coe_insert]
    exact hchain.insert (fun z hz _ => Or.inr (relation_trans (hrel z hz) hpq))
  have hbound : (insert q C).card ≤ rank S edge q := Finset.le_sup (f := Finset.card) hC'
  rw [Finset.card_insert_of_notMem hnot, hcard] at hbound
  exact hbound

private theorem exists_long_edge_chain (S : Finset InteriorWeights) (k : ℕ) (hk : 0 < k)
    (hsize : (k - 1)^2 < S.card) :
    ∃ edge : Fin 3, ∃ C : Finset InteriorWeights,
      C ⊆ S ∧ k ≤ C.card ∧ IsChain (relation edge) (C : Set InteriorWeights) := by
  classical
  by_cases hsome : ∃ C : Finset InteriorWeights,
      C ⊆ S ∧ k ≤ C.card ∧ IsChain (relation (0 : Fin 3)) (C : Set InteriorWeights)
  · exact ⟨0, hsome⟩
  have hmaps : ∀ p ∈ S, rank S (0 : Fin 3) p ∈ Finset.Icc 1 (k - 1) := by
    intro p hp
    rw [Finset.mem_Icc]
    refine ⟨rank_pos hp, ?_⟩
    by_contra! hb
    obtain ⟨C, hC, hcard⟩ := exists_rank_chain (edge := (0 : Fin 3)) hp
    obtain ⟨hCS, _, _, hchain⟩ := mem_endChains.mp hC
    exact hsome ⟨C, hCS, by omega, hchain⟩
  have hcount : (Finset.Icc 1 (k - 1)).card * (k - 1) < S.card := by
    rw [Nat.card_Icc]
    have he : k - 1 + 1 - 1 = k - 1 := by omega
    simpa only [he, pow_two] using hsize
  obtain ⟨n, _, hn⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcount
  let C := S.filter fun p => rank S (0 : Fin 3) p = n
  refine ⟨1, C, Finset.filter_subset _ _, by change k - 1 < C.card at hn; omega, ?_⟩
  intro p hp q hq hne
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hnot : ¬ Comparable (0 : Fin 3) p q := by
    rintro (hpq | hqp)
    · have hh := rank_strict hp'.1 hq'.1 hne hpq
      rw [hp'.2, hq'.2] at hh
      exact (lt_irrefl _) hh
    · have hh := rank_strict hq'.1 hp'.1 hne.symm hqp
      rw [hp'.2, hq'.2] at hh
      exact (lt_irrefl _) hh
  exact comparable_of_incomparable hne hnot (by decide : (1 : Fin 3) ≠ 0)

private theorem square_root_chain (S : Finset InteriorWeights) (hS : S.Nonempty) :
    ∃ edge : Fin 3, ∃ C : Finset InteriorWeights, C ⊆ S ∧ S.card ≤ C.card ^ 2 ∧
      IsChain (relation edge) (C : Set InteriorWeights) := by
  let k := (S.card - 1).sqrt + 1
  have hk : 0 < k := Nat.zero_lt_succ _
  have hS₀ := Finset.card_pos.mpr hS
  have hs := Nat.sqrt_le' (S.card - 1)
  have hsize : (k - 1)^2 < S.card := by
    change (((S.card - 1).sqrt + 1) - 1)^2 < S.card
    rw [Nat.add_sub_cancel]
    exact hs.trans_lt (by omega)
  obtain ⟨edge, C, hCS, hcard, hchain⟩ := exists_long_edge_chain S k hk hsize
  have h₁ : S.card - 1 < k ^ 2 := Nat.lt_succ_sqrt' _
  have h₂ : S.card ≤ k ^ 2 := by omega
  exact ⟨edge, C, hCS, h₂.trans (Nat.pow_le_pow_left hcard _), hchain⟩

end OrderTriangle

namespace OrderTriangle

private abbrev Pt := ℝ × ℝ
private abbrev Weights := Fin 3 → ℝ

private def evaluate (v : Fin 3 → Pt) (w : Weights) : Pt :=
  ∑ j, w j • v j

private theorem evaluate_eq_affineCombination (v : Fin 3 → Pt) (w : Weights)
    (hw : (∑ j, w j) = 1) :
    evaluate v w = Finset.univ.affineCombination ℝ v w := by
  simpa [evaluate, vsub_eq_sub] using
    Finset.univ.sum_smul_vsub_const_eq_affineCombination_vsub w v (0 : Pt) hw

private theorem evaluate_injective_on_normalized {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    {a b : Weights} (ha : (∑ j, a j) = 1) (hb : (∑ j, b j) = 1)
    (h : evaluate v a = evaluate v b) : a = b :=
  (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1 hv a b ha hb
    ((evaluate_eq_affineCombination v a ha).symm.trans (h.trans (evaluate_eq_affineCombination v b hb)))

private theorem weights_of_hull {v : Fin 3 → Pt} (hv : Function.Injective v) {x : Pt}
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Weights, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ evaluate v w = x := by
  classical
  let V : Finset Pt := Finset.univ.image v
  have hV : (V : Set Pt) = Set.range v := by simp [V]
  rw [← hV, Finset.mem_convexHull'] at hx
  obtain ⟨w, h₀, h₁, hx⟩ := hx
  refine ⟨fun j => w (v j), fun j => h₀ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_, ?_⟩
  · rw [← Finset.sum_image (f := w) (s := Finset.univ) hv.injOn]
    exact h₁
  · unfold evaluate
    rw [← Finset.sum_image (f := fun y => w y • y) (s := Finset.univ) hv.injOn]
    exact hx

private theorem evaluate_mem_hull (v : Fin 3 → Pt) {w : Weights}
    (h₀ : ∀ j, 0 ≤ w j) (h₁ : (∑ j, w j) = 1) : evaluate v w ∈ convexHull ℝ (Set.range v) :=
  mem_convexHull_of_exists_fintype w v h₀ h₁ Set.mem_range_self rfl

private def child (v : Fin 3 → Pt) (q : InteriorWeights) (i : Fin 3) : Fin 3 → Pt :=
  fun j => if j = i then location v q else v j

private def residual (i : Fin 3) (w : Weights) (j : Fin 3) : ℝ :=
  if j = i then 0 else w j

private def lifted (q : InteriorWeights) (i : Fin 3) (w : Weights) (j : Fin 3) : ℝ :=
  w i * q.weight j + residual i w j

private theorem residual_sum (i : Fin 3) (w : Weights) : (∑ j, residual i w j) + w i = ∑ j, w j := by
  have h₀ : (∑ j, residual i w j) = ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, w j := by
    rw [← Finset.sum_erase_add Finset.univ (residual i w) (Finset.mem_univ i)]
    simp only [residual, ite_true, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [h₀, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

private theorem lifted_sum (q : InteriorWeights) (i : Fin 3) (w : Weights) :
    (∑ j, lifted q i w j) = ∑ j, w j := by
  unfold lifted
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, q.total, mul_one, add_comm, residual_sum]

private theorem lifted_injective (q : InteriorWeights) (i : Fin 3) : Function.Injective (lifted q i) := by
  intro a b he
  have hi := congrFun he i
  simp only [lifted, residual, ite_true, add_zero] at hi
  have hai : a i = b i := (mul_left_inj' (q.pos i).ne').mp hi
  funext j
  by_cases hj : j = i
  · simpa [hj] using hai
  · have hj' := congrFun he j
    simpa [lifted, residual, hj, hai] using hj'

private theorem evaluate_lifted (v : Fin 3 → Pt) (q : InteriorWeights) (i : Fin 3) (w : Weights) :
    evaluate v (lifted q i w) = evaluate (child v q i) w := by
  have hres : (∑ j, (residual i w j) • v j) = ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, w j • v j := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => residual i w j • v j) (Finset.mem_univ i)]
    simp only [residual, ite_true, zero_smul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  unfold evaluate
  simp only [lifted, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hres, ← Finset.sum_erase_add Finset.univ (fun j => w j • child v q i j) (Finset.mem_univ i)]
  have hc : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, w j • child v q i j) =
      ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, w j • v j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [child, (Finset.mem_erase.mp hj).1]
  rw [hc]
  simp only [child, ite_true, location]
  exact add_comm _ _

private theorem child_independent {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i : Fin 3) : AffineIndependent ℝ (child v q i) := by
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ (child v q i)).2
  intro a b ha hb he
  apply lifted_injective q i
  apply evaluate_injective_on_normalized hv ((lifted_sum q i a).trans ha) ((lifted_sum q i b).trans hb)
  rw [evaluate_lifted, evaluate_lifted, evaluate_eq_affineCombination _ _ ha,
    evaluate_eq_affineCombination _ _ hb, he]

private theorem weights_from_min (q : InteriorWeights) (i : Fin 3) (a : Weights)
    (ha : ∀ j, 0 ≤ a j)
    (hi : ∀ j, a i / q.weight i ≤ a j / q.weight j) :
    ∃ w : Weights, (∀ j, 0 ≤ w j) ∧ lifted q i w = a := by
  let t := a i / q.weight i
  let w (j : Fin 3) := if j = i then t else a j - t * q.weight j
  refine ⟨w, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simp only [w, hj, ite_true]
      exact div_nonneg (ha _) (q.pos _).le
    · simp only [w, hj, ite_false]
      exact sub_nonneg.mpr ((le_div_iff₀ (q.pos j)).mp (hi j))
  · funext j
    by_cases hj : j = i
    · subst j
      simp [lifted, w, residual, t, div_mul_cancel₀ _ (q.pos i).ne']
    · simp [lifted, w, residual, hj]

private theorem lifted_min (q : InteriorWeights) (i : Fin 3) {w : Weights}
    (h₀ : ∀ j, 0 ≤ w j) :
    ∀ j, lifted q i w i / q.weight i ≤ lifted q i w j / q.weight j := by
  intro j
  have hb : 0 ≤ residual i w j := by
    by_cases hji : j = i
    · simp [residual, hji]
    · simpa [residual, hji] using h₀ j
  have h_at : lifted q i w i / q.weight i = w i := by
    simp [lifted, residual, mul_div_cancel_right₀ _ (q.pos i).ne']
  rw [h_at]
  exact (le_div_iff₀ (q.pos j)).mpr (le_add_of_nonneg_right hb)

private theorem mem_child_iff {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i : Fin 3) {a : Weights} (ha₀ : ∀ j, 0 ≤ a j) (ha₁ : (∑ j, a j) = 1) :
    evaluate v a ∈ convexHull ℝ (Set.range (child v q i)) ↔
      ∀ j, a i / q.weight i ≤ a j / q.weight j := by
  constructor
  · intro h
    obtain ⟨w, h₀, h₁, hw⟩ := weights_of_hull (child_independent hv q i).injective h
    have he := evaluate_injective_on_normalized hv ((lifted_sum q i w).trans h₁) ha₁
      ((evaluate_lifted v q i w).trans hw)
    rw [← he]
    exact lifted_min q i h₀
  · intro hi
    obtain ⟨w, h₀, hwa⟩ := weights_from_min q i a ha₀ hi
    have h₁ : (∑ j, w j) = 1 := by rwa [← lifted_sum q i w, hwa]
    rw [← hwa, evaluate_lifted]
    exact evaluate_mem_hull (child v q i) h₀ h₁

private theorem child_hulls_cover {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) :
    convexHull ℝ (Set.range v) = ⋃ i : Fin 3, convexHull ℝ (Set.range (child v q i)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha₀, ha₁, rfl⟩ := weights_of_hull hv.injective hx
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun j => a j / q.weight j) Finset.univ_nonempty
    exact Set.mem_iUnion.mpr ⟨i, (mem_child_iff hv q i ha₀ ha₁).2
      (fun j => hi j (Finset.mem_univ j))⟩
  · apply Set.iUnion_subset
    intro i
    apply convexHull_min _ (convex_convexHull _ _)
    rintro y ⟨j, rfl⟩
    by_cases hj : j = i
    · simp only [child, hj, ite_true]
      exact evaluate_mem_hull v (fun j => (q.pos j).le) q.total
    · exact subset_convexHull ℝ _ ⟨j, by simp [child, hj]⟩

private theorem child_hull_subset {v : Fin 3 → Pt} (q : InteriorWeights) (i : Fin 3) :
    convexHull ℝ (Set.range (child v q i)) ⊆ convexHull ℝ (Set.range v) := by
  apply convexHull_min _ (convex_convexHull _ _)
  rintro x ⟨j, rfl⟩
  by_cases hj : j = i
  · simp only [child, hj, ite_true]
    exact evaluate_mem_hull v (fun j => (q.pos j).le) q.total
  · exact subset_convexHull ℝ _ ⟨j, by simp [child, hj]⟩

private theorem third_index (i j : Fin 3) (hij : i ≠ j) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;>
    first
    | contradiction
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

private theorem fin3_other_eq {i j k l : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) : l = k := by
  apply Fin.ext
  have h1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have h2 : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
  have h3 : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
  have h4 : (l : ℕ) ≠ i := fun h => hli (Fin.ext h)
  have h5 : (l : ℕ) ≠ j := fun h => hlj (Fin.ext h)
  omega

private theorem child_intersection_segment {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {x : Pt} (hi : x ∈ convexHull ℝ (Set.range (child v q i)))
    (hj : x ∈ convexHull ℝ (Set.range (child v q j))) :
    x ∈ segment ℝ (location v q) (v k) := by
  obtain ⟨a, ha₀, ha₁, rfl⟩ := weights_of_hull hv.injective (child_hull_subset q i hi)
  have hi' := (mem_child_iff hv q i ha₀ ha₁).mp hi
  have hj' := (mem_child_iff hv q j ha₀ ha₁).mp hj
  let t := a i / q.weight i
  let w (l : Fin 3) := a l - t * q.weight l
  have ht : 0 ≤ t := div_nonneg (ha₀ _) (q.pos _).le
  have hw (l : Fin 3) : 0 ≤ w l :=
    sub_nonneg.mpr ((le_div_iff₀ (q.pos l)).mp (hi' l))
  have hi₀ : w i = 0 := by
    dsimp [w, t]
    rw [div_mul_cancel₀ _ (q.pos i).ne', sub_self]
  have hj₀ : w j = 0 := by
    have hratio := le_antisymm (hj' i) (hi' j)
    exact sub_eq_zero.mpr ((div_eq_iff (q.pos j).ne').mp hratio)
  have hzero (l : Fin 3) (hl : l ≠ k) : w l = 0 := by
    by_cases hli : l = i
    · simpa [hli] using hi₀
    · by_cases hlj : l = j
      · simpa [hlj] using hj₀
      · exact False.elim (hl (fin3_other_eq hij hki hkj hli hlj))
  have hsum : t + ∑ l, w l = 1 := by
    simp [w, Finset.sum_sub_distrib, ← Finset.mul_sum, ha₁, q.total]
  have hsum₁ : (∑ l, w l) = w k := Finset.sum_eq_single k (fun l _ hl => hzero l hl) (by simp)
  have hsum₂ : (∑ l, w l • v l) = w k • v k :=
    Finset.sum_eq_single k (fun l _ hl => by rw [hzero l hl, zero_smul]) (by simp)
  rw [hsum₁] at hsum
  have hpoint : evaluate v a = t • location v q + w k • v k := by
    rw [← hsum₂]
    unfold evaluate location
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← mul_smul, ← add_smul]
    congr 1
    dsimp [w]
    ring
  rw [segment_eq_image]
  refine ⟨w k, ⟨hw k, by linarith⟩, ?_⟩
  change (1 - w k) • location v q + w k • v k = evaluate v a
  rw [show 1 - w k = t by linarith, hpoint]

private def cornerWeights (i : Fin 3) : Weights := fun j => if j = i then 1 else 0

private theorem corner_sum (i : Fin 3) : (∑ j, cornerWeights i j) = 1 := by
  simp [cornerWeights]

private theorem corner_evaluate (v : Fin 3 → Pt) (i : Fin 3) :
    evaluate v (cornerWeights i) = v i := by
  simp [evaluate, cornerWeights, ite_smul]

private theorem vertex_mem_child_iff {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i j : Fin 3) :
    v j ∈ convexHull ℝ (Set.range (child v q i)) ↔ j ≠ i := by
  constructor
  · intro h he
    subst j
    rw [← corner_evaluate v i] at h
    have hm := (mem_child_iff hv q i (a := cornerWeights i)
      (fun j => by unfold cornerWeights; split <;> norm_num) (corner_sum i)).mp h
    obtain ⟨j, hj, _⟩ := third_index i (i + 1) (by fin_cases i <;> decide)
    have hc := hm j
    simp only [cornerWeights, ite_true, hj, ite_false, zero_div] at hc
    exact (one_div_pos.mpr (q.pos i)).not_ge hc
  · intro h
    exact subset_convexHull ℝ _ ⟨j, by simp [child, h]⟩

private theorem center_not_vertex {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i : Fin 3) : location v q ≠ v i := by
  intro h
  have hm : location v q ∈ convexHull ℝ (Set.range (child v q i)) :=
    subset_convexHull ℝ _ ⟨i, by simp [child]⟩
  rw [h] at hm
  exact ((vertex_mem_child_iff hv q i i).mp hm) rfl

private theorem interior_weights_in_child (v : Fin 3 → Pt) {p q : InteriorWeights} {i : Fin 3}
    (h : ∀ j, j ≠ i → p.weight i / q.weight i < p.weight j / q.weight j) :
    ∃ w : InteriorWeights, location (child v q i) w = location v p := by
  have hl (j : Fin 3) : p.weight i / q.weight i ≤ p.weight j / q.weight j := by
    by_cases hj : j = i
    · simp [hj]
    · exact (h j hj).le
  obtain ⟨w, _, hw⟩ := weights_from_min q i p.weight (fun j => (p.pos j).le) hl
  have hieq := congrFun hw i
  simp only [lifted, residual, ite_true, add_zero] at hieq
  have hi : w i = p.weight i / q.weight i := (eq_div_iff (q.pos i).ne').2 hieq
  have hwpos (j : Fin 3) : 0 < w j := by
    by_cases hj : j = i
    · rw [hj, hi]
      exact div_pos (p.pos _) (q.pos _)
    · have hlt := (lt_div_iff₀ (q.pos j)).mp (h j hj)
      rw [← hi] at hlt
      have he := congrFun hw j
      simp only [lifted, residual, hj, ite_false] at he
      linarith
  have hsum : (∑ j, w j) = 1 := by rw [← lifted_sum q i w, hw, p.total]
  refine ⟨⟨w, hwpos, hsum⟩, ?_⟩
  change evaluate (child v q i) w = evaluate v p.weight
  rw [← evaluate_lifted, hw]

end OrderTriangle

namespace OrderTriangle

open SlopeFan

private noncomputable def vertices (v : Fin 3 → Pt) : Finset Pt := by
  classical
  exact Finset.univ.image v

@[simp] private theorem mem_vertices {v : Fin 3 → Pt} {x : Pt} :
    x ∈ vertices v ↔ ∃ j, v j = x := by
  classical
  simp [vertices]

@[simp] private theorem coe_vertices (v : Fin 3 → Pt) : (vertices v : Set Pt) = Set.range v := by
  ext x
  exact mem_vertices

private theorem vertices_card {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) : (vertices v).card = 3 := by
  classical
  rw [vertices, Finset.card_image_of_injective _ hv.injective]
  simp

@[simp] private theorem mem_child_vertices {v : Fin 3 → Pt} {q : InteriorWeights} {i : Fin 3} {x : Pt} :
    x ∈ vertices (child v q i) ↔ x = location v q ∨ ∃ j, j ≠ i ∧ v j = x := by
  rw [mem_vertices]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · left
      simpa [child, hji] using hj.symm
    · right
      exact ⟨j, hji, by simpa [child, hji] using hj⟩
  · rintro (rfl | ⟨j, hji, hj⟩)
    · exact ⟨i, by simp [child]⟩
    · exact ⟨j, by simpa [child, hji] using hj⟩

private theorem child_vertices_injective {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) : Function.Injective (fun i => vertices (child v q i)) := by
  intro i j h
  by_contra hij
  have hm : v i ∈ vertices (child v q j) := mem_child_vertices.mpr (Or.inr ⟨i, hij, rfl⟩)
  change vertices (child v q i) = vertices (child v q j) at h
  rw [← h] at hm
  exact (vertex_mem_child_iff hv q i i).mp
    (subset_convexHull ℝ _ (coe_vertices _ ▸ hm : v i ∈ Set.range (child v q i))) rfl

private noncomputable def children (v : Fin 3 → Pt) (q : InteriorWeights) : Finset (Finset Pt) := by
  classical
  exact Finset.univ.image (fun i => vertices (child v q i))

@[simp] private theorem mem_children {v : Fin 3 → Pt} {q : InteriorWeights} {T : Finset Pt} :
    T ∈ children v q ↔ ∃ i, vertices (child v q i) = T := by
  classical
  simp [children]

private theorem children_card {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (q : InteriorWeights) :
    (children v q).card = 3 := by
  classical
  rw [children, Finset.card_image_of_injective _ (child_vertices_injective hv q)]
  simp

private theorem children_cover {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) {p : Pt} (hp : p ∈ convexHull ℝ (vertices v : Set Pt)) :
    ∃ C ∈ children v q, p ∈ convexHull ℝ (C : Set Pt) := by
  rw [coe_vertices, child_hulls_cover hv q] at hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  exact ⟨_, mem_children.mpr ⟨i, rfl⟩, coe_vertices _ ▸ hi⟩

private theorem point_on_segment_eq_endpoint {X : Finset Pt} (hX : GeneralCloud X) {a b p : Pt}
    (ha : a ∈ X) (hb : b ∈ X) (hp : p ∈ X) (hab : a ≠ b)
    (hs : p ∈ segment ℝ a b) : p = a ∨ p = b := by
  by_contra! he
  apply hX ha hb hp hab he.1.symm he.2.symm
  have hspan : p ∈ affineSpan ℝ ({a, b} : Set Pt) :=
    convexHull_subset_affineSpan _ (segment_subset_convexHull (by simp) (by simp) hs)
  have hc := collinear_insert_of_mem_affineSpan_pair hspan
  exact hc.subset (by intro x hx; simpa only [Set.mem_insert_iff, Set.mem_singleton_iff,
    or_left_comm, or_comm, or_assoc] using hx)

private theorem children_separate {X : Finset Pt} (hX : GeneralCloud X) {v : Fin 3 → Pt}
    (hv : AffineIndependent ℝ v) (q : InteriorWeights)
    (hvertices : vertices v ⊆ X) (hq : location v q ∈ X)
    {C D : Finset Pt} (hC : C ∈ children v q) (hD : D ∈ children v q) (hne : C ≠ D)
    {p : Pt} (hp : p ∈ X) (hpC : p ∈ convexHull ℝ (C : Set Pt))
    (hpD : p ∈ convexHull ℝ (D : Set Pt)) : p ∈ C ∧ p ∈ D := by
  obtain ⟨i, rfl⟩ := mem_children.mp hC
  obtain ⟨j, rfl⟩ := mem_children.mp hD
  have hij : i ≠ j := fun h => hne (congrArg (fun k => vertices (child v q k)) h)
  obtain ⟨k, hki, hkj⟩ := third_index i j hij
  rw [coe_vertices] at hpC hpD
  have hs := child_intersection_segment hv q hij hki hkj hpC hpD
  rcases point_on_segment_eq_endpoint hX hq (hvertices (mem_vertices.mpr ⟨k, rfl⟩))
    hp (center_not_vertex hv q k) hs with rfl | rfl
  · exact ⟨mem_child_vertices.mpr (Or.inl rfl), mem_child_vertices.mpr (Or.inl rfl)⟩
  · exact ⟨mem_child_vertices.mpr (Or.inr ⟨k, hki, rfl⟩),
      mem_child_vertices.mpr (Or.inr ⟨k, hkj, rfl⟩)⟩

private theorem child_hull_uses_old_vertices {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i : Fin 3) {p : Pt} (hp : p ∈ vertices v)
    (hpC : p ∈ convexHull ℝ (vertices (child v q i) : Set Pt)) :
    p ∈ vertices (child v q i) := by
  obtain ⟨j, rfl⟩ := mem_vertices.mp hp
  rw [coe_vertices] at hpC
  exact mem_child_vertices.mpr (Or.inr ⟨j, (vertex_mem_child_iff hv q i j).mp hpC, rfl⟩)

private noncomputable def splitCells (cells : Finset (Finset Pt)) (v : Fin 3 → Pt)
    (q : InteriorWeights) : Finset (Finset Pt) := by
  classical
  exact cells.erase (vertices v) ∪ children v q

private theorem split_cell_cover {X R B : Finset Pt} {A : Set Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (hB : B ⊆ R)
    (D : CellCover X R B A) {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (hparent : vertices v ∈ D.cells) (q : InteriorWeights)
    (hqR : location v q ∈ R) (hqB : location v q ∉ B)
    (hanchor : ∀ i, ∃ j, j ≠ i ∧ v j ∈ A) :
    ∃ E : CellCover X R (insert (location v q) B) A,
      E.cells = splitCells D.cells v q ∧ E.cells.card = D.cells.card + 2 := by
  classical
  let old := D.cells.erase (vertices v)
  let K := children v q
  let cells := splitCells D.cells v q
  have hOld (C : Finset Pt) (hC : C ∈ old) : C ∈ D.cells := (Finset.mem_erase.mp hC).2
  have hOld_ne (C : Finset Pt) (hC : C ∈ old) : C ≠ vertices v := (Finset.mem_erase.mp hC).1
  have hPrim : vertices v ⊆ X := (D.vertices _ hparent).trans (hB.trans hR)
  have hCenters (C : Finset Pt) (hC : C ∈ K) : location v q ∈ C := by
    obtain ⟨i, rfl⟩ := mem_children.mp hC
    exact mem_child_vertices.mpr (Or.inl rfl)
  have hdisj : Disjoint old K := Finset.disjoint_left.mpr fun C hC hCK =>
    hqB (D.vertices C (hOld C hC) (hCenters C hCK))
  have hnewcount : cells.card = D.cells.card + 2 := by
    change (old ∪ K).card = D.cells.card + 2
    rw [Finset.card_union_of_disjoint hdisj]
    have hco : old.card = D.cells.card - 1 := Finset.card_erase_of_mem hparent
    have hck : K.card = 3 := children_card hv q
    have hpos : 0 < D.cells.card := Finset.card_pos.mpr ⟨_, hparent⟩
    omega
  have hnew_vertices (C : Finset Pt) (hc : C ∈ K) : C ⊆ insert (location v q) B := by
    obtain ⟨i, rfl⟩ := mem_children.mp hc
    intro x hx
    rcases mem_child_vertices.mp hx with he | ⟨j, _, rfl⟩
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (D.vertices _ hparent (mem_vertices.mpr ⟨j, rfl⟩))
  have hmix {C E : Finset Pt} (hc : C ∈ old) (he : E ∈ K) {p : Pt} (hp : p ∈ X)
      (hpC : p ∈ convexHull ℝ (C : Set Pt)) (hpE : p ∈ convexHull ℝ (E : Set Pt)) : p ∈ C ∧ p ∈ E := by
    obtain ⟨i, rfl⟩ := mem_children.mp he
    have hmem' : p ∈ convexHull ℝ (Set.range v) := child_hull_subset q i (coe_vertices _ ▸ hpE)
    have hmem := D.separate C (hOld C hc) (vertices v) hparent (hOld_ne C hc) p hp hpC
      (coe_vertices _ ▸ hmem')
    exact ⟨hmem.1, child_hull_uses_old_vertices hv q i hmem.2 hpE⟩
  refine ⟨⟨cells, ?_, ?_, ?_, ?_, ?_⟩, rfl, hnewcount⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact (D.vertices C (hOld C hC)).trans (Finset.subset_insert _ _)
    · exact hnew_vertices C hC
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact D.card_three C (hOld C hC)
    · obtain ⟨i, rfl⟩ := mem_children.mp hC
      exact vertices_card (child_independent hv q i)
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · exact D.incident C (hOld C hC)
    · obtain ⟨i, rfl⟩ := mem_children.mp hC
      obtain ⟨j, hji, hjA⟩ := hanchor i
      exact ⟨v j, mem_child_vertices.mpr (Or.inr ⟨j, hji, rfl⟩), hjA⟩
  · intro p hp hpB
    obtain ⟨C, hC, hpC⟩ := D.covers p hp (fun h => hpB (Finset.mem_insert_of_mem h))
    by_cases he : C = vertices v
    · subst C
      obtain ⟨E, hE, hpE⟩ := children_cover hv q hpC
      exact ⟨E, Finset.mem_union.mpr (Or.inr hE), hpE⟩
    · exact ⟨C, Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨he, hC⟩)), hpC⟩
  · intro C hC E hE hne p hp hpC hpE
    rcases Finset.mem_union.mp hC with hC | hC <;> rcases Finset.mem_union.mp hE with hE | hE
    · exact D.separate C (hOld C hC) E (hOld E hE) hne p hp hpC hpE
    · exact hmix hC hE hp hpC hpE
    · exact (hmix hE hC hp hpE hpC).symm
    · exact children_separate hX hv q hPrim (hR hqR) hC hE hne hp hpC hpE

private theorem interior_child_of_relation {X : Finset Pt} (hX : GeneralCloud X) {v : Fin 3 → Pt}
    (hv : AffineIndependent ℝ v) (hvertices : vertices v ⊆ X)
    {p q : InteriorWeights} {i : Fin 3} (hp : location v p ∈ X) (hq : location v q ∈ X)
    (hpq : location v p ≠ location v q) (h : relation i p q) :
    ∃ w : InteriorWeights, location (child v q i) w = location v p := by
  apply interior_weights_in_child v
  intro j hji
  have hle := relation_iff_min.mp h
  apply lt_of_le_of_ne (hle j)
  intro he
  have hmax (k : Fin 3) : p.weight j / q.weight j ≤ p.weight k / q.weight k := by
    rw [← he]
    exact hle k
  have hi : location v p ∈ convexHull ℝ (Set.range (child v q i)) :=
    (mem_child_iff hv q i (fun j => (p.pos j).le) p.total).2 hle
  have hj : location v p ∈ convexHull ℝ (Set.range (child v q j)) :=
    (mem_child_iff hv q j (fun j => (p.pos j).le) p.total).2 hmax
  obtain ⟨k, hki, hkj⟩ := third_index i j hji.symm
  have hs := child_intersection_segment hv q hji.symm hki hkj hi hj
  rcases point_on_segment_eq_endpoint hX hq (hvertices (mem_vertices.mpr ⟨k, rfl⟩))
    hp (center_not_vertex hv q k) hs with hc | hc
  · exact hpq hc
  · exact center_not_vertex hv p k hc

end OrderTriangle

namespace OrderTriangle

open SlopeFan

private def NestedOnEdge (i : Fin 3) : (Fin 3 → Pt) → List Pt → Prop
  | _, [] => True
  | v, p :: tail => ∃ q : InteriorWeights, location v q = p ∧ NestedOnEdge i (child v q i) tail

private theorem child_twice {v : Fin 3 → Pt} {p q w : InteriorWeights} {i : Fin 3}
    (h : location (child v q i) w = location v p) :
    child (child v q i) w i = child v p i := by
  funext j
  by_cases he : j = i
  · simp [child, he, h]
  · simp [child, he]

private theorem nested_after_first {X : Finset Pt} (hX : GeneralCloud X)
    {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (hvertices : vertices v ⊆ X)
    (i : Fin 3) (tail : List InteriorWeights) (q : InteriorWeights)
    (hnodup : ((q :: tail).map (location v)).Nodup)
    (hXpoints : ∀ p ∈ q :: tail, location v p ∈ X)
    (hchain : (q :: tail).Pairwise (fun a b => relation i b a)) :
    NestedOnEdge i (child v q i) (tail.map (location v)) := by
  induction tail generalizing q with
  | nil => trivial
  | cons p rest ih =>
    have hnodup₀ : location v q ∉ (p :: rest).map (location v) :=
      (List.nodup_cons.mp hnodup).1
    have hpq : location v p ≠ location v q := by
      intro he
      apply hnodup₀
      rw [← he]
      simp
    have h₁ := (List.pairwise_cons.mp hchain).1 p (by simp)
    have h₂ := (List.pairwise_cons.mp hchain).2
    obtain ⟨w, hw⟩ := interior_child_of_relation hX hv hvertices (hXpoints p (by simp))
      (hXpoints q (by simp)) hpq h₁
    change ∃ w : InteriorWeights, location (child v q i) w = location v p ∧
      NestedOnEdge i (child (child v q i) w i) (rest.map (location v))
    refine ⟨w, hw, ?_⟩
    rw [child_twice hw]
    exact ih p (List.nodup_cons.mp hnodup).2 (fun a ha => hXpoints a (List.mem_cons_of_mem _ ha)) h₂

private theorem nested_of_weight_chain {X : Finset Pt} (hX : GeneralCloud X)
    {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (hvertices : vertices v ⊆ X)
    (i : Fin 3) (chain : List InteriorWeights)
    (hnodup : (chain.map (location v)).Nodup)
    (hXpoints : ∀ p ∈ chain, location v p ∈ X)
    (hchain : chain.Pairwise (fun a b => relation i b a)) :
    NestedOnEdge i v (chain.map (location v)) := by
  cases chain with
  | nil => trivial
  | cons q tail =>
    exact ⟨q, rfl, nested_after_first hX hv hvertices i tail q hnodup hXpoints hchain⟩

private theorem insert_nested_chain {X R : Finset Pt} {A : Set Pt}
    (hX : GeneralCloud X) (hR : R ⊆ X) (i l r : Fin 3)
    (hlr : l ≠ r) (hli : l ≠ i) (hri : r ≠ i)
    (path : List Pt) {B : Finset Pt} (hB : B ⊆ R)
    (D : CellCover X R B A) {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (hparent : vertices v ∈ D.cells) (hlA : v l ∈ A) (hrA : v r ∈ A)
    (hpath : NestedOnEdge i v path) (hN : path.Nodup)
    (hNew : ∀ p ∈ path, p ∈ R ∧ p ∉ B) :
    ∃ E : CellCover X R (B ∪ path.toFinset) A,
      E.cells.card = D.cells.card + 2 * path.length ∧
      ∀ C ∈ D.cells, C ≠ vertices v → C ∈ E.cells := by
  classical
  induction path generalizing B v with
  | nil =>
    change ∃ E : CellCover X R (B ∪ ∅) A, E.cells.card = D.cells.card + 2 * 0 ∧
      ∀ C ∈ D.cells, C ≠ vertices v → C ∈ E.cells
    rw [Finset.union_empty]
    exact ⟨D, rfl, fun _ hC _ => hC⟩
  | cons p tail ih =>
    obtain ⟨q, rfl, htail⟩ := hpath
    obtain ⟨hpR, hpB⟩ := hNew (location v q) (by simp)
    have hmark : ∀ j, ∃ k, k ≠ j ∧ v k ∈ A := by
      intro j
      by_cases he : l = j
      · exact ⟨r, he ▸ hlr.symm, hrA⟩
      · exact ⟨l, he, hlA⟩
    obtain ⟨D', hD', hcount⟩ := split_cell_cover hX hR hB D hv hparent q hpR hpB hmark
    have hActive : vertices (child v q i) ∈ D'.cells := by
      rw [hD']
      exact Finset.mem_union.mpr (Or.inr (mem_children.mpr ⟨i, rfl⟩))
    have hB' : insert (location v q) B ⊆ R := Finset.insert_subset_iff.mpr ⟨hpR, hB⟩
    have hNew' : ∀ p ∈ tail, p ∈ R ∧ p ∉ insert (location v q) B := by
      intro x hx
      obtain ⟨hxR, hxB⟩ := hNew x (List.mem_cons_of_mem _ hx)
      refine ⟨hxR, ?_⟩
      intro he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact (List.nodup_cons.mp hN).1 hx
      · exact hxB he
    obtain ⟨E, hEcard, hEkeep⟩ :=
      ih hB' D' (child_independent hv q i) hActive
        (by simpa [child, hli] using hlA) (by simpa [child, hri] using hrA)
        htail (List.nodup_cons.mp hN).2 hNew'
    have hBaseEq :
        insert (location v q) B ∪ tail.toFinset = B ∪ ((location v q) :: tail).toFinset := by
      ext x
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [← hBaseEq]
    refine ⟨E, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro C hC hCne
      have hC' : C ∈ D'.cells := by
        rw [hD']
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hCne, hC⟩))
      have hne : C ≠ vertices (child v q i) := by
        intro he
        exact hpB (D.vertices C hC (he.symm ▸ mem_child_vertices.mpr (Or.inl rfl)))
      exact hEkeep C hC' hne

end OrderTriangle

namespace OrderTriangle

open SlopeFan

private theorem other_index (i : Fin 3) : ∃ j : Fin 3, j ≠ i := by
  fin_cases i <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

private theorem positive_weights_of_nonvertex {X : Finset Pt} (hX : GeneralCloud X)
    {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (hV : vertices v ⊆ X)
    {p : Pt} (hpX : p ∈ X) (hpV : p ∉ vertices v)
    (hp : p ∈ convexHull ℝ (vertices v : Set Pt)) :
    ∃ w : InteriorWeights, location v w = p := by
  classical
  rw [coe_vertices] at hp
  obtain ⟨w, h₀, h₁, rfl⟩ := weights_of_hull hv.injective hp
  refine ⟨⟨w, ?_, h₁⟩, rfl⟩
  intro i
  by_contra! hi
  have hi₀ : w i = 0 := le_antisymm hi (h₀ i)
  obtain ⟨j, hji⟩ := other_index i
  obtain ⟨k, hkj, hki⟩ := third_index j i hji
  have hzero (l : Fin 3) (hl : l ∉ ({j, k} : Finset (Fin 3))) : w l = 0 := by
    have hlj : l ≠ j := fun he => hl (by simp [he])
    have hlk : l ≠ k := fun he => hl (by simp [he])
    rw [fin3_other_eq hkj.symm hji.symm hki.symm hlj hlk, hi₀]
  have hsum : w j + w k = 1 := by
    rw [← Finset.sum_pair hkj.symm, Finset.sum_subset (Finset.subset_univ _)
      (fun l _ hl => hzero l hl), h₁]
  have hval : evaluate v w = w j • v j + w k • v k := by
    unfold evaluate
    rw [← Finset.sum_subset (s₁ := ({j, k} : Finset (Fin 3))) (Finset.subset_univ _)
      (fun l _ hl => by rw [hzero l hl, zero_smul]), Finset.sum_pair hkj.symm]
  have hs : evaluate v w ∈ segment ℝ (v j) (v k) := by
    rw [segment_eq_image]
    refine ⟨w k, ⟨h₀ k, by linarith [h₀ j]⟩, ?_⟩
    change (1 - w k) • v j + w k • v k = evaluate v w
    rw [show 1 - w k = w j by linarith, hval]
  rcases point_on_segment_eq_endpoint hX (hV (mem_vertices.mpr ⟨j, rfl⟩))
    (hV (mem_vertices.mpr ⟨k, rfl⟩)) hpX (fun he => hkj (hv.injective he).symm) hs with he | he
  · exact hpV (mem_vertices.mpr ⟨j, he.symm⟩)
  · exact hpV (mem_vertices.mpr ⟨k, he.symm⟩)

private theorem location_injective {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) :
    Function.Injective (location v) := by
  intro p q he
  have hw := evaluate_injective_on_normalized hv p.total q.total he
  cases p
  cases q
  simp_all

private theorem chain_to_descending_list {C : Finset InteriorWeights} {i : Fin 3}
    (hC : IsChain (relation i) (C : Set InteriorWeights)) :
    ∃ l : List InteriorWeights, l.Nodup ∧ (∀ p, p ∈ l ↔ p ∈ C) ∧ l.length = C.card ∧
      l.Pairwise (fun p q => relation i q p) := by
  classical
  let cmp (p q : ↥C) : Bool := decide (relation i q.val p.val)
  let sorted := C.attach.toList.mergeSort cmp
  have hperm : sorted.Perm C.attach.toList := List.mergeSort_perm _ _
  have hN : sorted.Nodup := hperm.nodup_iff.2 C.attach.nodup_toList
  have hP : sorted.Pairwise (fun p q => relation i q.val p.val) := by
    have hp := List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc => decide_eq_true (relation_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by
        have ht : relation i b.val a.val ∨ relation i a.val b.val := by
          by_cases h : a.val = b.val
          · exact Or.inl (h ▸ relation_refl i a.val)
          · exact (hC a.property b.property h).symm
        simpa [cmp] using ht)
      C.attach.toList
    simpa only [cmp, decide_eq_true_eq] using hp
  let l : List InteriorWeights := sorted.map Subtype.val
  refine ⟨l, hN.map Subtype.val_injective, ?_, ?_, List.pairwise_map.mpr hP⟩
  · intro p
    change p ∈ sorted.map Subtype.val ↔ p ∈ C
    rw [List.mem_map]
    constructor
    · rintro ⟨q, _, rfl⟩
      exact q.property
    · intro hp
      exact ⟨⟨p, hp⟩, hperm.mem_iff.mpr (by simp), rfl⟩
  · exact (List.length_map _).trans (hperm.length_eq.trans (by simp))

private theorem initial_cellCover {X R : Finset Pt} {v : Fin 3 → Pt}
    (hv : AffineIndependent ℝ v)
    (hHull : ∀ p ∈ R, p ∈ convexHull ℝ (vertices v : Set Pt)) :
    ∃ D : CellCover X R (vertices v) (Set.range v), D.cells = {vertices v} := by
  classical
  refine ⟨⟨{vertices v}, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact vertices_card hv
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact ⟨v 0, mem_vertices.mpr ⟨0, rfl⟩, Set.mem_range_self 0⟩
  · intro p hp _
    exact ⟨vertices v, Finset.mem_singleton_self _, hHull p hp⟩
  · intro C hC D hD hne
    rw [Finset.mem_singleton.mp hC, Finset.mem_singleton.mp hD] at hne
    exact False.elim (hne rfl)

private theorem triangle_order_refinement {X R : Finset Pt} (hX : GeneralCloud X) (hR : R ⊆ X)
    {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v) (hV : vertices v ⊆ R)
    (hHull : ∀ p ∈ R, p ∈ convexHull ℝ (vertices v : Set Pt)) :
    ∃ k : ℕ, (R \ vertices v).card ≤ k ^ 2 ∧
      Nonempty (CellRefinement X R (Set.range v) (R.card + k - 2)) := by
  classical
  obtain ⟨D, hD⟩ := initial_cellCover (X := X) hv hHull
  let I := R \ vertices v
  have hI : I.card + 3 = R.card := by
    simpa only [vertices_card hv] using Finset.card_sdiff_add_card_eq_card hV
  have hcount : D.cells.card = 1 := by simp [hD]
  by_cases hn : I.Nonempty
  · let w (x : ↥I) := Classical.choose (positive_weights_of_nonvertex hX hv
      (hV.trans hR) (hR (Finset.mem_sdiff.mp x.property).1) (Finset.mem_sdiff.mp x.property).2
      (hHull x (Finset.mem_sdiff.mp x.property).1))
    have hw (x : ↥I) : location v (w x) = x :=
      Classical.choose_spec (positive_weights_of_nonvertex hX hv (hV.trans hR)
        (hR (Finset.mem_sdiff.mp x.property).1) (Finset.mem_sdiff.mp x.property).2
        (hHull x (Finset.mem_sdiff.mp x.property).1))
    have hw_inj : Function.Injective w := fun x y he =>
      Subtype.ext ((hw x).symm.trans ((congrArg (location v) he).trans (hw y)))
    let S := I.attach.image w
    have hS : S.card = I.card := by
      rw [show S = I.attach.image w from rfl, Finset.card_image_of_injective _ hw_inj]
      simp
    have hS₀ : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ Finset.card_pos.mpr hn)
    obtain ⟨i, C, hCS, hm, hC⟩ := square_root_chain S hS₀
    obtain ⟨chain, hnChain, hpoints, hlen, horder⟩ := chain_to_descending_list hC
    let path := chain.map (location v)
    have hlpath : path.length = C.card := (List.length_map _).trans hlen
    have hN : path.Nodup := hnChain.map (location_injective hv)
    have hM (p : InteriorWeights) (hp : p ∈ chain) : location v p ∈ I := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (hCS ((hpoints p).mp hp))
      simpa only [hw] using x.property
    have hpX (p : InteriorWeights) (hp : p ∈ chain) : location v p ∈ X :=
      hR (Finset.mem_sdiff.mp (hM p hp)).1
    have hNested : NestedOnEdge i v path :=
      nested_of_weight_chain hX hv (hV.trans hR) i chain hN hpX horder
    have hNew (p : Pt) (hp : p ∈ path) : p ∈ R ∧ p ∉ vertices v := by
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hp
      exact Finset.mem_sdiff.mp (hM w' hw')
    obtain ⟨l, hli⟩ := other_index i
    obtain ⟨r, hrl, hri⟩ := third_index l i hli
    obtain ⟨E, hE, _⟩ := insert_nested_chain hX hR i l r hrl.symm hli hri path hV D hv
      (by simp [hD]) (Set.mem_range_self _) (Set.mem_range_self _) hNested hN hNew
    have hBase : vertices v ∪ path.toFinset ⊆ R := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hV h
      · exact (hNew p (List.mem_toFinset.mp h)).1
    have hd : Disjoint (vertices v) path.toFinset := Finset.disjoint_left.mpr fun _ hp h =>
      (hNew _ (List.mem_toFinset.mp h)).2 hp
    have hBcard : (vertices v ∪ path.toFinset).card = 3 + C.card := by
      rw [Finset.card_union_of_disjoint hd, vertices_card hv, List.toFinset_card_of_nodup hN, hlpath]
    have hrem := Finset.card_sdiff_add_card_eq_card hBase
    have hR' : E.cells.card + (R \ (vertices v ∪ path.toFinset)).card = R.card + C.card - 2 := by
      rw [hE, hcount, hlpath]
      omega
    refine ⟨C.card, ?_, ?_⟩
    · exact hS ▸ hm
    · rw [← hR']
      exact cellCover_refinement hX hR hBase E
  · have hI₀ : I.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    refine ⟨0, by simpa [I] using hI₀.le, ?_⟩
    have heq : D.cells.card + I.card = R.card + 0 - 2 := by omega
    rw [← heq]
    exact cellCover_refinement hX hR hV D

end OrderTriangle

namespace SlopeFan

private def cross (o u v : Pt) : ℝ :=
  (u.1 - o.1) * (v.2 - o.2) - (u.2 - o.2) * (v.1 - o.1)

private noncomputable def leftWeight (o u v p : Pt) : ℝ := cross o p v / cross o u v

private noncomputable def rightWeight (o u v p : Pt) : ℝ := cross o u p / cross o u v

private theorem oriented_cross_pos {o u v : Pt}
    (hu : o.1 < u.1) (hv : o.1 < v.1) (hs : slope o u < slope o v) :
    0 < cross o u v := by
  have h := (div_lt_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hv)).mp hs
  exact sub_pos.mpr (by simpa only [mul_comm (u.1 - o.1)] using h)

private theorem weight_formula {o u v p : Pt} (hd : cross o u v ≠ 0) :
    p = (1 - leftWeight o u v p - rightWeight o u v p) • o +
      leftWeight o u v p • u + rightWeight o u v p • v := by
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, leftWeight, rightWeight]
    field_simp
    unfold cross
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, leftWeight, rightWeight]
    field_simp
    unfold cross
    ring

private theorem nonneg_leftWeight_iff {o u v p : Pt} (hd : 0 < cross o u v)
    (hv : o.1 < v.1) (hp : o.1 < p.1) :
    0 ≤ leftWeight o u v p ↔ slope o p ≤ slope o v := by
  rw [leftWeight, le_div_iff₀ hd, zero_mul, slope, slope,
    div_le_div_iff₀ (sub_pos.mpr hp) (sub_pos.mpr hv)]
  unfold cross
  constructor <;> intro h <;> nlinarith

private theorem nonneg_rightWeight_iff {o u v p : Pt} (hd : 0 < cross o u v)
    (hu : o.1 < u.1) (hp : o.1 < p.1) :
    0 ≤ rightWeight o u v p ↔ slope o u ≤ slope o p := by
  rw [rightWeight, le_div_iff₀ hd, zero_mul, slope, slope,
    div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hp)]
  unfold cross
  constructor <;> intro h <;> nlinarith

private theorem triangle_of_weights {o u v p : Pt} (hd : cross o u v ≠ 0)
    (hu : 0 ≤ leftWeight o u v p) (hv : 0 ≤ rightWeight o u v p)
    (hs : leftWeight o u v p + rightWeight o u v p ≤ 1) :
    p ∈ convexHull ℝ ({o, u, v} : Set Pt) := by
  let a := leftWeight o u v p
  let b := rightWeight o u v p
  let w : Fin 3 → ℝ := ![1 - a - b, a, b]
  let z : Fin 3 → Pt := ![o, u, v]
  apply mem_convexHull_of_exists_fintype w z
  · intro i
    fin_cases i
    · change 0 ≤ 1 - a - b
      linarith
    · exact hu
    · exact hv
  · rw [Fin.sum_univ_three]
    change (1 - a - b) + a + b = 1
    ring
  · intro i
    fin_cases i <;> simp [z]
  · rw [Fin.sum_univ_three]
    exact (weight_formula hd).symm

private theorem convex_weight_sublevel (o u v : Pt) :
    Convex ℝ {p | leftWeight o u v p + rightWeight o u v p ≤ 1} := by
  intro x hx y hy a b ha hb hab
  have hfst : (a • x + b • y).1 - o.1 = a * (x.1 - o.1) + b * (y.1 - o.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination o.1 * hab
  have hsnd : (a • x + b • y).2 - o.2 = a * (x.2 - o.2) + b * (y.2 - o.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination o.2 * hab
  have hA : leftWeight o u v (a • x + b • y) =
      a * leftWeight o u v x + b * leftWeight o u v y := by
    unfold leftWeight cross
    rw [hfst, hsnd]
    ring
  have hB : rightWeight o u v (a • x + b • y) =
      a * rightWeight o u v x + b * rightWeight o u v y := by
    unfold rightWeight cross
    rw [hfst, hsnd]
    ring
  change leftWeight o u v (a • x + b • y) + rightWeight o u v (a • x + b • y) ≤ 1
  rw [hA, hB]
  exact
    calc
      _ = a * (leftWeight o u v x + rightWeight o u v x) +
          b * (leftWeight o u v y + rightWeight o u v y) := by ring
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by simpa using hab

private theorem extreme_lower_weight_sum_le {K : Set Pt} (hK : Convex ℝ K)
    {o u v p : Pt} (ho : o ∈ K) (hu : u ∈ K.extremePoints ℝ)
    (hv : v ∈ K) (hp : p ∈ K) (hne : p ≠ u) {a b : ℝ}
    (hformula : p = (1 - a - b) • o + a • u + b • v) (hb : b < 0) :
    a + b ≤ 1 := by
  by_contra! hs
  have ha : 1 < a := by linarith
  have ha₀ : 0 < a := by linarith
  let t : ℝ := 1 / a
  let c : ℝ := -b / a
  let d : ℝ := (a + b - 1) / a
  have ht : 0 < t := one_div_pos.mpr ha₀
  have ht₁ : t < 1 := (div_lt_one ha₀).mpr ha
  have hpos : 0 < 1 - t := sub_pos.mpr ht₁
  have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr hb.le) ha₀.le
  have hd : 0 ≤ d := div_nonneg (by linarith) ha₀.le
  have hsum : c + d = 1 - t := by
    dsimp [c, d, t]
    field_simp
    ring
  let z : Pt := (c / (1 - t)) • v + (d / (1 - t)) • o
  have hz : z ∈ K :=
    hK hv ho (div_nonneg hc hpos.le) (div_nonneg hd hpos.le)
      (by rw [← add_div, hsum, div_self hpos.ne'])
  have hcomb : t • p + (1 - t) • z = u := by
    have hz' : (1 - t) • z = c • v + d • o := by
      dsimp [z]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne', mul_div_cancel₀ _ hpos.ne']
    rw [hz', hformula]
    apply Prod.ext
    · simp only [Prod.fst_add]
      dsimp [t, c, d]
      field_simp
      ring
    · simp only [Prod.snd_add]
      dsimp [t, c, d]
      field_simp
      ring
  have hseg : u ∈ openSegment ℝ p z := ⟨t, 1 - t, ht, hpos, by ring, hcomb⟩
  exact hne ((mem_extremePoints_iff_left.mp hu).2 p hp z hz hseg)

private theorem extreme_support_of_slope_gap {K : Set Pt} (hK : Convex ℝ K)
    {o u v p : Pt} (ho : o ∈ K) (hu : u ∈ K.extremePoints ℝ)
    (hv : v ∈ K.extremePoints ℝ) (hp : p ∈ K)
    (hu₁ : o.1 < u.1) (hv₁ : o.1 < v.1) (horder : slope o u < slope o v)
    (hgap : p = o ∨ o.1 < p.1 ∧
      (slope o p < slope o u ∨ p = u ∨ p = v ∨ slope o v < slope o p)) :
    leftWeight o u v p + rightWeight o u v p ≤ 1 := by
  have hd := oriented_cross_pos hu₁ hv₁ horder
  rcases hgap with rfl | ⟨hpos, hgap⟩
  · simp [leftWeight, rightWeight, cross]
  rcases hgap with hbelow | rfl | rfl | habove
  · have hb : rightWeight o u v p < 0 := lt_of_not_ge
      (fun h => hbelow.not_ge ((nonneg_rightWeight_iff hd hu₁ hpos).mp h))
    have hne : p ≠ u := fun he => (lt_irrefl _) (he ▸ hbelow)
    exact extreme_lower_weight_sum_le hK ho hu hv.1 hp hne (weight_formula hd.ne') hb
  · unfold leftWeight rightWeight
    rw [div_self hd.ne', show cross o p p = 0 by unfold cross; ring, zero_div, add_zero]
  · unfold leftWeight rightWeight
    rw [div_self hd.ne', show cross o p p = 0 by unfold cross; ring, zero_div, zero_add]
  · have ha : leftWeight o u v p < 0 := lt_of_not_ge
      (fun h => habove.not_ge ((nonneg_leftWeight_iff hd hv₁ hpos).mp h))
    have hne : p ≠ v := fun he => (lt_irrefl _) (he ▸ habove)
    have hformula : p = (1 - rightWeight o u v p - leftWeight o u v p) • o +
        rightWeight o u v p • v + leftWeight o u v p • u := by
      have h₁ := weight_formula (u := u) (v := v) (p := p) hd.ne'
      simpa only [sub_sub, add_comm (leftWeight o u v p) (rightWeight o u v p), add_assoc,
        add_comm (leftWeight o u v p • u) (rightWeight o u v p • v)] using h₁
    have hs := extreme_lower_weight_sum_le hK ho hv hu.1 hp hne hformula ha
    linarith

end SlopeFan

namespace SlopeFan

namespace OrderedSide

variable {H : Finset Pt} {o : Pt} (S : OrderedSide H o true)

private theorem bracket (hm : 2 ≤ S.length) {x : ℝ}
    (hlo : slope o (S.point (S.first (by omega))) ≤ x)
    (hhi : x ≤ slope o (S.point (S.last (by omega)))) :
    ∃ i : Fin (S.length - 1),
      slope o (S.point (before i)) ≤ x ∧ x ≤ slope o (S.point (after i)) := by
  classical
  let good := (Finset.univ : Finset (Fin S.length)).filter (fun j => slope o (S.point j) ≤ x)
  have hg₀ : good.Nonempty :=
    ⟨S.first (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩⟩
  let j := good.max' hg₀
  have hj : slope o (S.point j) ≤ x := (Finset.mem_filter.mp (Finset.max'_mem good hg₀)).2
  by_cases hed : (j : ℕ) < S.length - 1
  · let i : Fin (S.length - 1) := ⟨j, hed⟩
    have hi : before i = j := rfl
    have hnext : ¬ slope o (S.point (after i)) ≤ x := by
      intro hn
      have hj' : after i ≤ j := Finset.le_max' good _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      change (j : ℕ) + 1 ≤ (j : ℕ) at hj'
      omega
    exact ⟨i, hi.symm ▸ hj, (lt_of_not_ge hnext).le⟩
  · let i : Fin (S.length - 1) := ⟨S.length - 2, by omega⟩
    have hjLast : j = S.last (by omega) := by
      apply Fin.ext
      change (j : ℕ) = S.length - 1
      omega
    have hiR : after i = S.last (by omega) := by
      apply Fin.ext
      change S.length - 2 + 1 = S.length - 1
      omega
    refine ⟨i, ?_, hiR.symm ▸ hhi⟩
    have hidx : before i ≤ j := by
      rw [hjLast]
      change S.length - 2 ≤ S.length - 1
      omega
    exact (S.order.monotone hidx).trans hj

private theorem hull_in_slope_band (hm : 0 < S.length)
    (_ho : o ∈ H) (hside : ∀ p ∈ H, p ≠ o → o.1 < p.1) :
    convexHull ℝ (H : Set Pt) ⊆
      wedge o (slope o (S.point (S.first hm))) (slope o (S.point (S.last hm))) := by
  apply convexHull_min _ (convex_wedge _ _ _)
  intro p hp
  by_cases hpo : p = o
  · subst p
    simp [wedge]
  obtain ⟨j, rfl⟩ := S.covers p hp (hside p hp hpo)
  have hs : 0 < (S.point j).1 - o.1 := sub_pos.mpr (S.side j)
  refine ⟨hs.le, ?_, ?_⟩
  · exact (le_div_iff₀ hs).mp (S.first_le hm j)
  · exact (div_le_iff₀ hs).mp (S.le_last hm j)

private theorem support_between_neighbors
    (ho : o ∈ H) (hside : ∀ p ∈ H, p ≠ o → o.1 < p.1)
    (hext : ∀ p ∈ H, p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ)
    (i : Fin (S.length - 1)) :
    convexHull ℝ (H : Set Pt) ⊆
      {p | leftWeight o (S.point (before i)) (S.point (after i)) p +
        rightWeight o (S.point (before i)) (S.point (after i)) p ≤ 1} := by
  apply convexHull_min _ (convex_weight_sublevel _ _ _)
  intro p hp
  refine extreme_support_of_slope_gap (convex_convexHull ℝ _) (subset_convexHull ℝ _ ho)
    (hext _ (S.member _)) (hext _ (S.member _)) (subset_convexHull ℝ _ hp)
    (S.side _) (S.side _) (S.endpoints_order i) ?_
  by_cases he : p = o
  · exact Or.inl he
  have hs := hside p hp he
  refine Or.inr ⟨hs, ?_⟩
  by_cases hbelow : slope o p < slope o (S.point (before i))
  · exact Or.inl hbelow
  by_cases habove : slope o (S.point (after i)) < slope o p
  · exact Or.inr (Or.inr (Or.inr habove))
  rcases S.no_gap i hp hs (le_of_not_gt hbelow) (le_of_not_gt habove) with hu | hv
  · exact Or.inr (Or.inl hu)
  · exact Or.inr (Or.inr (Or.inl hv))

private theorem triangles_cover_hull (hlen : 2 ≤ S.length)
    (ho : o ∈ H) (hside : ∀ p ∈ H, p ≠ o → o.1 < p.1)
    (hext : ∀ p ∈ H, p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ)
    {p : Pt} (hp : p ∈ convexHull ℝ (H : Set Pt)) :
    ∃ T ∈ S.triangles, p ∈ convexHull ℝ (T : Set Pt) := by
  classical
  by_cases hpo : p = o
  · subst p
    let i : Fin (S.length - 1) := ⟨0, by omega⟩
    exact ⟨S.triangle i, S.mem_triangles.mpr ⟨i, rfl⟩,
      subset_convexHull ℝ _ (S.triangle_valid ho i).1⟩
  · obtain ⟨hpos, hmin, hmax⟩ :=
      slope_in_wedge (S.hull_in_slope_band (by omega) ho hside hp) hpo
    obtain ⟨i, hleft, hright⟩ := S.bracket hlen hmin hmax
    have hd := oriented_cross_pos (S.side (before i)) (S.side (after i)) (S.endpoints_order i)
    refine ⟨S.triangle i, S.mem_triangles.mpr ⟨i, rfl⟩, ?_⟩
    rw [triangle, coe_tri]
    exact triangle_of_weights hd.ne'
      ((nonneg_leftWeight_iff hd (S.side _) hpos).mpr hright)
      ((nonneg_rightWeight_iff hd (S.side _) hpos).mpr hleft)
      (S.support_between_neighbors ho hside hext i hp)

private theorem common_vertex_of_le {X : Finset Pt} (hX : GeneralCloud X) (hHX : H ⊆ X)
    (ho : o ∈ H) {i j : Fin (S.length - 1)} (hij : i < j) {p : Pt} (hpX : p ∈ X)
    (hpi : p ∈ convexHull ℝ (S.triangle i : Set Pt))
    (hpj : p ∈ convexHull ℝ (S.triangle j : Set Pt)) :
    p ∈ S.triangle i ∧ p ∈ S.triangle j := by
  classical
  by_cases hpo : p = o
  · subst p
    exact ⟨(S.triangle_valid ho i).1, (S.triangle_valid ho j).1⟩
  simp only [triangle, coe_tri] at hpi hpj
  have hseq : after i ≤ before j := Nat.succ_le_of_lt hij
  obtain ⟨hpos, hsi, hsj⟩ :=
    intersection_slopes (S.side (before i)) (S.side (after i)) (S.side (before j)) (S.side (after j))
      (S.endpoints_order i).le (S.endpoints_order j).le (S.order.monotone hseq) hpi hpj hpo
  have eq_of_shared_slope (k : Fin S.length) (hk : slope o p = slope o (S.point k)) :
      p = S.point k := by
    by_contra hpne
    exact hX (hHX ho) (hHX (S.member k)) hpX (onSide_ne (S.side k)).symm (fun he => hpo he.symm) (fun he => hpne he.symm)
      (shared_slope_collinear hpos (S.side k) hk)
  exact ⟨by simp [triangle, tri, eq_of_shared_slope _ hsi],
    by simp [triangle, tri, eq_of_shared_slope _ hsj]⟩

private theorem triangles_separate {X : Finset Pt} (hX : GeneralCloud X) (hHX : H ⊆ X)
    (ho : o ∈ H) {C D : Finset Pt} (hC : C ∈ S.triangles) (hD : D ∈ S.triangles)
    (hne : C ≠ D) {p : Pt} (hpX : p ∈ X)
    (hpC : p ∈ convexHull ℝ (C : Set Pt)) (hpD : p ∈ convexHull ℝ (D : Set Pt)) :
    p ∈ C ∧ p ∈ D := by
  obtain ⟨i, rfl⟩ := S.mem_triangles.mp hC
  obtain ⟨j, rfl⟩ := S.mem_triangles.mp hD
  rcases lt_trichotomy i j with hi | rfl | hj
  · exact S.common_vertex_of_le hX hHX ho hi hpX hpC hpD
  · exact False.elim (hne rfl)
  · exact (S.common_vertex_of_le hX hHX ho hj hpX hpD hpC).symm

end OrderedSide

private theorem normalized_hull_fan {X R H : Finset Pt} {o : Pt}
    (hX : GeneralCloud X) (hRX : R ⊆ X) (hHR : H ⊆ R) (ho : o ∈ H) (hH : 3 ≤ H.card)
    (hside : ∀ p ∈ H, p ≠ o → o.1 < p.1)
    (hHull : (R : Set Pt) ⊆ convexHull ℝ (H : Set Pt))
    (hext : ∀ p ∈ H, p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ) :
    ∃ D : CellCover X R H (H : Set Pt), D.cells.card = H.card - 2 := by
  classical
  let S := orderedHalf hX (hHR.trans hRX) ho true
  have hh : half H o true = H.erase o := by
    ext p
    rw [mem_half, Finset.mem_erase]
    exact ⟨fun h => ⟨onSide_ne h.2, h.1⟩, fun h => ⟨h.2, hside p h.2 h.1⟩⟩
  have hlen : S.length = H.card - 1 := by
    change (orderedHalf hX (hHR.trans hRX) ho true).length = _
    rw [orderedHalf_length, hh, Finset.card_erase_of_mem ho]
  have hlen' : 2 ≤ S.length := by omega
  have hv (T : Finset Pt) (hT : T ∈ S.triangles) : TriValid H o T := by
    obtain ⟨i, rfl⟩ := S.mem_triangles.mp hT
    exact S.triangle_valid ho i
  refine ⟨⟨S.triangles, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T hT p hp
    have hp' : p ∈ (T : Set Pt) := hp
    rw [← (hv T hT).2.2] at hp'
    exact hp'.1
  · intro T hT
    exact (hv T hT).2.1
  · intro T hT
    exact ⟨o, (hv T hT).1, ho⟩
  · intro p hp _
    exact S.triangles_cover_hull hlen' ho hside hext (hHull hp)
  · intro C hC E hE hne p hp hpC hpE
    exact S.triangles_separate hX (hHR.trans hRX) ho hC hE hne hp hpC hpE
  · rw [S.triangles_card, hlen]
    omega

end SlopeFan

namespace SlopeFan

private theorem exists_injective_shear_projection (X : Finset Pt) :
    ∃ a : ℝ, Set.InjOn (fun p => (shear a p).1) (X : Set Pt) := by
  classical
  let Y := (X.product X).image (fun t : Pt × Pt => t.1 - t.2)
  obtain ⟨a, ha⟩ := exists_generic_axis Y (0 : Pt)
  refine ⟨a, ?_⟩
  intro p hp q hq hpq
  by_contra hne
  have hm : p - q ∈ Y :=
    Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
  have he := ha (p - q) hm (sub_ne_zero.mpr hne)
  apply he
  change p.1 + a * p.2 = q.1 + a * q.2 at hpq
  change p.1 - q.1 - 0 + a * (p.2 - q.2 - 0) = 0
  linarith

private theorem extreme_image {K : Set Pt} {p : Pt} (hp : p ∈ K.extremePoints ℝ)
    (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    f p ∈ (f '' K).extremePoints ℝ := by
  apply mem_extremePoints_iff_left.mpr
  refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hseg
  rw [openSegment_eq_image] at hseg
  obtain ⟨t, ht, he⟩ := hseg
  have he' : (1 - t) • a + t • b = p :=
    hf (by simpa only [map_add, map_smul] using he)
  have hseg' : p ∈ openSegment ℝ a b :=
    (openSegment_eq_image ℝ a b).symm ▸ (show p ∈ _ from ⟨t, ht, he'⟩)
  exact congrArg f ((mem_extremePoints_iff_left.mp hp).2 a ha b hb hseg')

private theorem image_finset_injective (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    Function.Injective (fun T : Finset Pt => T.image f) := by
  classical
  intro C D he
  have hs (U V : Finset Pt) (hUV : U.image f = V.image f) : U ⊆ V := by
    intro x hx
    have hx' : f x ∈ U.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [hUV] at hx'
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx'
    exact hf hxy ▸ hy
  exact Finset.Subset.antisymm (hs C D he) (hs D C he.symm)

private theorem mem_image_hull {T : Finset Pt} {p : Pt}
    (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    f p ∈ convexHull ℝ (T.image f : Set Pt) ↔ p ∈ convexHull ℝ (T : Set Pt) := by
  classical
  rw [Finset.coe_image, ← f.image_convexHull]
  constructor
  · rintro ⟨q, hq, hpq⟩
    exact hf hpq ▸ hq
  · intro h
    exact ⟨p, h, rfl⟩

private noncomputable def CellCover.map {X R B : Finset Pt} {A : Set Pt}
    (D : CellCover X R B A) (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    CellCover (X.image f) (R.image f) (B.image f) (f '' A) := by
  classical
  let transform (C : Finset Pt) := C.image f
  refine ⟨D.cells.image transform, ?_, ?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.image_mono f (D.vertices E hE)
  · intro C hC
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
    exact (Finset.card_image_of_injective E hf).trans (D.card_three E hE)
  · intro C hC
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨a, ha, haA⟩ := D.incident E hE
    exact ⟨f a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, ⟨a, haA, rfl⟩⟩
  · intro p hp hB
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨C, hC, hpC⟩ := D.covers x hx (fun h => hB (Finset.mem_image.mpr ⟨x, h, rfl⟩))
    exact ⟨transform C, Finset.mem_image.mpr ⟨C, hC, rfl⟩, (mem_image_hull f hf).mpr hpC⟩
  · intro C hC E hE hne p hp hpC hpE
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hxT, hxU⟩ := D.separate T hT U hU (fun he => hne (congrArg transform he))
      x hx ((mem_image_hull f hf).mp hpC) ((mem_image_hull f hf).mp hpE)
    exact ⟨Finset.mem_image.mpr ⟨x, hxT, rfl⟩, Finset.mem_image.mpr ⟨x, hxU, rfl⟩⟩

private theorem CellCover.card_map {X R B : Finset Pt} {A : Set Pt}
    (D : CellCover X R B A) (f : Pt →ₗ[ℝ] Pt) (hf : Function.Injective f) :
    (D.map f hf).cells.card = D.cells.card := by
  classical
  exact Finset.card_image_of_injective D.cells (image_finset_injective f hf)

private theorem outer_cells_exist {X R H : Finset Pt}
    (hX : GeneralCloud X) (hRX : R ⊆ X) (hHR : H ⊆ R) (hH : 3 ≤ H.card)
    (hHull : (R : Set Pt) ⊆ convexHull ℝ (H : Set Pt))
    (hext : ∀ p ∈ H, p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ) :
    ∃ D : CellCover X R H (H : Set Pt), D.cells.card = H.card - 2 := by
  classical
  obtain ⟨a, ha⟩ := exists_injective_shear_projection X
  let f := shear a
  let g := shear (-a)
  have hf : Function.Injective f := shear_injective a
  have hg : Function.Injective g := shear_injective (-a)
  have hgf : Function.LeftInverse g f := shear_undo a
  let X' := X.image f
  let R' := R.image f
  let H' := H.image f
  have hcard : H'.card = H.card := Finset.card_image_of_injective H hf
  have hn : H'.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image H' Prod.fst hn
  have hside : ∀ p ∈ H', p ≠ o → o.1 < p.1 := by
    intro p hp hne
    apply lt_of_le_of_ne (hmin p hp)
    intro he
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨o₀, ho₀, rfl⟩ := Finset.mem_image.mp ho
    exact hne (congrArg f (ha (hRX (hHR hp₀)) (hRX (hHR ho₀)) he.symm))
  have hHull' : (R' : Set Pt) ⊆ convexHull ℝ (H' : Set Pt) := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_image_hull f hf).mpr (hHull hr)
  have hext' : ∀ p ∈ H', p ∈ (convexHull ℝ (H' : Set Pt)).extremePoints ℝ := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hex := extreme_image (hext z hz) f hf
    rwa [f.image_convexHull, ← Finset.coe_image] at hex
  obtain ⟨D, hD⟩ := normalized_hull_fan (general_image hX f g hgf) (Finset.image_mono f hRX)
    (Finset.image_mono f hHR) ho (hcard.symm ▸ hH) hside hHull' hext'
  have hmap (S : Finset Pt) : (S.image f).image g = S := by
    rw [Finset.image_image, show g ∘ f = id from funext hgf, Finset.image_id]
  have hA : g '' (H' : Set Pt) = (H : Set Pt) := by
    rw [← Finset.coe_image]
    exact congrArg (fun C : Finset Pt => (C : Set Pt)) (hmap H)
  have hfam : ∃ E : CellCover (X'.image g) (R'.image g) (H'.image g) (g '' (H' : Set Pt)),
      E.cells.card = H.card - 2 := ⟨D.map g hg, (D.card_map g hg).trans (hcard ▸ hD)⟩
  rwa [hmap X, hmap R, hmap H, hA] at hfam

end SlopeFan

namespace Layers

/-- Separate local square bounds combine without losing the Order Lemma
constant when the convex hull is first split into triangles. -/
private theorem sqrt_sum_le_sum_of_sq_bounds {ι : Type*} (cells : Finset ι) (m k : ι → ℕ)
    (h : ∀ i ∈ cells, m i ≤ k i ^ 2) :
    Real.sqrt (∑ i ∈ cells, (m i : ℝ)) ≤ ∑ i ∈ cells, (k i : ℝ) := by
  let total : ℝ := ∑ i ∈ cells, (k i : ℝ)
  have hnonneg : 0 ≤ total := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hterm (i : ι) (hi : i ∈ cells) : (m i : ℝ) ≤ (k i : ℝ) * total := by
    have hk : (k i : ℝ) ≤ total := Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hi
    have hm : (m i : ℝ) ≤ (k i : ℝ) ^ 2 := by exact_mod_cast h i hi
    exact hm.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))
  have hsum : (∑ i ∈ cells, (m i : ℝ)) ≤ total ^ 2 := by
    rw [pow_two, show total * total = ∑ i ∈ cells, (k i : ℝ) * total from Finset.sum_mul ..]
    exact Finset.sum_le_sum hterm
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hnonneg)

end Layers

namespace SlopeFan

open OrderTriangle

private theorem enumerate_triangle {C : Finset Pt} (hC : C.card = 3) :
    ∃ v : Fin 3 → Pt, Function.Injective v ∧ vertices v = C := by
  classical
  let e := (Finset.equivFinOfCardEq hC).symm
  let v : Fin 3 → Pt := fun i => (e i).val
  refine ⟨v, Subtype.val_injective.comp e.injective, ?_⟩
  ext x
  rw [mem_vertices]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).property, fun hx =>
    ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩

private theorem CellCover.order_refinement {X R H : Finset Pt}
    (hX : Layers.General X) (hR : R ⊆ X) (hH : H ⊆ R)
    (D : CellCover X R H (H : Set Pt)) :
    ∃ m k : ℕ, (R \ H).card ≤ m ∧ Real.sqrt (m : ℝ) ≤ k ∧
      Nonempty (CellRefinement X R (H : Set Pt) (D.cells.card + m + k)) := by
  classical
  let extra (C : Finset Pt) := cellPoints R C \ C
  have refine_cell (C : Finset Pt) (hC : C ∈ D.cells) :
      ∃ k : ℕ, (extra C).card ≤ k ^ 2 ∧
        Nonempty (CellRefinement X (cellPoints R C) (C : Set Pt) (1 + (extra C).card + k)) := by
    obtain ⟨v, _, hv⟩ := enumerate_triangle (D.card_three C hC)
    have hCX : C ⊆ X := fun x hx => hR (hH (D.vertices C hC hx))
    have ha : AffineIndependent ℝ v := by
      rw [affineIndependent_iff_not_collinear, ← coe_vertices, hv]
      exact hX C hCX (D.card_three C hC)
    have hV : OrderTriangle.vertices v ⊆ cellPoints R C := by
      rw [hv]
      intro x hx
      exact mem_cellPoints.mpr ⟨hH (D.vertices C hC hx), subset_convexHull ℝ _ hx⟩
    have hU : cellPoints R C ⊆ X := fun x hx => hR (mem_cellPoints.mp hx).1
    obtain ⟨k, hk, hf⟩ := triangle_order_refinement (Layers.generalCloud_of_general hX) hU
      ha hV (fun x hx => by simpa only [hv] using (mem_cellPoints.mp hx).2)
    have hc := Finset.card_sdiff_add_card_eq_card hV
    rw [hv, D.card_three C hC] at hc
    rw [hv] at hk
    rw [← coe_vertices, hv, show (cellPoints R C).card + k - 2 = 1 + (extra C).card + k by
      change (extra C).card + 3 = (cellPoints R C).card at hc
      omega] at hf
    exact ⟨k, hk, hf⟩
  let amount (C : Finset Pt) (hC : C ∈ D.cells) := Classical.choose (refine_cell C hC)
  let k (C : Finset Pt) := if hC : C ∈ D.cells then amount C hC else 0
  have hlocal (C : Finset Pt) (hC : C ∈ D.cells) :
      (extra C).card ≤ (k C) ^ 2 ∧
        Nonempty (CellRefinement X (cellPoints R C) (C : Set Pt) (1 + (extra C).card + k C)) := by
    simpa only [k, dite_eq_left hC] using Classical.choose_spec (refine_cell C hC)
  let F (C : Finset Pt) (hC : C ∈ D.cells) := Classical.choice (hlocal C hC).2
  let fine (C : Finset Pt) : Finset (Finset Pt) :=
    if hC : C ∈ D.cells then (F C hC).triangles else ∅
  have hfine (C : Finset Pt) (hC : C ∈ D.cells) : fine C = (F C hC).triangles :=
    dite_eq_left hC
  have hvalid (C : Finset Pt) (hC : C ∈ D.cells) (T : Finset Pt) (hT : T ∈ fine C) :
      T.card = 3 ∧ (cellPoints R C : Set Pt) ∩ convexHull ℝ (T : Set Pt) = (T : Set Pt) := by
    exact (F C hC).valid T (hfine C hC ▸ hT)
  have hverts (C : Finset Pt) (hC : C ∈ D.cells) (T : Finset Pt) (hT : T ∈ fine C) :
      T ⊆ cellPoints R C := by
    intro p hp
    have h : p ∈ (T : Set Pt) := hp
    rw [← (hvalid C hC T hT).2] at h
    exact h.1
  have hhull (C : Finset Pt) (hC : C ∈ D.cells) (T : Finset Pt) (hT : T ∈ fine C) :
      convexHull ℝ (T : Set Pt) ⊆ convexHull ℝ (C : Set Pt) :=
    convexHull_min (fun p hp => (mem_cellPoints.mp (hverts C hC T hT hp)).2)
      (convex_convexHull ℝ _)
  have hdisjoint : (D.cells : Set (Finset Pt)).PairwiseDisjoint fine := by
    intro C hC E hE hne
    apply Finset.disjoint_left.mpr
    intro T hTC hTE
    have hsub (p : Pt) (hp : p ∈ T) : p ∈ C ∧ p ∈ E := by
      have hpC := mem_cellPoints.mp (hverts C hC T hTC hp)
      have hpE := mem_cellPoints.mp (hverts E hE T hTE hp)
      exact D.separate C hC E hE hne p (hR hpC.1) hpC.2 hpE.2
    have heqC : T = C := Finset.eq_of_subset_of_card_le (fun p hp => (hsub p hp).1) (by
      rw [D.card_three C hC, (hvalid C hC T hTC).1])
    have heqE : T = E := Finset.eq_of_subset_of_card_le (fun p hp => (hsub p hp).2) (by
      rw [D.card_three E hE, (hvalid C hC T hTC).1])
    exact hne (heqC.symm.trans heqE)
  have hcover : R \ H ⊆ D.cells.biUnion extra := by
    intro p hp
    obtain ⟨hpR, hpH⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨C, hC, hpC⟩ := D.covers p hpR hpH
    exact Finset.mem_biUnion.mpr ⟨C, hC,
      Finset.mem_sdiff.mpr ⟨mem_cellPoints.mpr ⟨hpR, hpC⟩, fun h => hpH (D.vertices C hC h)⟩⟩
  have hmass := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  refine ⟨∑ C ∈ D.cells, (extra C).card, ∑ C ∈ D.cells, k C, hmass, ?_, ?_⟩
  · push_cast
    exact Layers.sqrt_sum_le_sum_of_sq_bounds D.cells (fun C => (extra C).card) k
      (fun C hC => (hlocal C hC).1)
  refine ⟨⟨D.cells.biUnion fine, ?_, ?_, ?_, ?_⟩⟩
  · rw [Finset.card_biUnion hdisjoint]
    have hsize (C : Finset Pt) (hC : C ∈ D.cells) :
        1 + (extra C).card + k C ≤ (fine C).card := by
      rw [hfine C hC]
      exact (F C hC).size
    have hs := Finset.sum_le_sum (s := D.cells) hsize
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one] using hs
  · intro T hT
    obtain ⟨C, hC, hTC⟩ := Finset.mem_biUnion.mp hT
    have hv := hvalid C hC T hTC
    refine ⟨hv.1, le_antisymm ?_ ?_⟩
    · intro p hp
      rw [← hv.2]
      exact ⟨mem_cellPoints.mpr ⟨hp.1, hhull C hC T hTC hp.2⟩, hp.2⟩
    · intro p hp
      exact ⟨(mem_cellPoints.mp (hverts C hC T hTC hp)).1, subset_convexHull ℝ _ hp⟩
  · intro T hT
    obtain ⟨C, hC, hTC⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨p, hp, hpC⟩ := (F C hC).incident T (hfine C hC ▸ hTC)
    exact ⟨p, hp, D.vertices C hC hpC⟩
  · intro p hp hpR T hT U hU hpT hpU
    obtain ⟨C, hC, hTC⟩ := Finset.mem_biUnion.mp hT
    obtain ⟨E, hE, hUE⟩ := Finset.mem_biUnion.mp hU
    by_cases hce : C = E
    · subst E
      exact (F C hC).exclusive p hp (fun h => hpR (mem_cellPoints.mp h).1)
        T (hfine C hC ▸ hTC) U (hfine C hC ▸ hUE) hpT hpU
    · exact False.elim (hpR (hH (D.vertices C hC (D.separate C hC E hE hce p hp
        (hhull C hC T hTC hpT) (hhull E hE U hUE hpU)).1)))

end SlopeFan

namespace Layers

open SlopeFan

private theorem extremePoints_finset {R : Cloud} :
    ∃ H : Cloud, (H : Set Pt) = (convexHull ℝ (R : Set Pt)).extremePoints ℝ ∧
      H ⊆ R ∧ convexHull ℝ (H : Set Pt) = convexHull ℝ (R : Set Pt) := by
  classical
  let K := convexHull ℝ (R : Set Pt)
  let H := R.filter fun p => p ∈ K.extremePoints ℝ
  have hH : (H : Set Pt) = K.extremePoints ℝ := by
    ext p
    change (p ∈ R.filter fun x => x ∈ K.extremePoints ℝ) ↔ p ∈ K.extremePoints ℝ
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨extremePoints_convexHull_subset h, h⟩⟩
  refine ⟨H, hH, Finset.filter_subset _ _, ?_⟩
  have he := closure_convexHull_extremePoints
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) R.finite_toSet) (convex_convexHull ℝ (R : Set Pt))
  rw [show (convexHull ℝ (R : Set Pt)).extremePoints ℝ = (H : Set Pt) from hH.symm,
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) H.finite_toSet).isClosed.closure_eq] at he
  exact he

private theorem card_extreme_ge_three {X R H : Cloud} (hX : General X) (hRX : R ⊆ X)
    (hR : 3 ≤ R.card) (hHull : (R : Set Pt) ⊆ convexHull ℝ (H : Set Pt)) :
    3 ≤ H.card := by
  classical
  by_contra! hsmall
  have hc : Collinear ℝ (H : Set Pt) := by
    by_cases htwo : H.card = 2
    · obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp htwo
      simpa using collinear_pair ℝ p q
    · obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.mp (show H.card ≤ 1 by omega)
      exact (collinear_singleton ℝ p).subset
        (by simpa using (Finset.coe_subset.mpr hp : (H : Set Pt) ⊆ (↑({p} : Cloud) : Set Pt)))
  have hc' : Collinear ℝ (affineSpan ℝ (H : Set Pt) : Set Pt) := by
    unfold Collinear at hc ⊢
    rwa [← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
  obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq hR
  exact hX T (hTR.trans hRX) hT <| hc'.subset
    ((Finset.coe_subset.mpr hTR).trans (hHull.trans (convexHull_subset_affineSpan _)))

private theorem hull_incident_families {X : Cloud} (hX : General X) (f : Paint) :
    HullIncidentFamilies X f := by
  classical
  intro Y hYX _ hY b hmaj
  let U := inColorHull Y f b
  let R := colorClass U f b
  have hRU : R ⊆ U := Finset.filter_subset _ _
  have hUX : U ⊆ X := (Finset.filter_subset _ _).trans hYX
  have hU : General U := fun T hTU hT => hX T (hTU.trans hUX) hT
  have hR_eq : R = colorClass Y f b := colorClass_inColorHull Y f b
  have hRmass : mass U f b = R.card := rfl
  have hR : 3 ≤ R.card := by
    have hYreal : (6 : ℝ) ≤ Y.card := by exact_mod_cast hY
    rw [← show U = inColorHull Y f b from rfl, hRmass] at hmaj
    exact_mod_cast (show (3 : ℝ) ≤ R.card by linarith)
  obtain ⟨H, hH, hHR, hHull⟩ := extremePoints_finset (R := R)
  have hRH : (R : Set Pt) ⊆ convexHull ℝ (H : Set Pt) := hHull ▸ subset_convexHull ℝ _
  have hHcard := card_extreme_ge_three hU hRU hR hRH
  have hExt (p : Pt) (hp : p ∈ H) : p ∈ (convexHull ℝ (H : Set Pt)).extremePoints ℝ := by
    rw [hHull, ← hH]
    exact hp
  obtain ⟨D, hD⟩ := outer_cells_exist (generalCloud_of_general hU) hRU hHR hHcard hRH hExt
  obtain ⟨m, k, hm, hk, ⟨F⟩⟩ := D.order_refinement hU hRU hHR
  have hPeel : colorClass (peelColorHull Y f b) f b = R \ H := by
    ext p
    have hH₀ : p ∈ H ↔ p ∈ (convexHull ℝ (colorClass Y f b : Set Pt)).extremePoints ℝ := by
      rw [← hR_eq, ← hH]
      rfl
    change (p ∈ (peelColorHull Y f b).filter fun x => f x = b) ↔ p ∈ R \ H
    rw [Finset.mem_filter, Finset.mem_sdiff, hH₀]
    change ((p ∈ U.filter fun x => x ∉ (convexHull ℝ (colorClass Y f b : Set Pt)).extremePoints ℝ) ∧
      f p = b) ↔ (p ∈ U.filter fun x => f x = b) ∧
      p ∉ (convexHull ℝ (colorClass Y f b : Set Pt)).extremePoints ℝ
    simp only [Finset.mem_filter]
    tauto
  have hPeelMass : mass (peelColorHull Y f b) f b = (R \ H).card := by
    exact congrArg (fun S : Cloud => (S.card : ℝ)) hPeel
  have hroot : Real.sqrt (mass (peelColorHull Y f b) f b) ≤ k := by
    rw [hPeelMass]
    exact (Real.sqrt_le_sqrt (by exact_mod_cast hm)).trans hk
  have hsize : (D.cells.card : ℝ) + m + k ≤ F.triangles.card := by exact_mod_cast F.size
  have hbase : (R.card : ℝ) ≤ D.cells.card + m + 2 := by
    have hcompl := Finset.card_sdiff_add_card_eq_card hHR
    exact_mod_cast (show R.card ≤ D.cells.card + m + 2 by omega)
  refine ⟨⟨F.triangles, F.valid, ?_⟩, ?_, ?_⟩
  · intro p hp T hT E hE hpT hpE
    have hp' := Finset.mem_filter.mp hp
    have hpR : p ∉ R := by
      intro hr
      have he := (Finset.mem_filter.mp hr).2.symm.trans hp'.2
      cases b <;> simp at he
    exact F.exclusive p hp'.1 hpR T hT E hE hpT hpE
  · change mass U f b + Real.sqrt (mass (peelColorHull Y f b) f b) - 2 ≤ F.triangles.card
    rw [hRmass]
    linarith
  · intro T hT
    obtain ⟨p, hp, hpH⟩ := F.incident T hT
    refine ⟨p, hp, ?_⟩
    rw [← hR_eq, ← hH]
    exact hpH


end Layers

namespace D5.S3.Geometry.Convex.MonochromaticEmptyTriangles

public theorem monochromatic_empty_triangles_five_fourths :
    ∀ X : Finset (ℝ × ℝ), 65536 ≤ X.card →
    (∀ T : Finset (ℝ × ℝ), T ⊆ X → T.card = 3 → ¬ Collinear ℝ (T : Set (ℝ × ℝ))) →
    ∀ color : (ℝ × ℝ) → Bool,
      let triangles := {T : Finset (ℝ × ℝ) | T ⊆ X ∧ T.card = 3 ∧
        (∃ b : Bool, ∀ x ∈ T, color x = b) ∧
        (X : Set (ℝ × ℝ)) ∩ convexHull ℝ (T : Set (ℝ × ℝ)) = (T : Set (ℝ × ℝ))}
      (1 / 96 : ℝ) * (X.card : ℝ) ^ (5 / 4 : ℝ) ≤ (triangles.ncard : ℝ) := by
  intro X hX hg f
  have hN : (65536 : ℝ) ≤ X.card := by exact_mod_cast hX
  have hp : 0 < (X.card : ℝ) := by linarith
  let t := (X.card : ℝ) ^ (1/4 : ℝ)
  have hn : (X.card : ℝ) = t^4 := by
    unfold t
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have ht : 16 ≤ t := by
    by_contra! h
    have ht0 : 0 ≤ t := Real.rpow_nonneg hp.le _
    have e := pow_lt_pow_left₀ h ht0 (by decide : (4 : ℕ) ≠ 0)
    linarith
  have e := Layers.potential
    (fun _ hYX hclean _ => Layers.discrepancy_unconditional hg hYX hclean)
    (Layers.orderStep_of_hull_incident_families (Layers.hull_incident_families hg f))
    t ht hn X (Finset.Subset.refl X)
    (fun _ h _ => h)
  change 1/96 * (X.card : ℝ) ^ (5/4 : ℝ) ≤ Layers.count X f X
  rw [show (5/4 : ℝ) = 1+1/4 by norm_num, Real.rpow_add hp, Real.rpow_one]
  change 1/96 * ((X.card : ℝ)*t) ≤ Layers.count X f X
  linarith

end D5.S3.Geometry.Convex.MonochromaticEmptyTriangles
