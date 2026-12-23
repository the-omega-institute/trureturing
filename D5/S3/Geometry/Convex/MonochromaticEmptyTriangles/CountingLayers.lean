/- GID: D5/S3/Geometry/Convex/MonochromaticEmptyTriangles/CountingLayers
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull]
   utility: none
   digest: Discrepancy and convex peeling reduce the global bound to local triangle families. -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology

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
