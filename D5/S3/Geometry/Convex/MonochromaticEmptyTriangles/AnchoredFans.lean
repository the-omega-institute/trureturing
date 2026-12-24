/- GID: D5/S3/Geometry/Convex/MonochromaticEmptyTriangles/AnchoredFans
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull]
   utility: none
   digest: Two ordered half-plane fans assemble around an arbitrary planar anchor. -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.SlopeGeometry
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.CountingLayers

/-! Two ordered half-plane fans assemble around an arbitrary planar anchor. -/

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
