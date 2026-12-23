/- GID: D5/S3/Geometry/Convex/MonochromaticEmptyTriangles
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/MonochromaticEmptyTriangles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull]
   utility: none
   digest: A two-color point set in general position has at least n to the five-fourths over 96 empty monochromatic triangles once n reaches 65536. -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.CountingLayers
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.SlopeGeometry
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.AnchoredFans
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.SimplexRefinement
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.ConvexHullFan

/-! The five-fourths lower bound for closed empty triangles. -/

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
    ∀ (color : (ℝ × ℝ) → Bool) (X : Finset (ℝ × ℝ)), 65536 ≤ X.card →
    (∀ T : Finset (ℝ × ℝ), T ⊆ X → T.card = 3 → ¬ Collinear ℝ (T : Set (ℝ × ℝ))) →
      (1 / 96 : ℝ) * (X.card : ℝ) ^ (5 / 4 : ℝ) ≤
        (({T : Finset (ℝ × ℝ) | T ⊆ X ∧ T.card = 3 ∧
        (∃ b : Bool, ∀ x ∈ T, color x = b) ∧
        (X : Set (ℝ × ℝ)) ∩ convexHull ℝ (T : Set (ℝ × ℝ)) = (T : Set (ℝ × ℝ))}
          : Set (Finset (ℝ × ℝ))).ncard : ℝ) := by
  intro f X hX hg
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
