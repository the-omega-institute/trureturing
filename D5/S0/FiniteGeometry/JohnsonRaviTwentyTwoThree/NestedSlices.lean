/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/NestedSlices
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/NestedSlices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/NestedSlices.normalized_checked
   digest: Exclusion by nested slices, omitted directions, and the residual axial configurations. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.FiberReduction

/-! Exclusion by nested slices, omitted directions, and the residual axial configurations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset

private def support (X : Finset Cube) : Finset Cube :=
  ((X ×ˢ X).image fun p => p.2 - p.1).erase 0

private def tetrahedron : Finset Cube := {0, cubeFirst, cubeSecond, cubeThird}

private theorem support_mono : Monotone support := by
  intro X Y hXY
  exact erase_subset_erase _ (image_subset_image (product_subset_product hXY hXY))

private theorem tetrahedron_card : tetrahedron.card = 4 := by decide +kernel

private theorem five_directions :
    ∀ x : Cube, x ∉ tetrahedron → 16 ≤ (support (insert x tetrahedron)).card := by
  decide +kernel

/-- A cube set containing a normalized affine basis and a fifth point
realizes at least eight unoriented nonzero difference directions. -/
private theorem eight_directions_of_five (X : Finset Cube)
    (h0 : 0 ∈ X) (h1 : cubeFirst ∈ X) (h2 : cubeSecond ∈ X) (h3 : cubeThird ∈ X)
    (h5 : 5 ≤ X.card) : 16 ≤ (support X).card := by
  have ht : tetrahedron ⊆ X := by
    simp only [tetrahedron, insert_subset_iff, singleton_subset_iff]
    exact ⟨h0,h1,h2,h3⟩
  obtain ⟨x, hxX, hxT⟩ : ∃ x ∈ X, x ∉ tetrahedron := by
    by_contra! h
    have hl := card_le_card h
    rw [tetrahedron_card] at hl
    omega
  exact (five_directions x hxT).trans (card_le_card (support_mono (insert_subset hxX ht)))

private theorem mem_support_iff (X : Finset Cube) (d : Cube) :
    d ∈ support X ↔ d ≠ 0 ∧ 0 < shiftCount X d := by
  simp only [support, mem_erase, mem_image, mem_product, shiftCount, card_pos, filter_nonempty_iff,
    ne_eq]
  constructor
  · rintro ⟨hn, ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩⟩
    exact ⟨hn, x, hx, by simpa [h.symm, sub_add_cancel] using hy⟩
  · rintro ⟨hn,x,hx,hy⟩
    exact ⟨hn, (x,d+x), ⟨hx,hy⟩, by simp⟩

open scoped BigOperators
/-- Eight difference pairs leave at least six ordered overlap counts
outside any horizontal 11-set containing zero. -/
private theorem missing_horizontal_mass (X D : Finset Cube) (hD : D.card = 11) (hzero : 0 ∈ D)
    (hsupport : 16 ≤ (support X).card) :
    6 ≤ ∑ d ∈ (univ : Finset Cube) \ D, shiftCount X d := by
  let T := support X
  have hi : T ∩ D ⊆ D.erase 0 := by
    intro d hd
    obtain ⟨ht, hD'⟩ := mem_inter.mp hd
    exact mem_erase.mpr ⟨((mem_support_iff X d).mp ht).1,hD'⟩
  have h10 : (T ∩ D).card ≤ 10 := by
    have h := card_le_card hi
    rwa [card_erase_of_mem hzero, hD] at h
  have hpart : (T \ D).card + (T ∩ D).card = T.card := card_sdiff_add_card_inter T D
  have h6 : 6 ≤ (T \ D).card := by change 16 ≤ T.card at hsupport; omega
  have hscore : (T \ D).card ≤ ∑ d ∈ T \ D, shiftCount X d := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun d hd => ((mem_support_iff X d).mp (mem_sdiff.mp hd).1).2
  refine h6.trans (hscore.trans (sum_le_sum_of_subset ?_))
  exact fun d hd => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hd).2⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset Module
open scoped BigOperators

theorem shiftCount_mono {X Y : Finset Cube} (hXY : X ⊆ Y) (d : Cube) :
    shiftCount X d ≤ shiftCount Y d := by
  unfold shiftCount
  exact card_le_card (fun x hx => mem_filter.mpr
    ⟨hXY (mem_filter.mp hx).1, hXY (mem_filter.mp hx).2⟩)

private theorem cube_finrank : Module.finrank F Cube = 3 := by
  rw [← cubeCoordinates.finrank_eq, Module.finrank_fin_fun]

private theorem cube_basis_coordinates {u v w : Cube}
    (h : LinearIndependent F ![u, v, w]) :
    ∃ e : Cube ≃ₗ[F] Cube, e u = cubeFirst ∧ e v = cubeSecond ∧ e w = cubeThird := by
  let b := basisOfLinearIndependentOfCardEqFinrank h (by rw [Fintype.card_fin, cube_finrank])
  let e := b.equivFun.trans cubeCoordinates
  have hb (i : Fin 3) : b i = ![u, v, w] i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank h _) i
  have he (i : Fin 3) : e (![u, v, w] i) = cubeCoordinates (Pi.single i 1) := by
    rw [← hb i]
    simp [e]
    funext j
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  exact ⟨e, he 0, he 1, he 2⟩

/-- Positive overlap in the three coordinate axes forces the differences of X to
span the cube. With at least five points, X has at least sixteen directed
nonzero differences, by affine normalization and the checked five-point table. -/
private theorem sixteen_directions_of_axes (X : Finset Cube) (h5 : 5 ≤ X.card)
    (h1 : 0 < shiftCount X cubeFirst) (h2 : 0 < shiftCount X cubeSecond)
    (h3 : 0 < shiftCount X cubeThird) :
    16 ≤ (support X).card := by
  classical
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < X.card by omega)
  let T := X.map (Equiv.addRight (-p)).toEmbedding
  have hmem (x : Cube) : x ∈ T ↔ x+p ∈ X := by
    simp [T, mem_map_equiv]
  have h0 : 0 ∈ T := by simpa only [hmem, zero_add] using hp
  let S := Submodule.span F (T : Set Cube)
  have haxis (d : Cube) (hd : 0 < shiftCount X d) : d ∈ S := by
    have hh : 0 < shiftCount T d := by rw [shiftCount_translate]; exact hd
    unfold shiftCount at hh
    obtain ⟨x,hx⟩ := card_pos.mp hh
    obtain ⟨hx,hdx⟩ := mem_filter.mp hx
    have hxs : x ∈ S := Submodule.subset_span hx
    have hdxs : d+x ∈ S := Submodule.subset_span hdx
    simpa only [add_sub_cancel_right] using S.sub_mem hdxs hxs
  have htop : S = ⊤ := by
    rw [← Eighteen.span_eq_top_of_axes ({cubeFirst,cubeSecond,cubeThird} : Finset Cube)
      (by simp) (by simp) (by simp)]
    apply le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [Eighteen.span_eq_top_of_axes _ (by simp) (by simp) (by simp)]
      exact le_top
    · intro d hd
      change d ∈ ({cubeFirst,cubeSecond,cubeThird} : Finset Cube) at hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact haxis _ h1
      · exact haxis _ h2
      · exact haxis _ h3
  have hrank : Module.finrank F S = 3 := by rw [htop, finrank_top, cube_finrank]
  obtain ⟨v,hv,_,hLI⟩ := (show ∃ f : Fin 3 → Cube, (∀ i, f i ∈ T) ∧
      Submodule.span F (Set.range f) = S ∧ LinearIndependent F f from by
    have h := Submodule.exists_fun_fin_finrank_span_eq F (T : Set Cube)
    change ∃ f : Fin (Module.finrank F S) → Cube, _ at h
    rwa [hrank] at h)
  have heq : ![v 0, v 1, v 2] = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨e,he1,he2,he3⟩ := cube_basis_coordinates (heq.symm ▸ hLI)
  let U := T.map e.toAddEquiv.toEquiv.toEmbedding
  have hU0 : 0 ∈ U := mem_map.mpr ⟨0,h0,map_zero e⟩
  have hU1 : cubeFirst ∈ U := mem_map.mpr ⟨v 0,hv 0,he1⟩
  have hU2 : cubeSecond ∈ U := mem_map.mpr ⟨v 1,hv 1,he2⟩
  have hU3 : cubeThird ∈ U := mem_map.mpr ⟨v 2,hv 2,he3⟩
  have hU5 : 5 ≤ U.card := by
    change 5 ≤ (T.map _).card
    rw [card_map]
    exact h5.trans_eq (card_map _).symm
  have h16 := eight_directions_of_five U hU0 hU1 hU2 hU3 hU5
  refine h16.trans (card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn)
  intro d hd
  obtain ⟨hne,hpos⟩ := (mem_support_iff U d).mp hd
  apply (mem_support_iff X (e.symm d)).mpr
  refine ⟨fun h => hne (by simpa using congrArg e h),?_⟩
  rw [← shiftCount_translate X (-p), ← shiftCount_map e.toAddEquiv T (e.symm d)]
  simpa [U] using hpos

def horizontalScore (X Y Z : Finset Cube) (d : Cube) : ℕ :=
  shiftCount X d + shiftCount Y d + shiftCount Z d

def crossScore (X Y Z : Finset Cube) : ℕ :=
  (X ∩ Y).card + (Y ∩ Z).card + (Z ∩ X).card

private theorem exact_cross_defect (X Y Z : Finset Cube) (q f : ℕ)
    (hab : X.card ≤ Y.card) (hbc : Y.card ≤ Z.card)
    (hf : spread X.card Y.card Z.card = f)
    (hq : crossScore X Y Z + q = X.card + Y.card + Z.card) :
    f ≤ q ∧
    (X.card - (X ∩ Y).card) + (Y.card - (Y ∩ Z).card) +
      (X.card - (Z ∩ X).card) = q-f := by
  have hxy := card_le_card (inter_subset_left : X ∩ Y ⊆ X)
  have hyz := card_le_card (inter_subset_left : Y ∩ Z ⊆ Y)
  have hzx := card_le_card (inter_subset_right : Z ∩ X ⊆ X)
  unfold spread at hf
  unfold crossScore at hq
  omega

theorem nested_of_zero_defect (X Y Z : Finset Cube) (q : ℕ)
    (hab : X.card ≤ Y.card) (hbc : Y.card ≤ Z.card)
    (hf : spread X.card Y.card Z.card = q)
    (hq : crossScore X Y Z + q = X.card + Y.card + Z.card) :
    X ⊆ Y ∧ Y ⊆ Z := by
  apply nested_of_saturated
  unfold spread at hf
  unfold crossScore at hq
  omega

private theorem horizontalScore_total (X Y Z : Finset Cube) :
    (∑ d : Cube, horizontalScore X Y Z d) = X.card^2 + Y.card^2 + Z.card^2 := by
  simp only [horizontalScore, sum_add_distrib]
  simp_rw [← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_univ]

private theorem nested_missing_mass (X Y Z D : Finset Cube)
    (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) (h5 : 5 ≤ Z.card) (hD : D.card = 11)
    (h0 : 0 ∈ D) (h1 : cubeFirst ∈ D) (h2 : cubeSecond ∈ D) (h3 : cubeThird ∈ D)
    (hpositive : ∀ d ∈ D, 0 < horizontalScore X Y Z d) :
    6 ≤ ∑ d ∈ (univ : Finset Cube) \ D, horizontalScore X Y Z d := by
  have hpos (d : Cube) (hd : d ∈ D) : 0 < shiftCount Z d := by
    have h := hpositive d hd
    have hx := shiftCount_mono (hXY.trans hYZ) d
    have hy := shiftCount_mono hYZ d
    unfold horizontalScore at h
    omega
  have h16 := sixteen_directions_of_axes Z h5 (hpos _ h1) (hpos _ h2) (hpos _ h3)
  refine (missing_horizontal_mass Z D hD h0 h16).trans (sum_le_sum ?_)
  intro d _
  unfold horizontalScore
  omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset
open scoped BigOperators
open TwentyTwoThree (Fits deficit proposed scores)

def axialRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,5,5,6), (1,3,6,6), (0,4,6,6), (1,2,7,6), (0,5,6,6),
   (0,6,6,6), (2,2,8,6), (1,3,8,7), (2,2,9,7), (2,3,9,7)]

/-- Exactly the local implications reserved for the independent coordinate-compression proof.
The last component of each axial row is the transverse loss. -/
def AxialExclusion : Prop :=
  ∀ (X Y Z : Finset Cube) (q : ℕ),
    (X.card,Y.card,Z.card,q) ∈ axialRows →
    (∀ d ∈ ({cubeFirst,cubeSecond,cubeThird} : Finset Cube),
      X.card + Y.card + Z.card - q ≤ horizontalScore X Y Z d) →
    crossScore X Y Z + q = X.card + Y.card + Z.card → False

private def prefixBudget (s r q : ℕ) : ℕ :=
  min ((s-1)*q) (deficit23 r - ((23-s)*q+2))

private def normalizedCase (s r q f : ℕ) (a b c : ℕ) : Prop :=
  let (x,y,z) := normSizes a b c
  (x,y,z,q) ∈ axialRows ∨
    (s = 11 ∧ q = f ∧ 5 ≤ z ∧ q < x+y+z ∧
      x^2+y^2+z^2 + prefixBudget s r q ≤ 11*(x+y+z)+4)

private instance (s r q f a b c : ℕ) : Decidable (normalizedCase s r q f a b c) := by
  unfold normalizedCase
  infer_instance

private theorem normalized_checked :
    rows.all (fun row =>
      let (s,r,q,f,allowed) := row
      if 9 < r then allowed.all (fun t =>
        let (a,b,c) := t
        decide ((a+b+c = r ∨ r = 13 ∧ a+b+c = 67) →
          normalizedCase s r q f a b c))
      else true) = true := by decide +kernel

private theorem normalized_dichotomy (s r q f a b c : ℕ) (allowed : List Occ)
    (hr : 9 < r) (hrow : (s,r,q,f,allowed) ∈ rows) (hocc : (a,b,c) ∈ allowed)
    (hm : a+b+c = r ∨ r = 13 ∧ a+b+c = 67) :
    let (x,y,z) := normSizes a b c
    (x,y,z,q) ∈ axialRows ∨
      (s = 11 ∧ q = f ∧ 5 ≤ z ∧ q < x+y+z ∧
        x^2+y^2+z^2 + prefixBudget s r q ≤ 11*(x+y+z)+4) := by
  have h := List.all_eq_true.mp normalized_checked _ hrow
  change (if 9 < r then allowed.all (fun t =>
    let (a,b,c) := t
    decide ((a+b+c = r ∨ r = 13 ∧ a+b+c = 67) →
      normalizedCase s r q f a b c)) else true) = true at h
  simp only [ite_eq_left hr] at h
  exact of_decide_eq_true (List.all_eq_true.mp h _ hocc) hm

private theorem horizontal_prefix_score (V : Finset (Cube × F)) (D : Finset Cube) :
    shiftTripleCount (cubeHorizontal D) V =
      ∑ d ∈ D, shiftCount V (d,0) := by
  rw [shiftTripleCount_eq_sum_shiftCount, cubeHorizontal, sum_map]
  rfl

/-- Transfer the normalized four-dimensional fiber to sorted cube slices.
The transverse deficit is determined by their three pairwise intersections,
and the prefix loss is determined by their horizontal overlap function. -/
private theorem local_slice_constraints (V : Finset (Cube × F)) (D : Finset Cube) (a b c q f H : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hperm : Perm3 (slice V 0).card (slice V 1).card (slice V 2).card a b c)
    (hf : spread a b c = f)
    (hzloss : V.card - shiftCount V (0,1) = q)
    (hInside : ∀ d ∈ D, V.card - shiftCount V (d,0) ≤ q)
    (hH : D.card * V.card - shiftTripleCount (cubeHorizontal D) V = H) :
    ∃ X Y Z : Finset Cube,
      (X.card,Y.card,Z.card) = normSizes a b c ∧
      X.card ≤ Y.card ∧ Y.card ≤ Z.card ∧
      spread X.card Y.card Z.card = f ∧
      crossScore X Y Z + q = X.card+Y.card+Z.card ∧
      (∀ d ∈ D, X.card+Y.card+Z.card-q ≤ horizontalScore X Y Z d) ∧
      (∑ d ∈ D, horizontalScore X Y Z d) + H =
        D.card*(X.card+Y.card+Z.card) ∧
      (X.card - (X ∩ Y).card) + (Y.card - (Y ∩ Z).card) +
        (X.card - (Z ∩ X).card) = q-f := by
  classical
  let V' := normalized V
  let a' := (normSizes a b c).1
  let b' := (normSizes a b c).2.1
  let c' := (normSizes a b c).2.2
  have hnorm := normalize_occupancy V a b c hab hbc hperm
  change a' ≤ b' ∧ b' ≤ c' ∧ spread a' b' c' = spread a b c ∧
    Perm3 (slice V' 0).card (slice V' 1).card (slice V' 2).card a' b' c' at hnorm
  obtain ⟨X,Y,Z,hX,hY,hZ,hscore,hcross⟩ := sorted_slice_data V' a' b' c' hnorm.2.2.2
  have hmass : V'.card = X.card+Y.card+Z.card := by
    rw [hX,hY,hZ,card_eq_sum_cube_slices]
    exact (perm3_sum id hnorm.2.2.2).symm
  have hxle : X.card ≤ Y.card := by rw [hX,hY]; exact hnorm.1
  have hyle : Y.card ≤ Z.card := by rw [hY,hZ]; exact hnorm.2.1
  have hsp : spread X.card Y.card Z.card = f := by rw [hX,hY,hZ,hnorm.2.2.1,hf]
  have hc : crossScore X Y Z + q = X.card+Y.card+Z.card := by
    have hl := (normalize_loss V (0,1)).trans hzloss
    have hle := shiftCount_le_card V' (0,1)
    change V'.card - shiftCount V' (0,1) = q at hl
    rw [hcross,hmass] at hl hle
    unfold crossScore
    omega
  have hin (d : Cube) (hd : d ∈ D) :
      X.card+Y.card+Z.card-q ≤ horizontalScore X Y Z d := by
    have h := hInside d hd
    rw [← normalize_loss V (d,0)] at h
    change V'.card - shiftCount V' (d,0) ≤ q at h
    rw [hscore,hmass] at h
    unfold horizontalScore
    omega
  have hsum : (∑ d ∈ D, horizontalScore X Y Z d) + H =
      D.card*(X.card+Y.card+Z.card) := by
    have hh := (normalized_prefix_loss V D).trans hH
    change D.card*V'.card - shiftTripleCount (cubeHorizontal D) V' = H at hh
    have hle := score_le_mul_card (cubeHorizontal D) V'
    rw [show (cubeHorizontal D).card = D.card from card_map _] at hle
    rw [horizontal_prefix_score,hmass] at hh hle
    simp only [hscore] at hh hle
    change (∑ d ∈ D, (shiftCount X d + shiftCount Y d + shiftCount Z d)) + H =
      D.card*(X.card+Y.card+Z.card)
    omega
  refine ⟨X,Y,Z,?_,hxle,hyle,hsp,hc,hin,hsum,(exact_cross_defect X Y Z q f hxle hyle hsp hc).2⟩
  rw [hX,hY,hZ]

/-- The seven nested geometries are impossible using only the exact slice deficit,
the cardinality budget, and the three axial positive-overlap constraints. -/
private theorem close_nested_profile (X Y Z D : Finset Cube) (r q f H : ℕ)
    (hD : D.card = 11) (h0 : 0 ∈ D)
    (h1 : cubeFirst ∈ D) (h2 : cubeSecond ∈ D) (h3 : cubeThird ∈ D)
    (hab : X.card ≤ Y.card) (hbc : Y.card ≤ Z.card)
    (h5 : 5 ≤ Z.card) (hpos : q < X.card+Y.card+Z.card)
    (hspread : spread X.card Y.card Z.card = f) (hzero : f = q)
    (hcross : crossScore X Y Z + q = X.card+Y.card+Z.card)
    (hin : ∀ d ∈ D, X.card+Y.card+Z.card-q ≤ horizontalScore X Y Z d)
    (hH : (∑ d ∈ D, horizontalScore X Y Z d) + H =
      D.card*(X.card+Y.card+Z.card))
    (hbudget : H ≤ prefixBudget 11 r q)
    (hmass : X.card^2+Y.card^2+Z.card^2+prefixBudget 11 r q ≤
      11*(X.card+Y.card+Z.card)+4) : False := by
  have ⟨hXY,hYZ⟩ := nested_of_zero_defect X Y Z q hab hbc (hspread.trans hzero) hcross
  have h6 := nested_missing_mass X Y Z D hXY hYZ h5 hD h0 h1 h2 h3
    (fun d hd => by have h := hin d hd; omega)
  have htot := horizontalScore_total X Y Z
  have hsum := sum_sdiff (s₁ := D) (s₂ := (univ : Finset Cube))
    (f := horizontalScore X Y Z) (subset_univ D)
  rw [htot] at hsum
  rw [hD] at hH
  omega

/-- Close a large-residue ambient profile using the exact independent-axes implication. -/
private theorem close_large_profile (haxial : AxialExclusion) {n : ℕ}
    (B S : Finset (Ambient n)) (z : Ambient n) (W : Submodule F (Ambient n)) [Fintype W]
    (e : Ambient n ≃+ (Cube × F) × W) (D : Finset Cube)
    (hmap : (cubeHorizontal D).map (liftProductShift e) = S)
    (hD : D.card = S.card) (h0 : 0 ∈ D)
    (h1 : cubeFirst ∈ D) (h2 : cubeSecond ∈ D) (h3 : cubeThird ∈ D)
    (hz : e z = ((0,1),0))
    (hInside : ∀ d ∈ S, shiftCount B z ≤ shiftCount B d)
    (hOutside : ∀ d ∉ S, shiftCount B d ≤ shiftCount B z)
    (hr : 9 < (B.card : ZMod 27).val)
    (hcost : ∑ i : W, TwentyTwoThree.localHorizontal S.card (B.card - shiftCount B z)
      (Eighteen.sliceOccupancy (productFiber e B i) 0)
      (Eighteen.sliceOccupancy (productFiber e B i) 1)
      (Eighteen.sliceOccupancy (productFiber e B i) 2) ≤
        S.card * B.card - shiftTripleCount S B)
    (hfit : Fits S.card (B.card : ZMod 27) (B.card - shiftCount B z)
      (∑ i : W, spread (slice (productFiber e B i) 0).card
        (slice (productFiber e B i) 1).card (slice (productFiber e B i) 2).card)
      (S.card * B.card - shiftTripleCount S B))
    (low : ℕ)
    (hrow : (S.card,(B.card : ZMod 27).val,B.card - shiftCount B z,
      ∑ i : W, spread (slice (productFiber e B i) 0).card
        (slice (productFiber e B i) 1).card (slice (productFiber e B i) 2).card,low)
        ∈ TwentyTwoThree.profileRows) : False := by
  classical
  let r : ZMod 27 := B.card
  let s := S.card
  let q := B.card - shiftCount B z
  let H := s * B.card - shiftTripleCount S B
  let C := productFiber e B
  let f := ∑ i : W, spread (slice (C i) 0).card (slice (C i) 1).card (slice (C i) 2).card
  change (s,r.val,q,f,low) ∈ TwentyTwoThree.profileRows at hrow
  have hres : (∑ i : W, ((C i).card : ZMod 27)) = r := by
    rw [← Nat.cast_sum, ← card_eq_sum_productFibers e B]
  obtain ⟨w,a,b,c,allowed,hallowed,hocc,hab,hbc,hperm,hm,hf,hspread,hother⟩ :=
    unique_large_fiber C s q f H low r hr hrow hres rfl hcost hfit
  have hr13 := (large_row_parameters s r.val q f low hrow hr).2.1
  have hsmall : 8 < (C w).card := by
    change 9 < r.val at hr
    rcases hm with hm | ⟨_,hm⟩ <;> rw [hm] <;> omega
  have hlarge : 8 + (C w).card < 81 := by
    rcases hm with hm | ⟨_,hm⟩ <;> rw [hm] <;> omega
  obtain ⟨_,hloss⟩ := transport_unique B W e w hsmall hlarge hother
  obtain ⟨hzloss,hin,hout,hH⟩ := prefix_transport B S z W e D (C w) hmap hz hInside hOutside hloss
  obtain ⟨X,Y,Z,hcards,hXY,hYZ,hsp,hcross,hax,hH',hdefect⟩ :=
    local_slice_constraints (C w) D a b c q f H hab hbc hperm hspread hzloss hin hH
  have hmass : (C w).card = a+b+c := (card_eq_sum_cube_slices _).trans (perm3_sum id hperm).symm
  rw [hmass] at hm
  have hdichotomy := normalized_dichotomy s r.val q f a b c allowed hr hallowed hocc hm
  let x := (normSizes a b c).1
  let y := (normSizes a b c).2.1
  let z' := (normSizes a b c).2.2
  change (x,y,z',q) ∈ axialRows ∨
    (s = 11 ∧ q = f ∧ 5 ≤ z' ∧ q < x+y+z' ∧
      x^2+y^2+z'^2+prefixBudget s r.val q ≤ 11*(x+y+z')+4) at hdichotomy
  have hx : x = X.card := (congrArg Prod.fst hcards).symm
  have hy : y = Y.card := (congrArg (fun p : Occ => p.2.1) hcards).symm
  have hz' : z' = Z.card := (congrArg (fun p : Occ => p.2.2) hcards).symm
  rw [hx,hy,hz'] at hdichotomy
  rcases hdichotomy with haxrow | ⟨hs,hq,h5,hpos,hbudget⟩
  · apply haxial X Y Z q haxrow ?_ hcross
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact hax _ h1
    · exact hax _ h2
    · exact hax _ h3
  · change s = 11 at hs
    have hD11 : D.card = 11 := hD.trans hs
    have hb : H ≤ prefixBudget 11 r.val q := by
      change Fits s r q f H at hfit
      have hh := hfit.2.2.1
      have hstrict := hfit.2.2.2
      rw [deficit_eq_deficit23] at hstrict
      unfold prefixBudget
      rw [← hs]
      exact le_min hh (by omega)
    exact close_nested_profile X Y Z D r.val q f H hD11 h0 h1 h2 h3 hXY hYZ h5 hpos
      hsp hq.symm hcross hax hH' hb (by simpa only [hs] using hbudget)

/-- Full 23 upper bound, conditional solely on the ten local axial geometries. -/
private theorem upper23_of_axial (haxial : AxialExclusion) {n : ℕ}
    (A B : Finset (Ambient n)) (hn : 4 ≤ n) (ht : B.card < 3^n) (hA : A.card = 23) :
    shiftTripleCount A B ≤ proposed 23 B.card := by
  by_cases hsmall : cyclicDistance (B.card : ZMod 27) ≤ 9
  · exact TwentyTwoThree.upper_cyclic_distance_le_nine A B hn ht hA hsmall
  by_contra! hbad
  apply TwentyTwoThree.transverse_reduction23 A B hn ht hA hbad
  intro C P j Q z W _ e D hQP hmap hD h0 h1 h2 h3 hz hInside a b c s r q f H
    hs hm hdist hr hh hfit hcap hout hmargin
  have hr9 : 9 < r.val := by
    rw [← hdist] at hsmall
    unfold cyclicDistance at hsmall
    omega
  obtain ⟨low,hlow,hrow⟩ := TwentyTwoThree.aggregate_profiles univ a b c s q H r hs hm hr hh hfit
  exact close_large_profile haxial C Q.shifts z W e D hmap hD h0 h1 h2 h3 hz hInside hout
    hr9 hh hfit low hrow

/-- The asserted maxima for both 22 and 23 follow from the independent local premise. -/
theorem exact22_23_of_axial (haxial : AxialExclusion) {n t : ℕ}
    (hn : 4 ≤ n) (ht : t < 3^n) :
    IsGreatest (scores n 22 t) (proposed 22 t) ∧ IsGreatest (scores n 23 t) (proposed 23 t) := by
  have hupper (A B : Finset (Ambient n)) (hA : A.card = 23) (hB : B.card = t) :
      shiftTripleCount A B ≤ proposed 23 t := by
    rw [← hB]
    exact upper23_of_axial haxial A B hn (hB ▸ ht) hA
  exact ⟨TwentyTwoThree.result_twentytwo_of_twentythree_upper hn ht hupper,
    TwentyTwoThree.result_twentythree_of_upper hn ht hupper⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
