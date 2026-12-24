/- GID: D5/S3/Combinatorics/SquareTilings/LayerPartition
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop layer partition for the enumeration of square tilings of the binary cube. -/

import Mathlib

/-! Develop layer partition for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Set

def gkwGluedProduct {α β : Type*} (holes : Set α) (layers : β → Set (Set α)) :
    Set (Set (α × β)) :=
  {B | (∃ y C, C ∈ layers y ∧ B = C ×ˢ {y}) ∨
       ∃ x ∈ holes, B = {x} ×ˢ univ}

theorem gkwGluedProduct_sUnion {α β : Type*} {holes : Set α} {layers : β → Set (Set α)}
    (hcover : ∀ y, ⋃₀ layers y = holesᶜ) :
    ⋃₀ gkwGluedProduct holes layers = univ := by
  apply eq_univ_of_forall
  rintro ⟨x, y⟩
  by_cases hx : x ∈ holes
  · exact mem_sUnion.mpr ⟨{x} ×ˢ univ, Or.inr ⟨x, hx, rfl⟩, by simp⟩
  · have hUnion : x ∈ ⋃₀ layers y := by simpa [hcover y] using hx
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.mp hUnion
    exact mem_sUnion.mpr ⟨C ×ˢ {y}, Or.inl ⟨y, C, hC, rfl⟩, by simp [hxC]⟩

theorem gkwGluedProduct_disjoint {α β : Type*} {holes : Set α} {layers : β → Set (Set α)}
    (hpair : ∀ y, (layers y).Pairwise Disjoint)
    (hcover : ∀ y, ⋃₀ layers y = holesᶜ) :
    (gkwGluedProduct holes layers).Pairwise Disjoint := by
  intro B hB B' hB' hne
  apply Set.disjoint_left.mpr
  rintro ⟨x, y⟩ hxy hxy'
  have not_hole {C : Set α} {y' : β} (hC : C ∈ layers y') (hxC : x ∈ C) : x ∉ holes :=
    show x ∈ holesᶜ from hcover y' ▸ mem_sUnion.mpr ⟨C, hC, hxC⟩
  change (∃ z C, C ∈ layers z ∧ B = C ×ˢ {z}) ∨
    ∃ z ∈ holes, B = {z} ×ˢ univ at hB
  change (∃ z C, C ∈ layers z ∧ B' = C ×ˢ {z}) ∨
    ∃ z ∈ holes, B' = {z} ×ˢ univ at hB'
  rcases hB with ⟨z, C, hC, rfl⟩ | ⟨z, hz, rfl⟩
  · rcases hB' with ⟨w, E, hE, rfl⟩ | ⟨w, hw, rfl⟩
    · obtain ⟨hx, rfl⟩ : x ∈ C ∧ y = z := by simpa using hxy
      obtain ⟨hx', rfl⟩ : x ∈ E ∧ y = w := by simpa using hxy'
      have hCE : C ≠ E := fun h => hne (by rw [h])
      exact Set.disjoint_left.mp (hpair y hC hE hCE) hx hx'
    · have hxC : x ∈ C := (mem_prod.mp hxy).1
      have hxw : x = w := mem_singleton_iff.mp (mem_prod.mp hxy').1
      exact not_hole hC hxC (hxw ▸ hw)
  · rcases hB' with ⟨w, E, hE, rfl⟩ | ⟨w, hw, rfl⟩
    · have hxE : x ∈ E := (mem_prod.mp hxy').1
      have hxz : x = z := mem_singleton_iff.mp (mem_prod.mp hxy).1
      exact not_hole hE hxE (hxz ▸ hz)
    · have hxz : x = z := mem_singleton_iff.mp (mem_prod.mp hxy).1
      have hxw : x = w := mem_singleton_iff.mp (mem_prod.mp hxy').1
      exact hne (by rw [← hxz, ← hxw])

theorem gkwGluedProduct_layer_iff {α β : Type*} [Nontrivial β]
    {holes : Set α} {layers : β → Set (Set α)} {y : β} {B : Set α}
    (hB : B.Nonempty) : B ×ˢ {y} ∈ gkwGluedProduct holes layers ↔ B ∈ layers y := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := hB
    rcases h with ⟨z, C, hC, hEq⟩ | ⟨z, _, hEq⟩
    · have hm : (a, y) ∈ C ×ˢ {z} := hEq ▸ (show (a, y) ∈ B ×ˢ {y} by simp [ha])
      have hyz : y = z := by simpa using (mem_prod.mp hm).2
      subst z
      have hBC : B = C := by
        ext x
        simpa using Set.ext_iff.mp hEq (x, y)
      exact hBC.symm ▸ hC
    · obtain ⟨w, hwy⟩ := exists_ne y
      have hAll : (z, w) ∈ B ×ˢ {y} := hEq.symm ▸
        (show (z, w) ∈ ({z} : Set α) ×ˢ (univ : Set β) by simp)
      exact (hwy (by simpa using (mem_prod.mp hAll).2)).elim
  · exact fun h => Or.inl ⟨y, B, h, rfl⟩


abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

def gkwSplitPoint (d : ℕ) : GKWPoint 2 (d + 2) ≃ GKWPoint 2 d × GKWPoint 2 2 where
  toFun z := (fun i => z (Fin.castAdd 2 i), fun j => z (Fin.natAdd d j))
  invFun z := Fin.append z.1 z.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv z := by
    ext i <;> simp

theorem gkw_leftCoord_ne_rightCoord {d : ℕ} (i : Fin d) (j : Fin 2) :
    Fin.castAdd 2 i ≠ Fin.natAdd d j := by
  intro h
  have hVal := congrArg Fin.val h
  change i.val = d + j.val at hVal
  omega

theorem gkw_square_layer {d : ℕ} {C : Set (GKWPoint 2 d)} (hC : gkwCube C 2)
    (y : GKWPoint 2 2) :
    gkwCube (gkwSplitPoint d ⁻¹' (C ×ˢ {y})) 2 := by
  classical
  obtain ⟨S, a, hcard, rfl⟩ := hC
  refine ⟨S.map (Fin.castAddEmb 2), Fin.append a y, by simpa using hcard, ?_⟩
  ext z
  change (((fun i => z (Fin.castAdd 2 i)) ∈ {x | ∀ i, i ∉ S → x i = a i}) ∧
      (fun j => z (Fin.natAdd d j)) = y) ↔
    (∀ k, k ∉ S.map (Fin.castAddEmb 2) → z k = Fin.append a y k)
  have hLeft (i : Fin d) : Fin.castAdd 2 i ∈ S.map (Fin.castAddEmb 2) ↔ i ∈ S := by
    exact Finset.mem_map' (f := Fin.castAddEmb 2)
  have hRight (j : Fin 2) : Fin.natAdd d j ∉ S.map (Fin.castAddEmb 2) := by
    rw [Finset.mem_map]
    rintro ⟨i, _, hi⟩
    exact gkw_leftCoord_ne_rightCoord i j hi
  constructor
  · rintro ⟨h, h'⟩
    rw [Fin.forall_fin_add]
    constructor
    · intro i hi
      simpa using h i (fun hs => hi ((hLeft i).mpr hs))
    · intro j _
      simpa using congrFun h' j
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa using h _ (fun hs => hi ((hLeft i).mp hs))
    · funext j
      simpa using h _ (hRight j)

theorem gkw_square_filled_hole {d : ℕ} (x : GKWPoint 2 d) :
    gkwCube (gkwSplitPoint d ⁻¹' (({x} : Set (GKWPoint 2 d)) ×ˢ univ)) 2 := by
  classical
  let S := (Finset.univ : Finset (Fin 2)).map (Fin.natAddEmb d)
  refine ⟨S, Fin.append x (fun _ => 0), by simp [S], ?_⟩
  ext z
  simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true]
  change (fun i => z (Fin.castAdd 2 i)) = x ↔
    (∀ k, k ∉ S → z k = Fin.append x (fun _ => 0) k)
  have hLeft (i : Fin d) : Fin.castAdd 2 i ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨j, hj⟩
    exact gkw_leftCoord_ne_rightCoord i j hj.symm
  have hRight (j : Fin 2) : Fin.natAdd d j ∈ S :=
    Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  constructor
  · intro h
    rw [Fin.forall_fin_add]
    exact ⟨fun i _ => by simpa using congrFun h i, fun j hj => (hj (hRight j)).elim⟩
  · intro h
    funext i
    simpa using h _ (hLeft i)


def gkwPartitions (q d : ℕ) (D : Set ℕ) (A : Set (GKWPoint q d)) :=
  {P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, ∃ r ∈ D, gkwCube B r) ∧
    P.Pairwise Disjoint ∧ ⋃₀ P = A}

def gkwGluedSquares {d : ℕ} (holes : Set (GKWPoint 2 d))
    (layers : GKWPoint 2 2 → Set (Set (GKWPoint 2 d))) :
    Set (Set (GKWPoint 2 (d + 2))) :=
  (fun B => gkwSplitPoint d ⁻¹' B) '' gkwGluedProduct holes layers

theorem gkwGluedSquares_partition {d : ℕ} {holes : Set (GKWPoint 2 d)}
    {layers : GKWPoint 2 2 → Set (Set (GKWPoint 2 d))}
    (hLayers : ∀ y, layers y ∈ gkwPartitions 2 d {2} holesᶜ) :
    gkwGluedSquares holes layers ∈ gkwPartitions 2 (d + 2) {2} univ := by
  have hSquare (y : GKWPoint 2 2) (C : Set (GKWPoint 2 d)) (hC : C ∈ layers y) :
      gkwCube C 2 := by
    obtain ⟨r, hr, h⟩ := (hLayers y).1 C hC
    exact (mem_singleton_iff.mp hr) ▸ h
  have hDisj := gkwGluedProduct_disjoint (fun y => (hLayers y).2.1) (fun y => (hLayers y).2.2)
  have hCover := gkwGluedProduct_sUnion (fun y => (hLayers y).2.2)
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨D, hD, rfl⟩ := hB
    refine ⟨2, rfl, ?_⟩
    rcases hD with ⟨y, C, hC, rfl⟩ | ⟨x, _, rfl⟩
    · exact gkw_square_layer (hSquare y C hC) y
    · exact gkw_square_filled_hole x
  · intro B hB C hC hne
    obtain ⟨B', hB', rfl⟩ := hB
    obtain ⟨C', hC', rfl⟩ := hC
    have hne' : B' ≠ C' := fun h => hne (congrArg (fun S => gkwSplitPoint d ⁻¹' S) h)
    apply Set.disjoint_left.mpr
    intro z hzB hzC
    exact Set.disjoint_left.mp (hDisj hB' hC' hne') hzB hzC
  · apply eq_univ_of_forall
    intro z
    have hz : gkwSplitPoint d z ∈ ⋃₀ gkwGluedProduct holes layers := by rw [hCover]; trivial
    obtain ⟨B, hB, hzB⟩ := mem_sUnion.mp hz
    exact mem_sUnion.mpr ⟨gkwSplitPoint d ⁻¹' B, ⟨B,hB,rfl⟩, hzB⟩

theorem gkwGluedSquares_injOn {d : ℕ} {holes : Set (GKWPoint 2 d)}
    {left right : GKWPoint 2 2 → Set (Set (GKWPoint 2 d))}
    (hLeft : ∀ y, left y ∈ gkwPartitions 2 d {2} holesᶜ)
    (hRight : ∀ y, right y ∈ gkwPartitions 2 d {2} holesᶜ)
    (hEq : gkwGluedSquares holes left = gkwGluedSquares holes right) :
    left = right := by
  have hpre : Function.Injective
      (fun B : Set (GKWPoint 2 d × GKWPoint 2 2) => gkwSplitPoint d ⁻¹' B) :=
    Set.preimage_injective.mpr (gkwSplitPoint d).surjective
  have hProduct : gkwGluedProduct holes left = gkwGluedProduct holes right :=
    Set.image_injective.mpr hpre hEq
  have hNonempty {layers : GKWPoint 2 2 → Set (Set (GKWPoint 2 d))}
      (hLayers : ∀ y, layers y ∈ gkwPartitions 2 d {2} holesᶜ)
      {y : GKWPoint 2 2} {B : Set (GKWPoint 2 d)} (hB : B ∈ layers y) : B.Nonempty := by
    obtain ⟨_, _, S, a, _, rfl⟩ := (hLayers y).1 B hB
    exact ⟨a, fun _ _ => rfl⟩
  funext y
  ext B
  constructor
  · intro hB
    have hmem := (gkwGluedProduct_layer_iff (holes := holes) (hNonempty hLeft hB)).mpr hB
    rw [hProduct] at hmem
    exact (gkwGluedProduct_layer_iff (hNonempty hLeft hB)).mp hmem
  · intro hB
    have hmem := (gkwGluedProduct_layer_iff (holes := holes) (hNonempty hRight hB)).mpr hB
    rw [← hProduct] at hmem
    exact (gkwGluedProduct_layer_iff (hNonempty hRight hB)).mp hmem


theorem gkwGluedProduct_hole_iff {α β : Type*} [Nontrivial β]
    {holes : Set α} {layers : β → Set (Set α)} (x : α) :
    ({x} : Set α) ×ˢ (univ : Set β) ∈ gkwGluedProduct holes layers ↔ x ∈ holes := by
  constructor
  · rintro (⟨y, B, _, hB⟩ | ⟨a, ha, hEq⟩)
    · obtain ⟨z, hzy⟩ := exists_ne y
      have hz : (x, z) ∈ B ×ˢ {y} := hB ▸ (show (x,z) ∈ ({x} : Set α) ×ˢ univ by simp)
      exact (hzy (mem_singleton_iff.mp (mem_prod.mp hz).2)).elim
    · obtain ⟨z⟩ := (inferInstance : Nonempty β)
      have hz : (x, z) ∈ ({a} : Set α) ×ˢ univ :=
        hEq ▸ (show (x,z) ∈ ({x} : Set α) ×ˢ univ by simp)
      have hxa : x = a := mem_singleton_iff.mp (mem_prod.mp hz).1
      exact hxa ▸ ha
  · exact fun hx => Or.inr ⟨x, hx, rfl⟩

theorem gkwGluedSquares_holes_inj {d : ℕ} {leftHoles rightHoles : Set (GKWPoint 2 d)}
    {left right : GKWPoint 2 2 → Set (Set (GKWPoint 2 d))}
    (hEq : gkwGluedSquares leftHoles left = gkwGluedSquares rightHoles right) :
    leftHoles = rightHoles := by
  have hpre : Function.Injective
      (fun B : Set (GKWPoint 2 d × GKWPoint 2 2) => gkwSplitPoint d ⁻¹' B) :=
    Set.preimage_injective.mpr (gkwSplitPoint d).surjective
  have hProduct : gkwGluedProduct leftHoles left = gkwGluedProduct rightHoles right :=
    Set.image_injective.mpr hpre hEq
  ext x
  rw [← gkwGluedProduct_hole_iff (layers := left) x, hProduct, gkwGluedProduct_hole_iff]

def gkwPartialFamily {d : ℕ} (families : Set (Set (Set (GKWPoint 2 d))))
    (holes : Set (GKWPoint 2 d)) : Set (Set (Set (GKWPoint 2 d))) :=
  families ∩ gkwPartitions 2 d {2} holesᶜ

theorem gkw_four_layer_card {d : ℕ} (holeSets : Finset (Set (GKWPoint 2 d)))
    (families : Set (Set (Set (GKWPoint 2 d)))) :
    ∑ U ∈ holeSets, (gkwPartialFamily families U).ncard ^ 4 ≤
      (gkwPartitions 2 (d + 2) {2} univ).ncard := by
  classical
  let source := Σ U : ↥holeSets, GKWPoint 2 2 → gkwPartialFamily families U.1
  let target := ↥(gkwPartitions 2 (d + 2) {2} univ)
  let glue (s : source) : target :=
    ⟨gkwGluedSquares s.1.1 (fun y => (s.2 y).1),
      gkwGluedSquares_partition (fun y => (s.2 y).property.2)⟩
  have hGlue : Function.Injective glue := by
    rintro ⟨U, layers⟩ ⟨V, layers'⟩ h
    have heq := congrArg Subtype.val h
    have hUV : U = V := Subtype.ext (gkwGluedSquares_holes_inj heq)
    subst V
    congr 1
    funext y
    apply Subtype.ext
    exact congrFun (gkwGluedSquares_injOn (fun y => (layers y).property.2)
      (fun y => (layers' y).property.2) heq) y
  have hCard := Fintype.card_le_of_injective glue hGlue
  have hNcard :
      Fintype.card target = (gkwPartitions 2 (d + 2) {2} univ).ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hNcard] at hCard
  convert hCard using 1
  dsimp [source]
  rw [Fintype.card_sigma, ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro U _
  simp [Set.ncard_eq_toFinset_card']


theorem gkw_partial_family_sum {d : ℕ} (holeSets : Finset (Set (GKWPoint 2 d)))
    (families : Set (Set (Set (GKWPoint 2 d))))
    (hFamily : ∀ P ∈ families, ∃ U ∈ holeSets, P ∈ gkwPartitions 2 d {2} Uᶜ) :
    families.ncard = ∑ U ∈ holeSets, (gkwPartialFamily families U).ncard := by
  classical
  let choice := families.toFinset
  let holes (P : Set (Set (GKWPoint 2 d))) := (⋃₀ P)ᶜ
  have hMap : ∀ P ∈ choice, holes P ∈ holeSets := by
    intro P hP
    obtain ⟨U, hU, hpart⟩ := hFamily P (Set.mem_toFinset.mp hP)
    simpa [holes, hpart.2.2] using hU
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise hMap]
  apply Finset.sum_congr rfl
  intro U _
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext P
  rw [Finset.mem_filter, Set.mem_toFinset, Set.mem_toFinset]
  change (P ∈ families ∧ holes P = U) ↔ P ∈ families ∩ gkwPartitions 2 d {2} Uᶜ
  constructor
  · rintro ⟨hP, hU⟩
    obtain ⟨V, _, hpart⟩ := hFamily P hP
    have hV : V = U := by simpa [holes, hpart.2.2] using hU
    exact ⟨hP, hV ▸ hpart⟩
  · rintro ⟨hP, hpart⟩
    exact ⟨hP, by simp [holes, hpart.2.2]⟩


noncomputable def gkwSmallHoleSets (d h : ℕ) : Finset (Set (GKWPoint 2 d)) := by
  classical
  exact Finset.univ.filter (fun U => U.ncard ≤ h)

theorem gkwSmallHoleSets_card (d h : ℕ) :
    (gkwSmallHoleSets d h).card = ∑ j ∈ Finset.range (h + 1), (2^d : ℕ).choose j := by
  classical
  have hMap : ∀ U ∈ gkwSmallHoleSets d h, U.ncard ∈ Finset.range (h + 1) := by
    intro U hU
    have hn : U.ncard ≤ h := (Finset.mem_filter.mp hU).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hCard := Set.ncard_powerset_ncard (s := (univ : Set (GKWPoint 2 d))) (Set.toFinite _) j
  have hSet : (↑((gkwSmallHoleSets d h).filter (fun U => U.ncard = j)) :
      Set (Set (GKWPoint 2 d))) = {U ⊆ univ | Set.ncard U = j} := by
    ext U
    constructor
    · intro hU
      exact ⟨Set.subset_univ _, (Finset.mem_filter.mp hU).2⟩
    · rintro ⟨_, hU⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hU ▸ hj'⟩, hU⟩
  rw [← Set.ncard_coe_finset, hSet, hCard]
  simp

end GKW
