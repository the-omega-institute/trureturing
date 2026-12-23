/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transport of directional losses to the unique partial four-dimensional fiber. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyLocalGeometry

/-! # Coordinate reduction for twenty shifts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Twenty

open Finset
open scoped BigOperators
open SeventeenCertificate (tripleResidue)

/-- A shift supported in the first factor loses the sum of its directional losses in the fibers. -/
private theorem sum_fiber_losses {n : ℕ} (W : Submodule F (Ambient n)) [Fintype W]
    (e : Ambient n ≃+ (Cube × F) × W) (B : Finset (Ambient n))
    (z : Ambient n) (t : Cube × F) (hz : e z = (t, 0)) :
    (∑ i : W, ((productFiber e B i).card - shiftCount (productFiber e B i) t)) =
      B.card - shiftCount B z := by
  classical
  rw [card_eq_sum_productFibers e B, shiftCount_eq_sum_productFibers e B z t hz,
    sum_tsub_distrib _ (fun i _ => shiftCount_le_card (productFiber e B i) t)]

/-- Put the horizontal prefix and transverse unit direction in the same coordinates,
and transfer the score and spread constraints to the indexed fibers. -/
theorem with_full_transverse_coordinates_and_direction
    {n : ℕ} (S B : Finset (Ambient n))
    (hneg : ∀ p ∈ S, -p ∈ S) (h0 : 0 ∈ S)
    (u v w z : Ambient n) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hLI : LinearIndependent F ![u, v, w])
    (hspan : ∀ p ∈ S, p ∈ Submodule.span F (Set.range ![u, v, w]))
    (hz : z ∉ Submodule.span F (Set.range ![u, v, w]))
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (finish : ∀ (W : Submodule F (Ambient n)) [Fintype W]
      (e : Ambient n ≃+ (Cube × F) × W) (D : Finset Cube),
      (cubeHorizontal D).map (liftProductShift e) = S →
      D.card = S.card → 0 ∈ D → (∀ p ∈ D, -p ∈ D) →
      cubeFirst ∈ D → cubeSecond ∈ D → cubeThird ∈ D →
      e z = ((0, 1), 0) →
      let C := productFiber e B
      let a := fun i => Eighteen.sliceOccupancy (C i) 0
      let b := fun i => Eighteen.sliceOccupancy (C i) 1
      let c := fun i => Eighteen.sliceOccupancy (C i) 2
      (∀ i p, p ∈ D → (C i).card - shiftCount (C i) (p, 0) ≤ B.card - shiftCount B z) →
      (∑ i : W, tripleResidue (a i) (b i) (c i)) = (B.card : ZMod 27) →
      (∑ i : W, spread (a i).val (b i).val (c i).val) ≤ B.card - shiftCount B z →
      (∑ i : W, (S.card * (C i).card - shiftTripleCount (cubeHorizontal D) (C i))) =
        S.card * B.card - shiftTripleCount S B → False) : False := by
  classical
  obtain ⟨W, e, D, hmap, eu, ev, ew, ez⟩ :=
    exists_transverse_cube_coordinates S u v w z hLI hspan hz
  let : Fintype W := Fintype.ofFinite W
  let f := e.toAddEquiv
  let C := productFiber f B
  have hD : D.card = S.card := by
    simpa only [cubeHorizontal, Finset.card_map] using congrArg Finset.card hmap
  have hmem (p : Cube) : f.symm ((p, 0), 0) ∈ S ↔ p ∈ D := by
    rw [← hmap]
    exact (mem_map' (liftProductShift f)).trans
      (mem_map' (liftProductShift (AddEquiv.refl (Cube × F))))
  have axis {p : Ambient n} {d : Cube} (hp : p ∈ S) (he : f p = ((d, 0), 0)) : d ∈ D :=
    (hmem d).mp ((f.symm_apply_eq.mpr he.symm).symm ▸ hp)
  refine finish W f D hmap hD (axis h0 (map_zero f)) ?_
    (axis hu eu) (axis hv ev) (axis hw ew) ez ?_ ?_ ?_ ?_
  · intro d hd
    exact axis (hneg _ ((hmem d).mpr hd)) (by simp)
  · intro i d hd
    let p := f.symm ((d, 0), 0)
    have htotal := sum_fiber_losses W f B p (d, 0) (f.apply_symm_apply _)
    calc
      _ ≤ ∑ i : W, ((C i).card - shiftCount (C i) (d, 0)) :=
        single_le_sum (f := fun i : W => (C i).card - shiftCount (C i) (d, 0))
          (fun _ _ => Nat.zero_le _) (mem_univ i)
      _ ≤ _ := htotal.le.trans (Nat.sub_le_sub_left (hInside p ((hmem d).mpr hd)) _)
  · simp only [tripleResidue, Eighteen.sliceOccupancy, ← Nat.cast_sum]
    congr 1
    rw [card_eq_sum_productFibers f B]
    exact sum_congr rfl fun i _ => (card_eq_sum_cube_slices (C i)).symm
  · rw [← sum_fiber_losses W f B z (0, 1) ez]
    refine sum_le_sum fun i _ => ?_
    have h := fourth_le_pairwise_min (C i)
    have hcard := card_eq_sum_cube_slices (C i)
    change spread (Eighteen.sliceOccupancy (C i) 0).val
      (Eighteen.sliceOccupancy (C i) 1).val (Eighteen.sliceOccupancy (C i) 2).val ≤
      (C i).card - shiftCount (C i) (0, 1)
    simp only [Eighteen.sliceOccupancy, spread]
    omega
  · have hlocal (i : W) :
        shiftTripleCount (cubeHorizontal D) (C i) ≤ S.card * (C i).card := by
      simpa only [cubeHorizontal, card_map, hD] using score_le_mul_card (cubeHorizontal D) (C i)
    rw [sum_tsub_distrib _ (fun i _ => hlocal i), ← mul_sum,
      ← card_eq_sum_productFibers f B, ← shiftTripleCount_liftProductShift, hmap]

/-- Retain the coordinate map while transferring the score and spread constraints.
The map lets the terminal step transport directions outside the horizontal prefix. -/
theorem with_full_transverse_coordinates
    {n : ℕ} (S B : Finset (Ambient n))
    (hneg : ∀ p ∈ S, -p ∈ S) (h0 : 0 ∈ S)
    (u v w z : Ambient n) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hLI : LinearIndependent F ![u, v, w])
    (hspan : ∀ p ∈ S, p ∈ Submodule.span F (Set.range ![u, v, w]))
    (hz : z ∉ Submodule.span F (Set.range ![u, v, w]))
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (finish : ∀ (W : Submodule F (Ambient n)) [Fintype W]
      (e : Ambient n ≃+ (Cube × F) × W) (D : Finset Cube),
      (cubeHorizontal D).map (liftProductShift e) = S →
      D.card = S.card → 0 ∈ D → (∀ p ∈ D, -p ∈ D) →
      cubeFirst ∈ D → cubeSecond ∈ D → cubeThird ∈ D →
      let C := productFiber e B
      let a := fun i => Eighteen.sliceOccupancy (C i) 0
      let b := fun i => Eighteen.sliceOccupancy (C i) 1
      let c := fun i => Eighteen.sliceOccupancy (C i) 2
      (∀ i p, p ∈ D → (C i).card - shiftCount (C i) (p, 0) ≤ B.card - shiftCount B z) →
      (∑ i : W, tripleResidue (a i) (b i) (c i)) = (B.card : ZMod 27) →
      (∑ i : W, spread (a i).val (b i).val (c i).val) ≤ B.card - shiftCount B z →
      (∑ i : W, (S.card * (C i).card - shiftTripleCount (cubeHorizontal D) (C i))) =
        S.card * B.card - shiftTripleCount S B → False) : False := by
  refine with_full_transverse_coordinates_and_direction S B hneg h0 u v w z hu hv hw hLI hspan hz hInside ?_
  intro W _ e D hmap hD hd0 hdneg hfirst hsecond hthird _
  exact finish W e D hmap hD hd0 hdneg hfirst hsecond hthird

theorem unique_partial {W : Type*} [Fintype W]
    (C : W → Finset (Cube × F)) (a b c : W → Fin 28) (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (ha : ∀ i, (a i).val = (slice (C i) 0).card)
    (hb : ∀ i, (b i).val = (slice (C i) 1).card)
    (hc : ∀ i, (c i).val = (slice (C i) 2).card)
    (hspread : (∑ i : W, spread (a i).val (b i).val (c i).val) = f)
    (hocc : ∀ i, allowedOccupancy s (m : ZMod 27) f (a i) (b i) (c i) = true) :
    ∃ w : W, (C w).card = m ∧
      PartialPattern m (slice (C w) 0).card (slice (C w) 1).card (slice (C w) 2).card ∧
      ∀ i ≠ w, C i = ∅ ∨ C i = univ := by
  classical
  have hdata (i : W) := occupancy_data s m q f low (a i) (b i) (c i) hrow (hocc i)
  have hCard (i : W) : (C i).card = (a i).val + (b i).val + (c i).val := by
    rw [ha, hb, hc]
    exact card_eq_sum_cube_slices (C i)
  have hf : 0 < f := (row_data s m q f low hrow).1
  have hzero (i : W) (h : (a i).val + (b i).val + (c i).val = 0 ∨
      (a i).val + (b i).val + (c i).val = 81) :
      spread (a i).val (b i).val (c i).val = 0 := by
    have ha' := (a i).isLt
    have hb' := (b i).isLt
    have hc' := (c i).isLt
    unfold spread
    omega
  have hex : ∃ w : W, spread (a w).val (b w).val (c w).val ≠ 0 := by
    by_contra! h
    simp [h] at hspread
    omega
  obtain ⟨w, hw⟩ := hex
  rcases hdata w with h | h | ⟨hm,hfw,hpat⟩
  · exact (hw (hzero w (Or.inl h))).elim
  · exact (hw (hzero w (Or.inr h))).elim
  refine ⟨w, (hCard w).trans hm, ?_, ?_⟩
  · rwa [ha, hb, hc] at hpat
  · intro i hi
    have hsum := sum_erase_add (univ : Finset W)
      (fun j => spread (a j).val (b j).val (c j).val) (mem_univ w)
    rw [hfw, hspread] at hsum
    have hle : spread (a i).val (b i).val (c i).val ≤
      ∑ j ∈ (univ : Finset W).erase w, spread (a j).val (b j).val (c j).val :=
      single_le_sum (f := fun j => spread (a j).val (b j).val (c j).val) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hi, mem_univ i⟩)
    rcases hdata i with h | h | ⟨_,hfi,_⟩
    · exact Or.inl (card_eq_zero.mp ((hCard i).trans h))
    · exact Or.inr ((card_eq_iff_eq_univ (C i)).mp ((hCard i).trans (h.trans (by decide))))
    · omega

theorem close_ambient_partial {n : ℕ} (A S B : Finset (Ambient n)) (z : Ambient n)
    (W : Submodule F (Ambient n)) [Fintype W]
    (e : Ambient n ≃+ (Cube × F) × W)
    (D : Finset Cube) (C : W → Finset (Cube × F)) (w : W)
    (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (hA : A.card = 20) (hS : S.card = s) (hSA : S ⊆ A) (h0 : 0 ∈ S)
    (hmap : (cubeHorizontal D).map (liftProductShift e) = S)
    (hC : ∀ i, C i = productFiber e B i)
    (hm : (C w).card = m)
    (hpat : PartialPattern m (slice (C w) 0).card (slice (C w) 1).card (slice (C w) 2).card)
    (hother : ∀ i ≠ w, C i = ∅ ∨ C i = univ)
    (hq : q = B.card - shiftCount B z)
    (hcap : ∀ d ∈ A, B.card - shiftCount B d + 1 ≤ min m 9)
    (hInside : ∀ d ∈ S, shiftCount B z ≤ shiftCount B d)
    (hOutside : ∀ d ∉ S, shiftCount B d ≤ shiftCount B z)
    (hbudget : low ≤ s * B.card - shiftTripleCount S B) :
    twentyDeficit (m : ZMod 27) ≤ 20 * B.card - shiftTripleCount A B := by
  classical
  let B' := B.map e.toEquiv.toEmbedding
  let g : Ambient n → Cube × F := fun d => (e d).1
  have hB' : B'.card = B.card := card_map _
  have hC' (i : W) : productFiber (AddEquiv.refl ((Cube × F) × W)) B' i = C i := by
    rw [hC i]
    ext p
    rw [mem_productFiber, mem_productFiber]
    change (p, i) ∈ B' ↔ e.symm (p, i) ∈ B
    simp [B', mem_map_equiv]
  have hother' (i : W) (hi : i ≠ w) :
      productFiber (AddEquiv.refl ((Cube × F) × W)) B' i = ∅ ∨
        productFiber (AddEquiv.refl ((Cube × F) × W)) B' i = univ := by
    rw [hC']
    exact hother i hi
  have hdim : Fintype.card (Cube × F) = 81 := by decide
  have hsmall : min m 9 - 1 < m := by
    obtain ⟨_, h, _⟩ := row_data s m q f low hrow
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have hlarge : min m 9 - 1 + m < 81 := by
    obtain ⟨_, h, _⟩ := row_data s m q f low hrow
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have hstay (d : Ambient n) (hd : d ∈ A) : (e d).2 = 0 := by
    have h := hcap d hd
    apply stays_in_unique_partial_fiber B' w (e d) (min m 9 - 1) hother'
    · rw [hB', shiftCount_map]
      omega
    · change min m 9 - 1 < (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card
      rw [hC', hm]
      exact hsmall
    · change min m 9 - 1 + (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card < Fintype.card (Cube × F)
      rw [hC', hm, hdim]
      exact hlarge
  have hloss (d : Ambient n) (hd : d ∈ A) :
      B.card - shiftCount B d = (C w).card - shiftCount (C w) (g d) := by
    have h := loss_eq_unique_partial_fiber B' w (g d) hother'
    change B'.card - shiftCount B' (g d,0) =
      (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card -
        shiftCount (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w) (g d) at h
    rw [hC', hB', ← show e d = (g d, 0) from Prod.ext rfl (hstay d hd), shiftCount_map] at h
    exact h
  have hinj : Set.InjOn g (↑A : Set (Ambient n)) := by
    intro a ha b hb heq
    exact e.injective (Prod.ext heq ((hstay a ha).trans (hstay b hb).symm))
  let A' := A.image g
  let S' := S.image g
  have hA' : A'.card = 20 := (card_image_of_injOn hinj).trans hA
  have hS' : S'.card = s := (card_image_of_injOn (hinj.mono hSA)).trans hS
  have hSA' : S' ⊆ A' := image_subset_image hSA
  have h0' : 0 ∈ S' := mem_image.mpr ⟨0,h0,by simp [g]⟩
  have hhor (d : Cube × F) (hd : d ∈ S') : d.2 = 0 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    rw [← hmap] at hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    rw [cubeHorizontal] at hy
    obtain ⟨u,_,rfl⟩ := mem_map.mp hy
    change (e (e.symm ((u,0),0))).1.2 = 0
    rw [e.apply_symm_apply]
  have hsum (T : Finset (Ambient n)) (hTA : T ⊆ A) :
      T.card * B.card - shiftTripleCount T B =
        (T.image g).card * (C w).card - shiftTripleCount (T.image g) (C w) := by
    rw [← sum_losses_eq, ← sum_losses_eq, sum_image (hinj.mono hTA)]
    exact sum_congr rfl (fun d hd => hloss d (hTA hd))
  have hlocalInside (d : Cube × F) (hd : d ∈ S') :
      (C w).card - shiftCount (C w) d ≤ q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    rw [← hloss x (hSA hx), hq]
    exact Nat.sub_le_sub_left (hInside x hx) _
  have hlocalOutside (d : Cube × F) (hd : d ∈ A' \ S') :
      q ≤ (C w).card - shiftCount (C w) d := by
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have hxS : x ∉ S := fun h => hn (mem_image.mpr ⟨x,h,rfl⟩)
    rw [← hloss x hx, hq]
    exact Nat.sub_le_sub_left (hOutside x hxS) _
  have hSbudget := hsum S hSA
  rw [hS, show (S.image g).card = s from hS'] at hSbudget
  have hp := close_partial A' S' (C w) s m q f low hrow hA' hS' hSA' h0' hhor hm hpat
    hlocalInside hlocalOutside (by exact hbudget.trans_eq hSbudget)
  have hAsum := hsum A (Subset.refl _)
  rw [hA, show (A.image g).card = 20 from hA'] at hAsum
  exact hp.trans_eq hAsum.symm

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Twenty
