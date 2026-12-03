/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp ordered additive-triple count for twenty-one shifts in every dimension at least four. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyOneLocalGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open Finset
open scoped BigOperators
namespace TwentyOne

open EighteenCertificate (tripleHorizontal)

/-- The exact value is attained in every admissible ambient space. -/
private theorem attainment {n t : ℕ} (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    ∃ A B : Finset (Ambient n), A.card = 21 ∧ B.card = t ∧
      shiftTripleCount A B = 21 * t - twentyOneDeficit (t : ZMod 27) := by
  have hR := residue_attainment (t : ZMod 27)
  rw [ZMod.val_natCast] at hR
  obtain ⟨A, B, hA, hB, hscore⟩ :=
    exists_lifted_cube_attainment (by omega) ht (cubeInitialSegment 21) _ hR.1
  have hcard : (cubeInitialSegment 21).card = 21 := by decide +kernel
  rw [hcard] at hA hscore
  exact ⟨A, B, hA, hB, by omega⟩

/-- The rank-three bound on one cube follows from the common omitted-shift inequality. -/
private theorem cube_upper (D C : Finset Cube) (hD : D.card = 21) :
    shiftTripleCount D C + twentyOneDeficit (C.card : ZMod 27) ≤ 21 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + twentyOneDeficit (m.val : ZMod 27) =
      21 * m.val + 6 * omittedMin m.val) ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  change _ + 6 * omittedMin C.card ≤ _ at h
  dsimp only at hOcc
  omega

/-- Deleting a selected shift and using the checked 20-shift endpoint bounds its loss.
The odd greedy prefix supplies the two-unit margin. -/
private theorem directional_cap {n : ℕ} {B : Finset (Ambient n)} (P : GreedyPrefix B 10)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n)
    (hbad : 21 * B.card < shiftTripleCount P.shifts B + twentyOneDeficit (B.card : ZMod 27)) :
    21 * B.card + 2 ≤ shiftTripleCount P.shifts B + twentyOneDeficit (B.card : ZMod 27) ∧
    ∀ a ∈ P.shifts, B.card - shiftCount B a + 2 ≤ min (cyclicDistance (B.card : ZMod 27)) 9 := by
  classical
  have hpar := P.parity
  have heven := Nat.even_iff.mp (even (B.card : ZMod 27))
  have hmargin : 21 * B.card + 2 ≤ shiftTripleCount P.shifts B +
      twentyOneDeficit (B.card : ZMod 27) := by omega
  refine ⟨hmargin, ?_⟩
  intro a ha
  have hcard : (P.shifts.erase a).card = 20 := by rw [card_erase_of_mem ha, P.card_eq]
  have h20 := (result_twenty hn hB).2 ⟨P.shifts.erase a, B, hcard, rfl, rfl⟩
  rw [← Twenty.formula] at h20
  change shiftTripleCount (P.shifts.erase a) B ≤ _ at h20
  have hdef : Twenty.twentyDeficit (B.card : ZMod 27) ≤ 20 * B.card := by
    have hres := (by decide +kernel : ∀ r : ZMod 27,
      Twenty.twentyDeficit r ≤ 20 * r.val) (B.card : ZMod 27)
    rw [ZMod.val_natCast] at hres
    exact hres.trans (Nat.mul_le_mul_left 20 (Nat.mod_le B.card 27))
  have hsum : shiftTripleCount (P.shifts.erase a) B + shiftCount B a =
      shiftTripleCount P.shifts B := by
    simp only [shiftTripleCount_eq_sum_shiftCount, sum_erase_add _ _ ha]
  have hinc := increment (B.card : ZMod 27)
  have hscore := shiftCount_le_card B a
  omega

/-- The transverse arithmetic hypothesis after transporting the rank-three prefix and its first
outside direction. The callback receives the actual four-dimensional fibres and a checked row. -/
private theorem transverse {n : ℕ} (S B : Finset (Ambient n))
    (hs : S.card = 7 ∨ S.card = 9 ∨ S.card = 11 ∨ S.card = 13 ∨ S.card = 15 ∨ S.card = 17 ∨ S.card = 19)
    (hneg : ∀ p ∈ S, -p ∈ S) (hzero : 0 ∈ S)
    (z : Ambient n) (hrank : Module.finrank F (Eighteen.shiftSpan S) = 3)
    (hz : z ∉ Eighteen.shiftSpan S)
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (hq : (B.card - shiftCount B z) + 2 ≤ min (cyclicDistance (B.card : ZMod 27)) 9)
    (hbad : S.card * B.card - shiftTripleCount S B +
      (21 - S.card) * (B.card - shiftCount B z) + 2 ≤ twentyOneDeficit (B.card : ZMod 27))
    (finish : ∀ (W : Submodule F (Ambient n)) [Fintype W] (e : Ambient n ≃+ (Cube × F) × W)
        (D : Finset Cube),
      (cubeHorizontal D).map (liftProductShift e) = S →
      let C := productFiber e B
      let a := fun i => Eighteen.sliceOccupancy (C i) 0
      let b := fun i => Eighteen.sliceOccupancy (C i) 1
      let c := fun i => Eighteen.sliceOccupancy (C i) 2
      let q := B.card - shiftCount B z
      let r := (B.card : ZMod 27)
      let f := ∑ i : W, spread (a i).val (b i).val (c i).val
      let H := S.card * B.card - shiftTripleCount S B
      (∑ i : W, SeventeenCertificate.tripleResidue (a i) (b i) (c i)) = r →
      (∑ i : W, tripleHorizontal S.card q (a i) (b i) (c i)) ≤ H →
      f ≤ q → H ≤ (S.card - 1) * q →
      ∀ low ≤ H, (S.card, cyclicDistance r, q, f, low) ∈ profileRows → False) : False := by
  classical
  obtain ⟨u, v, w, hu, hv, hw, hLI, hspan⟩ := Eighteen.basis_of_span_rank_three S hrank
  refine Twenty.with_full_transverse_coordinates S B hneg hzero u v w z hu hv hw hLI
    (fun p hp => hspan.symm ▸ Submodule.subset_span hp) (hspan.symm ▸ hz) hInside ?_
  intro W _ e D hmap hD hDz hDn hFirst hSecond hThird C a b c hdir hr hSpread hSum
  have hSeven (h : S.card = 7) : D = cubeSevenShifts :=
    (Finset.eq_of_subset_of_card_le
      (cubeSeven_subset D hDz hDn hFirst hSecond hThird) (by rw [hD, h]; decide)).symm
  have hSpanD := Eighteen.span_eq_top_of_axes D hFirst hSecond hThird
  let q := B.card - shiftCount B z
  have hq8 : q ≤ 8 := by change q + 2 ≤ _ at hq; omega
  let H := S.card * B.card - shiftTripleCount S B
  let f := ∑ i : W, spread (a i).val (b i).val (c i).val
  have hhq : H ≤ (S.card - 1) * q :=
    horizontal_cap S B hzero q (fun p hp => Nat.sub_le_sub_left (hInside p hp) _)
  by_cases h19 : S.card = 19
  · have hh : ∑ i : W, Twenty.lastLocal (a i) (b i) (c i) ≤ H := by
      change _ ≤ S.card * B.card - _
      rw [← hSum]
      apply sum_le_sum
      intro i _
      rw [h19]
      exact Twenty.last_fiber D (C i) (hD.trans h19)
    apply last_prefix_impossible univ a b c q H f (B.card : ZMod 27) hr hh rfl hSpread hq
    · simpa [h19] using hhq
    · change H + (21 - S.card) * q + 2 ≤ _ at hbad
      simpa [h19] using hbad
  have hs' : S.card = 7 ∨ S.card = 9 ∨ S.card = 11 ∨ S.card = 13 ∨ S.card = 15 ∨ S.card = 17 := by
    rcases hs with h | h | h | h | h | h | h <;> omega
  have hh : ∑ i : W, tripleHorizontal S.card q (a i) (b i) (c i) ≤ H := by
    change _ ≤ S.card * B.card - _
    rw [← hSum]
    apply sum_le_sum
    intro i _
    exact Eighteen.horizontal_fiber _ q hs' D (C i) hD hDz hDn hSpanD hSeven hq8 (hdir i)
  obtain ⟨low, hlow, hrow⟩ := aggregate_profiles univ a b c S.card q H f (B.card : ZMod 27)
    hs' hr hh rfl hSpread hq hhq hbad
  exact finish W e D hmap hr hh hSpread hhq low hlow hrow

/-- The marked-fibre constraints force a unique partial four-dimensional fibre. -/
private theorem unique_partial {W : Type*} [Fintype W]
    (C : W → Finset (Cube × F)) (a b c : W → Fin 28) (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (ha : ∀ i, (a i).val = (slice (C i) 0).card)
    (hb : ∀ i, (b i).val = (slice (C i) 1).card)
    (hc : ∀ i, (c i).val = (slice (C i) 2).card)
    (hspread : (∑ i : W, spread (a i).val (b i).val (c i).val) = f)
    (hocc : ∀ i, (a i).val + (b i).val + (c i).val = 0 ∨
      (a i).val + (b i).val + (c i).val = 81 ∨
      PartialPattern s m (a i).val (b i).val (c i).val) :
    ∃ w : W, (C w).card ∈ [8, 10, 11, 12, 13, 67] ∧
      PartialPattern s m (slice (C w) 0).card (slice (C w) 1).card (slice (C w) 2).card ∧
      ∀ i ≠ w, C i = ∅ ∨ C i = univ := by
  classical
  have hrowFacts : 0 < f ∧
      ∀ a b c : ℕ, PartialPattern s m a b c →
        (a + b + c) ∈ [8, 10, 11, 12, 13, 67] ∧ spread a b c = f := by
    simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
    rcases hrow with h | h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
      simp [PartialPattern, spread] <;> omega
  have hdata (i : W) :
      (a i).val + (b i).val + (c i).val = 0 ∨
      (a i).val + (b i).val + (c i).val = 81 ∨
      (((a i).val + (b i).val + (c i).val) ∈ [8, 10, 11, 12, 13, 67] ∧
        spread (a i).val (b i).val (c i).val = f) ∧
      PartialPattern s m (a i).val (b i).val (c i).val :=
    (hocc i).imp_right (Or.imp_right fun hp => ⟨hrowFacts.2 _ _ _ hp, hp⟩)
  have hCard (i : W) : (C i).card = (a i).val + (b i).val + (c i).val := by
    rw [ha, hb, hc]
    exact card_eq_sum_cube_slices (C i)
  have hf : 0 < f := hrowFacts.1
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
  rcases hdata w with h | h | ⟨⟨hm,hfw⟩,hpat⟩
  · exact (hw (hzero w (Or.inl h))).elim
  · exact (hw (hzero w (Or.inr h))).elim
  refine ⟨w, (hCard w).symm ▸ hm, ?_, ?_⟩
  · rwa [ha, hb, hc] at hpat
  · intro i hi
    have hsum := sum_erase_add (univ : Finset W)
      (fun j => spread (a j).val (b j).val (c j).val) (mem_univ w)
    rw [hfw, hspread] at hsum
    have hle : spread (a i).val (b i).val (c i).val ≤
      ∑ j ∈ (univ : Finset W).erase w, spread (a j).val (b j).val (c j).val :=
      single_le_sum (f := fun j => spread (a j).val (b j).val (c j).val) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hi, mem_univ i⟩)
    rcases hdata i with h | h | ⟨⟨_,hfi⟩,_⟩
    · exact Or.inl (card_eq_zero.mp ((hCard i).trans h))
    · exact Or.inr ((card_eq_iff_eq_univ (C i)).mp ((hCard i).trans (h.trans (by decide))))
    · omega

/-- Transport the ambient 21-shift loss, prefix loss, and greedy comparison to the
unique partial fibre. The cardinality gap hypotheses work in either orientation. -/
private theorem localize {n : ℕ} (A S B : Finset (Ambient n)) (z : Ambient n)
    (W : Submodule F (Ambient n)) [Fintype W]
    (e : Ambient n ≃+ (Cube × F) × W) (D : Finset Cube) (w : W)
    (hA : A.card = 21) (hSA : S ⊆ A) (h0 : 0 ∈ S)
    (hmap : (cubeHorizontal D).map (liftProductShift e) = S)
    (hsmall : 7 < (productFiber e B w).card)
    (hlarge : 7 + (productFiber e B w).card < 81)
    (hother : ∀ i ≠ w, productFiber e B i = ∅ ∨ productFiber e B i = univ)
    (hcap : ∀ d ∈ A, B.card - shiftCount B d ≤ 7)
    (hInside : ∀ d ∈ S, shiftCount B z ≤ shiftCount B d)
    (hOutside : ∀ d ∉ S, shiftCount B d ≤ shiftCount B z) :
    let C := productFiber e B w
    let q := B.card - shiftCount B z
    ∃ A' S' : Finset (Cube × F), A'.card = 21 ∧ S'.card = S.card ∧ S' ⊆ A' ∧ 0 ∈ S' ∧
      (∀ d ∈ S', d.2 = 0) ∧
      (∀ d ∈ S', C.card - shiftCount C d ≤ q) ∧
      (∀ d ∈ A' \ S', q ≤ C.card - shiftCount C d) ∧
      (∀ d ∈ A', C.card - shiftCount C d ≤ 7) ∧
      S'.card * C.card - shiftTripleCount S' C = S.card * B.card - shiftTripleCount S B ∧
      21 * C.card - shiftTripleCount A' C = 21 * B.card - shiftTripleCount A B := by
  dsimp only
  let C := productFiber e B
  let q := B.card - shiftCount B z
  classical
  let B' := B.map e.toEquiv.toEmbedding
  let g : Ambient n → Cube × F := fun d => (e d).1
  have hB' : B'.card = B.card := card_map _
  have hC' (i : W) : productFiber (AddEquiv.refl ((Cube × F) × W)) B' i = C i := by
    dsimp only [C]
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
  have hstay (d : Ambient n) (hd : d ∈ A) : (e d).2 = 0 := by
    have h := hcap d hd
    apply Twenty.stays_in_unique_partial_fiber B' w (e d) 7 hother'
    · rw [hB', shiftCount_map]
      omega
    · change 7 < (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card
      rw [hC']
      exact hsmall
    · change 7 + (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card < Fintype.card (Cube × F)
      rw [hC', hdim]
      exact hlarge
  have hloss (d : Ambient n) (hd : d ∈ A) :
      B.card - shiftCount B d = (C w).card - shiftCount (C w) (g d) := by
    have h := Twenty.loss_eq_unique_partial_fiber B' w (g d) hother'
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
  have hA' : A'.card = 21 := (card_image_of_injOn hinj).trans hA
  have hS' : S'.card = S.card := card_image_of_injOn (hinj.mono hSA)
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
    rw [← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq, sum_image (hinj.mono hTA)]
    exact sum_congr rfl (fun d hd => hloss d (hTA hd))
  have hlocalInside (d : Cube × F) (hd : d ∈ S') :
      (C w).card - shiftCount (C w) d ≤ q := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    rw [← hloss x (hSA hx)]
    exact Nat.sub_le_sub_left (hInside x hx) _
  have hlocalOutside (d : Cube × F) (hd : d ∈ A' \ S') :
      q ≤ (C w).card - shiftCount (C w) d := by
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have hxS : x ∉ S := fun h => hn (mem_image.mpr ⟨x,h,rfl⟩)
    rw [← hloss x hx]
    exact Nat.sub_le_sub_left (hOutside x hxS) _
  refine ⟨A', S', hA', hS', hSA', h0', hhor, hlocalInside, hlocalOutside, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
    rw [← hloss x hx]
    exact hcap x hx
  · exact (hsum S hSA).symm
  · have h := (hsum A (Subset.refl _)).symm
    simpa only [hA, show (A.image g).card = 21 from hA'] using h

private theorem transverse_closed {n : ℕ}
    (A S B : Finset (Ambient n)) (z : Ambient n)
    (hA : A.card = 21) (hSA : S ⊆ A)
    (hs : S.card = 7 ∨ S.card = 9 ∨ S.card = 11 ∨ S.card = 13 ∨ S.card = 15 ∨ S.card = 17 ∨ S.card = 19)
    (hneg : ∀ p ∈ S, -p ∈ S) (hzero : 0 ∈ S)
    (hrank : Module.finrank F (Eighteen.shiftSpan S) = 3)
    (hz : z ∉ Eighteen.shiftSpan S)
    (hInside : ∀ p ∈ S, shiftCount B z ≤ shiftCount B p)
    (hOutside : ∀ p ∉ S, shiftCount B p ≤ shiftCount B z)
    (hq : (B.card - shiftCount B z) + 2 ≤ min (cyclicDistance (B.card : ZMod 27)) 9)
    (hcap : ∀ p ∈ A, B.card - shiftCount B p ≤ 7)
    (hm : (B.card : ZMod 27).val ≤ 13)
    (hbad : S.card * B.card - shiftTripleCount S B +
      (21 - S.card) * (B.card - shiftCount B z) + 2 ≤ twentyOneDeficit (B.card : ZMod 27))
    (hstrict : 21 * B.card + 2 ≤ shiftTripleCount A B + twentyOneDeficit (B.card : ZMod 27)) : False := by
  classical
  apply transverse S B hs hneg hzero z hrank hz hInside hq hbad
  intro W _ e D hmap C a b c q r f H hr hh hf hhq low hlow hrow
  have hdist : cyclicDistance r = r.val := by
    unfold cyclicDistance
    change r.val ≤ 13 at hm
    omega
  let m := r.val
  rw [hdist] at hrow
  have hs' : S.card = 7 ∨ S.card = 9 ∨ S.card = 11 ∨ S.card = 13 ∨ S.card = 15 ∨ S.card = 17 := by
    simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
    omega
  have hocc (i : W) :=
    forced_occupancy univ a b c S.card q H f r hm hs' hr hh rfl hf hq hhq hbad i (mem_univ i)
  obtain ⟨w, hw, hpat, hother⟩ :=
    unique_partial C a b c S.card m q f low hrow (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl hocc
  have hsmall : 7 < (C w).card := by simp at hw; omega
  have hlarge : 7 + (C w).card < 81 := by simp at hw; omega
  obtain ⟨A', S', hA', hS', hSA', h0', hhor, hin', hout', hcap', hH', hLoss'⟩ :=
    localize A S B z W e D w hA hSA hzero hmap hsmall hlarge hother hcap hInside hOutside
  have hmcast : (m : ZMod 27) = r := ZMod.natCast_zmod_val _
  have hbad' : S'.card * (C w).card - shiftTripleCount S' (C w) +
      (21 - S.card) * q + 2 ≤ twentyOneDeficit (m : ZMod 27) := by
    rw [hH', hmcast]
    exact hbad
  have hstrict' : 21 * (C w).card - shiftTripleCount A' (C w) + 2 ≤
      twentyOneDeficit (m : ZMod 27) := by
    rw [hLoss', hmcast]
    have hle := score_le_mul_card A B
    rw [hA] at hle
    change 21 * B.card + 2 ≤ shiftTripleCount A B + twentyOneDeficit r at hstrict
    omega
  by_cases hsolved : m = 8 ∨ m = 10 ∨ (m = 13 ∧ (C w).card = 13)
  · have h := close_eight_ten_thirteen A' S' (C w) S.card m q f low
      hrow hA' hS' hSA' hhor hpat hout' hsolved
    omega
  have hremaining : m = 11 ∨ m = 12 ∨ (m = 13 ∧ (C w).card = 67) := by
    have hm' : m = 8 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by
      change (S.card, m, q, f, low) ∈ profileRows at hrow
      simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
      omega
    rcases hm' with h | h | h | h | h
    · exact (hsolved (Or.inl h)).elim
    · exact (hsolved (Or.inr (Or.inl h))).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hc := card_eq_sum_cube_slices (C w)
      change PartialPattern S.card m _ _ _ at hpat
      rw [h] at hpat
      rcases hpat with h13 | h67
      · exact (hsolved (Or.inr (Or.inr ⟨h, hc.trans h13.1⟩))).elim
      · exact Or.inr (Or.inr ⟨h, hc.trans h67.1⟩)
  rcases hremaining with he | ht | hc
  · exact close_remaining_eleven A' S' (C w) S.card m q f low hrow hA' hS' hSA' h0'
      hhor hpat hin' hout' hcap' (by rw [hH']; exact hlow) hbad' hstrict' he
  · exact close_remaining_twelve A' S' (C w) S.card m q f low hrow hA' hS' hSA' h0'
      hhor hpat hin' hout' hcap' (by rw [hH']; exact hlow) hbad' hstrict' ht
  · exact close_remaining_thirteen_complement A' S' (C w) S.card m q f low hrow hA' hS' hSA' h0'
      hhor hpat hin' hout' hcap' (by rw [hH']; exact hlow) hbad' hstrict' hc

private theorem upper_small {n : ℕ}
    (A B : Finset (Ambient n)) (hA : A.card = 21)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) (hm : (B.card : ZMod 27).val ≤ 13) :
    shiftTripleCount A B + twentyOneDeficit (B.card : ZMod 27) ≤ 21 * B.card := by
  classical
  have hroom : 21 ≤ 3 ^ n := (show 21 ≤ 3 ^ 4 by decide).trans
    (Nat.pow_le_pow_right (by decide) hn)
  obtain ⟨P, _, hCross⟩ := Eighteen.greedy_prefix_with_rank B 10 hroom
  have hP : P.shifts.card = 21 := P.card_eq
  have hfull : (univ : Finset (Ambient n)).card = 3 ^ n := by simp [Ambient, ZMod.card]
  obtain ⟨u, _, hu, humax⟩ := choose_shift univ B P.shifts (by rw [hP,hfull]; exact lt_of_lt_of_le (by decide : 21 < 3 ^ 4) (Nat.pow_le_pow_right (by decide) hn))
  have hcompare := shiftTripleCount_le_of_threshold A P.shifts B (shiftCount B u)
    (fun p _ hp => humax p (mem_univ _) hp)
    (fun p hp => P.scores p hp u hu)
  rw [hA, hP] at hcompare
  apply (Nat.add_le_add_right (Nat.le_of_add_le_add_right hcompare) _).trans
  by_contra! hbad
  obtain ⟨hmargin, hcap⟩ := directional_cap P hn hB hbad
  by_cases hLarge : 3 < Module.finrank F (Eighteen.shiftSpan P.shifts)
  · obtain ⟨j, Q, p, hj, hj10, hQP, hRank, hp, hpQ, hpmax⟩ := hCross hLarge
    let s := Q.shifts.card
    have hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 ∨ s = 19 := by
      have hc : s = 2 * j + 1 := Q.card_eq
      omega
    have hq : (B.card - shiftCount B p) + 2 ≤ min (cyclicDistance (B.card : ZMod 27)) 9 := by
      have hsub := card_le_card hQP
      have hcd : Q.shifts.card = 2 * j + 1 := Q.card_eq
      have hex : (P.shifts \ Q.shifts).Nonempty := by
        apply card_pos.mp
        rw [card_sdiff_of_subset hQP, hP]
        omega
      obtain ⟨a, ha⟩ := hex
      obtain ⟨haP, haQ⟩ := mem_sdiff.mp ha
      exact (Nat.add_le_add_right (Nat.sub_le_sub_left (hpmax a haQ) B.card) 2).trans (hcap a haP)
    have htail := score_add_tail_bound P.shifts Q.shifts B p hQP hpmax
    rw [hP] at htail
    have hprefix : s * B.card - shiftTripleCount Q.shifts B +
        (21 - s) * (B.card - shiftCount B p) + 2 ≤ twentyOneDeficit (B.card : ZMod 27) := by
      have hsB : shiftTripleCount Q.shifts B ≤ s * B.card := score_le_mul_card _ _
      have hpB := Nat.mul_le_mul_left (21 - s) (shiftCount_le_card B p)
      have hs21 : s ≤ 21 := (card_le_card hQP).trans_eq hP
      have hmul : 21 * B.card = s * B.card + (21 - s) * B.card := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hs21]
      change _ ≤ _ + (21 - s) * shiftCount B p at htail
      rw [Nat.mul_sub_left_distrib]
      omega
    exact transverse_closed P.shifts Q.shifts B p hP hQP hs Q.neg_mem Q.zero_mem hRank hp
      (fun d hd => Q.scores d hd p hpQ) hpmax hq
      (fun d hd => by have := hcap d hd; omega) hm hprefix hmargin
  · have hRank : Module.finrank F (Eighteen.shiftSpan P.shifts) = 3 := by
      have := Eighteen.span_rank_ge_three P.shifts (by omega)
      omega
    obtain ⟨u, v, w, _, _, _, hLI, hspan⟩ := Eighteen.basis_of_span_rank_three P.shifts hRank
    exact (not_lt_of_ge (cube_span_upper P.shifts B hP u v w hLI
      (fun d hd => hspan.symm ▸ Submodule.subset_span hd)
      twentyOneDeficit (by decide) subadditive cube_upper)) hbad

private theorem upper {n : ℕ}
    (A B : Finset (Ambient n)) (hA : A.card = 21)
    (hn : 4 ≤ n) (hB : B.card < 3 ^ n) :
    shiftTripleCount A B + twentyOneDeficit (B.card : ZMod 27) ≤ 21 * B.card := by
  classical
  by_cases hm : (B.card : ZMod 27).val ≤ 13
  · exact upper_small A B hA hn hB hm
  have hfull : Fintype.card (Ambient n) = 3 ^ n := by simp [Ambient, ZMod.card]
  have hBpos : 0 < B.card := by
    by_contra! h
    have hz : B.card = 0 := by omega
    rw [hz] at hm
    exact hm (by decide)
  have hBc : Bᶜ.card < 3 ^ n := by rw [card_compl, hfull]; omega
  have hpow : ((3 ^ n : ℕ) : ZMod 27) = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [pow_add, Nat.cast_mul, show (((3 ^ 3 : ℕ) : ZMod 27)) = 0 by decide, zero_mul]
  have hmod : (Bᶜ.card : ZMod 27) = -(B.card : ZMod 27) := by
    rw [card_compl, hfull, Nat.cast_sub hB.le, hpow, zero_sub]
  have hsmall : (Bᶜ.card : ZMod 27).val ≤ 13 := by
    rw [hmod]
    exact (by decide +kernel : ∀ r : ZMod 27, ¬ r.val ≤ 13 → (-r).val ≤ 13) _ hm
  have h := upper_small A Bᶜ hA hn hBc hsmall
  rw [hmod, neg] at h
  have hloss : 21 * Bᶜ.card - shiftTripleCount A Bᶜ = 21 * B.card - shiftTripleCount A B := by
    rw [← hA, ← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq]
    exact sum_congr rfl fun d _ => Twenty.loss_compl_general B d
  have hle := score_le_mul_card A B
  rw [hA] at hle
  omega

end TwentyOne

open TwentyOne

/-- Exact ordered additive-triple maximum for twenty-one shifts. -/
theorem result_twentyone {n t : ℕ}
    (hn : 4 ≤ n) (ht : t < 3 ^ n) :
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 21 ∧ B.card = t ∧
        ((A ×ˢ B ×ˢ B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (21 * (t - t % 27) + (t % 27) ^ 2 -
        6 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27))) := by
  rw [← formula]
  constructor
  · obtain ⟨A, B, hA, hB, hscore⟩ := attainment hn ht
    exact ⟨A, B, hA, hB, hscore⟩
  · rintro k ⟨A, B, hA, hB, rfl⟩
    change shiftTripleCount A B ≤ _
    have h := upper A B hA hn (hB ▸ ht)
    rw [hB] at h
    exact Nat.le_sub_of_add_le h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
