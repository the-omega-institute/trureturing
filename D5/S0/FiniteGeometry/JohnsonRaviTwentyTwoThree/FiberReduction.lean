/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberReduction.checkSmall
   digest: Removal of full fibers at small residues and localization to one partial fiber at large residues. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.TransverseProfiles
import D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree.FiberCertificate

/-! Removal of full fibers at small residues and localization to one partial fiber at large residues. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

open Finset
open scoped BigOperators

private theorem productFiber_map_refl {n : ℕ} {W : Submodule F (Ambient n)}
    (e : Ambient n ≃+ (Cube × F) × W) (B : Finset (Ambient n)) (w : W) :
    productFiber (AddEquiv.refl ((Cube × F) × W)) (B.map e.toEquiv.toEmbedding) w =
      productFiber e B w := by
  classical
  ext p
  rw [mem_productFiber, mem_productFiber]
  change (p, w) ∈ B.map e.toEquiv.toEmbedding ↔ e.symm (p, w) ∈ B
  simp [mem_map_equiv]

/-- With at most nine points outside full fibers, losses at most eight keep the full
fiber union invariant. The partial points contribute at most the square of their number. -/
private theorem upper_of_small_partial_mass {n : ℕ} {W : Submodule F (Ambient n)} [Fintype W]
    (e : Ambient n ≃+ (Cube × F) × W) (A B : Finset (Ambient n)) (m : ℕ)
    (hA : A.card = 23) (hm : m ≤ 9)
    (hmass : ((∑ i : W, if productFiber e B i = univ then 0 else (productFiber e B i).card) : ℕ) = m)
    (hcap : ∀ d ∈ A, B.card - shiftCount B d ≤ 8) :
    shiftTripleCount A B ≤ proposed 23 B.card := by
  classical
  let C := productFiber e B
  let B' := B.map e.toEquiv.toEmbedding
  have hC' (i : W) : productFiber (AddEquiv.refl ((Cube × F) × W)) B' i = C i :=
    productFiber_map_refl e B i
  let G := B.filter fun x => C (e x).2 = univ
  let R := B.filter fun x => C (e x).2 ≠ univ
  have hG (i : W) : productFiber e G i = if C i = univ then univ else ∅ := by
    ext x
    simp only [G, mem_productFiber, mem_filter, AddEquiv.apply_symm_apply]
    rw [← mem_productFiber e B i x]
    change x ∈ C i ∧ C i = univ ↔ _
    split <;> simp_all
  have hR (i : W) : productFiber e R i = if C i = univ then ∅ else C i := by
    ext x
    simp only [R, mem_productFiber, mem_filter, AddEquiv.apply_symm_apply]
    rw [← mem_productFiber e B i x]
    change x ∈ C i ∧ C i ≠ univ ↔ _
    split <;> simp_all
  have hRcard : R.card = m := by
    rw [card_eq_sum_productFibers e R]
    rw [← hmass]
    refine sum_congr rfl fun i _ => ?_
    change (productFiber e R i).card = if C i = univ then 0 else (C i).card
    rw [hR]
    split <;> rfl
  have hGres : (G.card : ZMod 27) = 0 := by
    rw [card_eq_sum_productFibers e G, Nat.cast_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [hG]
    split <;> decide
  have hcards : G.card + R.card = B.card := card_filter_add_card_filter_not _
  have hres : (B.card : ZMod 27) = m := by
    rw [← hcards, Nat.cast_add, hGres, hRcard, zero_add]
  have hmod : B.card % 27 = m := by
    have hv := congrArg ZMod.val hres
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : m < 27)] at hv
  have hproposed : proposed 23 B.card = 23 * G.card + m ^ 2 := by
    rw [proposed, hmod]
    have hg : B.card - m = G.card := by omega
    have ho : omittedMin m = 0 := by unfold omittedMin; omega
    simp [hg, ho]
  have full_step (d : Ambient n) (hd : B.card - shiftCount B d ≤ 8)
      (w : W) (hw : C w = univ) : C ((e d).2 + w) = univ := by
    by_contra h
    have hsmall : (C ((e d).2 + w)).card ≤ m :=
      (show (C ((e d).2 + w)).card ≤
        ∑ i : W, if C i = univ then 0 else (C i).card from by
          have hle := single_le_sum (f := fun i : W => if C i = univ then 0 else (C i).card)
            (fun _ _ => Nat.zero_le _) (mem_univ ((e d).2 + w))
          rwa [ite_eq_right h] at hle).trans_eq hmass
    have hl := Twenty.across_le_loss B' (e d) w
    change (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card -
      (productFiber (AddEquiv.refl ((Cube × F) × W)) B' ((e d).2 + w)).card ≤
      B'.card - shiftCount B' (e d) at hl
    rw [hC', hC', show B'.card = B.card from card_map _,
      show shiftCount B' (e d) = shiftCount B d from shiftCount_map e B d] at hl
    change (C w).card - (C ((e d).2 + w)).card ≤ _ at hl
    rw [hw, card_univ, show Fintype.card (Cube × F) = 81 by decide] at hl
    omega
  have full_iff (d : Ambient n) (hd : d ∈ A) (w : W) :
      C ((e d).2 + w) = univ ↔ C w = univ := by
    refine ⟨fun h => ?_, full_step d (hcap d hd) w⟩
    have hneg : B.card - shiftCount B (-d) ≤ 8 := by simpa using hcap d hd
    simpa using full_step (-d) hneg ((e d).2 + w) h
  have count_split (d : Ambient n) (hd : d ∈ A) :
      shiftCount B d = G.card + shiftCount R d := by
    let hits := B.filter fun x => d + x ∈ B
    have hf : hits.filter (fun x => C (e x).2 = univ) = G := by
      ext x
      simp only [hits, G, mem_filter, and_assoc]
      refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
      have hu := (full_iff d hd (e x).2).mpr h.2
      rw [← Prod.snd_add, ← map_add] at hu
      have hp : (e (d + x)).1 ∈ productFiber e B (e (d + x)).2 := by
        rw [show productFiber e B (e (d + x)).2 = univ from hu]
        exact mem_univ _
      simpa only [Prod.mk.eta, e.symm_apply_apply] using
        (mem_productFiber e B (e (d + x)).2 (e (d + x)).1).mp hp
    have hr : hits.filter (fun x => C (e x).2 ≠ univ) = R.filter (fun x => d + x ∈ R) := by
      ext x
      have he : C (e (d + x)).2 = univ ↔ C (e x).2 = univ := by
        rw [map_add, Prod.snd_add, full_iff d hd]
      simp only [hits, R, mem_filter]
      simp only [Ne, he]
      tauto
    have h := card_filter_add_card_filter_not (s := hits) (fun x => C (e x).2 = univ)
    rw [hf, hr] at h
    exact h.symm
  rw [hproposed, shiftTripleCount_eq_sum_shiftCount]
  calc
    _ = ∑ d ∈ A, (G.card + shiftCount R d) := sum_congr rfl count_split
    _ = 23 * G.card + shiftTripleCount A R := by
      rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), hA, shiftTripleCount_eq_sum_shiftCount]
    _ ≤ 23 * G.card + m ^ 2 := by
      apply Nat.add_le_add_left
      rw [← hRcard, ← shiftTripleCount_univ]
      simp only [shiftTripleCount_eq_sum_shiftCount]
      exact sum_le_sum_of_subset (subset_univ A)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

open Finset
open scoped BigOperators
open SeventeenCertificate (tripleResidue)
open EighteenCertificate (M selectProfile profile_of_shiftCount M_sum_le tripleHorizontal)

private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

private def budget (s m q : ℕ) : ℕ :=
  min ((s - 1) * q) (deficit 23 (m : ZMod 27) - ((23 - s) * q + 2))

private def checkCell (row : Row) (a b c : ℕ) : Bool :=
  let (s, m, q, f, _) := row
  if ha : a < 28 then
    if hb : b < 28 then
      if hc : c < 28 then
        let cost := tripleHorizontal s q ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
        let g := spread a b c
        decide (f < g ∨ a + b + c = 81 ∨ 2 * (a + b + c) ≤ cost ∨
          budget s m q < cost + M (selectProfile s q)
            ((m : ZMod 27) - ((a + b + c : ℕ) : ZMod 27)) (f - g))
      else false
    else false
  else false

private def checkSmall (row : Row) : Bool :=
  let (s, m, q, _, _) := row
  if m ≤ 9 then
    decide (budget s m q ≤ 53 ∧ (s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13)) &&
      (List.range 28).all fun a => (List.range 28).all fun b =>
        (List.range 28).all (checkCell row a b)
  else true

private theorem small_checked : profileRows.all checkSmall = true := by
  -- For spread at most f, each occupancy lies within f of the first one.
  let near (a f : ℕ) := List.range' (a - f) (min 28 (a + f + 1) - (a - f))
  have checked : profileRows.all (fun row =>
      let s := row.1
      let m := row.2.1
      let q := row.2.2.1
      let f := row.2.2.2.1
      if m ≤ 9 then
        decide (budget s m q ≤ 53 ∧ (s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13)) &&
          (List.range 28).all fun a => (near a f).all fun b =>
            (near a f).all (checkCell row a b)
      else true) = true := by decide +kernel
  apply List.all_eq_true.mpr
  rintro ⟨s, m, q, f, low⟩ hrow
  by_cases hm : m ≤ 9
  · have h := List.all_eq_true.mp checked _ hrow
    simp only [ite_eq_left hm, Bool.and_eq_true_iff] at h
    simp only [checkSmall, ite_eq_left hm, Bool.and_eq_true_iff]
    refine ⟨h.1, ?_⟩
    simp only [List.all_eq_true, List.mem_range]
    intro a ha b hb c hc
    by_cases hg : f < spread a b c
    · simp only [checkCell, dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, decide_eq_true_eq]
      exact Or.inl hg
    · have hmin_a := Nat.min_le_left a (min b c)
      have hmin_b := (Nat.min_le_right a (min b c)).trans (Nat.min_le_left b c)
      have hmin_c := (Nat.min_le_right a (min b c)).trans (Nat.min_le_right b c)
      have hmax_a := Nat.le_max_left a (max b c)
      have hmax_b := (Nat.le_max_left b c).trans (Nat.le_max_right a (max b c))
      have hmax_c := (Nat.le_max_right b c).trans (Nat.le_max_right a (max b c))
      have hclose {x y : ℕ} (hmin : min a (min b c) ≤ y) (hmax : x ≤ max a (max b c)) :
          x ≤ y + f :=
        hmax.trans ((Nat.sub_le_iff_le_add'.mp (Nat.le_of_not_gt hg)).trans
          (Nat.add_le_add_right hmin f))
      have hnear (x : ℕ) (hx : x < 28) (hlo : a ≤ x + f) (hhi : x ≤ a + f) :
          x ∈ near a f := by
        change x ∈ List.range' _ _
        rw [List.mem_range'_1]
        have hlower : a - f ≤ x := Nat.sub_le_of_le_add hlo
        have hupper : x < min 28 (a + f + 1) := Nat.lt_min.mpr ⟨hx, Nat.lt_succ_of_le hhi⟩
        exact ⟨hlower, (Nat.add_sub_of_le (hlower.trans hupper.le)).symm ▸ hupper⟩
      have hcells := List.all_eq_true.mp h.2 a (List.mem_range.mpr ha)
      have hbnear := hnear b hb (hclose hmin_b hmax_a) (hclose hmin_a hmax_b)
      have hcnear := hnear c hc (hclose hmin_c hmax_a) (hclose hmin_a hmax_c)
      exact List.all_eq_true.mp (List.all_eq_true.mp hcells b hbnear) c hcnear
  · simp only [checkSmall, ite_eq_right hm]

private theorem all_range {n : ℕ} {p : ℕ → Bool}
    (check : (List.range n).all p = true) (i : ℕ) (hi : i < n) : p i = true :=
  List.all_eq_true.mp check i (List.mem_range.mpr hi)

private def partialMass (a b c : Fin 28) : ℕ :=
  if a.val + b.val + c.val = 81 then 0 else a.val + b.val + c.val

/-- In the checked small-residue rows, the total occupancy outside full fibers is the residue. -/
private theorem small_partial_mass {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q f H low : ℕ) (r : ZMod 27)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, localHorizontal s q (a i) (b i) (c i)) ≤ H)
    (hfit : Fits s r q f H) (hsmall : r.val ≤ 9)
    (hrow : (s, r.val, q, f, low) ∈ profileRows) :
    (∑ i ∈ I, partialMass (a i) (b i) (c i)) = r.val := by
  classical
  have hall := List.all_eq_true.mp small_checked _ hrow
  change checkSmall (s, r.val, q, f, low) = true at hall
  simp only [checkSmall, ite_eq_left hsmall, Bool.and_eq_true, decide_eq_true_eq] at hall
  have hHs : H ≤ budget s r.val q := by
    unfold budget
    rw [ZMod.natCast_zmod_val]
    exact le_min hfit.2.2.1 (by have h := hfit.2.2.2; omega)
  have hs' : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 := by
    rcases hall.1.2 with e | e | e | e <;> rw [e] <;> decide
  have h19 : s ≠ 19 := by omega
  have h21 : s ≠ 21 := by omega
  simp only [localHorizontal, ite_eq_right h21, ite_eq_right h19] at hh
  obtain ⟨p, _, hp, hlocal⟩ := profile_of_shiftCount s q hs'
  have pointwise (i : ι) (hi : i ∈ I) :
      2 * partialMass (a i) (b i) (c i) ≤ tripleHorizontal s q (a i) (b i) (c i) := by
    let g := spread (a i).val (b i).val (c i).val
    let residue := tripleResidue (a i) (b i) (c i)
    let cost := tripleHorizontal s q (a i) (b i) (c i)
    have hgs := sum_erase_add I (fun j => spread (a j).val (b j).val (c j).val) hi
    change _ + g = _ at hgs
    rw [hf] at hgs
    have hg : g ≤ f := by omega
    have hrest : (∑ j ∈ I.erase i, spread (a j).val (b j).val (c j).val) = f - g := by omega
    have hq := hfit.1
    have hfg := hfit.2.1
    have h8 : f - g ≤ 8 := by omega
    have hres := sum_erase_add I (fun j => tripleResidue (a j) (b j) (c j)) hi
    change _ + residue = _ at hres
    rw [hr, ← eq_sub_iff_add_eq] at hres
    have hpot := M_sum_le (I.erase i) a b c p (hrest.symm ▸ h8)
    rw [hres, hrest] at hpot
    simp only [hlocal] at hpot
    rw [← hp] at hpot
    have hcs := sum_erase_add I (fun j => tripleHorizontal s q (a j) (b j) (c j)) hi
    rw [← hcs] at hh
    have hle : cost + M (selectProfile s q) (r - residue) (f - g) ≤ budget s r.val q := by omega
    have hc := all_range (all_range (all_range hall.2 _ (a i).isLt) _ (b i).isLt) _ (c i).isLt
    simp only [checkCell, dite_eq_left (a i).isLt, dite_eq_left (b i).isLt,
       dite_eq_left (c i).isLt, decide_eq_true_eq, ZMod.natCast_zmod_val] at hc
    change f < g ∨ _ = 81 ∨ 2 * _ ≤ cost ∨ _ < cost + M (selectProfile s q) (r - residue) (f - g) at hc
    unfold partialMass
    split
    · omega
    · omega
  have hsum := sum_le_sum pointwise
  rw [← mul_sum] at hsum
  have hT : (∑ i ∈ I, partialMass (a i) (b i) (c i)) < 27 := by
    have hbudget := hall.1.1
    omega
  have hcast : ((∑ i ∈ I, partialMass (a i) (b i) (c i) : ℕ) : ZMod 27) = r := by
    rw [← hr, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    unfold partialMass tripleResidue
    split
    · rename_i h
      rw [h]
      decide
    · rfl
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hT] at hv

theorem upper_cyclic_distance_le_nine {n : ℕ} (A B : Finset (Ambient n))
    (hn : 4 ≤ n) (ht : B.card < 3 ^ n) (hA : A.card = 23)
    (hm : cyclicDistance (B.card : ZMod 27) ≤ 9) :
    shiftTripleCount A B ≤ proposed 23 B.card := by
  by_contra! hbad
  apply counterexample_profiles A B hn ht hA hbad
  intro C P j Q z W _ e D hQP hmap a b c s r q f H hdist hr hh hfit hcap hout hmargin low hlow hrow
  have hr13 : r.val ≤ 13 := by
    have hall : profileRows.all (fun row => decide (row.2.1 ≤ 13)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hrow)
  have hr9 : r.val ≤ 9 := by
    rw [← hdist] at hm
    unfold cyclicDistance at hm
    omega
  have hsum := small_partial_mass univ a b c s q f H low r rfl hr hh hfit hr9 hrow
  have hmass : (∑ i : W, if productFiber e C i = univ then 0 else (productFiber e C i).card) = r.val := by
    rw [← hsum]
    apply sum_congr rfl
    intro i _
    have hsize : (productFiber e C i).card = (a i).val + (b i).val + (c i).val :=
      card_eq_sum_cube_slices _
    have hfull : productFiber e C i = univ ↔ (a i).val + (b i).val + (c i).val = 81 := by
      rw [← hsize, ← card_eq_iff_eq_univ, show Fintype.card (Cube × F) = 81 by decide]
    unfold partialMass
    by_cases hi : productFiber e C i = univ
    · simp only [ite_eq_left hi, ite_eq_left (hfull.mp hi)]
    · simp only [ite_eq_right hi, ite_eq_right (fun ht => hi (hfull.mpr ht))]
      exact hsize
  have hup := upper_of_small_partial_mass e P.shifts C r.val P.card_eq hr9 hmass
    (fun d hd => by have h := hcap d hd; omega)
  have hbal := proposed_balance 23 C.card (by decide)
  change proposed 23 C.card + deficit 23 r = _ at hbal
  omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyTwoThree

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset
open scoped BigOperators
open EighteenCertificate (tripleHorizontal)
open SeventeenCertificate (tripleResidue)

def Perm3 {α : Type*} (x y z a b c : α) : Prop :=
  (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨
  (a = y ∧ b = x ∧ c = z) ∨ (a = y ∧ b = z ∧ c = x) ∨
  (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x)

theorem exists_sorted3 {α : Type*} (key : α → ℕ) (x y z : α) :
    ∃ a b c, Perm3 x y z a b c ∧ key a ≤ key b ∧ key b ≤ key c := by
  by_cases hxy : key x ≤ key y
  · by_cases hyz : key y ≤ key z
    · exact ⟨x,y,z,Or.inl ⟨rfl,rfl,rfl⟩,hxy,hyz⟩
    · by_cases hxz : key x ≤ key z
      · exact ⟨x,z,y,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩), hxz, by omega⟩
      · exact ⟨z,x,y,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)))),by omega,hxy⟩
  · by_cases hxz : key x ≤ key z
    · exact ⟨y,x,z,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)),by omega,hxz⟩
    · by_cases hyz : key y ≤ key z
      · exact ⟨y,z,x,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))),hyz,by omega⟩
      · exact ⟨z,y,x,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)))),by omega,by omega⟩

private theorem perm3_map {α β : Type*} (g : α → β) {x y z a b c : α}
    (h : Perm3 x y z a b c) : Perm3 (g x) (g y) (g z) (g a) (g b) (g c) := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp [Perm3]

theorem perm3_sum {α : Type*} {β : Type*} [AddCommMonoid β] (g : α → β)
    {x y z a b c : α} (h : Perm3 x y z a b c) :
    g a + g b + g c = g x + g y + g z := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> ac_rfl

private theorem perm3_spread {x y z a b c : ℕ} (h : Perm3 x y z a b c) :
    spread a b c = spread x y z := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> unfold spread <;> omega

private theorem perm3_cost (s q : ℕ) (hq : 5 ≤ q)
    {x y z a b c : Fin 28} (h : Perm3 x y z a b c) :
    tripleHorizontal s q a b c = tripleHorizontal s q x y z := by
  have h3 : ¬ q ≤ 3 := by omega
  have h4 : ¬ q ≤ 4 := by omega
  unfold tripleHorizontal
  simp only [h3,h4,false_and,and_false,false_or]
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp [EighteenCertificate.ElevenExceptional, add_comm, add_left_comm, add_assoc,
      or_comm, or_left_comm, and_comm, and_left_comm, and_assoc]

theorem large_row_parameters (s r q f low : ℕ)
    (hrow : (s,r,q,f,low) ∈ TwentyTwoThree.profileRows) (hr : 9 < r) :
    (s = 7 ∨ s = 9 ∨ s = 11) ∧ r ≤ 13 ∧ 6 ≤ q ∧
      ∃ allowed, (s,r,q,f,allowed) ∈ rows := by
  have h : TwentyTwoThree.profileRows.all (fun row =>
      if 9 < row.2.1 then
        decide ((row.1 = 7 ∨ row.1 = 9 ∨ row.1 = 11) ∧ row.2.1 ≤ 13 ∧
          6 ≤ row.2.2.1) &&
        rows.any (fun t => decide ((row.1,row.2.1,row.2.2.1,row.2.2.2.1) =
          (t.1,t.2.1,t.2.2.1,t.2.2.2.1)))
      else true) = true := by decide +kernel
  have ht := List.all_eq_true.mp h _ hrow
  change (if 9 < r then decide ((s = 7 ∨ s = 9 ∨ s = 11) ∧ r ≤ 13 ∧ 6 ≤ q) &&
    rows.any (fun t => decide ((s,r,q,f) = (t.1,t.2.1,t.2.2.1,t.2.2.2.1))) else true) = true at ht
  simp only [ite_eq_left hr, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨t, htrow, he⟩ := List.any_eq_true.mp ht.2
  rcases t with ⟨s',r',q',f',allowed⟩
  simp only [decide_eq_true_eq, Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨ht.1.1,ht.1.2.1,ht.1.2.2,allowed,htrow⟩

theorem deficit_eq_deficit23 (r : ZMod 27) :
    TwentyTwoThree.deficit 23 r = deficit23 r.val := by
  have h : ∀ r : ZMod 27, TwentyTwoThree.deficit 23 r = deficit23 r.val := by decide +kernel
  exact h r

/-- A large row forces a unique partial fiber and specifies its sorted occupancies. -/
theorem unique_large_fiber {W : Type*} [Fintype W]
    (C : W → Finset (Cube × F)) (s q f H low : ℕ) (r : ZMod 27)
    (hr : 9 < r.val)
    (hrow : (s,r.val,q,f,low) ∈ TwentyTwoThree.profileRows)
    (hres : (∑ i : W, ((C i).card : ZMod 27)) = r)
    (hspread : (∑ i : W, spread (slice (C i) 0).card (slice (C i) 1).card
      (slice (C i) 2).card) = f)
    (hcost : (∑ i : W, TwentyTwoThree.localHorizontal s q
      (Eighteen.sliceOccupancy (C i) 0) (Eighteen.sliceOccupancy (C i) 1)
      (Eighteen.sliceOccupancy (C i) 2)) ≤ H)
    (hfit : TwentyTwoThree.Fits s r q f H) :
    ∃ w : W, ∃ a b c : ℕ, ∃ allowed,
      (s,r.val,q,f,allowed) ∈ rows ∧ (a,b,c) ∈ allowed ∧ a ≤ b ∧ b ≤ c ∧
      Perm3 (slice (C w) 0).card (slice (C w) 1).card (slice (C w) 2).card a b c ∧
      ((C w).card = r.val ∨ r.val = 13 ∧ (C w).card = 67) ∧
      0 < f ∧ spread a b c = f ∧
      ∀ i ≠ w, C i = ∅ ∨ C i = univ := by
  classical
  obtain ⟨hs,hr13,hq6,allowed,hallowed⟩ := large_row_parameters s r.val q f low hrow hr
  let x := fun i => Eighteen.sliceOccupancy (C i) 0
  let y := fun i => Eighteen.sliceOccupancy (C i) 1
  let z := fun i => Eighteen.sliceOccupancy (C i) 2
  have hex (i : W) := exists_sorted3 Fin.val (x i) (y i) (z i)
  choose a b c habc using hex
  have hcard (i : W) : (C i).card = (a i).val + (b i).val + (c i).val := by
    rw [perm3_sum Fin.val (habc i).1]
    exact card_eq_sum_cube_slices (C i)
  have hres' : (∑ i : W, tripleResidue (a i) (b i) (c i)) = (r.val : ZMod 27) := by
    rw [ZMod.natCast_zmod_val, ← hres]
    apply sum_congr rfl
    intro i _
    unfold tripleResidue
    rw [← hcard]
  have hspread' : (∑ i : W, spread (a i).val (b i).val (c i).val) = f := by
    rw [← hspread]
    exact sum_congr rfl fun i _ => perm3_spread (perm3_map Fin.val (habc i).1)
  have hs' : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 := by omega
  have h21 : s ≠ 21 := by omega
  have h19 : s ≠ 19 := by omega
  simp only [TwentyTwoThree.localHorizontal, ite_eq_right h21, ite_eq_right h19] at hcost
  have hcost' : (∑ i : W, tripleHorizontal s q (a i) (b i) (c i)) ≤ H := by
    refine le_trans ?_ hcost
    exact le_of_eq (sum_congr rfl fun i _ => perm3_cost s q (by omega) (habc i).1)
  have hf8 : f ≤ 8 := by have hq := hfit.1; have hf := hfit.2.1; omega
  have hstrict := hfit.2.2.2
  rw [deficit_eq_deficit23] at hstrict
  have hocc (i : W) : ((a i).val,(b i).val,(c i).val) ∈ allowed :=
    marked_from_aggregate univ a b c s r.val q f H allowed hs' hallowed hres' hspread'
      hf8 hcost' hfit.2.2.1 hstrict i (mem_univ i) (habc i).2.1 (habc i).2.2
  let occ := fun i => ((a i).val,(b i).val,(c i).val)
  have hres'' : (∑ i : W, (((occ i).1 + (occ i).2.1 + (occ i).2.2 : ℕ) : ZMod 27)) = r.val := hres'
  obtain ⟨w,_,hw,hother⟩ := large_joint_unique univ occ s r.val q f allowed hallowed hr
    (by omega) (fun i _ => hocc i) hres'' hspread'
  change (a w).val + (b w).val + (c w).val = r.val ∨
    r.val = 13 ∧ (a w).val + (b w).val + (c w).val = 67 at hw
  rw [← hcard] at hw
  have hpartial := large_marked_spread s r.val q f allowed hallowed hr (occ w) (hocc w)
  have hpartial' := hpartial.2
  change (a w).val + (b w).val + (c w).val = 0 ∨
    (a w).val + (b w).val + (c w).val = 81 ∨
    ((_ ∨ _) ∧ spread (a w).val (b w).val (c w).val = f) at hpartial'
  rw [← hcard] at hpartial'
  have hp := (hpartial'.resolve_left (by omega)).resolve_left (by omega)
  refine ⟨w,(a w).val,(b w).val,(c w).val,allowed,hallowed,hocc w,(habc w).2.1,
    (habc w).2.2,perm3_map Fin.val (habc w).1,hw,hpartial.1,hp.2,?_⟩
  intro i hi
  have h := hother i (mem_univ i) hi
  change (a i).val + (b i).val + (c i).val = 0 ∨
    (a i).val + (b i).val + (c i).val = 81 at h
  rw [← hcard] at h
  rcases h with h | h
  · exact Or.inl (card_eq_zero.mp h)
  · exact Or.inr ((card_eq_iff_eq_univ (C i)).mp (h.trans (by decide)))

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset
open scoped BigOperators

theorem transverse_score_intersections (C : Finset (Cube × F)) :
    shiftCount C (0,1) = (slice C 0 ∩ slice C 1).card +
      (slice C 1 ∩ slice C 2).card + (slice C 2 ∩ slice C 0).card := by
  classical
  have h (z : F) : Twenty.cross C 0 z = (slice C z ∩ slice C (1+z)).card := by
    unfold Twenty.cross
    congr 1
    ext x
    simp
  rw [Twenty.cross_eq_sum, ternary_sum, h, h, h]
  simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide,
    show (1+2:F)=0 by decide]

theorem nested_of_saturated {α : Type*} [DecidableEq α] (X Y Z : Finset α)
    (h : 2*X.card+Y.card ≤ (X ∩ Y).card + (Y ∩ Z).card + (Z ∩ X).card) :
    X ⊆ Y ∧ Y ⊆ Z := by
  have hxy := card_le_card (inter_subset_left : X ∩ Y ⊆ X)
  have hyz := card_le_card (inter_subset_left : Y ∩ Z ⊆ Y)
  have hzx := card_le_card (inter_subset_right : Z ∩ X ⊆ X)
  have e₁ := eq_of_subset_of_card_le (inter_subset_left : X ∩ Y ⊆ X) (by omega)
  have e₂ := eq_of_subset_of_card_le (inter_subset_left : Y ∩ Z ⊆ Y) (by omega)
  exact ⟨e₁ ▸ inter_subset_right, e₂ ▸ inter_subset_right⟩

theorem horizontal_decomposition (C : Finset (Cube × F)) (d : Cube) :
    shiftCount C (d,0) = ∑ z : F, shiftCount (slice C z) d := by
  exact shiftCount_eq_sum_productFibers (AddEquiv.refl (Cube × F)) C (d,0) d rfl

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
open Finset
open scoped BigOperators

/-- Every shift of loss at most eight has zero quotient coordinate. Every shift
with zero quotient coordinate has exactly the loss on the partial fiber. -/
theorem transport_unique {n : ℕ} (B : Finset (Ambient n))
    (W : Submodule F (Ambient n)) [Fintype W]
    (e : Ambient n ≃+ (Cube × F) × W) (w : W)
    (hsmall : 8 < (productFiber e B w).card)
    (hlarge : 8 + (productFiber e B w).card < 81)
    (hother : ∀ i ≠ w, productFiber e B i = ∅ ∨ productFiber e B i = univ) :
    (∀ d, B.card - shiftCount B d ≤ 8 → (e d).2 = 0) ∧
    (∀ d, (e d).2 = 0 → B.card - shiftCount B d =
      (productFiber e B w).card - shiftCount (productFiber e B w) (e d).1) := by
  classical
  let C := productFiber e B
  let B' := B.map e.toEquiv.toEmbedding
  have hB' : B'.card = B.card := card_map _
  have hC' (i : W) : productFiber (AddEquiv.refl ((Cube × F) × W)) B' i = C i :=
    TwentyTwoThree.productFiber_map_refl e B i
  have hother' (i : W) (hi : i ≠ w) :
      productFiber (AddEquiv.refl ((Cube × F) × W)) B' i = ∅ ∨
        productFiber (AddEquiv.refl ((Cube × F) × W)) B' i = univ := by
    rw [hC']
    exact hother i hi
  constructor
  · intro d hd
    apply Twenty.stays_in_unique_partial_fiber B' w (e d) 8 hother'
    · rwa [hB', shiftCount_map]
    · change 8 < (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card
      rwa [hC']
    · change 8 + (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card < Fintype.card (Cube × F)
      rwa [hC', show Fintype.card (Cube × F) = 81 by decide]
  · intro d hd
    have h := Twenty.loss_eq_unique_partial_fiber B' w (e d).1 hother'
    change B'.card - shiftCount B' ((e d).1,0) =
      (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w).card -
        shiftCount (productFiber (AddEquiv.refl ((Cube × F) × W)) B' w) (e d).1 at h
    rw [hC', hB', ← show e d = ((e d).1, 0) from Prod.ext rfl hd, shiftCount_map] at h
    exact h

theorem prefix_transport {n : ℕ} (B S : Finset (Ambient n)) (z : Ambient n)
    (W : Submodule F (Ambient n)) [Fintype W]
    (e : Ambient n ≃+ (Cube × F) × W) (D : Finset Cube) (V : Finset (Cube × F))
    (hmap : (cubeHorizontal D).map (liftProductShift e) = S)
    (hz : e z = ((0,1),0))
    (hInside : ∀ d ∈ S, shiftCount B z ≤ shiftCount B d)
    (hOutside : ∀ d ∉ S, shiftCount B d ≤ shiftCount B z)
    (hloss : ∀ d, (e d).2 = 0 → B.card - shiftCount B d = V.card - shiftCount V (e d).1) :
    let q := B.card - shiftCount B z
    V.card - shiftCount V (0,1) = q ∧
    (∀ d ∈ D, V.card - shiftCount V (d,0) ≤ q) ∧
    (∀ d ∉ cubeHorizontal D, q ≤ V.card - shiftCount V d) ∧
    D.card * V.card - shiftTripleCount (cubeHorizontal D) V =
      S.card * B.card - shiftTripleCount S B := by
  classical
  dsimp only
  have hzloss := hloss z (by rw [hz])
  rw [hz] at hzloss
  have hlocal (d : Cube × F) :
      B.card - shiftCount B (liftProductShift e d) = V.card - shiftCount V d := by
    have h := hloss (liftProductShift e d) (by change (e (e.symm (d,0))).2 = 0; simp)
    change _ = V.card - shiftCount V (e (e.symm (d,0))).1 at h
    simpa only [e.apply_symm_apply] using h
  have hmem (d : Cube × F) : liftProductShift e d ∈ S ↔ d ∈ cubeHorizontal D := by
    rw [← hmap]
    exact mem_map' _
  refine ⟨hzloss.symm, ?_, ?_, ?_⟩
  · intro d hd
    have hm : (d,0) ∈ cubeHorizontal D := by
      change (d,0) ∈ D.map (liftProductShift (AddEquiv.refl (Cube × F)))
      exact mem_map.mpr ⟨d,hd,rfl⟩
    rw [← hlocal]
    exact Nat.sub_le_sub_left (hInside _ ((hmem _).mpr hm)) _
  · intro d hd
    rw [← hlocal]
    exact Nat.sub_le_sub_left (hOutside _ (fun h => hd ((hmem d).mp h))) _
  · have hc : (cubeHorizontal D).card = D.card := card_map _
    rw [← hc, ← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq, ← hmap]
    simp only [sum_map]
    exact sum_congr rfl fun d _ => (hlocal _).symm

private theorem slice_compl_card (C : Finset (Cube × F)) (z : F) :
    (slice Cᶜ z).card = 27 - (slice C z).card := by
  have h : slice Cᶜ z = (slice C z)ᶜ := by
    ext x
    simp [slice]
  rw [h, card_compl, show Fintype.card Cube = 27 by decide]

def normSizes (a b c : ℕ) : Occ :=
  if a+b+c = 67 then (27-c,27-b,27-a) else (a,b,c)

noncomputable def normalized (V : Finset (Cube × F)) : Finset (Cube × F) :=
  if V.card = 67 then Vᶜ else V

theorem normalize_loss (V : Finset (Cube × F)) (d : Cube × F) :
    (normalized V).card - shiftCount (normalized V) d = V.card - shiftCount V d := by
  unfold normalized
  split
  · exact Twenty.loss_compl_general V d
  · rfl

theorem normalized_prefix_loss (V : Finset (Cube × F)) (D : Finset Cube) :
    D.card * (normalized V).card - shiftTripleCount (cubeHorizontal D) (normalized V) =
      D.card * V.card - shiftTripleCount (cubeHorizontal D) V := by
  have hc : (cubeHorizontal D).card = D.card := card_map _
  rw [← hc, ← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq]
  exact sum_congr rfl fun d _ => normalize_loss V d

theorem normalize_occupancy (V : Finset (Cube × F)) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hperm : Perm3 (slice V 0).card (slice V 1).card (slice V 2).card a b c) :
    let (a',b',c') := normSizes a b c
    a' ≤ b' ∧ b' ≤ c' ∧ spread a' b' c' = spread a b c ∧
    Perm3 (slice (normalized V) 0).card (slice (normalized V) 1).card
      (slice (normalized V) 2).card a' b' c' := by
  have hcard : V.card = a+b+c := (card_eq_sum_cube_slices V).trans (perm3_sum id hperm).symm
  have ha : a ≤ 27 := by
    rcases hperm with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;>
      exact (card_le_univ _).trans_eq card_cube
  have hc : c ≤ 27 := by
    rcases hperm with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;>
      exact (card_le_univ _).trans_eq card_cube
  by_cases h : V.card = 67
  · have hs : a+b+c = 67 := hcard.symm.trans h
    simp only [normalized, ite_eq_left h, normSizes, ite_eq_left hs, slice_compl_card]
    refine ⟨by omega, by omega, by unfold spread; omega, ?_⟩
    have hp := perm3_map (fun x => 27-x) hperm
    rcases hp with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ |
      ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;> simp [Perm3, h1,h2,h3]
  · have hs : a+b+c ≠ 67 := hcard ▸ h
    simp only [normalized, ite_eq_right h, normSizes, ite_eq_right hs]
    exact ⟨hab,hbc,True.intro,hperm⟩

/-- The sorted slices retain the entire horizontal overlap function and the
three unordered intersections that measure the transverse loss. -/
theorem sorted_slice_data (V : Finset (Cube × F)) (a b c : ℕ)
    (hperm : Perm3 (slice V 0).card (slice V 1).card (slice V 2).card a b c) :
    ∃ X Y Z : Finset Cube, X.card = a ∧ Y.card = b ∧ Z.card = c ∧
      (∀ d : Cube, shiftCount V (d,0) = shiftCount X d + shiftCount Y d + shiftCount Z d) ∧
      shiftCount V (0,1) = (X ∩ Y).card + (Y ∩ Z).card + (Z ∩ X).card := by
  classical
  have hx (d : Cube) : shiftCount V (d,0) =
      shiftCount (slice V 0) d + shiftCount (slice V 1) d + shiftCount (slice V 2) d := by
    rw [horizontal_decomposition, ternary_sum]
  have hz := transverse_score_intersections V
  rcases hperm with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact ⟨_,_,_,rfl,rfl,rfl,hx,hz⟩
  · refine ⟨_,_,_,rfl,rfl,rfl,fun d => ?_,?_⟩
    · rw [hx]; ac_rfl
    · rw [hz]; simp [inter_comm, add_comm, add_left_comm]
  · refine ⟨_,_,_,rfl,rfl,rfl,fun d => ?_,?_⟩
    · rw [hx]; ac_rfl
    · rw [hz]; simp [inter_comm, add_comm, add_left_comm, add_assoc]
  · refine ⟨_,_,_,rfl,rfl,rfl,fun d => ?_,?_⟩
    · rw [hx]; ac_rfl
    · rw [hz]; ac_rfl
  · refine ⟨_,_,_,rfl,rfl,rfl,fun d => ?_,?_⟩
    · rw [hx]; ac_rfl
    · rw [hz]; ac_rfl
  · refine ⟨_,_,_,rfl,rfl,rfl,fun d => ?_,?_⟩
    · rw [hx]; ac_rfl
    · rw [hz]; simp [inter_comm, add_comm, add_left_comm]

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
