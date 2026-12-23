/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directional loss bounds for the partial four-dimensional twenty-one-shift fiber. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyOneCertificate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open Finset
open scoped BigOperators
namespace TwentyOne

private theorem all_score_le_square (A C : Finset (Cube × F)) :
    shiftTripleCount A C ≤ C.card ^ 2 := by
  rw [← shiftTripleCount_univ, shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_eq_sum_shiftCount]
  exact sum_le_sum_of_subset (subset_univ _)

private theorem local_eight (A C : Finset (Cube × F)) (hC : C.card = 8) :
    twentyOneDeficit 8 ≤ 21 * C.card - shiftTripleCount A C := by
  have h := all_score_le_square A C
  change 104 ≤ _
  rw [hC] at h ⊢
  omega

private theorem saturated_small (C : Finset (Cube × F)) (z : F) {k : ℕ}
    (heq : (slice C z).card = (slice C (1 + z)).card)
    (hsize : 0 < (slice C z).card ∧ (slice C z).card ≤ 2)
    (hmin : (∑ w : F, min (slice C w).card (slice C (1 + w)).card) = k) :
    (univ.filter fun u : Cube => k ≤ shiftCount C (u, 1)).card ≤ 1 := by
  obtain ⟨j, hj, hj'⟩ := Twenty.saturated_transverse_count C z (card_pos.mp hsize.1) heq
  rw [hmin] at hj
  apply hj.trans
  rcases hj' with rfl | ⟨hdvd,hcard⟩
  · decide
  have : j ≤ 2 := hcard.trans hsize.2
  interval_cases j <;> (first | decide | contradiction)

/-- The common horizontal mass argument for the 10- and 13-point cases. -/
private theorem small_matched_tail (A S C : Finset (Cube × F)) (k M : ℕ)
    (hk : 0 < k) (hSA : S ⊆ A) (hhor : ∀ d ∈ S, d.2 = 0)
    (hM : (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = M)
    (z : F) (heq : (slice C z).card = (slice C (1 + z)).card)
    (hsize : 0 < (slice C z).card ∧ (slice C z).card ≤ 2)
    (hmin : (∑ w : F, min (slice C w).card (slice C (1 + w)).card) = k)
    (hcap : ∀ d ∈ A \ S, shiftCount C d ≤ k) :
    shiftTripleCount A C ≤ M + (k - 1) * (A.card - S.card) + 2 := by
  have hs := Twenty.horizontal_score_le S C hhor
  rw [hM] at hs
  have h := Twenty.tail_score_le S A C k (M - shiftTripleCount S C) 1 hk hSA hhor
    (by omega) (saturated_small C z heq hsize hmin) hcap
  rw [card_sdiff_of_subset hSA] at h
  omega

private theorem geometry_ten (C : Finset (Cube × F)) (hC : C.card = 10)
    (hpat : Twenty.SliceShape (slice C 0).card (slice C 1).card (slice C 2).card 1 8) :
    ∃ z : F, (slice C z).card = (slice C (1 + z)).card ∧
      (0 < (slice C z).card ∧ (slice C z).card ≤ 2) ∧
      (∑ w : F, min (slice C w).card (slice C (1 + w)).card) = 3 ∧
      (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = 66 := by
  have hsum := (card_eq_sum_cube_slices C).symm.trans hC
  unfold Twenty.SliceShape at hpat
  have hp : ((slice C 0).card = 1 ∧ (slice C 1).card = 1 ∧ (slice C 2).card = 8) ∨
      ((slice C 0).card = 1 ∧ (slice C 1).card = 8 ∧ (slice C 2).card = 1) ∨
      ((slice C 0).card = 8 ∧ (slice C 1).card = 1 ∧ (slice C 2).card = 1) := by omega
  rcases hp with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · refine ⟨0, ?_⟩
    simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide,
      show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc]
    decide
  · refine ⟨2, ?_⟩
    simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide,
      show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc]
    decide
  · refine ⟨1, ?_⟩
    simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide,
      show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc]
    decide

private theorem local_ten (A S C : Finset (Cube × F))
    (hA : A.card = 21) (hS : S.card = 11) (hSA : S ⊆ A)
    (hhor : ∀ d ∈ S, d.2 = 0) (hC : C.card = 10)
    (hpat : Twenty.SliceShape (slice C 0).card (slice C 1).card (slice C 2).card 1 8)
    (hout : ∀ d ∈ A \ S, 7 ≤ C.card - shiftCount C d) :
    twentyOneDeficit 10 ≤ 21 * C.card - shiftTripleCount A C := by
  obtain ⟨z,heq,hsize,hmin,hmass⟩ := geometry_ten C hC hpat
  have h := small_matched_tail A S C 3 66 (by decide) hSA hhor hmass z heq hsize hmin
    (fun d hd => by have := hout d hd; omega)
  rw [hA,hS] at h
  change 116 ≤ _
  omega

private theorem local_thirteen (A S C : Finset (Cube × F))
    (hA : A.card = 21) (hS : S.card = 11) (hSA : S ⊆ A)
    (hhor : ∀ d ∈ S, d.2 = 0) (hC : C.card = 13)
    (hpat : Twenty.SliceShape (slice C 0).card (slice C 1).card (slice C 2).card 2 9)
    (hout : ∀ d ∈ A \ S, 7 ≤ C.card - shiftCount C d) :
    twentyOneDeficit 13 ≤ 21 * C.card - shiftTripleCount A C := by
  have hp : Twenty.PartialPattern 13 (slice C 0).card (slice C 1).card (slice C 2).card :=
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,hpat⟩)))
  obtain ⟨z,heq,hz,h⟩ := Twenty.shape_geometry C 13 hC hp (by decide) (by decide)
  rcases h with h | h | ⟨_,hz',hmin,hmass⟩
  · omega
  · omega
  have h := small_matched_tail A S C 6 89 (by decide) hSA hhor hmass z heq ⟨hz,hz'⟩ hmin
    (fun d hd => by have := hout d hd; omega)
  rw [hA,hS] at h
  change 128 ≤ _
  omega

/-- Local loss bound for the rows whose marked fibre is already discharged. -/
theorem close_eight_ten_thirteen (A S C : Finset (Cube × F)) (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (hA : A.card = 21) (hS : S.card = s) (hSA : S ⊆ A)
    (hhor : ∀ d ∈ S, d.2 = 0)
    (hpat : PartialPattern s m (slice C 0).card (slice C 1).card (slice C 2).card)
    (hout : ∀ d ∈ A \ S, q ≤ C.card - shiftCount C d)
    (hm : m = 8 ∨ m = 10 ∨ (m = 13 ∧ C.card = 13)) :
    twentyOneDeficit (m : ZMod 27) ≤ 21 * C.card - shiftTripleCount A C := by
  have hc := card_eq_sum_cube_slices C
  rcases hm with rfl | rfl | ⟨rfl, hc13⟩
  · simp only [PartialPattern] at hpat
    exact local_eight A C (hc.trans hpat.1)
  · simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl⟩ : s = 11 ∧ q = 7 := by omega
    exact local_ten A S C hA hS hSA hhor (hc.trans hpat.1) hpat.2 hout
  · simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
    obtain ⟨rfl, rfl⟩ : s = 11 ∧ q = 7 := by omega
    rcases hpat with h | h
    · exact local_thirteen A S C hA hS hSA hhor hc13 h.2 hout
    · omega

/-- A finite set invariant under a nonzero translation of order three has size divisible by three. -/
private theorem three_dvd_card_of_period {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (u : G) (hu : u ≠ 0) (h3 : u + (u + u) = 0)
    (hperiod : ∀ x : G, u + x ∈ X ↔ x ∈ X) : 3 ∣ X.card := by
  revert hperiod
  refine Finset.strongInductionOn X ?_
  intro X ih hperiod
  by_cases hE : X.Nonempty
  · obtain ⟨x, hx⟩ := hE
    let P : Finset G := {x, u + x, u + (u + x)}
    have hcycle : u + (u + (u + x)) = x := by
      rw [← add_assoc u u x, ← add_assoc, ← add_assoc, add_assoc u u u, h3, zero_add]
    have hne₁ : x ≠ u + x := by
      intro he
      exact hu (add_right_cancel (he.symm.trans (zero_add x).symm))
    have hne₂ : x ≠ u + (u + x) := by
      intro he
      exact hne₁ (hcycle.symm.trans (congrArg (u + ·) he).symm)
    have hne₃ : u + x ≠ u + (u + x) :=
      fun he => hne₁ (add_left_cancel he)
    have hPcard : P.card = 3 := by
      simp [P, hne₁, hne₂, hne₃]
    have hsub : P ⊆ X := by
      intro a ha
      simp only [P, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hx
      · exact (hperiod _).mpr hx
      · exact (hperiod _).mpr ((hperiod _).mpr hx)
    have hP (a : G) : u + a ∈ P ↔ a ∈ P := by
      simp only [P, mem_insert, mem_singleton]
      constructor
      · rintro (he | he | he)
        · right
          right
          exact add_left_cancel (he.trans hcycle.symm)
        · exact Or.inl (add_left_cancel he)
        · exact Or.inr (Or.inl (add_left_cancel he))
      · rintro (rfl | rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl hcycle
    have hlt : X \ P ⊂ X := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
      intro he
      have hx' : x ∈ X \ P := he.symm ▸ hx
      exact (mem_sdiff.mp hx').2 (mem_insert_self _ _)
    have hrest := ih (X \ P) hlt (fun a => by rw [mem_sdiff, mem_sdiff, hperiod, hP])
    have hcard := card_sdiff_of_subset hsub
    rw [hPcard] at hcard
    have hle := card_le_card hsub
    rw [hPcard] at hle
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hE]

private theorem three_cube : ∀ u : Cube, u + (u + u) = 0 := by decide +kernel

private theorem translate_period (X : Finset Cube) (u : Cube)
    (h : Twenty.translate u X = X) :
    ∀ x : Cube, u + x ∈ X ↔ x ∈ X := by
  intro x
  conv_lhs => rw [← h]
  simp

private theorem translate_sub (X : Finset Cube) (u v : Cube) :
    Twenty.translate (u - v) (Twenty.translate v X) = Twenty.translate u X := by
  rw [← Twenty.translate_add, sub_add_cancel]

/-- A seven-point cube slice has at most one translate onto a prescribed slice. -/
private theorem translates_seven (X Y : Finset Cube) (hX : X.card = 7) :
    (univ.filter fun u => Twenty.translate u X = Y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro u hu v hv
  have hu' := (mem_filter.mp hu).2
  have hv' := (mem_filter.mp hv).2
  by_contra hne
  have hperiod : Twenty.translate (u - v) Y = Y := by
    rw [← hv', translate_sub, hu', hv']
  have hY : Y.card = 7 := by rw [← hv', Twenty.translate, card_map, hX]
  have hd := three_dvd_card_of_period Y (u - v) (sub_ne_zero.mpr hne) (three_cube _)
    (translate_period Y _ hperiod)
  omega

private theorem cross_saturated (C : Finset (Cube × F)) (u : Cube) (z : F)
    (hfull : (∑ w : F, min (slice C w).card (slice C (1+w)).card) ≤ shiftCount C (u,1)) :
    Twenty.cross C u z = min (slice C z).card (slice C (1 + z)).card := by
  rw [Twenty.cross_eq_sum] at hfull
  have hx := sum_erase_add (univ : Finset F) (Twenty.cross C u) (mem_univ z)
  have hy := sum_erase_add (univ : Finset F)
    (fun w => min (slice C w).card (slice C (1+w)).card) (mem_univ z)
  have hrest := sum_le_sum (s := univ.erase z) (fun w _ => Twenty.cross_le C u w)
  have hlocal := Twenty.cross_le C u z
  omega

private theorem cross_subset (C : Finset (Cube × F)) (u : Cube) (z : F)
    (hfull : Twenty.cross C u z = (slice C z).card) :
    Twenty.translate u (slice C z) ⊆ slice C (1 + z) := by
  classical
  have hf : ((slice C z).filter fun x => u + x ∈ slice C (1 + z)) = slice C z :=
    eq_of_subset_of_card_le (filter_subset _ _) hfull.ge
  intro x hx
  have hin := (Twenty.mem_translate ..).mp hx
  rw [← hf] at hin
  simpa using (mem_filter.mp hin).2

private theorem two_cube_losses (X : Finset Cube) (hX : X.card = 5) (u v : Cube)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) (huvn : u ≠ -v) :
    4 ≤ (X.card - shiftCount X u) + (X.card - shiftCount X v) := by
  let e := cubeCoordinates.symm.toAddEquiv
  have eZero : e 0 = 0 := e.map_zero
  have huv' : e u ≠ e v := fun h => huv (e.injective h)
  have huvn' : e u ≠ -e v := fun h => huvn (e.injective (h.trans (e.map_neg v).symm))
  have hu' : e u ≠ 0 := fun h => hu (e.injective (h.trans eZero.symm))
  have hv' : e v ≠ 0 := fun h => hv (e.injective (h.trans eZero.symm))
  let A := adjoinOpposite (adjoinOpposite ({0} : Finset (Ambient 3)) (e u)) (e v)
  have h1 : e u ∉ ({0} : Finset (Ambient 3)) := by simpa using hu'
  have h2 : e v ∉ adjoinOpposite ({0} : Finset (Ambient 3)) (e u) := by
    simp only [adjoinOpposite, mem_insert, mem_singleton, not_or]
    refine ⟨huv'.symm, ?_, hv'⟩
    intro hvu
    exact huvn' (by simp [hvu])
  have h0 : 0 ∈ ({0} : Finset (Ambient 3)) := by simp
  have hn0 : ∀ a ∈ ({0} : Finset (Ambient 3)), -a ∈ ({0} : Finset (Ambient 3)) := by simp
  have h0' := subset_adjoin ({0} : Finset (Ambient 3)) (e u) h0
  have hc1 := card_adjoin_opposite hn0 h0 h1
  have hc2 := card_adjoin_opposite (adjoin_neg_closed hn0) h0' h2
  have hA : A.card = 5 := by simpa [A, hc1] using hc2
  let X' := X.map e.toEmbedding
  have hX' : X'.card = 5 := (card_map _).trans hX
  have hs1 := adjoin_pair_score X' hn0 h0 h1
  have hs2 := adjoin_pair_score X' (adjoin_neg_closed hn0) h0' h2
  have hbound := (result (n := 3) (s := 5) (t := 5) (by decide) (Or.inr rfl)
    (by decide)).2 ⟨A, X', hA, hX', rfl⟩
  change shiftTripleCount A X' ≤ 17 at hbound
  have hz : shiftTripleCount ({0} : Finset (Ambient 3)) X' = 5 := by
    simp [shiftTripleCount_eq_sum_shiftCount, hX']
  have hx (a : Cube) : shiftCount X' (e a) = shiftCount X a := shiftCount_map e X a
  change shiftTripleCount A X' = _ at hs2
  have hsc : shiftTripleCount A X' = 5 + 2 * shiftCount X u + 2 * shiftCount X v := by
    rw [hs2, hs1, hz, hx u, hx v]
  rw [hsc] at hbound
  omega

private theorem sub_add_sub_right {G : Type*} [AddCommGroup G] (x u v : G) :
    (u - v) + (x - u) = x - v := by abel

private theorem add_sub_comm_right {G : Type*} [AddCommGroup G] (x u v : G) :
    (u + x) - v = (u - v) + x := by abel

private theorem loss_of_two_translates (X Y : Finset Cube) (u v : Cube)
    (hu : Twenty.translate u X ⊆ Y) (hv : Twenty.translate v X ⊆ Y) :
    X.card - shiftCount X (u - v) ≤ Y.card - X.card := by
  have hU : (Twenty.translate u X ∪ Twenty.translate v X).card ≤ Y.card :=
    card_le_card (union_subset hu hv)
  have hI : (Twenty.translate u X ∩ Twenty.translate v X).card = shiftCount X (u - v) := by
    unfold shiftCount
    refine card_nbij' (fun x => x - u) (fun x => u + x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxu,hxv⟩ := mem_inter.mp hx
      simp only [Twenty.mem_translate] at hxu hxv
      exact mem_filter.mpr ⟨hxu, by rwa [sub_add_sub_right]⟩
    · intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.mp hx
      refine mem_inter.mpr ⟨?_, ?_⟩
      · simpa using hx
      · rw [Twenty.mem_translate]
        rwa [add_sub_comm_right]
    · intro x _
      simpa only [add_comm u (x - u)] using sub_add_cancel x u
    · intro x _
      exact add_sub_cancel_left u x
  have h := card_union_add_card_inter (Twenty.translate u X) (Twenty.translate v X)
  rw [hI] at h
  have hcu : (Twenty.translate u X).card = X.card := card_map _
  have hcv : (Twenty.translate v X).card = X.card := card_map _
  rw [hcu, hcv] at h
  omega

/-- A five-point cube slice fits into a fixed six-point slice in at most three translations. -/
private theorem translate_five_into_six (X Y : Finset Cube) (hX : X.card = 5) (hY : Y.card = 6) :
    (univ.filter fun u => Twenty.translate u X ⊆ Y).card ≤ 3 := by
  classical
  let T := univ.filter fun u => Twenty.translate u X ⊆ Y
  change T.card ≤ 3
  by_contra! hT
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (T.erase u).card by rw [card_erase_of_mem hu]; omega)
  obtain ⟨hvu, hv⟩ := mem_erase.mp hv
  let U : Finset Cube := {u, v, u + (u - v)}
  have hex : (T \ U).Nonempty := by
    by_contra hE
    have hsub : T ⊆ U := by
      intro w hw
      by_contra hwu
      exact hE ⟨w, mem_sdiff.mpr ⟨hw,hwu⟩⟩
    have hcard := card_le_card hsub
    have hU : U.card ≤ 3 := by
      dsimp only [U]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right
        ((card_insert_le _ _).trans (by simp)) 1)
    omega
  obtain ⟨w, hw⟩ := hex
  obtain ⟨hwT, hwU⟩ := mem_sdiff.mp hw
  simp only [U, mem_insert, mem_singleton, not_or] at hwU
  have huv' : u - v ≠ 0 := sub_ne_zero.mpr hvu.symm
  have huw' : u - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwU.1)
  have hd : u - v ≠ u - w := by
    intro h
    exact hwU.2.1 (by simpa using (congrArg (u - ·) h).symm)
  have hn : u - v ≠ -(u - w) := by
    intro h
    apply hwU.2.2
    calc
      w = u + (-(u - w)) := by abel
      _ = u + (u - v) := by rw [h]
  have hbad := two_cube_losses X hX _ _ huv' huw' hd hn
  have hUV := loss_of_two_translates X Y u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have hUW := loss_of_two_translates X Y u w (mem_filter.mp hu).2 (mem_filter.mp hwT).2
  omega

/-- A saturated cross in the reverse orientation contains the reverse translate of its target. -/
private theorem reverse_cross_subset (C : Finset (Cube × F)) (u : Cube) (z : F)
    (h : Twenty.cross C u z = (slice C (1 + z)).card) :
    Twenty.translate (-u) (slice C (1 + z)) ⊆ slice C z := by
  classical
  let X := (slice C z).filter fun x => u + x ∈ slice C (1 + z)
  have hX : (Twenty.translate u X).card = (slice C (1 + z)).card := by
    rw [Twenty.translate, card_map]
    exact h
  have hsub : Twenty.translate u X ⊆ slice C (1 + z) := by
    intro x hx
    have hx' := (mem_filter.mp ((Twenty.mem_translate ..).mp hx)).2
    simpa using hx'
  have heq := eq_of_subset_of_card_le hsub hX.ge
  intro x hx
  have hx' := (Twenty.mem_translate ..).mp hx
  rw [← heq, Twenty.mem_translate] at hx'
  exact (mem_filter.mp (by simpa using hx' : x ∈ X)).1

private theorem permute_eleven (a b c : ℕ) (hsum : a + b + c = 11)
    (hmin : min a (min b c) = 0) (hmax : max a (max b c) = 6) :
    (a = 0 ∧ b = 5 ∧ c = 6) ∨ (a = 0 ∧ b = 6 ∧ c = 5) ∨
    (a = 5 ∧ b = 0 ∧ c = 6) ∨ (a = 5 ∧ b = 6 ∧ c = 0) ∨
    (a = 6 ∧ b = 0 ∧ c = 5) ∨ (a = 6 ∧ b = 5 ∧ c = 0) := by
  have hz : a = 0 ∨ b = 0 ∨ c = 0 := by omega
  have h6 : a = 6 ∨ b = 6 ∨ c = 6 := by omega
  rcases hz with rfl | rfl | rfl <;> rcases h6 with h | h | h <;> omega

private theorem geometry_eleven (C : Finset (Cube × F)) (s : ℕ)
    (hpat : PartialPattern s 11 (slice C 0).card (slice C 1).card (slice C 2).card) :
    C.card = 11 ∧
    (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = 61 ∧
    (∑ w : F, min (slice C w).card (slice C (1 + w)).card) = 5 ∧
    ∃ z : F, ((slice C z).card = 5 ∧ (slice C (1+z)).card = 6) ∨
      ((slice C z).card = 6 ∧ (slice C (1+z)).card = 5) := by
  have hc := card_eq_sum_cube_slices C
  simp only [PartialPattern] at hpat
  have hp := permute_eleven _ _ _ hpat.1 hpat.2.1 hpat.2.2
  refine ⟨hc.trans hpat.1, ?_⟩
  rcases hp with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ |
    ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · refine ⟨?_, ?_, 1, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
      show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum, ha,hb,hc] <;> decide
  · refine ⟨?_, ?_, 1, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
      show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum, ha,hb,hc] <;> decide
  · refine ⟨?_, ?_, 2, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
      show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum, ha,hb,hc] <;> decide
  · refine ⟨?_, ?_, 0, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
      show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum, ha,hb,hc] <;> decide
  · refine ⟨?_, ?_, 2, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
      show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum, ha,hb,hc] <;> decide
  · refine ⟨?_, ?_, 0, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
      show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum, ha,hb,hc] <;> decide

private theorem eleven_transverse_count (C : Finset (Cube × F)) (z : F)
    (hmin : (∑ w : F, min (slice C w).card (slice C (1 + w)).card) = 5)
    (hpair : ((slice C z).card = 5 ∧ (slice C (1+z)).card = 6) ∨
      ((slice C z).card = 6 ∧ (slice C (1+z)).card = 5)) :
    (univ.filter fun u : Cube => 5 ≤ shiftCount C (u, 1)).card ≤ 3 := by
  classical
  let T := univ.filter fun u : Cube => 5 ≤ shiftCount C (u, 1)
  have hsat (u : Cube) (hu : u ∈ T) : Twenty.cross C u z =
      min (slice C z).card (slice C (1+z)).card :=
    TwentyOne.cross_saturated C u z (hmin.symm ▸ (mem_filter.mp hu).2)
  rcases hpair with ⟨h5,h6⟩ | ⟨h6,h5⟩
  · apply (card_le_card (t := univ.filter fun u =>
      Twenty.translate u (slice C z) ⊆ slice C (1+z)) (fun u hu => ?_)).trans
      (translate_five_into_six _ _ h5 h6)
    have h := hsat u hu
    rw [h5,h6] at h
    exact mem_filter.mpr ⟨mem_univ _, TwentyOne.cross_subset C u z (h5.symm ▸ h)⟩
  · apply (card_le_card_of_injOn (fun u : Cube => -u) (t := univ.filter fun u =>
      Twenty.translate u (slice C (1+z)) ⊆ slice C z) (fun u hu => ?_)
      (fun _ _ _ _ he => neg_injective he)).trans (translate_five_into_six _ _ h5 h6)
    have h := hsat u hu
    rw [h5,h6] at h
    exact mem_filter.mpr ⟨mem_univ _, reverse_cross_subset C u z (h5.symm ▸ h)⟩

/-- The residue-eleven local exclusion. -/
theorem close_remaining_eleven (A S C : Finset (Cube × F)) (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (hA : A.card = 21) (hS : S.card = s) (hSA : S ⊆ A) (h0 : 0 ∈ S)
    (_hhor : ∀ d ∈ S, d.2 = 0)
    (hpat : PartialPattern s m (slice C 0).card (slice C 1).card (slice C 2).card)
    (hin : ∀ d ∈ S, C.card - shiftCount C d ≤ q)
    (hout : ∀ d ∈ A \ S, q ≤ C.card - shiftCount C d)
    (_hcap : ∀ d ∈ A, C.card - shiftCount C d ≤ 7)
    (hlow : low ≤ S.card * C.card - shiftTripleCount S C)
    (_hbad : S.card * C.card - shiftTripleCount S C + (21 - s) * q + 2 ≤
      twentyOneDeficit (m : ZMod 27))
    (hstrict : 21 * C.card - shiftTripleCount A C + 2 ≤ twentyOneDeficit (m : ZMod 27))
    (hm : m = 11) : False := by
  subst m
  simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  obtain ⟨rfl, hb⟩ : q = 6 ∧ low = (s - 1) * 6 := by omega
  obtain ⟨hC, hmass, hmin, z, hpair⟩ := geometry_eleven C s hpat
  have hsat := Twenty.saturated_prefix S C 6 h0 hin (by rw [hS, ← hb]; simpa only [hS] using hlow)
  have hsc (d : Cube × F) (hd : d ∈ A) (hne : d ≠ 0) : shiftCount C d ≤ 5 := by
    have h := if h : d ∈ S then hsat d h hne else hout d (mem_sdiff.mpr ⟨hd,h⟩)
    omega
  have hcount := Twenty.count_high_overlap C 5 10 3 (by omega) (eleven_transverse_count C z hmin hpair)
  have hR : (A.erase 0).card = 20 := by rw [card_erase_of_mem (hSA h0), hA]
  have hTop : ((A.erase 0).filter fun d => 5 ≤ shiftCount C d).card ≤ 16 := by
    refine (card_le_card (t := univ.filter fun d => d ≠ 0 ∧ 5 ≤ shiftCount C d)
      (fun d hd => ?_)).trans hcount
    exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hd).1).1,
      (mem_filter.mp hd).2⟩
  have h := Twenty.score_bound_at_threshold C (A.erase 0) 5 (by decide)
    (fun d hd => hsc d (mem_erase.mp hd).2 (mem_erase.mp hd).1)
  have hp := sum_erase_add A (shiftCount C) (hSA h0)
  rw [shiftCount_zero] at hp
  rw [shiftTripleCount_eq_sum_shiftCount] at hstrict
  change _ ≤ 122 at hstrict
  omega

private theorem slice_compl_card (C : Finset (Cube × F)) (z : F) :
    (slice Cᶜ z).card = 27 - (slice C z).card := by
  have h : slice Cᶜ z = (slice C z)ᶜ := by
    ext x
    simp [slice]
  rw [h, card_compl, show Fintype.card Cube = 27 by decide]

private theorem permute_sixtyseven (a b c : ℕ) (hsum : a + b + c = 67)
    (hmin : min a (min b c) = 20) (hmax : max a (max b c) = 27) :
    (a = 27 ∧ b = 20 ∧ c = 20) ∨ (a = 20 ∧ b = 27 ∧ c = 20) ∨
    (a = 20 ∧ b = 20 ∧ c = 27) := by
  have h27 : a = 27 ∨ b = 27 ∨ c = 27 := by omega
  rcases h27 with rfl | rfl | rfl <;> omega

private theorem geometry_complement_seven (C : Finset (Cube × F)) (s : ℕ)
    (hC : C.card = 67)
    (hpat : PartialPattern s 13 (slice C 0).card (slice C 1).card (slice C 2).card) :
    Cᶜ.card = 14 ∧
    (slice Cᶜ 0).card ^ 2 + (slice Cᶜ 1).card ^ 2 + (slice Cᶜ 2).card ^ 2 = 98 ∧
    (∑ w : F, min (slice Cᶜ w).card (slice Cᶜ (1 + w)).card) = 7 ∧
    ∃ z : F, (slice Cᶜ z).card = 7 ∧ (slice Cᶜ (1 + z)).card = 7 := by
  have hsum := (card_eq_sum_cube_slices C).symm.trans hC
  have hp := hpat
  simp only [PartialPattern] at hp
  obtain h | h := hp
  · omega
  · obtain hp := permute_sixtyseven _ _ _ h.1 h.2.1 h.2.2
    have hcard : Cᶜ.card = 14 := by
      rw [card_compl, show Fintype.card (Cube × F) = 81 by decide, hC]
    refine ⟨hcard, ?_⟩
    rcases hp with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · refine ⟨?_, ?_, 1, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
        show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum,
        slice_compl_card, ha,hb,hc] <;> decide
    · refine ⟨?_, ?_, 2, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
        show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum,
        slice_compl_card, ha,hb,hc] <;> decide
    · refine ⟨?_, ?_, 0, ?_⟩ <;> simp only [show (1+1:F)=2 by decide,
        show (1+0:F)=1 by decide, show (1+2:F)=0 by decide, ternary_sum,
        slice_compl_card, ha,hb,hc] <;> decide

private theorem seven_transverse_count (C : Finset (Cube × F)) (z : F)
    (hmin : (∑ w : F, min (slice C w).card (slice C (1 + w)).card) = 7)
    (h7 : (slice C z).card = 7) (h7' : (slice C (1 + z)).card = 7) :
    (univ.filter fun u : Cube => 7 ≤ shiftCount C (u, 1)).card ≤ 1 := by
  apply (card_le_card (t := univ.filter fun u =>
    Twenty.translate u (slice C z) = slice C (1+z)) (fun u hu => ?_)).trans
    (TwentyOne.translates_seven _ _ h7)
  exact mem_filter.mpr ⟨mem_univ _, Twenty.full_cross_forces_translation C u z
    (h7.trans h7'.symm) (hmin.symm ▸ (mem_filter.mp hu).2)⟩

private theorem total_loss_compl (A C : Finset (Cube × F)) :
    A.card * Cᶜ.card - shiftTripleCount A Cᶜ = A.card * C.card - shiftTripleCount A C := by
  rw [← Twenty.sum_losses_eq, ← Twenty.sum_losses_eq]
  exact sum_congr rfl fun d _ => Twenty.loss_compl_general C d

/-- The residue-thirteen complement-occupancy local exclusion. -/
theorem close_remaining_thirteen_complement (A S C : Finset (Cube × F)) (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (hA : A.card = 21) (hS : S.card = s) (hSA : S ⊆ A) (_h0 : 0 ∈ S)
    (hhor : ∀ d ∈ S, d.2 = 0)
    (hpat : PartialPattern s m (slice C 0).card (slice C 1).card (slice C 2).card)
    (_hin : ∀ d ∈ S, C.card - shiftCount C d ≤ q)
    (hout : ∀ d ∈ A \ S, q ≤ C.card - shiftCount C d)
    (_hcap : ∀ d ∈ A, C.card - shiftCount C d ≤ 7)
    (_hlow : low ≤ S.card * C.card - shiftTripleCount S C)
    (hbad : S.card * C.card - shiftTripleCount S C + (21 - s) * q + 2 ≤
      twentyOneDeficit (m : ZMod 27))
    (hstrict : 21 * C.card - shiftTripleCount A C + 2 ≤ twentyOneDeficit (m : ZMod 27))
    (hm : m = 13 ∧ C.card = 67) : False := by
  obtain ⟨rfl, hC⟩ := hm
  simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  obtain ⟨rfl, rfl⟩ : s = 11 ∧ q = 7 := by omega
  obtain ⟨hC', hmass, hmin, z, h7, h7'⟩ := geometry_complement_seven C 11 hC hpat
  have hH := total_loss_compl S C
  have hE := total_loss_compl A C
  change _ ≤ 128 at hbad hstrict
  rw [hS, hC'] at hH
  rw [hA, hC'] at hE
  rw [hS] at hbad
  have hprefix : 98 ≤ shiftTripleCount S Cᶜ := by omega
  have htail (d : Cube × F) (hd : d ∈ A \ S) : shiftCount Cᶜ d ≤ 7 := by
    have h := hout d hd
    rw [← Twenty.loss_compl_general C d, hC'] at h
    omega
  have h := Twenty.tail_score_le S A Cᶜ 7 0 1 (by decide) hSA hhor (by omega)
    (seven_transverse_count Cᶜ z hmin h7 h7') htail
  have hle := Twenty.horizontal_score_le S Cᶜ hhor
  rw [hmass] at hle
  rw [card_sdiff_of_subset hSA, hA, hS] at h
  omega

private theorem geometry_twelve (C : Finset (Cube × F)) (s : ℕ)
    (hpat : PartialPattern s 12 (slice C 0).card (slice C 1).card (slice C 2).card) :
    C.card = 12 ∧
    (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = 72 ∧
    (∑ w : F, min (slice C w).card (slice C (1+w)).card) = 6 ∧
    ∃ z : F, (slice C z).card = (slice C (1+z)).card ∧
      ((slice C z).card = 2 ∨ (slice C z).card = 6) := by
  change _ = 12 ∧ ((_ = 0 ∧ _ = 6) ∨ (s = 11 ∧ _ = 2 ∧ _ = 8)) at hpat
  have hC : C.card = 12 := (card_eq_sum_cube_slices C).trans hpat.1
  have hold : Twenty.PartialPattern 12 (slice C 0).card (slice C 1).card (slice C 2).card := by
    unfold Twenty.PartialPattern Twenty.SliceShape
    omega
  obtain ⟨z, heq, hz, hgeom⟩ := Twenty.shape_geometry C 12 hC hold (by decide) (by decide)
  rcases hgeom with ⟨_, hz6, hmin, hmass⟩ | ⟨hm, _⟩ | ⟨hm, _⟩
  · refine ⟨hC, hmass, hmin, z, heq, ?_⟩
    rcases (by decide : ∀ z : F, z = 0 ∨ z = 1 ∨ z = 2) z with rfl | rfl | rfl <;>
      simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide,
        show (1+2:F)=0 by decide] at heq <;> omega
  · contradiction
  · contradiction

private theorem saturated_six_periodic (C : Finset (Cube × F)) (z : F)
    (hC : C.card = 12)
    (heq : (slice C z).card = (slice C (1+z)).card)
    (hXcard : (slice C z).card = 6)
    (hmin : (∑ w : F, min (slice C w).card (slice C (1+w)).card) = 6)
    (hD : 1 < (univ.filter fun u : Cube => 6 ≤ shiftCount C (u,1)).card) :
    ∀ d : Cube × F, 3 ∣ shiftCount C d := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hD
  have hu' := Twenty.full_cross_forces_translation C u z heq
    (hmin.symm ▸ (mem_filter.mp hu).2)
  have hv' := Twenty.full_cross_forces_translation C v z heq
    (hmin.symm ▸ (mem_filter.mp hv).2)
  have htrans : Twenty.translate (u-v) (slice C (1+z)) = slice C (1+z) := by
    rw [← hv', translate_sub, hu', hv']
  have hpY := translate_period _ _ htrans
  have hnonzero : u-v ≠ 0 := sub_ne_zero.mpr huv
  have hYcard : (slice C (1+z)).card = 6 := heq.symm.trans hXcard
  have hx (x : Cube) : v+x ∈ slice C (1+z) ↔ x ∈ slice C z := by
    rw [← hv', Twenty.mem_translate, add_comm v x, add_sub_cancel_right]
  have hpX (x : Cube) : (u-v)+x ∈ slice C z ↔ x ∈ slice C z := by
    rw [← hx ((u-v)+x), ← hx x,
      show v+((u-v)+x) = (u-v)+(v+x) by abel, hpY]
  have hrest (w : F) (hw : w ≠ z) (hw' : w ≠ 1+z) :
      (slice C w).card = 0 := by
    have hz : z ≠ 1+z := (by decide : ∀ x : F, x ≠ 1+x) z
    have hsub : ({z, 1+z, w} : Finset F) ⊆ univ := subset_univ _
    have h := sum_le_sum_of_subset (f := fun i => (slice C i).card) hsub
    rw [sum_insert (by simp [hz, hw.symm]), sum_insert (by simpa using hw'.symm),
      sum_singleton, ternary_sum, ← card_eq_sum_cube_slices, hC, hXcard, hYcard] at h
    omega
  have hpSlice (w : F) (x : Cube) : (u-v)+x ∈ slice C w ↔ x ∈ slice C w := by
    by_cases hw : w = z
    · rw [hw]
      exact hpX x
    by_cases hw' : w = 1+z
    · rw [hw']
      exact hpY x
    simp [card_eq_zero.mp (hrest w hw hw')]
  let t : Cube × F := (u-v, 0)
  have ht : t ≠ 0 := fun h => hnonzero (congrArg Prod.fst h)
  have ht3 : t+(t+t) = 0 := Prod.ext (three_cube _) (by change (0 : F) + (0 + 0) = 0; simp)
  have hpC (p : Cube × F) : t+p ∈ C ↔ p ∈ C := by
    rcases p with ⟨x,w⟩
    simpa only [slice, mem_productFiber, AddEquiv.refl_symm, AddEquiv.refl_apply,
      t, Prod.mk_add_mk, zero_add] using hpSlice w x
  intro d
  unfold shiftCount
  apply three_dvd_card_of_period _ t ht ht3
  intro p
  simp only [mem_filter, hpC, show d+(t+p) = t+(d+p) by abel]

private theorem twelve_score_bound (A C : Finset (Cube × F))
    (hA : A.card = 21) (h0 : 0 ∈ A) (hC : C.card = 12)
    (hmass : (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = 72)
    (z : F) (heq : (slice C z).card = (slice C (1+z)).card)
    (hsize : (slice C z).card = 2 ∨ (slice C z).card = 6)
    (hmin : (∑ w : F, min (slice C w).card (slice C (1+w)).card) = 6)
    (hcap : ∀ d ∈ A, d ≠ 0 → shiftCount C d ≤ 6)
    (hstrict : 21 * C.card - shiftTripleCount A C + 2 ≤ 126) : False := by
  classical
  let D := univ.filter fun u : Cube => 6 ≤ shiftCount C (u,1)
  obtain ⟨n, hnD, hn⟩ := Twenty.saturated_transverse_count C z
    (card_pos.mp (by omega)) heq
  rw [hmin] at hnD
  have hn3 : n ≤ 3 := by
    rcases hn with rfl | ⟨hdvd, hcard⟩
    · decide
    have : n ≤ 6 := by omega
    interval_cases n <;> (first | decide | contradiction)
  have hD3 : D.card ≤ 3 := hnD.trans hn3
  have hD1 (hsmall : (slice C z).card = 2) : D.card ≤ 1 := by
    apply hnD.trans
    rcases hn with rfl | ⟨hdvd, hcard⟩
    · decide
    rw [hsmall] at hcard
    interval_cases n <;> (first | decide | contradiction)
  let R := A.erase 0
  let T := R.filter fun d => 6 ≤ shiftCount C d
  have hR : R.card = 20 := by rw [show R = A.erase 0 from rfl, card_erase_of_mem h0, hA]
  have hTsub : T ⊆ univ.filter fun d => d ≠ 0 ∧ 6 ≤ shiftCount C d := by
    intro d hd
    have hd' := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp hd'.1).1, hd'.2⟩
  have hT : T.card ≤ 10 + 2 * D.card := (card_le_card hTsub).trans
    (Twenty.count_high_overlap C 6 10 D.card (by omega) le_rfl)
  have hRcap (d : Cube × F) (hd : d ∈ R) : shiftCount C d ≤ 6 :=
    hcap d (mem_erase.mp hd).2 (mem_erase.mp hd).1
  have hsc := Twenty.score_bound_at_threshold C R 6 (by decide) hRcap
  change (∑ d ∈ R, shiftCount C d) ≤ 5 * R.card + T.card at hsc
  have hscore := sum_erase_add A (shiftCount C) h0
  rw [shiftCount_zero] at hscore
  rw [shiftTripleCount_eq_sum_shiftCount] at hstrict
  change (∑ d ∈ R, shiftCount C d) + C.card = _ at hscore
  have hD : D.card = 3 := by omega
  have hT16 : T.card = 16 := by omega
  have hXcard : (slice C z).card = 6 := by
    rcases hsize with hsmall | hlarge
    · have := hD1 hsmall
      omega
    · exact hlarge
  have hdiv := saturated_six_periodic C z hC heq hXcard hmin (show 1 < D.card by omega)
  have hstrong := sum_le_sum (s := R) (f := shiftCount C)
    (g := fun d => 3 + if 6 ≤ shiftCount C d then 3 else 0) (fun d hd => by
      have hc := hRcap d hd
      have hv := hdiv d
      split <;> omega)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at hstrong
  have hsum : (∑ d ∈ R, if 6 ≤ shiftCount C d then 3 else 0) = T.card * 3 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [hsum, hR, hT16] at hstrong
  omega

/-- The residue-twelve local exclusion. -/
theorem close_remaining_twelve (A S C : Finset (Cube × F)) (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (hA : A.card = 21) (hS : S.card = s) (hSA : S ⊆ A) (h0 : 0 ∈ S)
    (_hhor : ∀ d ∈ S, d.2 = 0)
    (hpat : PartialPattern s m (slice C 0).card (slice C 1).card (slice C 2).card)
    (hin : ∀ d ∈ S, C.card - shiftCount C d ≤ q)
    (hout : ∀ d ∈ A \ S, q ≤ C.card - shiftCount C d)
    (_hcap : ∀ d ∈ A, C.card - shiftCount C d ≤ 7)
    (hlow : low ≤ S.card * C.card - shiftTripleCount S C)
    (_hbad : S.card * C.card - shiftTripleCount S C + (21 - s) * q + 2 ≤
      twentyOneDeficit (m : ZMod 27))
    (hstrict : 21 * C.card - shiftTripleCount A C + 2 ≤ twentyOneDeficit (m : ZMod 27))
    (hm : m = 12) : False := by
  subst m
  simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  obtain ⟨rfl, hb⟩ : q = 6 ∧ low = (s - 1) * 6 := by omega
  obtain ⟨hC, hmass, hmin, z, heq, hsize⟩ := geometry_twelve C s hpat
  have hsat := Twenty.saturated_prefix S C 6 h0 hin (by rw [hS, ← hb]; simpa only [hS] using hlow)
  have hsc (d : Cube × F) (hd : d ∈ A) (hne : d ≠ 0) : shiftCount C d ≤ 6 := by
    have h := if h : d ∈ S then hsat d h hne else hout d (mem_sdiff.mpr ⟨hd,h⟩)
    omega
  exact twelve_score_bound A C hA (hSA h0) hC hmass z heq hsize hmin hsc hstrict


end TwentyOne

namespace TranslationPeriod

export TwentyOne (three_dvd_card_of_period)

end TranslationPeriod

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
