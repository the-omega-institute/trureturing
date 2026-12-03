/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Directional loss and matching bounds in the partial four-dimensional fiber. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyCertificate

/-! # Local loss bounds for twenty shifts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Twenty

open Finset
open scoped BigOperators

set_option maxRecDepth 4096

section Product

variable {P W : Type*} [AddCommGroup P] [Fintype P] [DecidableEq P]
  [AddCommGroup W] [Fintype W] [DecidableEq W]

private noncomputable abbrev fiber (B : Finset (P × W)) (w : W) : Finset P :=
  productFiber (AddEquiv.refl (P × W)) B w

omit [DecidableEq P] [Fintype W] [DecidableEq W] in
private theorem fiber_mem (B : Finset (P × W)) (w : W) (x : P) :
    x ∈ fiber B w ↔ (x, w) ∈ B :=
  mem_productFiber (AddEquiv.refl (P × W)) B w x

omit [Fintype W] in
private theorem across_le_loss (B : Finset (P × W)) (d : P × W) (w : W) :
    (fiber B w).card - (fiber B (d.2 + w)).card ≤ B.card - shiftCount B d := by
  classical
  let hits := (fiber B w).filter fun x => d.1 + x ∈ fiber B (d.2 + w)
  let misses := (fiber B w).filter fun x => d.1 + x ∉ fiber B (d.2 + w)
  have hpartition : hits.card + misses.card = (fiber B w).card :=
    card_filter_add_card_filter_not (fun x => d.1 + x ∈ fiber B (d.2 + w))
  have hhits : hits.card ≤ (fiber B (d.2 + w)).card := by
    refine card_le_card_of_injOn (fun x => d.1 + x) ?_ ?_
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro x _ y _ h
      exact add_left_cancel h
  have hmisses : misses.card ≤ (B.filter fun x => d + x ∉ B).card := by
    refine card_le_card_of_injOn (fun x => (x, w)) ?_ ?_
    · intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨(fiber_mem B w x).mp hx₁, fun hy => hx₂ ?_⟩
      exact (fiber_mem B (d.2 + w) (d.1 + x)).mpr hy
    · intro x _ y _ h
      exact congrArg Prod.fst h
  have hBpartition : shiftCount B d + (B.filter fun x => d + x ∉ B).card = B.card :=
    card_filter_add_card_filter_not (fun x => d + x ∈ B)
  omega

omit [Fintype W] in
/-- A shift below both occupancy gaps of the unique partial fiber lies in the first factor. -/
theorem stays_in_unique_partial_fiber (B : Finset (P × W)) (w : W) (d : P × W) (q : ℕ)
    (hother : ∀ v ≠ w, fiber B v = ∅ ∨ fiber B v = univ)
    (hloss : B.card - shiftCount B d ≤ q)
    (hsmall : q < (fiber B w).card)
    (hlarge : q + (fiber B w).card < Fintype.card P) :
    d.2 = 0 := by
  by_contra hne
  have hneq : d.2 + w ≠ w := by simpa using hne
  rcases hother (d.2 + w) hneq with h | h
  · have hb := across_le_loss B d w
    rw [h, card_empty, Nat.sub_zero] at hb
    omega
  · have hb := across_le_loss B (-d) (d.2 + w)
    rw [shiftCount_neg, h, card_univ] at hb
    simp only [Prod.snd_neg, neg_add_cancel_left] at hb
    omega

/-- For a shift in the first factor, full and empty fibers contribute zero loss. -/
theorem loss_eq_unique_partial_fiber (B : Finset (P × W)) (w : W) (d : P) :
    (∀ v ≠ w, fiber B v = ∅ ∨ fiber B v = univ) →
    B.card - shiftCount B (d, 0) = (fiber B w).card - shiftCount (fiber B w) d := by
  classical
  intro hother
  rw [card_eq_sum_productFibers (AddEquiv.refl (P × W)),
    shiftCount_eq_sum_productFibers (AddEquiv.refl (P × W)) B (d, 0) d rfl,
    ← sum_tsub_distrib _ (fun v _ => shiftCount_le_card (fiber B v) d)]
  exact sum_eq_single w (fun v _ hv => by
    rcases hother v hv with h | h <;> simp [h, shiftCount]) (by simp)

theorem sum_losses_eq {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    ∑ d ∈ A, (B.card - shiftCount B d) = A.card * B.card - shiftTripleCount A B := by
  rw [sum_tsub_distrib _ (fun d _ => shiftCount_le_card B d), sum_const, nsmul_eq_mul, Nat.cast_id,
    shiftTripleCount_eq_sum_shiftCount]

end Product

theorem loss_compl_general {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (d : G) :
    Bᶜ.card - shiftCount Bᶜ d = B.card - shiftCount B d := by
  let U := B.map (Equiv.addLeft (-d)).toEmbedding
  have hU (p : G) : p ∈ U ↔ d + p ∈ B := by simp [U, Finset.mem_map_equiv]
  have hInter : B ∩ U = B.filter (fun p => d + p ∈ B) := by ext p; simp [hU]
  have hCompl : (B ∪ U)ᶜ = Bᶜ.filter (fun p => d + p ∈ Bᶜ) := by ext p; simp [hU]
  have h := card_union_add_card_inter B U
  rw [hInter, show U.card = B.card from card_map _] at h
  have hcard := card_compl (B ∪ U)
  rw [hCompl] at hcard
  have hle := card_le_univ (B ∪ U)
  rw [card_compl B]
  unfold shiftCount
  omega

private def translate (u : Cube) (X : Finset Cube) : Finset Cube :=
  X.map (Equiv.addLeft u).toEmbedding

@[simp] private theorem mem_translate (u x : Cube) (X : Finset Cube) :
    x ∈ translate u X ↔ x - u ∈ X := by
  simp [translate, mem_map_equiv, sub_eq_add_neg, add_comm]

private theorem translate_add (u v : Cube) (X : Finset Cube) :
    translate (u + v) X = translate u (translate v X) := by
  ext x
  simp only [mem_translate]
  abel_nf

private def translationStabilizer (X : Finset Cube) : AddSubgroup Cube where
  carrier := {u | translate u X = X}
  zero_mem' := by
    change translate 0 X = X
    ext x
    simp
  add_mem' := fun {u v} hu hv => by
    change translate u X = X at hu
    change translate v X = X at hv
    change translate (u + v) X = X
    rw [translate_add, hv, hu]
  neg_mem' := fun {u} hu => by
    change translate u X = X at hu
    change translate (-u) X = X
    calc
      translate (-u) X = translate (-u) (translate u X) := by rw [hu]
      _ = X := by rw [← translate_add, neg_add_cancel]; ext x; simp

/-- For a nonempty slice, the number of translates onto a fixed target is
either zero or a divisor of 27 no larger than the source occupancy. -/
private theorem translation_count_dvd (X Y : Finset Cube) (hX : X.Nonempty) :
    let D := univ.filter fun u => translate u X = Y
    D.card = 0 ∨ (D.card ∣ 27 ∧ D.card ≤ X.card) := by
  classical
  let D := univ.filter fun u => translate u X = Y
  change D.card = 0 ∨ _
  by_cases hempty : D.card = 0
  · exact Or.inl hempty
  right
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hempty)
  have h₀ : translate u₀ X = Y := (mem_filter.mp hu₀).2
  let H := translationStabilizer X
  let J : Finset Cube := univ.filter (· ∈ H)
  have hcard : D.card = J.card := by
    refine card_nbij' (fun u => u - u₀) (fun u => u + u₀) ?_ ?_
      (fun x _ => sub_add_cancel x u₀) (fun x _ => add_sub_cancel_right x u₀)
    · intro u hu
      have h : translate u X = Y := (mem_filter.mp hu).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change translate (u - u₀) X = X
      rw [sub_eq_add_neg, add_comm, translate_add, h, ← h₀,
        ← translate_add, neg_add_cancel]
      ext x
      simp
    · intro v hv
      have h : translate v X = X := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change translate (v + u₀) X = Y
      rw [add_comm, translate_add, h, h₀]
  have hJ : J.card = Nat.card H := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun x => ⟨x, (mem_filter.mp x.property).2⟩,
      fun x => ⟨x, mem_filter.mpr ⟨mem_univ _, x.property⟩⟩, fun _ => rfl, fun _ => rfl⟩
  rw [hcard]
  constructor
  · rw [hJ, ← card_cube, ← Nat.card_eq_fintype_card]
    exact H.card_addSubgroup_dvd_card
  · obtain ⟨x, hx⟩ := hX
    refine card_le_card_of_injOn (fun u => u + x) ?_ (fun _ _ _ _ h => add_right_cancel h)
    intro u hu
    have heq : translate u X = X := (mem_filter.mp hu).2
    change u + x ∈ X
    rw [← heq, mem_translate]
    simpa using hx

private noncomputable def cross (C : Finset (Cube × F)) (u : Cube) (z : F) : ℕ :=
  ((slice C z).filter fun x => u + x ∈ slice C (1 + z)).card

private theorem cross_le (C : Finset (Cube × F)) (u : Cube) (z : F) :
    cross C u z ≤ min (slice C z).card (slice C (1 + z)).card := by
  classical
  apply le_min (card_filter_le _ _)
  exact card_le_card_of_injOn (fun x => u + x) (fun _ hx => (mem_filter.mp hx).2)
    (fun _ _ _ _ h => add_left_cancel h)

private theorem cross_eq_sum (C : Finset (Cube × F)) (u : Cube) :
    shiftCount C (u, 1) = ∑ z : F, cross C u z := by
  classical
  unfold shiftCount
  rw [card_eq_sum_productFibers (AddEquiv.refl (Cube × F))]
  apply sum_congr rfl
  intro z _
  congr 1
  ext x
  simp only [slice, mem_productFiber, AddEquiv.refl_symm, AddEquiv.refl_apply, Finset.mem_filter]
  rfl

/-- If one slice pair must attain its full matching count, its source slice
translates onto its target whenever their occupancies agree. -/
private theorem full_cross_forces_translation (C : Finset (Cube × F)) (u : Cube) (z : F)
    (heq : (slice C z).card = (slice C (1 + z)).card)
    (hfull : (∑ w : F, min (slice C w).card (slice C (1 + w)).card) ≤ shiftCount C (u, 1)) :
    translate u (slice C z) = slice C (1 + z) := by
  classical
  have hterm : cross C u z = min (slice C z).card (slice C (1 + z)).card := by
    have htotal := hfull
    rw [cross_eq_sum] at htotal
    have hx := sum_erase_add (univ : Finset F) (cross C u) (mem_univ z)
    have hy := sum_erase_add (univ : Finset F)
      (fun w => min (slice C w).card (slice C (1 + w)).card) (mem_univ z)
    have hothers := sum_le_sum (s := univ.erase z) (fun w _ => cross_le C u w)
    have hlocal := cross_le C u z
    omega
  have hsub : translate u (slice C z) ⊆ slice C (1 + z) := by
    have hf : (slice C z).filter (fun x => u + x ∈ slice C (1 + z)) = slice C z := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      rw [← heq, min_self] at hterm
      exact hterm.ge
    intro x hx
    have hin := (mem_translate ..).mp hx
    rw [← hf] at hin
    simpa using (mem_filter.mp hin).2
  exact eq_of_subset_of_card_le hsub (by simpa [translate] using heq.ge)

/-- At maximal overlap, a fixed orientation has at most one transverse shift
for a matched singleton or two-point slice, and at most three for a matched
six-point slice. Returns the more general divisibility bound. -/
private theorem saturated_transverse_count (C : Finset (Cube × F)) (z : F)
    (hne : (slice C z).Nonempty)
    (heq : (slice C z).card = (slice C (1 + z)).card) :
    let D := univ.filter fun u : Cube =>
      (∑ w : F, min (slice C w).card (slice C (1 + w)).card) ≤ shiftCount C (u, 1)
    ∃ k : ℕ, D.card ≤ k ∧ (k = 0 ∨ (k ∣ 27 ∧ k ≤ (slice C z).card)) := by
  classical
  refine ⟨_, card_le_card (fun u hu => ?_), translation_count_dvd (slice C z) (slice C (1 + z)) hne⟩
  exact mem_filter.mpr ⟨mem_univ _, full_cross_forces_translation C u z heq (mem_filter.mp hu).2⟩

/-- The horizontal score mass equals the number of ordered pairs in the same slice. -/
private theorem horizontal_score_mass (C : Finset (Cube × F)) :
    (∑ u : Cube, shiftCount C (u, 0)) =
      (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 := by
  classical
  have h (u : Cube) : shiftCount C (u, 0) = ∑ z : F, shiftCount (slice C z) u :=
    shiftCount_eq_sum_productFibers (AddEquiv.refl (Cube × F)) C (u, 0) u rfl
  simp_rw [h]
  rw [sum_comm]
  simp_rw [← shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_univ]
  exact ternary_sum _

private theorem sign_count {C : Finset (Cube × F)} (k : ℕ) :
    (univ.filter fun d : Cube × F => d.2 ≠ 0 ∧ k ≤ shiftCount C d).card =
    2 * (univ.filter fun u : Cube => k ≤ shiftCount C (u, 1)).card := by
  classical
  let S := univ.filter fun u : Cube => k ≤ shiftCount C (u, 1)
  let e : Cube ↪ Cube × F := ⟨fun u => (u, 1), fun _ _ h => congrArg Prod.fst h⟩
  let f : Cube ↪ Cube × F := ⟨fun u => (-u, -1), fun _ _ h =>
    neg_injective (congrArg Prod.fst h)⟩
  have hD : Disjoint (S.map e) (S.map f) := by
    refine disjoint_left.mpr ?_
    intro d hd hf
    obtain ⟨u, _, rfl⟩ := mem_map.mp hd
    obtain ⟨v, _, hv⟩ := mem_map.mp hf
    have he : (-1 : F) = 1 := congrArg Prod.snd hv
    exact (by decide : (-1 : F) ≠ 1) he
  have hEq : (univ.filter fun d : Cube × F => d.2 ≠ 0 ∧ k ≤ shiftCount C d) =
      S.map e ∪ S.map f := by
    ext ⟨u, a⟩
    have ha : a = 0 ∨ a = 1 ∨ a = -1 := (by decide : ∀ a : F, a = 0 ∨ a = 1 ∨ a = -1) a
    have e_apply (x : Cube) : e x = (x, 1) := rfl
    have f_apply (x : Cube) : f x = (-x, -1) := rfl
    have h10 : (1 : F) ≠ 0 := by decide
    have hn0 : (-1 : F) ≠ 0 := by decide
    have hn1 : (-1 : F) ≠ 1 := by decide
    have h1n : (1 : F) ≠ -1 := by decide
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, e_apply, f_apply, Prod.mk.injEq]
    rcases ha with rfl | rfl | rfl
    · simp [h10, hn0]
    · simp [S, h10, hn1]
    · have hs : shiftCount C (u, -1) = shiftCount C (-u, 1) := by
        rw [← shiftCount_neg C (-u, 1)]
        simp
      rw [hs]
      simp only [h1n, and_false, exists_false, false_or]
      constructor
      · intro hk
        exact ⟨-u, mem_filter.mpr ⟨mem_univ _, hk.2⟩, neg_neg _, trivial⟩
      · rintro ⟨v, hv, he⟩
        have he' : v = -u := neg_eq_iff_eq_neg.mp he.1
        subst v
        exact ⟨hn0, (mem_filter.mp hv).2⟩
  rw [hEq, card_union_of_disjoint hD, card_map, card_map]
  change S.card + S.card = 2 * S.card
  omega

/-- Bounds the number of nonzero shifts attaining a given overlap by the horizontal
pair mass and the number of saturated transverse shifts. -/
private theorem count_high_overlap (C : Finset (Cube × F)) (k h t : ℕ)
    (hh : (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 - C.card <
      k * (h + 1))
    (ht : (univ.filter fun u : Cube => k ≤ shiftCount C (u, 1)).card ≤ t) :
    (univ.filter fun d : Cube × F => d ≠ 0 ∧ k ≤ shiftCount C d).card ≤ h + 2 * t := by
  classical
  let H := (univ : Finset Cube).filter fun u => u ≠ 0 ∧ k ≤ shiftCount C (u, 0)
  have hsub : H ⊆ univ.erase 0 := by
    intro u hu
    exact mem_erase.mpr ⟨(mem_filter.mp hu).2.1, mem_univ _⟩
  have hmul : k * H.card ≤ ∑ u ∈ H, shiftCount C (u, 0) := by
    calc
      k * H.card = ∑ _ ∈ H, k := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun _ hu => (mem_filter.mp hu).2.2)
  have hbudget := sum_le_sum_of_subset (f := fun u => shiftCount C (u, (0 : F))) hsub
  have hmass := sum_erase_add (univ : Finset Cube) (fun u => shiftCount C (u, (0 : F))) (mem_univ 0)
  rw [horizontal_score_mass, show ((0 : Cube), (0 : F)) = (0 : Cube × F) from rfl,
    shiftCount_zero] at hmass
  have hH : H.card ≤ h := by
    by_contra! he
    have hprod := Nat.mul_le_mul_left k (show h + 1 ≤ H.card by omega)
    omega
  let e : Cube ↪ Cube × F := ⟨fun u => (u, 0), fun _ _ h => congrArg Prod.fst h⟩
  have hcover : (univ.filter fun d : Cube × F => d ≠ 0 ∧ k ≤ shiftCount C d) ⊆
      H.map e ∪ univ.filter (fun d : Cube × F => d.2 ≠ 0 ∧ k ≤ shiftCount C d) := by
    intro ⟨u, a⟩ hd
    obtain ⟨hne, hk⟩ := (mem_filter.mp hd).2
    by_cases ha : a = 0
    · subst a
      exact mem_union_left _ (mem_map.mpr ⟨u,
        mem_filter.mpr ⟨mem_univ _, fun hu => by apply hne; simp [hu], hk⟩, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ha, hk⟩)
  exact (card_le_card hcover).trans (card_union_le _ _ |>.trans (by
    rw [card_map, sign_count]
    omega))

private theorem score_bound_at_threshold (C : Finset (Cube × F)) (R : Finset (Cube × F))
    (k : ℕ) (hk : 0 < k) (hR : ∀ d ∈ R, shiftCount C d ≤ k) :
    (∑ d ∈ R, shiftCount C d) ≤ (k - 1) * R.card +
      (R.filter fun d => k ≤ shiftCount C d).card := by
  classical
  have h := sum_le_sum (s := R) (f := shiftCount C)
    (g := fun d => k - 1 + if k ≤ shiftCount C d then 1 else 0) (fun d hd => by
      have := hR d hd
      split <;> omega)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm R.card,
    ← card_filter] at h
  exact h

/-- For either twelve-point occupancy, at most sixteen nonzero shifts can
have overlap six, provided the indicated transverse maxima are saturated. -/
private theorem twelve_local_loss (A C : Finset (Cube × F))
    (hA : A.card = 20) (h0 : 0 ∈ A) (hC : C.card = 12)
    (hmass : (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = 72)
    (z : F) (heq : (slice C z).card = (slice C (1 + z)).card)
    (hz : 0 < (slice C z).card) (hz' : (slice C z).card ≤ 6)
    (hmin : (∑ w : F, min (slice C w).card (slice C (1 + w)).card) = 6)
    (hcap : ∀ d ∈ A, d ≠ 0 → shiftCount C d ≤ 6) :
    117 ≤ 20 * C.card - shiftTripleCount A C := by
  classical
  obtain ⟨n, hnd, hn⟩ := saturated_transverse_count C z (card_pos.mp hz) heq
  rw [hmin] at hnd
  have hn3 : n ≤ 3 := by
    rcases hn with rfl | ⟨hdvd, hsize⟩
    · decide
    have ht : n ≤ 6 := hsize.trans hz'
    interval_cases n <;> (first | decide | contradiction)
  have hcount := count_high_overlap C 6 10 3 (by omega) (hnd.trans hn3)
  have hR : (A.erase 0).card = 19 := by rw [card_erase_of_mem h0, hA]
  have hTop : ((A.erase 0).filter fun d => 6 ≤ shiftCount C d).card ≤ 16 := by
    refine (card_le_card (t := univ.filter fun d => d ≠ 0 ∧ 6 ≤ shiftCount C d)
      (fun d hd => ?_)).trans hcount
    exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hd).1).1,
      (mem_filter.mp hd).2⟩
  have h := score_bound_at_threshold C (A.erase 0) 6 (by decide)
    (fun d hd => hcap d (mem_erase.mp hd).2 (mem_erase.mp hd).1)
  have hp := sum_erase_add A (shiftCount C) h0
  rw [shiftCount_zero] at hp
  rw [shiftTripleCount_eq_sum_shiftCount]
  omega

/-- Once a horizontal prefix has spent all but `m` of the horizontal score
mass, count the remaining horizontal score and the saturated transverse shifts. -/
private theorem tail_score_le (S A C : Finset (Cube × F)) (k m t : ℕ)
    (hk : 0 < k) (hSA : S ⊆ A)
    (hS : ∀ d ∈ S, d.2 = 0)
    (hmass : (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 ≤
      shiftTripleCount S C + m)
    (ht : (univ.filter fun u : Cube => k ≤ shiftCount C (u, 1)).card ≤ t)
    (hcap : ∀ d ∈ A \ S, shiftCount C d ≤ k) :
    shiftTripleCount A C ≤ shiftTripleCount S C + m + (k - 1) * (A \ S).card + 2 * t := by
  classical
  let U : Finset (Cube × F) := univ.filter (fun d => d.2 = 0)
  let R := (A \ S).filter (fun d => d.2 ≠ 0)
  let J := (A \ S).filter (fun d => d.2 = 0)
  have hSU : S ⊆ U := fun d hd => mem_filter.mpr ⟨mem_univ _, hS d hd⟩
  have hU : ∑ d ∈ U, shiftCount C d =
      (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 := by
    let e : Cube ↪ Cube × F := ⟨fun u => (u, 0), fun _ _ h => congrArg Prod.fst h⟩
    have hEq : U = univ.map e := by
      apply Finset.ext
      intro d
      constructor
      · intro hd
        have hzero : d.2 = 0 := (mem_filter.mp hd).2
        exact mem_map.mpr ⟨d.1, mem_univ _, Prod.ext rfl hzero.symm⟩
      · intro hd
        obtain ⟨v, _, hv⟩ := mem_map.mp hd
        exact mem_filter.mpr ⟨mem_univ _, (congrArg Prod.snd hv).symm⟩
    rw [hEq, sum_map]
    exact horizontal_score_mass C
  have hJ : ∑ d ∈ J, shiftCount C d ≤ m := by
    have hsub : J ⊆ U \ S := by
      intro d hd
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩,
        (mem_sdiff.mp (mem_filter.mp hd).1).2⟩
    have hcomp := sum_sdiff hSU (f := shiftCount C)
    rw [hU] at hcomp
    rw [shiftTripleCount_eq_sum_shiftCount] at hmass
    have := sum_le_sum_of_subset (f := shiftCount C) hsub
    omega
  have hRS : R ⊆ A \ S := filter_subset _ _
  have hRcard := card_le_card hRS
  have hR := score_bound_at_threshold C R k hk (fun d hd => hcap d (hRS hd))
  have hrt : (R.filter fun d => k ≤ shiftCount C d).card ≤ 2 * t := by
    have hsub : (R.filter fun d => k ≤ shiftCount C d) ⊆
        univ.filter (fun d => d.2 ≠ 0 ∧ k ≤ shiftCount C d) := by
      intro d hd
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hd).1).2,
        (mem_filter.mp hd).2⟩
    have hle := card_le_card hsub
    rw [sign_count] at hle
    omega
  have hjr : ∑ d ∈ J, shiftCount C d + ∑ d ∈ R, shiftCount C d =
      ∑ d ∈ A \ S, shiftCount C d := sum_filter_add_sum_filter_not (A \ S)
        (fun d => d.2 = 0) (shiftCount C)
  have ha := sum_sdiff hSA (f := shiftCount C)
  rw [shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_eq_sum_shiftCount]
  have hmul := Nat.mul_le_mul_left (k - 1) hRcard
  omega

private theorem shape_geometry (C : Finset (Cube × F)) (m : ℕ) (hm : C.card = m)
    (hpat : PartialPattern m (slice C 0).card (slice C 1).card (slice C 2).card)
    (hm5 : m ≠ 5) (hm8 : m ≠ 8) :
    ∃ z : F,
      (slice C z).card = (slice C (1+z)).card ∧
      0 < (slice C z).card ∧
      (((m = 12 ∧ (slice C z).card ≤ 6 ∧
          (∑ w : F, min (slice C w).card (slice C (1+w)).card) = 6 ∧
          (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = 72)) ∨
       ((m = 11 ∧ (slice C z).card ≤ 2 ∧
          (∑ w : F, min (slice C w).card (slice C (1+w)).card) = 3 ∧
          (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = 83)) ∨
       ((m = 13 ∧ (slice C z).card ≤ 2 ∧
          (∑ w : F, min (slice C w).card (slice C (1+w)).card) = 6 ∧
          (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 = 89))) := by
  have hsum := (card_eq_sum_cube_slices C).symm.trans hm
  rcases hpat with h | h | ⟨rfl,h⟩ | ⟨rfl,h | h⟩ | ⟨rfl,h⟩
  · contradiction
  · contradiction
  · unfold SliceShape at h
    have hp : ((slice C 0).card = 1 ∧ (slice C 1).card = 1 ∧ (slice C 2).card = 9) ∨
        ((slice C 0).card = 1 ∧ (slice C 1).card = 9 ∧ (slice C 2).card = 1) ∨
        ((slice C 0).card = 9 ∧ (slice C 1).card = 1 ∧ (slice C 2).card = 1) := by omega
    rcases hp with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · refine ⟨0, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
    · refine ⟨2, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
    · refine ⟨1, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
  · unfold SliceShape at h
    have hp : ((slice C 0).card = 0 ∧ (slice C 1).card = 6 ∧ (slice C 2).card = 6) ∨
        ((slice C 0).card = 6 ∧ (slice C 1).card = 0 ∧ (slice C 2).card = 6) ∨
        ((slice C 0).card = 6 ∧ (slice C 1).card = 6 ∧ (slice C 2).card = 0) := by omega
    rcases hp with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · refine ⟨1, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
    · refine ⟨2, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
    · refine ⟨0, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
  · unfold SliceShape at h
    have hp : ((slice C 0).card = 2 ∧ (slice C 1).card = 2 ∧ (slice C 2).card = 8) ∨
        ((slice C 0).card = 2 ∧ (slice C 1).card = 8 ∧ (slice C 2).card = 2) ∨
        ((slice C 0).card = 8 ∧ (slice C 1).card = 2 ∧ (slice C 2).card = 2) := by omega
    rcases hp with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · refine ⟨0, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
    · refine ⟨2, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
    · refine ⟨1, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
  · unfold SliceShape at h
    have hp : ((slice C 0).card = 2 ∧ (slice C 1).card = 2 ∧ (slice C 2).card = 9) ∨
        ((slice C 0).card = 2 ∧ (slice C 1).card = 9 ∧ (slice C 2).card = 2) ∨
        ((slice C 0).card = 9 ∧ (slice C 1).card = 2 ∧ (slice C 2).card = 2) := by omega
    rcases hp with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
    · refine ⟨0, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
    · refine ⟨2, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide
    · refine ⟨1, ?_, ?_, ?_⟩ <;> simp only [show (1+0:F)=1 by decide, show (1+1:F)=2 by decide, show (1+2:F)=0 by decide, ternary_sum, ha, hb, hc] <;> decide

private theorem horizontal_score_le (S C : Finset (Cube × F))
    (hhor : ∀ d ∈ S, d.2 = 0) :
    shiftTripleCount S C ≤ (slice C 0).card ^ 2 + (slice C 1).card ^ 2 + (slice C 2).card ^ 2 := by
  classical
  let e : Cube ↪ Cube × F := ⟨fun u => (u,0), fun _ _ h => congrArg Prod.fst h⟩
  have hsub : S ⊆ univ.map e := by
    intro d hd
    exact mem_map.mpr ⟨d.1, mem_univ _, Prod.ext rfl (hhor d hd).symm⟩
  rw [shiftTripleCount_eq_sum_shiftCount, ← horizontal_score_mass C]
  change _ ≤ ∑ u : Cube, shiftCount C (e u)
  rw [← Finset.sum_map]
  exact sum_le_sum_of_subset hsub

private theorem saturated_prefix (S C : Finset (Cube × F)) (q : ℕ)
    (h0 : 0 ∈ S) (hcap : ∀ d ∈ S, C.card - shiftCount C d ≤ q)
    (hbudget : (S.card - 1) * q ≤ S.card * C.card - shiftTripleCount S C) :
    ∀ d ∈ S, d ≠ 0 → q ≤ C.card - shiftCount C d := by
  classical
  intro d hd hne
  let R := S.erase 0
  have hdR : d ∈ R := mem_erase.mpr ⟨hne,hd⟩
  have htotal := sum_losses_eq S C
  rw [← sum_erase_add S _ h0, shiftCount_zero, Nat.sub_self, add_zero] at htotal
  have hcard : R.card = S.card - 1 := card_erase_of_mem h0
  have hrest : ∑ a ∈ R.erase d, (C.card - shiftCount C a) ≤ ∑ _a ∈ R.erase d, q :=
    sum_le_sum (fun a ha => hcap a (mem_of_mem_erase (mem_of_mem_erase ha)))
  have hdecomp := sum_erase_add R (fun a => C.card - shiftCount C a) hdR
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem hdR] at hrest
  have hrpos : 0 < R.card := card_pos.mpr ⟨d,hdR⟩
  have hmul : (R.card - 1) * q + q = R.card * q := by
    calc
      _ = (R.card - 1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ R.card)]
  change _ ≤ _ at hrest
  change (∑ a ∈ R, _) = _ at htotal
  rw [← hcard] at hbudget
  omega

/-- A single partial four-dimensional fiber with the certified occupancy
cannot violate the twenty-shift bound. -/
theorem close_partial (A S C : Finset (Cube × F)) (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (hA : A.card = 20) (hS : S.card = s) (hSA : S ⊆ A) (h0 : 0 ∈ S)
    (hhor : ∀ d ∈ S, d.2 = 0) (hm : C.card = m)
    (hpat : PartialPattern m (slice C 0).card (slice C 1).card (slice C 2).card)
    (hInside : ∀ d ∈ S, C.card - shiftCount C d ≤ q)
    (hOutside : ∀ d ∈ A \ S, q ≤ C.card - shiftCount C d)
    (hbudget : low ≤ s * C.card - shiftTripleCount S C) :
    twentyDeficit (m : ZMod 27) ≤ 20 * C.card - shiftTripleCount A C := by
  classical
  have hmass : shiftTripleCount A C ≤ C.card ^ 2 := by
    rw [← shiftTripleCount_univ, shiftTripleCount_eq_sum_shiftCount, shiftTripleCount_eq_sum_shiftCount]
    exact sum_le_sum_of_subset (subset_univ _)
  by_cases hm5 : m = 5
  · rw [hm5] at hm ⊢
    change 75 ≤ _
    rw [hm] at hmass ⊢
    omega
  by_cases hm8 : m = 8
  · rw [hm8] at hm ⊢
    change 96 ≤ _
    rw [hm] at hmass ⊢
    omega
  obtain ⟨_, _, h12, h11, h13⟩ := row_data s m q f low hrow
  obtain ⟨z, heq, hz, hcases⟩ := shape_geometry C m hm hpat hm5 hm8
  rcases hcases with ⟨rfl,hz',hmin,hms⟩ | ⟨rfl,hz',hmin,hms⟩ | ⟨rfl,hz',hmin,hms⟩
  · obtain ⟨rfl,hlow⟩ := h12 rfl
    have hsatur := saturated_prefix S C 6 h0 hInside (by rwa [hS, ← hlow])
    have hsc (d : Cube × F) (hd : d ∈ A) (hne : d ≠ 0) : shiftCount C d ≤ 6 := by
      have h := if h : d ∈ S then hsatur d h hne else hOutside d (mem_sdiff.mpr ⟨hd,h⟩)
      omega
    have h := twelve_local_loss A C hA (hSA h0) hm hms z heq hz hz' hmin hsc
    exact (show twentyDeficit (12 : ZMod 27) ≤ 117 by decide).trans h
  · obtain ⟨rfl,rfl,_⟩ := h11 rfl
    have htail (d : Cube × F) (hd : d ∈ A \ S) : shiftCount C d ≤ 3 := by
      have := hOutside d hd
      omega
    obtain ⟨k,hkd,hk⟩ := saturated_transverse_count C z (card_pos.mp hz) heq
    rw [hmin] at hkd
    have hk1 : k ≤ 1 := by
      rcases hk with rfl | ⟨hdvd,hk⟩
      · decide
      have : k ≤ 2 := hk.trans hz'
      interval_cases k <;> (first | decide | contradiction)
    have hSle := horizontal_score_le S C hhor
    rw [hms] at hSle
    have h := tail_score_le S A C 3 (83 - shiftTripleCount S C) 1 (by decide)
      hSA hhor (by omega) (hkd.trans hk1) htail
    rw [card_sdiff_of_subset hSA, hA, hS] at h
    change 113 ≤ _
    rw [hm]
    omega
  · obtain ⟨rfl,rfl,_⟩ := h13 rfl
    have htail (d : Cube × F) (hd : d ∈ A \ S) : shiftCount C d ≤ 6 := by
      have := hOutside d hd
      omega
    obtain ⟨k,hkd,hk⟩ := saturated_transverse_count C z (card_pos.mp hz) heq
    rw [hmin] at hkd
    have hk1 : k ≤ 1 := by
      rcases hk with rfl | ⟨hdvd,hk⟩
      · decide
      have : k ≤ 2 := hk.trans hz'
      interval_cases k <;> (first | decide | contradiction)
    have hSle := horizontal_score_le S C hhor
    rw [hms] at hSle
    have h := tail_score_le S A C 6 (89 - shiftTripleCount S C) 1 (by decide)
      hSA hhor (by omega) (hkd.trans hk1) htail
    rw [card_sdiff_of_subset hSA, hA, hS] at h
    change 119 ≤ _
    rw [hm]
    omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Twenty
