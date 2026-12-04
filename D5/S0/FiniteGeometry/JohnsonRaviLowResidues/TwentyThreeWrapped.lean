/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyThreeWrapped
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Wrapped transverse shifts at residue distance twenty-three. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.CappedFiberProfile
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.EighteenNineteen

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open scoped BigOperators

attribute [local instance] CappedAxes.submoduleFintype

/-- A finite set closed under translation by a nonzero ternary vector is
a union of full cosets of its span. -/
private theorem three_dvd_card_of_translation_closed
    {G : Type*} [AddCommGroup G] [Module (ZMod 3) G]
    (E : Finset G) {a : G} (ha : a ≠ 0)
    (hclosed : ∀ x ∈ E, a + x ∈ E) : 3 ∣ E.card := by
  classical
  let H := Submodule.span (ZMod 3) ({a} : Set G)
  have htranslate (x : G) (hx : x ∈ E) (c : ZMod 3) : c • a + x ∈ E := by
    have hnat (n : ℕ) : n • a + x ∈ E := by
      induction n with
      | zero => simpa using hx
      | succ n ih => simpa [succ_nsmul, add_assoc, add_left_comm] using hclosed _ ih
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact hnat c.val
  rw [Finset.card_eq_sum_card_image H.mkQ E]
  apply Finset.dvd_sum
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  suffices hcard : (E.filter fun x => H.mkQ x = H.mkQ b).card = 3 by
    rw [hcard]
  calc
    _ = (Finset.univ : Finset (ZMod 3)).card := by
      symm
      apply Finset.card_bij (fun c _ => c • a + b)
      · intro c _
        refine Finset.mem_filter.mpr ⟨htranslate b hb c, ?_⟩
        apply (Submodule.Quotient.eq H).mpr
        rw [add_sub_cancel_right]
        exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
      · intro c _ d _ heq
        exact (LinearEquiv.toSpanNonzeroSingleton (ZMod 3) G a ha).injective
          (Subtype.ext (add_right_cancel heq))
      · intro x hx
        have hsub : x - b ∈ H := (Submodule.Quotient.eq H).mp (Finset.mem_filter.mp hx).2
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsub
        exact ⟨c, Finset.mem_univ c, by rw [hc, sub_add_cancel]⟩
    _ = 3 := by rw [Finset.card_univ, ZMod.card]

/-- A nonzero ternary shift loses a point of any finite set whose size is not divisible by three. -/
private theorem shift_loss_pos_of_card_mod_three_ne_zero
    {G : Type*} [AddCommGroup G] [Module (ZMod 3) G] [DecidableEq G]
    (E : Finset G) {a : G} (ha : a ≠ 0) (hcard : E.card % 3 ≠ 0) :
    0 < E.card - shiftCount E a := by
  apply Nat.sub_pos_of_lt
  refine lt_of_le_of_ne (shiftCount_le_card E a) fun heq => hcard ?_
  exact Nat.mod_eq_zero_of_dvd (three_dvd_card_of_translation_closed E ha
    (Finset.card_filter_eq_iff.mp heq))

/-- The unit loss forced by a nonzero shift on a ternary fiber. -/
private def modThreeDefect (z : ℕ) : ℕ := if z % 3 = 0 then 0 else 1

private def baselineBound (h z : ℕ) : ℕ :=
  min (z ^ 2) (h * z - (h - 1) * modThreeDefect z)

private def groupedBound (h c mass defect rest squares : ℕ) : ℕ :=
  h * mass - (h - 1) * defect - (c - rest - defect) + squares

section Family

variable {G W : Type*} [AddCommGroup G] [Module (ZMod 3) G] [DecidableEq G]

omit [Module (ZMod 3) G] in
private theorem all_pair_overlap (C D : Finset G) :
    shiftTripleCount D C ≤ C.card ^ 2 := by
  rw [shiftTripleCount, pow_two, ← card_product]
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).2
  · intro p hp q hq he
    have hp' := eq_sub_of_add_eq (mem_filter.mp hp).2
    have hq' := eq_sub_of_add_eq (mem_filter.mp hq).2
    exact Prod.ext (hp'.trans ((congrArg (fun r : G × G => r.2 - r.1) he).trans hq'.symm)) he

private theorem nonzero_fiber_loss (C : Finset G) {a : G} (ha : a ≠ 0) :
    modThreeDefect C.card ≤ C.card - shiftCount C a := by
  by_cases hc : C.card % 3 = 0
  · simp [modThreeDefect, hc]
  · rw [modThreeDefect, ite_eq_right hc]
    have h := shift_loss_pos_of_card_mod_three_ne_zero C ha hc
    omega

omit [Module (ZMod 3) G] in
/-- For a family of fibers, total loss is the sum of overlaps missing from each fiber. -/
private theorem fiber_loss_add_overlap (C : W → Finset G) (I : Finset W) (a : G) :
    (∑ w ∈ I, ((C w).card - shiftCount (C w) a)) +
      (∑ w ∈ I, shiftCount (C w) a) = ∑ w ∈ I, (C w).card := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => Nat.sub_add_cancel (shiftCount_le_card (C w) a)

omit [Module (ZMod 3) G] in
private theorem marked_restricted_loss [DecidableEq W] (C : W → Finset G) (J I : Finset W)
    (hI : I ⊆ J) (d : G) (c : ℕ)
    (hc : c ≤ ∑ w ∈ J, ((C w).card - shiftCount (C w) d)) :
    c - (∑ w ∈ J \ I, (C w).card) ≤
      ∑ w ∈ I, ((C w).card - shiftCount (C w) d) := by
  have hsplit := sum_sdiff hI (f := fun w => (C w).card - shiftCount (C w) d)
  have hrest := fiber_loss_add_overlap C (J \ I) d
  omega

private theorem mul_defect_le_sum_losses (D : Finset G) (C : W → Finset G) (I : Finset W) :
    (D.erase 0).card * (∑ w ∈ I, modThreeDefect (C w).card) ≤
      ∑ a ∈ D.erase 0, ∑ w ∈ I, ((C w).card - shiftCount (C w) a) := by
  simpa only [sum_const, Nat.nsmul_eq_mul] using
    (sum_le_sum (s := D.erase 0) fun a ha => sum_le_sum (s := I) fun w _ =>
      nonzero_fiber_loss (C w) (mem_erase.mp ha).1)

omit [Module (ZMod 3) G] in
private theorem sum_losses_add_overlap (D : Finset G) (C : W → Finset G) (I : Finset W) :
    (∑ a ∈ D, ∑ w ∈ I, ((C w).card - shiftCount (C w) a)) +
      (∑ w ∈ I, shiftTripleCount D (C w)) = D.card * ∑ w ∈ I, (C w).card := by
  simp only [shiftTripleCount_eq_sum_shiftCount]
  rw [sum_comm (s := I) (t := D), ← sum_add_distrib]
  simp_rw [fiber_loss_add_overlap]
  rw [sum_const, Nat.nsmul_eq_mul]

private theorem per_fiber_baseline (D C : Finset G) :
    shiftTripleCount D C ≤ baselineBound D.card C.card := by
  have h := mul_defect_le_sum_losses D (fun _ : Unit => C) {()}
  have he := sum_losses_add_overlap D (fun _ : Unit => C) {()}
  simp only [sum_singleton] at h he
  have hcard := Nat.mul_le_mul_right (modThreeDefect C.card)
    (pred_card_le_card_erase (s := D) (a := 0))
  have hsum : (∑ a ∈ D.erase 0, (C.card - shiftCount C a)) ≤
      ∑ a ∈ D, (C.card - shiftCount C a) := sum_le_sum_of_subset (erase_subset ..)
  exact le_min (all_pair_overlap C D) (by omega)

private theorem family_baseline (D : Finset G) (C : W → Finset G) (J : Finset W) :
    (∑ w ∈ J, shiftTripleCount D (C w)) ≤
      ∑ w ∈ J, baselineBound D.card (C w).card :=
  sum_le_sum fun w _ => per_fiber_baseline D (C w)

/-- The marked shift pays its restricted loss, with a unit loss for each other
nonzero shift on every fiber of nondivisible occupancy. -/
private theorem grouped_fiber_overlap [DecidableEq W] (D : Finset G) (C : W → Finset G)
    (J I : Finset W) (hI : I ⊆ J) (d : G) (hd : d ∈ D) (hd0 : d ≠ 0) (c : ℕ)
    (hc : c ≤ ∑ w ∈ J, ((C w).card - shiftCount (C w) d)) :
    (∑ w ∈ J, shiftTripleCount D (C w)) ≤
      groupedBound D.card c (∑ w ∈ I, (C w).card)
        (∑ w ∈ I, modThreeDefect (C w).card) (∑ w ∈ J \ I, (C w).card)
        (∑ w ∈ J \ I, (C w).card ^ 2) := by
  let δ := ∑ w ∈ I, modThreeDefect (C w).card
  let loss := fun a => ∑ w ∈ I, ((C w).card - shiftCount (C w) a)
  let N := D.erase 0
  have hdN : d ∈ N := mem_erase.mpr ⟨hd0, hd⟩
  have hmark : δ ≤ loss d := sum_le_sum fun w _ => nonzero_fiber_loss (C w) hd0
  have hcut := marked_restricted_loss C J I hI d c hc
  change c - (∑ w ∈ J \ I, (C w).card) ≤ loss d at hcut
  have hother : (N.erase d).card * δ ≤ ∑ a ∈ N.erase d, loss a := by
    simpa only [sum_const, Nat.nsmul_eq_mul] using
      (sum_le_sum (s := N.erase d) fun a ha => sum_le_sum (s := I) fun w _ =>
        nonzero_fiber_loss (C w) (mem_erase.mp (mem_of_mem_erase ha)).1)
  have hcard := card_erase_add_one hdN
  have hmul : (N.erase d).card * δ + δ = N.card * δ := by
    rw [← hcard, Nat.add_mul, Nat.one_mul]
  have hN : D.card - 1 ≤ N.card := pred_card_le_card_erase
  have hbase := Nat.mul_le_mul_right δ hN
  have hsplit := sum_erase_add N loss hdN
  have hsub : (∑ a ∈ N, loss a) ≤ ∑ a ∈ D, loss a :=
    sum_le_sum_of_subset (erase_subset ..)
  have hinside := sum_losses_add_overlap D C I
  change (∑ a ∈ D, loss a) + _ = _ at hinside
  have houtside : (∑ w ∈ J \ I, shiftTripleCount D (C w)) ≤
      ∑ w ∈ J \ I, (C w).card ^ 2 :=
    sum_le_sum fun w _ => all_pair_overlap (C w) D
  rw [← sum_sdiff hI (f := fun w => shiftTripleCount D (C w))]
  unfold groupedBound
  change _ ≤ _ - (D.card - 1) * δ - (c - _ - δ) + _
  omega

end Family

section Ambient

variable {n : ℕ} (H : Submodule (ZMod 3) (Ambient n))
local notation "W" => Exists.choose (Submodule.exists_isCompl H)
local notation "e" => LinearEquiv.toAddEquiv (coordinates H)

/-- The candidates lying in the horizontal subspace, with values in that subspace. -/
private noncomputable def horizontalShifts (L : Finset (Ambient n)) : Finset H := by
  classical
  exact Finset.univ.filter fun a : H => (a : Ambient n) ∈ L

private theorem horizontalShifts_map (L : Finset (Ambient n)) :
    (horizontalShifts H L).map (liftProductShift e) =
      (by classical exact L.filter fun a => a ∈ H) := by
  classical
  have hlift (a : H) : liftProductShift e a = (a : Ambient n) := by
    change (e).symm (a, 0) = a.val
    rw [← horizontal_of_mem H a.val a.property]
    exact (e).symm_apply_apply a.val
  ext a
  simp only [horizontalShifts, mem_map, mem_filter, mem_univ, true_and, hlift]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, u.property⟩
  · rintro ⟨ha, hH⟩
    exact ⟨⟨a, hH⟩, ha, rfl⟩

private theorem four_le_card_horizontalShifts (L : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (hf : LinearIndependent (ZMod 3) f)
    (hfL : ∀ i, f i ∈ L) (hfH : ∀ i, f i ∈ H) :
    4 ≤ (horizontalShifts H L).card := by
  classical
  let j : Fin 4 ↪ H :=
    ⟨fun i => ⟨f i, hfH i⟩, fun _ _ h => hf.injective (congrArg Subtype.val h)⟩
  have hj : univ.map j ⊆ horizontalShifts H L := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact mem_filter.mpr ⟨mem_univ _, hfL i⟩
  simpa using card_le_card hj

private theorem horizontal_score_eq_sum (L E : Finset (Ambient n)) :
    (by classical exact shiftTripleCount (L.filter fun a => a ∈ H) E) =
      ∑ w : ↥W, shiftTripleCount (horizontalShifts H L) (productFiber e E w) := by
  classical
  rw [← horizontalShifts_map H L, shiftTripleCount_liftProductShift]

private theorem horizontal_shift_loss_eq_sum (E : Finset (Ambient n)) (d : H) :
    E.card - shiftCount E d.val =
      ∑ w : ↥W, ((productFiber e E w).card - shiftCount (productFiber e E w) d) := by
  classical
  rw [card_eq_sum_productFibers e E,
    shiftCount_eq_sum_productFibers e E d.val d (horizontal_of_mem H d.val d.property),
    sum_tsub_distrib _ (fun w _ => shiftCount_le_card (productFiber e E w) d)]

end Ambient

/-- The occupancy charge for cap twenty-two. -/
def cap22Cost (z : ℕ) : ℕ :=
  (#[0, 4, 7, 9, 12, 14, 15, 17, 18, 18, 21, 23, 24, 26, 27, 27, 28, 28, 27, 29,
      30, 30, 31, 34, 36, 36, 37, 36, 38, 39, 39, 39, 40, 39, 39, 38, 36, 38, 39, 39, 40]
    : Array ℕ).getD z 0

/-- A common integer charge per point for occupancies up to the given cap. -/
private def chargeRate (cap : ℕ) : ℕ :=
  if cap ≤ 1 then 4 else if cap ≤ 4 then 3 else if cap ≤ 13 then 2 else 1

private theorem chargeRate_check (i j : Fin 41) :
    i.val ≤ j.val → chargeRate j.val * i.val ≤ cap22Cost i.val := by
  revert i j
  decide +kernel

private theorem tail_cost {W : Type*} (J : Finset W) (z : W → ℕ) {cap : ℕ}
    (hcap : ∀ w ∈ J, z w ≤ cap) (h40 : cap ≤ 40) :
    chargeRate (min cap (∑ w ∈ J, z w)) * (∑ w ∈ J, z w) ≤
      ∑ w ∈ J, cap22Cost (z w) := by
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  have hz := le_min (hcap w hw) (single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hw)
  exact chargeRate_check ⟨z w, by omega⟩
    ⟨min cap (∑ w ∈ J, z w), by omega⟩ hz

private structure Pattern where
  largest : ℕ
  second : ℕ
  third : ℕ
  tail : ℕ
  deriving DecidableEq

/-- Enumerate marked occupancies using the charge for the remaining mass at cap
`min third tail`. The smaller edit sign has total mass `y`. -/
private def wrappedRows (y : ℕ) : List Pattern :=
  (List.range 41).flatMap fun m =>
    (List.range (m + 1)).flatMap fun u =>
      (List.range (u + 1)).filterMap fun v =>
        let r := 58 + y - (m + u + v)
        if m ≤ v + 22 ∧ m + u + v ≤ 58 + y ∧
          cap22Cost m + cap22Cost u + cap22Cost v +
            chargeRate (min v r) * r + chargeRate (min 40 y) * y ≤ 88
        then some ⟨m, u, v, r⟩ else none

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem no_positive_smaller_rows (y : Fin 15) :
    wrappedRows (y.val + 1) = [] := by
  revert y
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem wrappedRows_zero_card :
    (wrappedRows 0).length = 27 ∧ ((wrappedRows 0).all fun p => decide (p.tail ≤ 1)) = true := by
  decide +kernel

private theorem mem_wrappedRows (m u v y : ℕ) (hm : m ≤ 40) (hu : u ≤ m) (hv : v ≤ u)
    (hspread : m ≤ v + 22) (hmass : m + u + v ≤ 58 + y)
    (hcost : cap22Cost m + cap22Cost u + cap22Cost v +
      chargeRate (min v (58 + y - (m + u + v))) * (58 + y - (m + u + v)) +
      chargeRate (min 40 y) * y ≤ 88) :
    (⟨m, u, v, 58 + y - (m + u + v)⟩ : Pattern) ∈ wrappedRows y := by
  unfold wrappedRows
  apply List.mem_flatMap.mpr
  refine ⟨m, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨u, List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
  refine ⟨v, List.mem_range.mpr (by omega), ?_⟩
  simp [hspread, hmass, hcost]

/-- Live occupancies reduce to one of the twenty-seven rows. The tail is carried
as a sum over the actual unmarked fibers, so a tail of size one is a singleton. -/
private theorem wrapped_partition_of_live_budget {W : Type*} [DecidableEq W]
    (J : Finset W) (x y : W → ℕ) (i j k : W)
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (horder : x k ≤ x j ∧ x j ≤ x i ∧ x i ≤ 40)
    (hrest : ∀ w ∈ J \ {i, j, k}, x w ≤ x k)
    (hycap : ∀ w ∈ J, y w ≤ 40) (hspread : x i ≤ x k + 22)
    (hmass : (∑ w ∈ J, x w) = 58 + ∑ w ∈ J, y w)
    (hbudget : (∑ w ∈ J, cap22Cost (x w)) + (∑ w ∈ J, cap22Cost (y w)) ≤ 88) :
    (∑ w ∈ J, y w) = 0 ∧
      ∑ w ∈ J \ {i, j, k}, x w ≤ 1 ∧
      (⟨x i, x j, x k, ∑ w ∈ J \ {i, j, k}, x w⟩ : Pattern) ∈ wrappedRows 0 := by
  let T : Finset W := {i, j, k}
  have hT : T ⊆ J := by simp [T, insert_subset_iff, hi, hj, hk]
  have split (g : W → ℕ) :
      (∑ w ∈ J \ T, g w) + (g i + g j + g k) = ∑ w ∈ J, g w := by
    have h := sum_sdiff hT (f := g)
    simpa [T, hij, hik, hjk, add_assoc, sum_insert] using h
  let r := ∑ w ∈ J \ T, x w
  let s := ∑ w ∈ J, y w
  have hr := split x
  change r + (x i + x j + x k) = _ at hr
  have hr' : r = 58 + s - (x i + x j + x k) := by omega
  have hcost := split (fun w => cap22Cost (x w))
  have htail := tail_cost (J \ T) x hrest (by omega : x k ≤ 40)
  change chargeRate (min (x k) r) * r ≤ _ at htail
  have hy := tail_cost J y hycap (by decide)
  change chargeRate (min 40 s) * s ≤ _ at hy
  have hmass_cost (z : W → ℕ) (hz : ∀ w ∈ J, z w ≤ 40) :
      (∑ w ∈ J, z w) ≤ ∑ w ∈ J, cap22Cost (z w) := by
    refine sum_le_sum fun w hw => ?_
    simpa [chargeRate] using chargeRate_check ⟨z w, by have := hz w hw; omega⟩ 40 (hz w hw)
  have hxcap (w : W) (hw : w ∈ J) : x w ≤ 40 := by
    by_cases hwT : w ∈ T
    · simp [T] at hwT
      rcases hwT with rfl | rfl | rfl <;> omega
    · have := hrest w (mem_sdiff.mpr ⟨hw, hwT⟩)
      omega
  have hxlo := hmass_cost x hxcap
  have hylo := hmass_cost y hycap
  have hs : s ≤ 15 := by omega
  have hrow : (⟨x i, x j, x k, r⟩ : Pattern) ∈ wrappedRows s := by
    rw [hr']
    exact mem_wrappedRows _ _ _ _ horder.2.2 horder.2.1 horder.1 hspread (by omega) (by
      rw [← hr']
      omega)
  have hs0 : s = 0 := by
    by_contra h
    have hn := no_positive_smaller_rows ⟨s - 1, by omega⟩
    change wrappedRows (s - 1 + 1) = [] at hn
    rw [show s - 1 + 1 = s by omega] at hn
    rw [hn] at hrow
    simp at hrow
  rw [hs0] at hrow
  exact ⟨hs0, of_decide_eq_true (List.all_eq_true.mp wrappedRows_zero_card.2 _ hrow), hrow⟩

/-- Baseline, and grouped bounds for the four nonempty prefixes of the row. -/
private def checkedOverlap (h : ℕ) (p : Pattern) : ℕ :=
  let m := p.largest
  let u := p.second
  let v := p.third
  let r := p.tail
  let a := modThreeDefect m
  let b := modThreeDefect u
  let c := modThreeDefect v
  let base := baselineBound h m + baselineBound h u + baselineBound h v + r
  let one := groupedBound h 22 m a (u + v + r) (u ^ 2 + v ^ 2 + r)
  let two := groupedBound h 22 (m + u) (a + b) (v + r) (v ^ 2 + r)
  let three := groupedBound h 22 (m + u + v) (a + b + c) r r
  let all := groupedBound h 22 (m + u + v + r) (a + b + c + r) 0 0
  min base (min one (min two (min three all)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem overlap_rows_check :
    ((wrappedRows 0).all fun p =>
      (List.range' 4 78).all fun h => decide (checkedOverlap h p ≤ 36 * h + 442)) = true := by
  decide +kernel

private theorem checkedOverlap_le {h : ℕ} {p : Pattern} (hp : p ∈ wrappedRows 0)
    (hlo : 4 ≤ h) (hhi : h ≤ 81) :
    checkedOverlap h p ≤ 36 * h + 442 := by
  have hh : h ∈ List.range' 4 78 := by
    apply List.mem_range'.mpr
    exact ⟨h - 4, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp overlap_rows_check _ hp) _ hh)

private theorem baseline_one {h : ℕ} (hh : 1 ≤ h) : baselineBound h 1 = 1 := by
  simp only [baselineBound, modThreeDefect]
  have he : h - (h - 1) = 1 := by omega
  simp [he]

/-- Apply the arithmetic certificate to actual horizontal shifts and actual
fibers, with the three largest indices supplied by the caller. -/
private theorem wrapped_horizontal_of_live_budget
    {G W : Type*} [AddCommGroup G] [Module (ZMod 3) G] [DecidableEq G] [DecidableEq W]
    (D : Finset G) (C : W → Finset G) (J : Finset W) (y : W → ℕ)
    (i j k : W) (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (d : G) (hd : d ∈ D) (hd0 : d ≠ 0) (hlo : 4 ≤ D.card) (hhi : D.card ≤ 81)
    (hmarked : 22 ≤ ∑ w ∈ J, ((C w).card - shiftCount (C w) d))
    (horder : (C k).card ≤ (C j).card ∧ (C j).card ≤ (C i).card ∧ (C i).card ≤ 40)
    (hrest : ∀ w ∈ J \ {i, j, k}, (C w).card ≤ (C k).card)
    (hycap : ∀ w ∈ J, y w ≤ 40) (hspread : (C i).card ≤ (C k).card + 22)
    (hmass : (∑ w ∈ J, (C w).card) = 58 + ∑ w ∈ J, y w)
    (hbudget : (∑ w ∈ J, cap22Cost (C w).card) + (∑ w ∈ J, cap22Cost (y w)) ≤ 88) :
    (∑ w ∈ J, y w) = 0 ∧ (∑ w ∈ J, shiftTripleCount D (C w)) ≤ 36 * D.card + 442 := by
  let z (w : W) := (C w).card
  let R := J \ {i, j, k}
  let r := ∑ w ∈ R, z w
  let h := D.card
  obtain ⟨hy0, hr, hp⟩ :=
    wrapped_partition_of_live_budget J z y i j k hi hj hk hij hik hjk
      horder hrest hycap hspread hmass hbudget
  change r ≤ 1 at hr
  change (⟨z i, z j, z k, r⟩ : Pattern) ∈ wrappedRows 0 at hp
  obtain ⟨hRi, hRj, hRk⟩ : i ∉ R ∧ j ∉ R ∧ k ∉ R := by simp [R]
  have hsets :
      J = insert i (insert j (insert k R)) ∧
      J \ {i} = insert j (insert k R) ∧
      J \ {i, j} = insert k R := by
    refine ⟨?_, ?_, ?_⟩ <;> ext w <;>
      by_cases hwi : w = i <;> by_cases hwj : w = j <;> by_cases hwk : w = k <;>
      simp_all [R, Ne.symm hij, Ne.symm hik, Ne.symm hjk]
  obtain ⟨hJ, h1, h2⟩ := hsets
  have hRi' : i ∉ insert j (insert k R) := by simp [hij, hik, hRi]
  have hRj' : j ∉ insert k R := by simp [hjk, hRj]
  have on_tail (g : ℕ → ℕ) (hg0 : g 0 = 0) (hg1 : g 1 = 1) :
      (∑ w ∈ R, g (z w)) = r := by
    refine sum_congr rfl fun w hw => ?_
    have hwle : z w ≤ r := single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hw
    rcases (show z w = 0 ∨ z w = 1 by omega) with h0 | h1
    · simp [h0, hg0]
    · simp [h1, hg1]
  have hsq := on_tail (fun z => z ^ 2) (by decide) (by decide)
  have hδ := on_tail modThreeDefect (by decide) (by decide)
  have hbase := on_tail (baselineBound h) (by simp [baselineBound]) (baseline_one (by omega))
  have hscores := family_baseline D C J
  have hg₁ := grouped_fiber_overlap D C J {i} (singleton_subset_iff.mpr hi) d hd hd0 22 hmarked
  have hg₂ := grouped_fiber_overlap D C J {i, j} (by simp [insert_subset_iff, hi, hj])
    d hd hd0 22 hmarked
  have hg₃ := grouped_fiber_overlap D C J {i, j, k} (by simp [insert_subset_iff, hi, hj, hk])
    d hd hd0 22 hmarked
  have hg₄ := grouped_fiber_overlap D C J J (Subset.rfl) d hd hd0 22 hmarked
  have hoverlap : (∑ w ∈ J, shiftTripleCount D (C w)) ≤ checkedOverlap h ⟨z i, z j, z k, r⟩ := by
    simp only [checkedOverlap, le_min_iff]
    change (∑ w ∈ J, shiftTripleCount D (C w)) ≤ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hb : (∑ w ∈ J, baselineBound h (z w)) =
          baselineBound h (z i) + baselineBound h (z j) + baselineBound h (z k) + r := by
        rw [hJ, sum_insert hRi', sum_insert hRj', sum_insert hRk, hbase]
        ac_rfl
      exact hscores.trans_eq hb
    · simpa only [h1, sum_singleton, sum_insert hRj', sum_insert hRk, hsq,
        ← add_assoc, z, h, r] using hg₁
    · simpa only [h2, sum_insert (notMem_singleton.mpr hij), sum_singleton,
        sum_insert hRk, hsq, z, h, r] using hg₂
    · rw [show J \ {i, j, k} = R by rfl] at hg₃
      simpa only [sum_insert (show i ∉ ({j, k} : Finset W) by simp [hij, hik]),
        sum_insert (notMem_singleton.mpr hjk), sum_singleton, hsq, ← add_assoc, z, h, r] using hg₃
    · have hmass' : (∑ w ∈ J, z w) = z i + z j + z k + r := by
        rw [hJ, sum_insert hRi', sum_insert hRj', sum_insert hRk]
        dsimp only [r]
        ac_rfl
      have hdefect' : (∑ w ∈ J, modThreeDefect (z w)) =
          modThreeDefect (z i) + modThreeDefect (z j) + modThreeDefect (z k) + r := by
        rw [hJ, sum_insert hRi', sum_insert hRj', sum_insert hRk, hδ]
        ac_rfl
      simpa only [sdiff_self, bot_eq_empty, sum_empty, hmass', hdefect', z, h] using hg₄
  exact ⟨hy0, hoverlap.trans (checkedOverlap_le hp hlo hhi)⟩

section Ambient

set_option maxHeartbeats 1000000 in
/-- Transport the checked bound to the two edit signs. The maximum-loss member
of the minimum basis marks the inside score, and its exchange inequality
bounds each outside shift. -/
private theorem wrapped_outside_of_minimum_basis
    {n : ℕ} (L B B₀ X Y : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (iMax : Fin 4) (hf : LinearIndependent (ZMod 3) f)
    (hfL : ∀ i, f i ∈ L)
    (hmin : ∀ a ∈ L, a ∉ Submodule.span (ZMod 3) (Set.range f) →
      B.card - shiftCount B (f iMax) ≤ B.card - shiftCount B a)
    (hmark : B.card - shiftCount B (f iMax) = 22)
    (hround : ∀ a ∈ L, ∀ b, a + b ∈ B₀ ↔ b ∈ B₀)
    (hedits : (X = B \ B₀ ∧ Y = B₀ \ B) ∨ (X = B₀ \ B ∧ Y = B \ B₀))
    (hL : 28 ≤ L.card) (hx : X.card = 58 + Y.card) :
    let H := Submodule.span (ZMod 3) (Set.range f)
    let e := (coordinates H).toAddEquiv
    let x := fun w => (productFiber e X w).card
    let y := fun w => (productFiber e Y w).card
    ∀ i j k,
      i ≠ j → i ≠ k → j ≠ k →
      (x k ≤ x j ∧ x j ≤ x i ∧ x i ≤ 40) →
      (∀ w, w ∉ ({i, j, k} : Finset _) → x w ≤ x k) →
      (∀ w, y w ≤ 40) → x i ≤ x k + 22 →
      ((∑ w, cap22Cost (x w)) + (∑ w, cap22Cost (y w)) ≤ 88) →
      Y.card = 0 ∧ shiftTripleCount L X ≤ 36 * L.card + 442 ∧
        shiftTripleCount L X < 35 * L.card + 529 := by
  classical
  intro H e x y i j k hij hik hjk horder hrest hycap hspread hbudget
  let D := horizontalShifts H L
  have hfH (i : Fin 4) : f i ∈ H := Submodule.subset_span ⟨i, rfl⟩
  have hlo : 4 ≤ D.card := four_le_card_horizontalShifts H L f hf hfL hfH
  have hH : Fintype.card H = 81 := by
    have hrank : Module.finrank (ZMod 3) H = 4 :=
      (finrank_span_eq_card hf).trans (Fintype.card_fin 4)
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, hrank]
    decide
  have hhi : D.card ≤ 81 := D.card_le_univ.trans_eq hH
  let d : H := ⟨f iMax, hfH iMax⟩
  have hdn : d ≠ 0 := fun hd => hf.ne_zero iMax (congrArg Subtype.val hd)
  have hdD : d ∈ D := by
    show d ∈ horizontalShifts H L
    unfold horizontalShifts
    exact mem_filter.mpr ⟨mem_univ _, hfL iMax⟩
  have split_loss (a : Ambient n) (ha : a ∈ L) :
      B.card - shiftCount B a =
        (X.card - shiftCount X a) + (Y.card - shiftCount Y a) := by
    have he := Rounding.loss_eq_loss_sdiff_add_loss_sdiff B B₀ a (hround a ha)
    rcases hedits with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simpa only [hx, hy] using he
    · simpa only [hx, hy, add_comm] using he
  have hsum_mass : (∑ w, x w) = 58 + ∑ w, y w := by
    simpa only [x, y, ← card_eq_sum_productFibers] using hx
  have hyloss_le : Y.card - shiftCount Y d.val ≤ Y.card := Nat.sub_le _ _
  have hloss : 22 ≤ X.card - shiftCount X d.val + Y.card := by
    have h := split_loss (f iMax) (hfL iMax)
    rw [hmark] at h
    change 22 = X.card - shiftCount X d.val + (Y.card - shiftCount Y d.val) at h
    omega
  obtain ⟨hySum, _, _⟩ :=
    wrapped_partition_of_live_budget univ x y i j k (mem_univ _) (mem_univ _) (mem_univ _)
      hij hik hjk horder (fun w hw => hrest w (mem_sdiff.mp hw).2) (fun w _ => hycap w)
      hspread hsum_mass hbudget
  have hy0 : Y.card = 0 := (card_eq_sum_productFibers e Y).trans hySum
  have hx58 : X.card = 58 := by omega
  have hmarked : 22 ≤ ∑ w, ((productFiber e X w).card - shiftCount (productFiber e X w) d) := by
    rw [← horizontal_shift_loss_eq_sum H X d]
    omega
  have hinside :=
    (wrapped_horizontal_of_live_budget D (productFiber e X) univ y
      i j k (mem_univ _) (mem_univ _) (mem_univ _) hij hik hjk
      d hdD hdn hlo hhi hmarked horder (fun w hw => hrest w (mem_sdiff.mp hw).2)
      (fun w _ => hycap w) hspread hsum_mass hbudget).2
  refine ⟨hy0, ?_⟩
  by_cases hl : L.card ≤ 81
  · let Li := L.filter fun a => a ∈ H
    let Lo := L.filter fun a => a ∉ H
    have hiCard : D.card = Li.card := by
      simpa only [card_map] using congrArg Finset.card (horizontalShifts_map H L)
    have hpartition : Li.card + Lo.card = L.card := by
      simpa only [Li, Lo, sum_const, Nat.nsmul_eq_mul, Nat.mul_one] using
        (sum_filter_add_sum_filter_not L (fun a => a ∈ H) (fun _ => (1 : ℕ)))
    have hiOverlap : shiftTripleCount Li X ≤ 36 * Li.card + 442 := by
      dsimp only [Li]
      rw [horizontal_score_eq_sum H]
      change _ ≤ 36 * Li.card + 442
      rw [← hiCard]
      exact hinside
    have hoOverlap : shiftTripleCount Lo X ≤ 36 * Lo.card := by
      rw [shiftTripleCount_eq_sum_shiftCount]
      have hsum : (∑ a ∈ Lo, shiftCount X a) ≤ ∑ _ ∈ Lo, (36 : ℕ) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨haL, haH⟩ := mem_filter.mp ha
        have hlossa := hmin a haL haH
        rw [hmark, split_loss a haL, hy0, hx58] at hlossa
        omega
      simpa only [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] using hsum
    rw [shiftTripleCount_eq_sum_shiftCount, ← sum_filter_add_sum_filter_not L (fun a => a ∈ H)]
    simp only [← shiftTripleCount_eq_sum_shiftCount]
    change shiftTripleCount Li X + shiftTripleCount Lo X ≤ _ ∧
      shiftTripleCount Li X + shiftTripleCount Lo X < _
    omega
  · have hp := all_pair_overlap X L
    rw [hx58] at hp
    omega

variable {n : ℕ} (H : Submodule (ZMod 3) (Ambient n))
local notation "W" => Exists.choose (Submodule.exists_isCompl H)
local notation "e" => LinearEquiv.toAddEquiv (coordinates H)

/-- A transverse shift of loss at most twenty-two yields the needed spread
bound on the three largest occupancies, with their actual indices. -/
private theorem exists_wrapped_top_three (X : Finset (Ambient n)) (a : Ambient n)
    (ha : a ∉ H) (hlow : X.card - shiftCount X a ≤ 22)
    (hcap : ∀ w : ↥W, (productFiber e X w).card ≤ 40) :
    let z := fun w => (productFiber e X w).card
    ∃ i j k,
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (z k ≤ z j ∧ z j ≤ z i ∧ z i ≤ 40) ∧
      (∀ w, w ∉ ({i, j, k} : Finset _) → z w ≤ z k) ∧ z i ≤ z k + 22 := by
  classical
  intro z
  let d : ↥W := ((e) a).2
  have hd : d ≠ 0 := fun h =>
    ha ((Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero H W
      (Submodule.exists_isCompl H).choose_spec).mp h)
  obtain ⟨i, _, hi⟩ := exists_max_image univ z univ_nonempty
  have hp : d + i ≠ i := by simpa using hd
  have hm : -d + i ≠ i := by simpa using hd
  have hpm : d + i ≠ -d + i := by
    intro he
    have hde := add_right_cancel he
    have hthree : (3 : ℕ) • d = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod 3), show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_smul]
    rw [three_nsmul] at hthree
    have htwo : d + d = 0 := by nth_rw 1 [hde]; exact neg_add_cancel d
    apply hd
    simpa [← add_assoc, htwo] using hthree
  let J := (univ : Finset ↥W).erase i
  have hpJ : d + i ∈ J := mem_erase.mpr ⟨hp, mem_univ _⟩
  have hmJ : -d + i ∈ J := mem_erase.mpr ⟨hm, mem_univ _⟩
  obtain ⟨j, hj, hjMax⟩ := exists_max_image J z ⟨_, hpJ⟩
  let K := J.erase j
  have hK : d + i ∈ K ∨ -d + i ∈ K := by
    by_cases h : d + i = j
    · exact Or.inr (mem_erase.mpr ⟨fun he => hpm (h.trans he.symm), hmJ⟩)
    · exact Or.inl (mem_erase.mpr ⟨h, hpJ⟩)
  have hne : K.Nonempty := hK.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  obtain ⟨k, hk, hkMax⟩ := exists_max_image K z hne
  have hki := (mem_erase.mp (mem_of_mem_erase hk)).1
  have hji := (mem_erase.mp hj).1
  have hkj := (mem_erase.mp hk).1
  have hdrop := QuotientLoss.card_fiber_drop (H := H) X a i
  have hdropNeg : z i - z (-d + i) ≤ X.card - shiftCount X a := by
    simpa only [z, d, map_neg, Prod.snd_neg, shiftCount_neg] using QuotientLoss.card_fiber_drop (H := H) X (-a) i
  refine ⟨i, j, k, hji.symm, hki.symm, hkj.symm,
    ⟨hjMax _ (mem_of_mem_erase hk), hi _ (mem_univ _), hcap i⟩, ?_, ?_⟩
  · intro w hw
    simp only [mem_insert, mem_singleton, not_or] at hw
    exact hkMax _ (mem_erase.mpr ⟨hw.2.1, mem_erase.mpr ⟨hw.1, mem_univ _⟩⟩)
  · change z i - z (d + i) ≤ _ at hdrop
    rcases hK with hpK | hmK
    · have := hkMax _ hpK
      omega
    · have := hkMax _ hmK
      omega

set_option maxHeartbeats 1000000 in
/-- The wrapped transverse branch, with the appropriate marked indices
obtained from a witnessed outside low-loss shift. -/
theorem wrapped_transverse_of_live_rounding
    {n : ℕ} (L B B₀ X Y : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (iMax : Fin 4) (hf : LinearIndependent (ZMod 3) f)
    (hfL : ∀ i, f i ∈ L)
    (hmin : ∀ a ∈ L, a ∉ Submodule.span (ZMod 3) (Set.range f) →
      B.card - shiftCount B (f iMax) ≤ B.card - shiftCount B a)
    (hmark : B.card - shiftCount B (f iMax) = 22)
    (hround : ∀ a ∈ L, ∀ b, a + b ∈ B₀ ↔ b ∈ B₀)
    (hedits : (X = B \ B₀ ∧ Y = B₀ \ B) ∨ (X = B₀ \ B ∧ Y = B \ B₀))
    (hL : 28 ≤ L.card) (hx : X.card = 58 + Y.card)
    (a : Ambient n) (haL : a ∈ L) (haH : a ∉ Submodule.span (ZMod 3) (Set.range f))
    (halow : B.card - shiftCount B a ≤ 22) :
    let H := Submodule.span (ZMod 3) (Set.range f)
    let coord := (coordinates H).toAddEquiv
    let x := fun w => (productFiber coord X w).card
    let y := fun w => (productFiber coord Y w).card
    (∀ w, x w ≤ 40 ∧ y w ≤ 40) →
    ((∑ w, cap22Cost (x w)) + (∑ w, cap22Cost (y w)) ≤ 88) →
    Y.card = 0 ∧ shiftTripleCount L X ≤ 36 * L.card + 442 ∧
        shiftTripleCount L X < 35 * L.card + 529 := by
  classical
  intro H coord x y hcap hbudget
  have halowX : X.card - shiftCount X a ≤ 22 := by
    have he := Rounding.loss_eq_loss_sdiff_add_loss_sdiff B B₀ a (hround a haL)
    rcases hedits with ⟨hX, _⟩ | ⟨hX, _⟩ <;> rw [hX] <;> omega
  obtain ⟨i, j, k, hij, hik, hjk, horder, hrest, hspread⟩ :=
    exists_wrapped_top_three H X a haH halowX (fun w => (hcap w).1)
  exact wrapped_outside_of_minimum_basis L B B₀ X Y f iMax hf hfL hmin hmark hround hedits
    hL hx i j k hij hik hjk horder hrest (fun w => (hcap w).2) hspread hbudget

end Ambient

private theorem cap22Cost_le_cappedProfile (i : Fin 41) :
    cap22Cost i.val ≤ cappedProfile i.val := by
  revert i
  decide +kernel

private theorem cap21_tail_cost {W : Type*} (J : Finset W) (z : W → ℕ) {cap : ℕ}
    (hcap : ∀ w ∈ J, z w ≤ cap) (h40 : cap ≤ 40) :
    chargeRate (min cap (∑ w ∈ J, z w)) * (∑ w ∈ J, z w) ≤
      ∑ w ∈ J, cappedProfile (z w) :=
  (tail_cost J z hcap h40).trans
    (sum_le_sum fun w hw => cap22Cost_le_cappedProfile ⟨z w, (hcap w hw).trans_lt (by omega)⟩)

private def cap21MarkedCost (y m u v : ℕ) : ℕ :=
  let r := 58 + y - (m + u + v)
  cappedProfile m + cappedProfile u + cappedProfile v +
    chargeRate (min v r) * r + chargeRate (min 40 y) * y

private def cap21MarkedRow (y m : ℕ) : Bool :=
  let lower := m - 22
  (List.range (m + 1 - lower)).all fun i =>
    let u := lower + i
    (List.range (min u (58 + y - m - u) + 1 - lower)).all fun j =>
      let v := lower + j
      decide (85 ≤ cap21MarkedCost y m u v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem cap21_marked_check (y : Fin 14) (m : Fin 41) :
    cap21MarkedRow y.val m.val = true := by
  revert y m
  decide +kernel

private theorem cap21_marked_certificate {y m u v : ℕ} (hy : y ≤ 13)
    (hm : m ≤ 40) (hu : u ≤ m) (hv : v ≤ u)
    (hspread : m ≤ v + 22) (hmass : m + u + v ≤ 58 + y) :
    85 ≤ cap21MarkedCost y m u v := by
  have h := cap21_marked_check ⟨y, by omega⟩ ⟨m, by omega⟩
  simp only [cap21MarkedRow] at h
  have hu' := List.all_eq_true.mp h (u - (m - 22)) (List.mem_range.mpr (by omega))
  rw [show m - 22 + (u - (m - 22)) = u by omega] at hu'
  have hv' := List.all_eq_true.mp hu' (v - (m - 22)) (List.mem_range.mpr (by omega))
  rw [show m - 22 + (v - (m - 22)) = v by omega] at hv'
  exact of_decide_eq_true hv'

/-- Under the cap-21 budget, the top three occupancies forced by any
transverse low shift make the wrapped configuration impossible. -/
theorem cap21_wrapped_no_transverse {n : ℕ} {H : Submodule F (Ambient n)}
    (X Y : Finset (Ambient n)) (a : Ambient n)
    (hwrap : X.card = 58 + Y.card) (hedit : X.card + Y.card ≤ 84)
    (hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
      (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
    (hcost : (∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv X w).card) +
      (∑ w, cappedProfile (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 84)
    (hlow : X.card - shiftCount X a ≤ 22) : a ∈ H := by
  let e := (coordinates H).toAddEquiv
  let x := fun w => (productFiber e X w).card
  let y := fun w => (productFiber e Y w).card
  change (∑ w, cappedProfile (x w)) + (∑ w, cappedProfile (y w)) ≤ 84 at hcost
  by_contra ha
  obtain ⟨i, j, k, hij, hik, hjk, horder, hrest, hspread⟩ :=
    exists_wrapped_top_three H X a ha hlow (fun w => (hcap w).1)
  change x k ≤ x j ∧ x j ≤ x i ∧ x i ≤ 40 at horder
  change x i ≤ x k + 22 at hspread
  let T : Finset _ := {i, j, k}
  let R := univ \ T
  have split (g : _ → ℕ) :
      (∑ w ∈ R, g w) + (g i + g j + g k) = ∑ w, g w := by
    simpa [R, T, hij, hik, hjk, add_assoc, sum_insert] using
      (sum_sdiff (subset_univ T) (f := g))
  have hmass : (∑ w, x w) = 58 + ∑ w, y w := by
    simpa only [x, y, ← card_eq_sum_productFibers] using hwrap
  let r := ∑ w ∈ R, x w
  let s := ∑ w, y w
  have hs : s = Y.card := (card_eq_sum_productFibers e Y).symm
  have hr : r + (x i + x j + x k) = 58 + s := (split x).trans hmass
  have htail := cap21_tail_cost R x (cap := x k)
    (fun w hw => hrest w (mem_sdiff.mp hw).2) (by omega)
  change chargeRate (min (x k) r) * r ≤ _ at htail
  have hy := cap21_tail_cost univ y (cap := 40) (fun w _ => (hcap w).2) (by decide)
  change chargeRate (min 40 s) * s ≤ _ at hy
  have h := cap21_marked_certificate (y := s) (m := x i) (u := x j) (v := x k)
    (by omega) horder.2.2 horder.2.1 horder.1 hspread (by omega)
  unfold cap21MarkedCost at h
  dsimp only at h
  rw [show 58 + s - (x i + x j + x k) = r by omega] at h
  have hsplit := split (fun w => cappedProfile (x w))
  omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
