/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rank bounds for low-weight ternary shifts and horizontal fiber overlap. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyThree
import Mathlib.FieldTheory.Finiteness

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues

open Finset Module Submodule TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open WrappedFibers
open scoped BigOperators

attribute [local instance] CappedAxes.submoduleFintype

section Exchange

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Independence is preserved by replacement outside the span of the unchanged indices. -/
private theorem independent_update_of_notMem_span_omitting [DecidableEq ι]
    {f : ι → V} (i : ι) (hf : LinearIndepOn K f ({i}ᶜ : Set ι)) {u : V}
    (hu : u ∉ span K (f '' ({i}ᶜ : Set ι))) :
    LinearIndependent K (Function.update f i u) := by
  let s : Set ι := {i}ᶜ
  let g := Function.update f i u
  have hEq : Set.EqOn f g s := fun _ hj => (Function.update_of_ne hj u f).symm
  have hrest : LinearIndepOn K g s := hf.congr hEq
  have hnew : g i ∉ span K (g '' s) := by
    rw [← hEq.image_eq]
    simpa [g] using hu
  have hall : insert i s = Set.univ := by
    ext j
    simp [s, em (j = i)]
  exact linearIndepOn_univ_iff.mp (hall ▸ hrest.insert hnew)

private theorem weight_le_of_independent_update [Fintype ι] [DecidableEq ι]
    (L : Finset V) (weight : V → ℕ) {f : ι → V} (i : ι)
    (hfL : ∀ j ≠ i, f j ∈ L)
    (hmin : ∀ g : ι → V, (∀ i, g i ∈ L) → LinearIndependent K g →
      (∑ i, weight (f i)) ≤ ∑ i, weight (g i))
    {u : V} (huL : u ∈ L) (hupdate : LinearIndependent K (Function.update f i u)) :
    weight (f i) ≤ weight u := by
  let g := Function.update f i u
  have hgL (j : ι) : g j ∈ L := by
    by_cases hj : j = i
    · simpa [g, hj] using huL
    · simpa [g, Function.update_of_ne hj] using hfL j hj
  have hle := hmin g hgL hupdate
  have hsum : (∑ j ∈ Finset.univ.erase i, weight (f j)) =
      ∑ j ∈ Finset.univ.erase i, weight (g j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show g j = f j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => weight (g j)) (Finset.mem_univ i), ← hsum] at hle
  simpa [g] using hle

/-- If the retained indices are admissible and independent, and the original
total weight bounds every admissible independent total from below, then an
admissible replacement outside the retained span cannot be lighter. -/
theorem weight_le_of_notMem_span_omitting [Fintype ι]
    (L : Finset V) (weight : V → ℕ) {f : ι → V} (i : ι)
    (hfL : ∀ j ≠ i, f j ∈ L) (hf : LinearIndepOn K f ({i}ᶜ : Set ι))
    (hmin : ∀ g : ι → V, (∀ i, g i ∈ L) → LinearIndependent K g →
      (∑ i, weight (f i)) ≤ ∑ i, weight (g i))
    {u : V} (huL : u ∈ L) (hu : u ∉ span K (f '' ({i}ᶜ : Set ι))) :
    weight (f i) ≤ weight u := by
  classical
  exact weight_le_of_independent_update L weight i hfL hmin huL
    (independent_update_of_notMem_span_omitting i hf hu)

/-- Below a threshold reached by some selected vector, every candidate
belongs to the span of the selected vectors below the threshold. -/
private theorem mem_span_below_weight [Fintype ι]
    (L : Finset V) (weight : V → ℕ) {f : ι → V}
    (hfL : ∀ i, f i ∈ L) (hf : LinearIndependent K f)
    (hmin : ∀ g : ι → V, (∀ i, g i ∈ L) → LinearIndependent K g →
      (∑ i, weight (f i)) ≤ ∑ i, weight (g i))
    {v : ℕ} (hheavy : ∃ i, v ≤ weight (f i))
    {u : V} (huL : u ∈ L) (huv : weight u < v) :
    u ∈ span K (f '' {i | weight (f i) < v}) := by
  by_cases hspan : u ∈ span K (Set.range f)
  · let coefficients := hf.repr ⟨u, hspan⟩
    by_contra hlow
    have hsupport : ¬ (↑coefficients.support : Set ι) ⊆ {i | weight (f i) < v} := by
      intro h
      exact hlow ((Finsupp.mem_span_image_iff_linearCombination K).2
        ⟨coefficients, (Finsupp.mem_supported K coefficients).2 h, hf.linearCombination_repr _⟩)
    obtain ⟨i, hi, hiHeavy⟩ := Set.not_subset.mp hsupport
    have homitted : u ∉ span K (f '' {j | j ≠ i}) := by
      intro hu
      obtain ⟨other, hother, hrepr⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hu
      have heq : coefficients = other := hf.repr_eq hrepr
      have hzero : other i = 0 := (Finsupp.mem_supported' K other).1 hother i (by simp)
      exact (Finsupp.mem_support_iff.1 hi) (heq ▸ hzero)
    have hw := weight_le_of_notMem_span_omitting L weight i (fun j _ => hfL j)
      (hf.linearIndepOn _) hmin huL homitted
    exact (Nat.not_lt.mpr (Nat.le_of_not_lt hiHeavy)) (hw.trans_lt huv)
  · classical
    obtain ⟨i, hi⟩ := hheavy
    have hupdate := WeightedBasis.linearIndependent_update_of_notMem_span hf i hspan
    have hw := weight_le_of_independent_update L weight i (fun j _ => hfL j) hmin huL hupdate
    exact (hi.not_gt (hw.trans_lt huv)).elim

/-- A pointwise submodule membership test gives a cardinality bound for a
filtered finite set, even in an infinite ambient space. -/
private theorem card_filter_le_natCard_submodule (L : Finset V) (p : V → Prop) [DecidablePred p]
    (H : Submodule K V) [Finite H] (h : ∀ x ∈ L, p x → x ∈ H) :
    (L.filter p).card ≤ Nat.card H := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let embed : ↥(L.filter p) → H :=
    fun x => ⟨x.1, h x.1 (Finset.mem_filter.mp x.2).1 (Finset.mem_filter.mp x.2).2⟩
  have hinj : Function.Injective embed := fun x y hxy => Subtype.ext (congrArg (fun z : H => (z : V)) hxy)
  simpa only [Fintype.card_coe, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective embed hinj

end Exchange

section Count

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- An independent family restricted to a finite set of indices has one
coordinate for every retained index. -/
private theorem natCard_span_image [Finite K] (s : Finset ι) {f : ι → V}
    (hf : LinearIndependent K f) :
    Nat.card (span K (f '' (s : Set ι))) = Nat.card K ^ s.card := by
  classical
  rw [Set.image_eq_range]
  let b := Module.Basis.span (hf.comp (fun i : s => i.1) Subtype.val_injective)
  calc
    _ = Nat.card (s → K) := Nat.card_congr b.equivFun.toEquiv
    _ = _ := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe]

/-- Every selected index below the threshold costs at least
`c - v + 1` in the total deficit from the cap `c`. -/
private theorem card_below_weight_le_min {ι : Type*} [Fintype ι]
    (w : ι → ℕ) {v c P : ℕ} {iMax : ι}
    (hcap : ∀ i, w i ≤ c) (hheavy : v ≤ w iMax) (hP : P ≤ ∑ i, w i) :
    (Finset.univ.filter fun i => w i < v).card ≤
      min (Fintype.card ι - 1) ((Fintype.card ι * c - P) / (c - v + 1)) := by
  classical
  let low := Finset.univ.filter fun i => w i < v
  apply le_min
  · have hsub : low ⊆ Finset.univ.erase iMax := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      rintro rfl
      exact (Nat.not_lt.mpr hheavy) (Finset.mem_filter.mp hi).2
    simpa [low] using Finset.card_le_card hsub
  · apply (Nat.le_div_iff_mul_le (by omega)).2
    have hvc : v ≤ c := hheavy.trans (hcap iMax)
    calc
      low.card * (c - v + 1) = ∑ _i ∈ low, (c - v + 1) := by simp
      _ ≤ ∑ i ∈ low, (c - w i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        omega
      _ ≤ ∑ i, (c - w i) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = Fintype.card ι * c - ∑ i, w i := by
        rw [Finset.sum_tsub_distrib _ (fun i _ => hcap i)]
        simp
      _ ≤ Fintype.card ι * c - P := Nat.sub_le_sub_left hP _

/-- Count the low-weight candidates by the span of the low-weight members
of a minimum-total-weight independent family. The parameter `P` may be
the exact total or any verified lower bound. -/
private theorem card_below_weight_le_pow [Finite K] [Fintype ι]
    (L : Finset V) (weight : V → ℕ) {f : ι → V}
    (hfL : ∀ i, f i ∈ L) (hf : LinearIndependent K f)
    (hmin : ∀ g : ι → V, (∀ i, g i ∈ L) → LinearIndependent K g →
      (∑ i, weight (f i)) ≤ ∑ i, weight (g i))
    {v c P : ℕ} {iMax : ι} (hcap : ∀ i, weight (f i) ≤ c)
    (hheavy : v ≤ weight (f iMax)) (hP : P ≤ ∑ i, weight (f i)) :
    (L.filter fun u => weight u < v).card ≤
      Nat.card K ^ min (Fintype.card ι - 1) ((Fintype.card ι * c - P) / (c - v + 1)) := by
  classical
  let low : Finset ι := Finset.univ.filter fun i => weight (f i) < v
  have hset : {i | weight (f i) < v} = (low : Set ι) := by ext i; simp [low]
  let H := span K (f '' (low : Set ι))
  have hcard : Nat.card H = Nat.card K ^ low.card := natCard_span_image low hf
  have : Finite H := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ Nat.card_pos.ne')
  have hcount := card_filter_le_natCard_submodule L (fun u => weight u < v) H
    (fun u hu huv => by
      change u ∈ span K (f '' (low : Set ι))
      rw [← hset]
      exact mem_span_below_weight L weight hfL hf hmin ⟨iMax, hheavy⟩ hu huv)
  rw [hcard] at hcount
  exact hcount.trans (Nat.pow_le_pow_right Nat.card_pos
    (card_below_weight_le_min (fun i => weight (f i)) hcap hheavy hP))

/-- Ternary version with the cap equal to the maximum selected weight. -/
private theorem ternary_card_below_weight_le {G : Type*} [AddCommGroup G] [Module (ZMod 3) G]
    {k : ℕ} (L : Finset G) (weight : G → ℕ) {f : Fin k → G}
    (hfL : ∀ i, f i ∈ L) (hf : LinearIndependent (ZMod 3) f)
    (hmin : ∀ g : Fin k → G, (∀ i, g i ∈ L) → LinearIndependent (ZMod 3) g →
      (∑ i, weight (f i)) ≤ ∑ i, weight (g i))
    {v P c : ℕ} {iMax : Fin k} (hcap : ∀ i, weight (f i) ≤ c)
    (hc : weight (f iMax) = c) (hvc : v ≤ c) (hP : P ≤ ∑ i, weight (f i)) :
    (L.filter fun u => weight u < v).card ≤ 3 ^ min (k - 1) ((k * c - P) / (c - v + 1)) := by
  simpa [Nat.card_eq_fintype_card, ZMod.card] using
    card_below_weight_le_pow L weight hfL hf hmin hcap (hc ▸ hvc) hP

end Count

/-- The excess above a baseline, clipped at a finite cap, counts its levels. -/
private theorem sum_levels_eq {α : Type*} (D : Finset α) (w : α → ℕ) (b k : ℕ) :
    (∑ j ∈ range k, (D.filter fun a => b + j + 1 ≤ w a).card) =
      ∑ a ∈ D, min k (w a - b) := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    split <;> omega

/-- The loss of the nonzero shifts pays the modular baseline and the excess
levels. A bound on every low-weight filter supplies a lower bound on those levels. -/
private theorem aggregate_rank_loss {G : Type*} [Zero G] [DecidableEq G]
    (D : Finset G) (w loss : G → ℕ) (δ m c P : ℕ)
    (hzero : w 0 = 0)
    (hbase : ∀ a ∈ D, a ≠ 0 → δ ≤ loss a)
    (hrest : ∀ a ∈ D, w a ≤ loss a + m)
    (hcut : ∀ v, v ≤ c →
      (D.filter fun a => w a < v).card ≤ 3 ^ min 3 ((4 * c - P) / (c - v + 1))) :
    (D.card - 1) * δ +
      (∑ j ∈ range (c - (m + δ)),
        (D.card - 3 ^ min 3 ((4 * c - P) / (c - (m + δ + j + 1) + 1)))) ≤
      ∑ a ∈ D, loss a := by
  let b := m + δ
  let k := c - b
  have hlevels :
      (∑ j ∈ range k, (D.card - 3 ^ min 3 ((4 * c - P) / (c - (b+j+1) + 1)))) ≤
      ∑ a ∈ D, min k (w a - b) := by
    rw [← sum_levels_eq]
    apply sum_le_sum
    intro j hj
    have hv : b + j + 1 ≤ c := by have := mem_range.mp hj; dsimp [k] at this; omega
    have hc := hcut _ hv
    have hs := card_filter_add_card_filter_not (s := D) (fun a => w a < b+j+1)
    simp only [not_lt] at hs
    omega
  have hcount : (D.card - 1) * δ ≤ ∑ a ∈ D, (if a = 0 then 0 else δ) := by
    calc
      _ ≤ (D.erase 0).card * δ := Nat.mul_le_mul_right _ pred_card_le_card_erase
      _ = ∑ a ∈ D.erase 0, δ := by simp
      _ = _ := by
        rw [show D.erase 0 = D.filter (fun a => a ≠ 0) by ext a; simp [and_comm], sum_filter]
        apply sum_congr rfl
        intro a _
        by_cases hz : a = 0 <;> simp [hz]
  have hsum : (∑ a ∈ D, (if a = 0 then 0 else δ)) +
      (∑ a ∈ D, min k (w a - b)) ≤ ∑ a ∈ D, loss a := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    by_cases hz : a = 0
    · subst a
      simp [hzero]
    · have hb := hbase a ha hz
      have hr := hrest a ha
      simp only [ite_eq_right hz]
      dsimp [b]
      omega
  exact (Nat.add_le_add hcount hlevels).trans hsum

/-- The summed rank deficit at thresholds strictly above the baseline and
complement mass. -/
private def rankExtra (h c P δ m : ℕ) : ℕ :=
  ∑ j ∈ range (c - (m + δ)),
    (h - 3 ^ min 3 ((4 * c - P) / (c - (m + δ + j + 1) + 1)))

def rankGroupedBound (h c P mass δ m squares : ℕ) : ℕ :=
  h * mass - (h - 1) * δ - rankExtra h c P δ m + squares

/-- The geometric overlap estimate applies to an arbitrary family of fibers.
Disjoint index sets for positive and negative edits may be combined in this
family, so the same weight and minimum basis pay for both signs. -/
private theorem grouped_rank_fiber_overlap
    {G W : Type*} [AddCommGroup G] [Module (ZMod 3) G] [DecidableEq G] [DecidableEq W]
    (D : Finset G) (C : W → Finset G) (J I : Finset W) (hI : I ⊆ J)
    (weight : G → ℕ) (c P : ℕ) (hzero : weight 0 = 0)
    (hw : ∀ a ∈ D, weight a ≤ ∑ w ∈ J, ((C w).card - shiftCount (C w) a))
    (hcut : ∀ v, v ≤ c →
      (D.filter fun a => weight a < v).card ≤ 3 ^ min 3 ((4 * c - P) / (c - v + 1))) :
    (∑ w ∈ J, shiftTripleCount D (C w)) ≤
      rankGroupedBound D.card c P (∑ w ∈ I, (C w).card)
        (∑ w ∈ I, modThreeDefect (C w).card)
        (∑ w ∈ J \ I, (C w).card) (∑ w ∈ J \ I, (C w).card ^ 2) := by
  let δ := ∑ w ∈ I, modThreeDefect (C w).card
  let m := ∑ w ∈ J \ I, (C w).card
  let loss (a : G) := ∑ w ∈ I, ((C w).card - shiftCount (C w) a)
  have hbase : ∀ a ∈ D, a ≠ 0 → δ ≤ loss a :=
    fun _ _ ha => sum_le_sum fun _ _ => nonzero_fiber_loss _ ha
  have hrest : ∀ a ∈ D, weight a ≤ loss a + m := by
    intro a ha
    have hs := hw a ha
    have hsplit := sum_sdiff hI (f := fun w => (C w).card - shiftCount (C w) a)
    have hle : (∑ w ∈ J \ I, ((C w).card - shiftCount (C w) a)) ≤ m :=
      sum_le_sum fun _ _ => Nat.sub_le _ _
    change _ ≤ loss a + m
    change _ + loss a = _ at hsplit
    omega
  have hagg := aggregate_rank_loss D weight loss δ m c P hzero hbase hrest hcut
  change (D.card - 1) * δ + rankExtra D.card c P δ m ≤ _ at hagg
  have hinside := sum_losses_add_overlap D C I
  change (∑ a ∈ D, loss a) + _ = _ at hinside
  have houtside : (∑ w ∈ J \ I, shiftTripleCount D (C w)) ≤ ∑ w ∈ J \ I, (C w).card ^ 2 :=
    sum_le_sum fun w _ => all_pair_overlap (C w) D
  rw [← sum_sdiff hI (f := fun w => shiftTripleCount D (C w))]
  change _ ≤ D.card * (∑ w ∈ I, (C w).card) -
    (D.card - 1) * δ - rankExtra D.card c P δ m + _
  omega

/-- Restrict the ambient minimum-basis rank count to the actual horizontal shifts. -/
private theorem live_horizontal_cutoff {n : ℕ} (L : Finset (Ambient n)) (weight : Ambient n → ℕ)
    (f : Fin 4 → Ambient n) (iMax : Fin 4)
    (hfL : ∀ i, f i ∈ L) (hf : LinearIndependent F f)
    (hmin : ∀ g : Fin 4 → Ambient n, (∀ i, g i ∈ L) → LinearIndependent F g →
      (∑ i, weight (f i)) ≤ ∑ i, weight (g i))
    (hcap : ∀ i, weight (f i) ≤ weight (f iMax))
    (P : ℕ) (hP : P ≤ ∑ i, weight (f i)) :
    let H := Submodule.span F (Set.range f)
    let D := horizontalShifts H L
    let c := weight (f iMax)
    ∀ v, v ≤ c →
      (D.filter fun a : H => weight (a : Ambient n) < v).card ≤
        3 ^ min 3 ((4 * c - P) / (c - v + 1)) := by
  classical
  intro H D c v hv
  have hinj : Function.Injective (fun a : H => (a : Ambient n)) := Subtype.val_injective
  let emb : H ↪ Ambient n := ⟨_, hinj⟩
  have hsub : (D.filter fun a : H => weight (a : Ambient n) < v).map emb ⊆
      L.filter fun a => weight a < v := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
    obtain ⟨haD, haw⟩ := mem_filter.mp ha
    have hmem : (a : Ambient n) ∈ L := (mem_filter.mp haD).2
    exact mem_filter.mpr ⟨hmem, haw⟩
  have hcard := card_le_card hsub
  rw [card_map] at hcard
  exact hcard.trans (ternary_card_below_weight_le L weight hfL hf hmin hcap rfl hv hP)

/-- With both edit signs indexed together, a selected set of horizontal fibers
pays the rank loss against the original ambient weight. -/
theorem live_horizontal_rank_overlap {n : ℕ} (L B X Y : Finset (Ambient n))
    (f : Fin 4 → Ambient n) (iMax : Fin 4)
    (hfL : ∀ i, f i ∈ L) (hf : LinearIndependent F f)
    (hmin : ∀ g : Fin 4 → Ambient n, (∀ i, g i ∈ L) → LinearIndependent F g →
      (∑ i, (B.card - shiftCount B (f i))) ≤ ∑ i, (B.card - shiftCount B (g i)))
    (hcap : ∀ i, B.card - shiftCount B (f i) ≤ B.card - shiftCount B (f iMax))
    (P : ℕ) (hP : P ≤ ∑ i, (B.card - shiftCount B (f i)))
    (hsplit : ∀ a ∈ L, a ∈ Submodule.span F (Set.range f) →
      B.card - shiftCount B a ≤
      (X.card - shiftCount X a) + (Y.card - shiftCount Y a)) :
    let H := Submodule.span F (Set.range f)
    let D := horizontalShifts H L
    let c := B.card - shiftCount B (f iMax)
    let W := Exists.choose (Submodule.exists_isCompl H)
    let e := (coordinates H).toAddEquiv
    let C : Sum ↥W ↥W → Finset H := Sum.elim (productFiber e X) (productFiber e Y)
    ∀ I : Finset (Sum ↥W ↥W),
      (by classical exact shiftTripleCount (L.filter fun a => a ∈ H) X) +
        (by classical exact shiftTripleCount (L.filter fun a => a ∈ H) Y) ≤
      rankGroupedBound D.card c P (∑ w ∈ I, (C w).card)
        (∑ w ∈ I, modThreeDefect (C w).card)
        (∑ w ∈ univ \ I, (C w).card)
        (∑ w ∈ univ \ I, (C w).card ^ 2) := by
  classical
  intro H D c W e C I
  let weight (a : H) := B.card - shiftCount B (a : Ambient n)
  have hzero : weight 0 = 0 := by simp [weight, shiftCount_zero]
  have hw : ∀ a ∈ D, weight a ≤ ∑ w, ((C w).card - shiftCount (C w) a) := by
    intro a ha
    have hmem : (a : Ambient n) ∈ L := (mem_filter.mp ha).2
    have h := hsplit _ hmem a.property
    rw [horizontal_shift_loss_eq_sum H X a, horizontal_shift_loss_eq_sum H Y a] at h
    simp only [C, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact h
  have hcut := live_horizontal_cutoff L (fun a => B.card - shiftCount B a)
    f iMax hfL hf hmin hcap P hP
  have h := grouped_rank_fiber_overlap D C univ I (subset_univ I) weight c P hzero hw hcut
  rw [horizontal_score_eq_sum H, horizontal_score_eq_sum H]
  simpa only [C, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
