/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/CycleObstructions
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/Minimum.twoSites_minimum_eight; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/CycleObstructions.eight_le_edgeCount
   digest: Neither seven-vertex cycle support realizes the forced two-site sign profile. -/

import Mathlib.Data.List.Permutation
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum

/-! Use integer coefficients for the weights, with a single signed nonzero scale.
The finite certificates concern only the order of these coefficients. The label
equations and the two-site obstruction hold over unrestricted integer labels. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions

open Finset Equiv.Perm

/-- The multiset of normalized coefficients forced by the two occupied sites. -/
private def profile : List ℤ := [2, 2, -2, 1, -1, -1, -1]

/-- Successor coordinates for the seven-cycle and the triangle with a square. -/
private def next (split : Bool) : Fin 7 → Fin 7 :=
  if split then ![1, 2, 0, 4, 5, 6, 3] else ![1, 2, 3, 4, 5, 6, 0]

/-- Predecessor coordinates for the same two supports. -/
private def prev (split : Bool) : Fin 7 → Fin 7 :=
  if split then ![2, 0, 1, 6, 3, 4, 5] else ![6, 0, 1, 2, 3, 4, 5]

private def triangle (i : Fin 3) : Fin 7 := i.castLE (by decide)

private def square (j : Fin 4) : Fin 7 := j.natAdd 3

private def walk : Fin 7 → Fin 7 := ![0, 2, 4, 6, 1, 3, 5]

private theorem walk_injective : Function.Injective walk := by decide +kernel

-- The weights on the intermediate vertices along the walk telescope.
private def offsets (r : Fin 7 → ℤ) : Fin 7 → ℤ :=
  let a := r 1
  let b := a + r 3
  let c := b + r 5
  let d := c + r 0
  let e := d + r 2
  ![0, a, b, c, d, e, e + r 4]

private def coefficients (xs : List ℤ) (i : Fin 7) : ℤ := xs[i.val]?.getD 0

private theorem coefficients_ofFn (r : Fin 7 → ℤ) : coefficients (List.ofFn r) = r := by
  funext i
  fin_cases i <;> rfl

-- Each cyclic ordering has a repeated prefix sum in step-two order.
private theorem repeated_offset :
    profile.permutations'.all (fun xs =>
      !(decide (List.ofFn (offsets (coefficients xs))).Nodup)) = true := by
  decide +kernel

private theorem seven_cycle_false (f r : Fin 7 → ℤ) (d : ℤ)
    (hperm : (List.ofFn r).Perm profile) (hinj : Function.Injective f)
    (hw : ∀ i, f (prev false i) - f (next false i) = d * r i) : False := by
  have hno := List.all_eq_true.mp repeated_offset _
    (List.mem_permutations'.mpr hperm)
  rw [coefficients_ofFn] at hno
  have hoff (i : Fin 7) : f (walk i) = f 0 - d * offsets r i := by
    have h1 := hw 1
    have h3 := hw 3
    have h5 := hw 5
    have h0 := hw 0
    have h2 := hw 2
    have h4 := hw 4
    simp [next, prev] at h1 h3 h5 h0 h2 h4
    fin_cases i <;>
      simp [walk, offsets, mul_add] <;> omega
  have hi : Function.Injective (offsets r) := by
    intro i j hij
    apply walk_injective
    apply hinj
    rw [hoff, hoff, hij]
  rw [decide_eq_true (List.nodup_ofFn.mpr hi)] at hno
  contradiction

private def squarePattern (r : Fin 7 → ℤ) : Prop :=
  ∃ (i : Fin 3) (j : Fin 4), r (triangle i) = 2 ∧ r (square j) = 2 ∧
    r (square (j + 2)) = -2 ∧ |r (square (j + 1))| = 1

private instance (r : Fin 7 → ℤ) : Decidable (squarePattern r) :=
  inferInstanceAs (Decidable (∃ (i : Fin 3) (j : Fin 4),
    r (triangle i) = 2 ∧ r (square j) = 2 ∧ r (square (j + 2)) = -2 ∧
      |r (square (j + 1))| = 1))

-- The triangle weights sum to zero, and opposite square weights cancel.
private theorem triangle_square_pattern :
    profile.permutations'.all (fun xs =>
      let r := coefficients xs
      decide ((r 0 + r 1 + r 2 = 0 ∧ r 3 + r 5 = 0 ∧ r 4 + r 6 = 0) →
        squarePattern r)) = true := by
  decide +kernel

private theorem count_ofFn (r : Fin 7 → ℤ) (c : ℤ) :
    (univ.filter (fun i => r i = c)).card = (List.ofFn r).count c := by
  rw [← List.toFinset_finRange 7, (List.nodup_finRange 7).card_eq_countP,
    List.ofFn_eq_map, List.count, List.countP_map]
  congr 1

private theorem profile_count (r : Fin 7 → ℤ) (c : ℤ)
    (hperm : (List.ofFn r).Perm profile) :
    (univ.filter (fun i => r i = c)).card = profile.count c := by
  rw [count_ofFn, hperm.count_eq c]

private theorem triangle_square_false (f r : Fin 7 → ℤ) (d : ℤ) (hd : d ≠ 0)
    (hperm : (List.ofFn r).Perm profile) (hhigh : ∀ i, |d| < f i)
    (hw : ∀ i, f (prev true i) - f (next true i) = d * r i)
    (hbal : (∑ i with r i = 2, f i) = ∑ i with r i = -2, f i) : False := by
  have hno := List.all_eq_true.mp triangle_square_pattern _
    (List.mem_permutations'.mpr hperm)
  rw [coefficients_ofFn] at hno
  have hc : r 0 + r 1 + r 2 = 0 ∧ r 3 + r 5 = 0 ∧ r 4 + r 6 = 0 := by
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    have h3 := hw 3
    have h4 := hw 4
    have h5 := hw 5
    have h6 := hw 6
    change f 2 - f 1 = _ at h0
    change f 0 - f 2 = _ at h1
    change f 1 - f 0 = _ at h2
    change f 6 - f 4 = _ at h3
    change f 3 - f 5 = _ at h4
    change f 4 - f 6 = _ at h5
    change f 5 - f 3 = _ at h6
    have cancel (x : ℤ) (h : d * x = 0) : x = 0 := (mul_eq_zero.mp h).resolve_left hd
    refine ⟨cancel _ ?_, cancel _ ?_, cancel _ ?_⟩
    · rw [mul_add, mul_add]; omega
    · rw [mul_add]; omega
    · rw [mul_add]; omega
  obtain ⟨i, j, htri, hsq, hopp, hmid⟩ := of_decide_eq_true hno hc
  have hdisj : triangle i ≠ square j := by
    intro he
    have he' := congrArg Fin.val he
    simp [triangle, square] at he'
    have := i.isLt
    omega
  have hp : univ.filter (fun v => r v = 2) = {triangle i, square j} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, htri, hsq]
    · rw [profile_count _ _ hperm, card_pair hdisj]
      decide
  have hm : univ.filter (fun v => r v = -2) = {square (j + 2)} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [hopp]
    · rw [profile_count _ _ hperm, card_singleton]
      decide
  rw [hp, hm, sum_pair hdisj, sum_singleton] at hbal
  have he : d * r (square (j + 1)) = -f (triangle i) := by
    rw [← hw (square (j + 1))]
    have hprev : prev true (square (j + 1)) = square j := by
      fin_cases j <;> decide +kernel
    have hnext : next true (square (j + 1)) = square (j + 2) := by
      fin_cases j <;> decide +kernel
    rw [hprev, hnext, ← hbal]
    omega
  have hbound := hhigh (triangle i)
  have habs := congrArg abs he
  rw [abs_mul, hmid, mul_one, abs_neg, abs_of_pos ((abs_nonneg d).trans_lt hbound)] at habs
  omega

private def triangleVertices : List (Fin 7) := [0, 1, 2]

private def squareVertices : List (Fin 7) := [3, 4, 5, 6]

private def cycleModel {A : Type} [DecidableEq A] (e : Fin 7 ≃ A) (split : Bool) :
    Equiv.Perm A :=
  if split then (triangleVertices.map e).formPerm * (squareVertices.map e).formPerm
  else ((List.finRange 7).map e).formPerm

private theorem cycleModel_type {A : Type} [Fintype A] [DecidableEq A]
    (e : Fin 7 ≃ A) (split : Bool) :
    (cycleModel e split).cycleType = if split then {3, 4} else {7} := by
  have cycles (l : List (Fin 7)) (hn : l.Nodup) (hl : 2 ≤ l.length) :
      (l.map e).formPerm.cycleType = {l.length} := by
    have hn' := hn.map e.injective
    have hl' : 2 ≤ (l.map e).length := by simpa using hl
    rw [(List.isCycle_formPerm hn' hl').cycleType,
      List.support_formPerm_of_nodup _ hn', List.toFinset_card_of_nodup hn', List.length_map]
    intro x he
    rw [he] at hl'
    simp at hl'
  cases split
  · exact cycles _ (List.nodup_finRange 7) (by decide)
  · have hd : Equiv.Perm.Disjoint (triangleVertices.map e).formPerm
        (squareVertices.map e).formPerm := by
      rw [Equiv.Perm.disjoint_iff_eq_or_eq]
      intro v
      obtain ⟨i, rfl⟩ := e.surjective v
      by_cases hi : i ∈ triangleVertices
      · right
        apply List.formPerm_apply_of_notMem
        simpa using (show i ∉ squareVertices from by
          fin_cases i <;> first | decide | exact False.elim (by contradiction))
      · left
        apply List.formPerm_apply_of_notMem
        simpa using hi
    change (_ * _ : Equiv.Perm A).cycleType = _
    rw [hd.cycleType_mul, cycles _ (by decide) (by decide), cycles _ (by decide) (by decide)]
    rfl

private theorem cycleModel_apply {A : Type} [DecidableEq A] (e : Fin 7 ≃ A) (split : Bool)
    (i : Fin 7) : cycleModel e split (e i) = e (next split i) := by
  cases split <;> fin_cases i <;>
    simp [cycleModel, triangleVertices, squareVertices, List.finRange_succ,
      List.formPerm_cons_cons, Equiv.swap_apply_def, Equiv.Perm.mul_apply, next,
      show ∀ i j : Fin 7, (e i = e j) ↔ i = j from fun _ _ => e.injective.eq_iff]

private theorem cycle_coordinates {A : Type} [Fintype A] [DecidableEq A]
    (hcard : Fintype.card A = 7) (σ : Equiv.Perm A) (split : Bool)
    (ht : σ.cycleType = if split then {3, 4} else {7}) :
    ∃ e : Fin 7 ≃ A, ∀ i, σ (e i) = e (next split i) := by
  let e := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨γ, hγ⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_of_cycleType_eq ((cycleModel_type e split).trans ht.symm))
  refine ⟨e.trans γ, fun i => ?_⟩
  change σ (γ (e i)) = γ (e (next split i))
  rw [← hγ]
  simp [Equiv.Perm.mul_apply, cycleModel_apply]

private theorem next_prev (split : Bool) (i : Fin 7) : next split (prev split i) = i := by
  cases split <;> fin_cases i <;> decide +kernel

open AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment unshiftedAttachment_iff)

open Classical in
private theorem arbitrary_labels {V : Type} [Fintype V]
    (D : Digraph V) (f : V → ℤ) (n a b : ℤ)
    (hor : Std.Asymm D.Adj) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (han : a ≤ n) (hbn : b ≤ n) (hf : ∀ v, n < f v) (hinj : Function.Injective f)
    (hw : ∀ v, weight D f v = 0 ∨
      (weight D f v = a ∨ weight D f v = -a) ∨ (weight D f v = b ∨ weight D f v = -b))
    (hoccA : ∃ v, weight D f v = a ∨ weight D f v = -a)
    (hoccB : ∃ v, weight D f v = b ∨ weight D f v = -b)
    (hbalA : (∑ v with weight D f v = a, f v) = ∑ v with weight D f v = -a, f v)
    (hbalB : (∑ v with weight D f v = b, f v) = ∑ v with weight D f v = -b, f v) :
    8 ≤ edgeCount D := by
  by_contra! hbudget
  obtain ⟨_, hcard, hiso, _, ⟨σ, hadj, htype⟩, c, d, s, hsites, hcd, h2, hm2, h1, hm1⟩ :=
    LowArcs.seven_support_of_edgeCount_le_seven D f n a b hor ha hb hab han hbn hf hinj hw
      hoccA hoccB hbalA hbalB (by omega)
  let w := weight D f
  let A := {v : V // w v ≠ 0}
  have hA : Fintype.card A = 7 :=
    (Fintype.card_of_subtype _ (fun v => by simp [w])).trans hcard
  obtain ⟨split, ht⟩ : ∃ split : Bool, σ.cycleType = if split then {3, 4} else {7} := by
    rcases htype with ht | ht
    · exact ⟨false, ht⟩
    · exact ⟨true, ht⟩
  obtain ⟨e, he⟩ := cycle_coordinates hA σ split ht
  let emb : Fin 7 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let F : Fin 7 → ℤ := f ∘ emb
  let t : ℤ := if s then -d else d
  have hd : 0 < d ∧ d ≤ n := by rcases hsites with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have ht0 : t ≠ 0 := by cases s <;> simp [t] <;> omega
  have htAbs : |t| = d := by cases s <;> simp [t, abs_of_pos hd.1]
  have hcSign : (if s then -c else c) = 2 * t := by rw [hcd]; cases s <;> simp [t]
  have hcover (i : Fin 7) : w (emb i) = 2 * t ∨ w (emb i) = -(2 * t) ∨
      w (emb i) = t ∨ w (emb i) = -t := by
    have hwne := (e i).property
    change w (emb i) ≠ 0 at hwne
    have h := hw (emb i)
    change w (emb i) = 0 ∨ (w (emb i) = a ∨ w (emb i) = -a) ∨
      (w (emb i) = b ∨ w (emb i) = -b) at h
    have ht' : t = -d ∨ t = d := by cases s <;> simp [t]
    rcases hsites with ⟨hec, hed⟩ | ⟨hec, hed⟩ <;> omega
  let r : Fin 7 → ℤ := fun i =>
    if w (emb i) = 2 * t then 2 else if w (emb i) = -(2 * t) then -2
    else if w (emb i) = t then 1 else -1
  have hr (i : Fin 7) : t * r i = w (emb i) := by
    unfold r
    have := hcover i
    split
    next h => exact (mul_comm t 2).trans h.symm
    split
    next h => simpa only [mul_neg, mul_comm t 2] using h.symm
    split
    next h => simpa only [mul_one] using h.symm
    next => simpa only [mul_neg, mul_one] using (show -t = w (emb i) by omega)
  have hrval (i : Fin 7) : r i = 2 ∨ r i = -2 ∨ r i = 1 ∨ r i = -1 := by
    unfold r
    split
    · exact Or.inl rfl
    split
    · exact Or.inr (Or.inl rfl)
    split
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have fibres (q : ℤ) (hq : q ≠ 0) :
      (univ.filter (fun i => r i = q)).map emb = univ.filter (fun v => w v = t * q) := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl, rfl⟩
      exact (hr i).symm
    · intro hv
      have hv' : w v ≠ 0 := hv ▸ mul_ne_zero ht0 hq
      obtain ⟨i, hi⟩ := e.surjective (⟨v, hv'⟩ : A)
      have hi' : emb i = v := congrArg Subtype.val hi
      refine ⟨i, mul_left_cancel₀ ht0 ?_, hi'⟩
      rw [hr, hi', hv]
  have counts (q : ℤ) (hq : q ≠ 0) :
      (univ.filter (fun i => r i = q)).card = (univ.filter (fun v => w v = t * q)).card := by
    rw [← fibres q hq, card_map]
  rw [hcSign] at h2 hm2
  have hp : (List.ofFn r).Perm profile := by
    apply List.perm_iff_count.mpr
    intro q
    rw [← count_ofFn]
    rcases eq_or_ne q 2 with rfl | hq2
    · simpa [profile] using (counts 2 (by decide)).trans (by simpa [w, mul_comm t 2] using h2)
    rcases eq_or_ne q (-2) with rfl | hqm2
    · simpa [profile] using (counts (-2) (by decide)).trans (by simpa [w, mul_comm t 2] using hm2)
    rcases eq_or_ne q 1 with rfl | hq1
    · simpa [profile, w, t] using (counts 1 (by decide)).trans (by simpa [t, w] using h1)
    rcases eq_or_ne q (-1) with rfl | hqm1
    · simpa [profile, w, t] using (counts (-1) (by decide)).trans (by simpa [t, w] using hm1)
    have hfilter : univ.filter (fun i => r i = q) = ∅ := by
      ext i
      have := hrval i
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      omega
    rw [hfilter, card_empty]
    symm
    apply List.count_eq_zero_of_not_mem
    simp only [profile, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hbal : (∑ i with r i = 2, F i) = ∑ i with r i = -2, F i := by
    change (∑ i with r i = 2, f (emb i)) = ∑ i with r i = -2, f (emb i)
    rw [← sum_map, ← sum_map, fibres 2 (by decide), fibres (-2) (by decide)]
    rw [mul_comm t 2, mul_neg, mul_comm t 2, ← hcSign]
    cases s <;> rcases hsites with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbalA
    · exact hbalB
    · simpa only [Bool.true_eq, ite_true, neg_neg] using hbalA.symm
    · simpa only [Bool.true_eq, ite_true, neg_neg] using hbalB.symm
  have adj_next (i j : Fin 7) : D.Adj (emb i) (emb j) ↔ next split i = j := by
    change D.Adj (e i).val (e j).val ↔ _
    rw [hadj, he, e.injective.eq_iff]
  have label_eq (i : Fin 7) : F (prev split i) - F (next split i) = t * r i := by
    have incoming (v : V) : D.Adj v (emb i) ↔ v = emb (prev split i) := by
      constructor
      · intro hv
        have hva : w v ≠ 0 := fun hz => (hiso v hz _).1 hv
        obtain ⟨j, hj⟩ := e.surjective (⟨v, hva⟩ : A)
        have hj' : emb j = v := congrArg Subtype.val hj
        have hv' := (adj_next j i).mp (hj' ▸ hv)
        have heq : e j = e (prev split i) := σ.injective (by rw [he, he, hv', next_prev])
        exact hj'.symm.trans (congrArg Subtype.val heq)
      · rintro rfl
        exact (adj_next _ _).mpr (next_prev split i)
    have outgoing (v : V) : D.Adj (emb i) v ↔ v = emb (next split i) := by
      constructor
      · intro hv
        have hva : w v ≠ 0 := fun hz => (hiso v hz _).2 hv
        obtain ⟨j, hj⟩ := e.surjective (⟨v, hva⟩ : A)
        have hj' : emb j = v := congrArg Subtype.val hj
        have hv' := (adj_next i j).mp (hj' ▸ hv)
        rw [← hj', hv']
      · rintro rfl
        exact (adj_next _ _).mpr rfl
    rw [hr]
    simp [weight, w, incoming, outgoing, F]
  cases split
  · exact seven_cycle_false F r t hp (hinj.comp emb.injective) label_eq
  · exact triangle_square_false F r t ht0 hp (fun i => htAbs ▸ hd.2.trans_lt (hf (emb i)))
      label_eq hbal

open Classical in
/-- Every two-site unshifted weighted attachment has at least eight internal arcs. -/
theorem eight_le_edgeCount {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
    (H : Digraph W) (h : W → ℤ) (hg : IsDDMLabeling G g)
    (hattach : UnshiftedAttachment 2 G g H h) : 8 ≤ edgeCount H := by
  obtain ⟨hh, _, hor, hfit, hbal, hcard⟩ := (unshiftedAttachment_iff hg).mp hattach
  let w := weight H h
  let sizes := (univ.image fun x => |w x|).erase 0
  obtain ⟨a, b, hab, hsites⟩ := card_eq_two.mp (show sizes.card = 2 from hcard)
  have site (q : ℤ) (hq : q ∈ sizes) :
      0 < q ∧ q ≤ (Fintype.card V : ℤ) ∧ (∃ x, w x = q ∨ w x = -q) ∧
        (∑ x with w x = q, h x) = ∑ x with w x = -q, h x := by
    obtain ⟨hne, hm⟩ := mem_erase.mp hq
    obtain ⟨x, _, he⟩ := mem_image.mp hm
    have hx : w x ≠ 0 := by intro h; simp [h] at he; exact hne he.symm
    obtain ⟨v, hv⟩ := (hfit x).resolve_left hx
    have hv' : g v = q := hv.symm.trans he
    have hvbound := hg.1.mapsTo (Set.mem_univ v)
    rw [← hv']
    refine ⟨by exact lt_of_lt_of_le Int.zero_lt_one hvbound.1, hvbound.2, ⟨x, ?_⟩, ?_⟩
    · exact abs_choice (w x) |>.imp (fun h => h.symm.trans hv)
        (fun h => neg_eq_iff_eq_neg.mp (h.symm.trans hv))
    · simpa only [sum_filter] using hbal v
  obtain ⟨ha, han, hoa, hba⟩ := site a (by simp [hsites])
  obtain ⟨hb, hbn, hob, hbb⟩ := site b (by simp [hsites])
  have hcover (x : W) : w x = 0 ∨ (w x = a ∨ w x = -a) ∨ (w x = b ∨ w x = -b) := by
    by_cases hx : w x = 0
    · exact Or.inl hx
    have hs : |w x| ∈ sizes :=
      mem_erase.mpr ⟨by simpa using hx, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
    rw [hsites, mem_insert, mem_singleton] at hs
    have hsign := abs_choice (w x)
    omega
  exact arbitrary_labels H h (Fintype.card V) a b hor ha hb hab han hbn
    (fun x => lt_of_lt_of_le (by omega) (hh.mapsTo (Set.mem_univ x)).1)
    (fun _ _ he => hh.injOn (Set.mem_univ _) (Set.mem_univ _) he) hcover hoa hob hba hbb

#print axioms eight_le_edgeCount

#print axioms seven_cycle_false
#print axioms triangle_square_false

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions
