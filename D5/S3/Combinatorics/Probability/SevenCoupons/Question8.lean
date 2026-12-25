/- GID: D5/S3/Combinatorics/Probability/SevenCoupons/Question8
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/SevenCoupons/Question8
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp three-draw probability and all equality cases for seven coupons. -/

import D5.S3.Combinatorics.Probability.SevenCoupons.MaskBridge
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Nonstar
import Mathlib.Algebra.BigOperators.Fin
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Classification
import D5.S3.Combinatorics.Probability.SevenCoupons.Certificate.Subdivision
import Mathlib.Tactic.FinCases

/-! The classified supports have the same ordered cubic as their certificate tensors. -/

open scoped BigOperators
open Finset
open SevenCoupon

namespace ZderzhikovSupport

set_option linter.deprecated false

private def splitTriples : List Triple :=
  [⟨{0, 1, 2}, by decide⟩, ⟨{3, 4, 5}, by decide⟩, ⟨{3, 4, 6}, by decide⟩,
    ⟨{3, 5, 6}, by decide⟩, ⟨{4, 5, 6}, by decide⟩]

private def splitTriple (i : Fin 5) : Triple := splitTriples.get i

private theorem splitTriple_injective : Function.Injective splitTriple := by
  have h : ∀ i j : Fin 5, splitTriple i = splitTriple j → i = j := by decide
  exact fun {_ _} => h _ _

private noncomputable def splitWeight (i : Fin 5) : ℝ :=
  if i = 0 then 1 / 3 else 1 / 6

private noncomputable def splitLaw (A : Triple) : ℝ :=
  ∑ i : Fin 5, if splitTriple i = A then splitWeight i else 0

private theorem splitLaw_at (i : Fin 5) : splitLaw (splitTriple i) = splitWeight i := by
  unfold splitLaw
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    have hne : splitTriple j ≠ splitTriple i := fun h => hj (splitTriple_injective h)
    exact if_neg hne
  · simp

private theorem split_sum (f : Triple → ℝ)
    (hf : ∀ A, (∀ i, splitTriple i ≠ A) → f A = 0) :
    ∑ A, f A = ∑ i : Fin 5, f (splitTriple i) := by
  calc
    _ = ∑ A ∈ univ.image splitTriple, f A := by
      symm
      apply sum_subset (subset_univ _)
      intro A _ hA
      exact hf A (fun i h => hA (mem_image.mpr ⟨i, mem_univ _, h⟩))
    _ = _ := sum_image fun i _ j _ h => splitTriple_injective h

private theorem splitLaw_off (A : Triple) (hA : ∀ i, splitTriple i ≠ A) : splitLaw A = 0 :=
  sum_eq_zero fun i _ => if_neg (hA i)

private theorem splitLaw_mem : splitLaw ∈ stdSimplex ℝ Triple := by
  refine ⟨fun A => sum_nonneg fun i _ => ?_, ?_⟩
  · split
    · unfold splitWeight
      split <;> norm_num
    · simp
  · rw [split_sum splitLaw splitLaw_off]
    simp only [splitLaw_at, Fin.sum_univ_succ, Fin.sum_univ_zero, splitWeight]
    norm_num

private def isCoveringSplit (i j k : Fin 5) : Prop :=
  (i = 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ j ≠ k) ∨
  (j = 0 ∧ i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k) ∨
  (k = 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j)
  deriving Decidable

private theorem covers_splitTriple (i j k : Fin 5) :
    Covers (splitTriple i) (splitTriple j) (splitTriple k) ↔ isCoveringSplit i j k := by
  have h : ∀ a b c : Fin 5,
      Covers (splitTriple a) (splitTriple b) (splitTriple c) ↔ isCoveringSplit a b c := by decide
  exact h i j k

private theorem splitLaw_probability : probability splitLaw = 1 / 3 := by
  let term : Triple → Triple → Triple → ℝ := fun A B C =>
    if Covers A B C then splitLaw A * splitLaw B * splitLaw C else 0
  have hz₁ (A B C : Triple) (hA : ∀ i, splitTriple i ≠ A) : term A B C = 0 := by
    simp [term, splitLaw_off A hA]
  have hz₂ (A B C : Triple) (hB : ∀ i, splitTriple i ≠ B) : term A B C = 0 := by
    simp [term, splitLaw_off B hB]
  have hz₃ (A B C : Triple) (hC : ∀ i, splitTriple i ≠ C) : term A B C = 0 := by
    simp [term, splitLaw_off C hC]
  change (∑ A, ∑ B, ∑ C, term A B C) = 1 / 3
  rw [split_sum (fun A => ∑ B, ∑ C, term A B C) (fun A h => by simp [hz₁ A _ _ h])]
  have second (A : Triple) : (∑ B, ∑ C, term A B C) =
      ∑ j : Fin 5, ∑ C, term A (splitTriple j) C :=
    split_sum _ (fun B h => by simp [hz₂ A B _ h])
  have third (A B : Triple) : (∑ C, term A B C) =
      ∑ k : Fin 5, term A B (splitTriple k) :=
    split_sum _ (fun C h => hz₃ A B C h)
  simp_rw [second]
  simp_rw [third]
  simp only [term, splitLaw_at, covers_splitTriple, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [splitWeight, isCoveringSplit, Fin.ext_iff]

/-- The split with center `{0,1,2}` and the four triples on its complement attains one third. -/
private theorem exists_attaining_law : ∃ x ∈ stdSimplex ℝ Triple, probability x = 1 / 3 :=
  ⟨splitLaw, splitLaw_mem, splitLaw_probability⟩

private theorem sorted_edges :
    ∀ (r : Fin 9) (i j k : Fin (coverType r).order),
      (i, j, k) ∈ (coverType r).edges → i < j ∧ j < k := by decide

private theorem covers_comm (a b c d e f : Pack)
    (h : (mask a ||| mask b ||| mask c) = (mask d ||| mask e ||| mask f)) :
    covers a b c = covers d e f := by
  simp only [covers, h]

private theorem covers_repeated (a b : Pack) : covers a a b = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hc := (mask_covers a a b).mp h
  change (maskEquiv a).val ∪ (maskEquiv a).val ∪ (maskEquiv b).val = univ at hc
  rw [Finset.union_self] at hc
  have hcard := card_union_le (maskEquiv a).val (maskEquiv b).val
  rw [(maskEquiv a).property, (maskEquiv b).property, hc] at hcard
  simp at hcard

private theorem covers_iff_hasEdge {s : Pack → Bool} {v : TypeWitness} (hv : v.sound s)
    (i j k : Fin (coverType v.row).order) :
    covers (v.vertices.get i) (v.vertices.get j) (v.vertices.get k) =
      (coverType v.row).hasEdge i j k := by
  have hs (a b c : Fin (coverType v.row).order) :
      (coverType v.row).edges.contains (a,b,c) = true →
      a < b ∧ b < c := fun h => sorted_edges v.row _ _ _ (List.contains_iff_mem.mp h)
  have hc (a b c : Fin (coverType v.row).order) (hab : a < b) (hbc : b < c) :
      covers (v.vertices.get a) (v.vertices.get b) (v.vertices.get c) =
        (coverType v.row).edges.contains (a,b,c) := by
    apply Bool.eq_iff_iff.mpr
    exact (hv.2.2 a b c hab hbc).trans List.contains_iff_mem.symm
  unfold CoverType.hasEdge
  split_ifs with hij hjk hik hik hjk
  · exact hc i j k hij hjk
  · rw [covers_comm _ _ _ (v.vertices.get i) (v.vertices.get k) (v.vertices.get j)
      (by ac_rfl)]
    by_cases hkj : k < j
    · exact hc i k j (by omega) hkj
    · have he : k = j := by omega
      subst k
      rw [covers_comm _ _ _ (v.vertices.get j) (v.vertices.get j) (v.vertices.get i)
        (by ac_rfl), covers_repeated]
      exact (Bool.eq_false_iff.mpr (fun h => (lt_irrefl j) (hs i j j h).2)).symm
  · rw [covers_comm _ _ _ (v.vertices.get k) (v.vertices.get i) (v.vertices.get j)
      (by ac_rfl)]
    by_cases hki : k < i
    · exact hc k i j hki hij
    · have he : k = i := by omega
      subst k
      rw [covers_repeated]
      exact (Bool.eq_false_iff.mpr (fun h => (lt_irrefl i) (hs i i j h).1)).symm
  · rw [covers_comm _ _ _ (v.vertices.get j) (v.vertices.get i) (v.vertices.get k)
      (by ac_rfl)]
    by_cases hji : j < i
    · exact hc j i k hji (by omega)
    · have he : j = i := by omega
      subst j
      rw [covers_repeated]
      exact (Bool.eq_false_iff.mpr (fun h => (lt_irrefl i) (hs i i k h).1)).symm
  · rw [covers_comm _ _ _ (v.vertices.get j) (v.vertices.get k) (v.vertices.get i)
      (by ac_rfl)]
    by_cases hki : k < i
    · exact hc j k i (by omega) hki
    · have he : k = i := by omega
      subst k
      rw [covers_comm _ _ _ (v.vertices.get i) (v.vertices.get i) (v.vertices.get j)
        (by ac_rfl), covers_repeated]
      exact (Bool.eq_false_iff.mpr (fun h => (lt_irrefl i) (hs j i i h).2)).symm
  · rw [covers_comm _ _ _ (v.vertices.get k) (v.vertices.get j) (v.vertices.get i)
      (by ac_rfl)]
    by_cases hkj : k < j
    · by_cases hji : j < i
      · exact hc k j i hkj hji
      · have he : j = i := by omega
        subst j
        rw [covers_comm _ _ _ (v.vertices.get i) (v.vertices.get i) (v.vertices.get k)
          (by ac_rfl), covers_repeated]
        exact (Bool.eq_false_iff.mpr (fun h => (lt_irrefl i) (hs k i i h).2)).symm
    · have he : k = j := by omega
      subst k
      rw [covers_repeated]
      exact (Bool.eq_false_iff.mpr (fun h => (lt_irrefl j) (hs j j i h).1)).symm

private theorem sum_on_image {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e) (f : β → ℝ)
    (hf : ∀ b, (∀ a, e a ≠ b) → f b = 0) :
    (∑ b, f b) = ∑ a, f (e a) := by
  calc
    _ = ∑ b ∈ univ.image e, f b := by
      symm
      apply sum_subset (subset_univ _)
      intro b _ hb
      exact hf b (fun a h => hb (mem_image.mpr ⟨a, mem_univ _, h⟩))
    _ = _ := sum_image fun _ _ _ _ h => he h

/-- On each certified support the tensor evaluates to one minus three times
the ordered covering probability. -/
private theorem maskProbability_eq_tensor {w : Pack → ℝ} (hw : w ∈ stdSimplex ℝ Pack)
    {v : TypeWitness} (hv : v.sound fun a => decide (0 < w a)) :
    trilinear (coverType v.row).tensor
      (fun i => w (v.vertices.get i)) (fun i => w (v.vertices.get i))
      (fun i => w (v.vertices.get i)) = 1 - 3 * maskProbability w := by
  let e := v.vertices.get
  let z := fun i => w (e i)
  have hoff (a : Pack) (ha : ∀ i, e i ≠ a) : w a = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (hw.1 a)
    obtain ⟨i, hi⟩ := (hv.2.1 a).mp (decide_eq_true hp)
    exact ha i hi
  have hsum : ∑ i, z i = 1 := (sum_on_image e hv.1 w hoff).symm.trans hw.2
  let term : Pack → Pack → Pack → ℝ := fun a b c =>
    if covers a b c then w a * w b * w c else 0
  have hprob : maskProbability w = ∑ i, ∑ j, ∑ k, term (e i) (e j) (e k) := by
    change (∑ a, ∑ b, ∑ c, term a b c) = _
    have hfirst : (∑ a, ∑ b, ∑ c, term a b c) = ∑ i, ∑ b, ∑ c, term (e i) b c :=
      sum_on_image e hv.1 _ (fun a ha => by simp [term, hoff a ha])
    have hsecond (a : Pack) : (∑ b, ∑ c, term a b c) = ∑ j, ∑ c, term a (e j) c :=
      sum_on_image e hv.1 _ (fun b hb => by simp [term, hoff b hb])
    have hthird (a b : Pack) : (∑ c, term a b c) = ∑ k, term a b (e k) :=
      sum_on_image e hv.1 _ (fun c hc => by simp [term, hoff c hc])
    rw [hfirst]
    simp_rw [hsecond]
    simp_rw [hthird]
  have hterm (i j k : Fin (coverType v.row).order) :
      z i * (z j * (z k * ((coverType v.row).tensor i j k : ℝ))) =
        z i * z j * z k - 3 * term (e i) (e j) (e k) := by
    have hh : covers (e i) (e j) (e k) = (coverType v.row).hasEdge i j k :=
      covers_iff_hasEdge hv i j k
    cases h : covers (e i) (e j) (e k) <;>
      simp [CoverType.tensor, term, z, h, ← hh] <;> ring
  show trilinear (coverType v.row).tensor z z z = _
  simp only [trilinear, mul_sum]
  simp only [hterm, sum_sub_distrib, ← mul_sum, ← hprob, ← sum_mul, hsum, one_mul]

/-- The unique prescribed mass function for a given center. -/
def StarLaw (x : Triple → ℝ) (A : Triple) : Prop :=
  ∀ B, x B = if B = A then 1 / 3 else if Disjoint A.val B.val then 1 / 6 else 0

private theorem card_complement (A : Triple) : A.valᶜ.card = 4 := by
  rw [card_compl, A.property]
  decide

/-- Four leaves whose pairs all cover with the center are exactly the triples
disjoint from the center. -/
private theorem leaves_of_pair_covers (A : Triple) (L : Fin 4 → Triple)
    (hcover : ∀ i j, i ≠ j → Covers A (L i) (L j)) :
    ∀ B, (∃ i, L i = B) ↔ Disjoint A.val B.val := by
  classical
  let U := A.valᶜ
  have hU : U.card = 4 := card_complement A
  have hmiss (i : Fin 4) : (U \ (L i).val).Nonempty := by
    apply sdiff_nonempty.mpr
    intro h
    have hc := card_le_card h
    rw [hU, (L i).property] at hc
    omega
  choose p hp using hmiss
  have hpU (i : Fin 4) : p i ∈ U := (mem_sdiff.mp (hp i)).1
  have hpL (i : Fin 4) : p i ∉ (L i).val := (mem_sdiff.mp (hp i)).2
  have hp_other (i j : Fin 4) (hij : i ≠ j) : p j ∈ (L i).val := by
    have hc : p j ∈ A.val ∪ (L i).val ∪ (L j).val := by
      rw [show A.val ∪ (L i).val ∪ (L j).val = univ from hcover i j hij]
      exact mem_univ _
    simpa only [mem_union, show p j ∉ A.val from mem_compl.mp (hpU j),
      hpL j, false_or, or_false] using hc
  have hp_inj : Function.Injective p := by
    intro i j he
    by_contra hne
    exact hpL i (he.symm ▸ hp_other i j hne)
  have hU_image : univ.image p = U := by
    apply eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      exact hpU i
    · rw [card_image_of_injective _ hp_inj, hU, card_univ, Fintype.card_fin]
  have hl (i : Fin 4) : U.erase (p i) = (L i).val := by
    apply eq_of_subset_of_card_le
    · intro q hq
      obtain ⟨hneq, hqU⟩ := mem_erase.mp hq
      rw [← hU_image] at hqU
      obtain ⟨j, _, rfl⟩ := mem_image.mp hqU
      exact hp_other i j (fun h => hneq (congrArg p h.symm))
    · rw [card_erase_of_mem (hpU i), hU, (L i).property]
  intro B
  constructor
  · rintro ⟨i, rfl⟩
    apply disjoint_left.mpr
    intro q hq hqL
    rw [← hl] at hqL
    exact (mem_compl.mp (mem_of_mem_erase hqL)) hq
  · intro hB
    have hBU : B.val ⊆ U := fun _ hb =>
      mem_compl.mpr (fun ha => disjoint_left.mp hB ha hb)
    have hmissing : (U \ B.val).Nonempty := by
      apply sdiff_nonempty.mpr
      intro hh
      have hc := card_le_card hh
      rw [hU, B.property] at hc
      omega
    obtain ⟨q, hq⟩ := hmissing
    obtain ⟨hqU, hqB⟩ := mem_sdiff.mp hq
    have hqim := hqU
    rw [← hU_image] at hqim
    obtain ⟨i, _, rfl⟩ := mem_image.mp hqim
    refine ⟨i, Subtype.ext ?_⟩
    rw [← hl]
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_erase.mpr ⟨fun he => hqB (he ▸ hz), hBU hz⟩
    · rw [card_erase_of_mem hqU, hU, B.property]

private theorem probability_relabel (e : Equiv.Perm (Fin 7)) (x : Triple → ℝ) :
    probability (x ∘ relabel e) = probability x := by
  unfold probability
  apply Fintype.sum_equiv (relabel e)
  intro A
  apply Fintype.sum_equiv (relabel e)
  intro B
  apply Fintype.sum_equiv (relabel e)
  intro C
  simp

private theorem completionMass_relabel (e : Equiv.Perm (Fin 7)) (x : Triple → ℝ) (A : Triple) :
    completionMass (x ∘ relabel e) A = completionMass x (relabel e A) := by
  unfold completionMass
  apply Fintype.sum_equiv (relabel e)
  intro B
  apply Fintype.sum_equiv (relabel e)
  intro C
  simp

private theorem starLaw_relabel (e : Equiv.Perm (Fin 7)) {x : Triple → ℝ} {A : Triple} :
    StarLaw (x ∘ relabel e) A ↔ StarLaw x (relabel e A) := by
  have h (B : Triple) := (relabel e).injective.eq_iff (a := B) (b := A)
  constructor
  · intro hs B
    obtain ⟨C, rfl⟩ := (relabel e).surjective B
    simpa [StarLaw, Function.comp_def] using hs C
  · intro hs B
    simpa [Function.comp_def] using hs (relabel e B)

private theorem exists_relabel_center (A : Triple) :
    ∃ e : Equiv.Perm (Fin 7), relabel e fixedFirst = A := by
  classical
  let f := Finset.equivOfCardEq (fixedFirst.property.trans A.property.symm)
  let e := f.extendSubtype
  refine ⟨e, Subtype.ext (eq_of_subset_of_card_le ?_ ?_)⟩
  · rw [relabel_val]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hq
    change f.extendSubtype p ∈ A.val
    rw [Equiv.extendSubtype_apply_of_mem f p hp]
    exact (f ⟨p, hp⟩).property
  · rw [relabel_val, card_map, fixedFirst.property, A.property]


private theorem split_center : splitTriple 0 = fixedFirst := by decide

private theorem split_leaves (B : Triple) :
    (∃ i : Fin 4, splitTriple i.succ = B) ↔ Disjoint fixedFirst.val B.val := by
  apply leaves_of_pair_covers
  have h : ∀ i j : Fin 4, i ≠ j → Covers fixedFirst (splitTriple i.succ) (splitTriple j.succ) :=
    by decide
  exact h

private theorem split_is_star : StarLaw splitLaw fixedFirst := by
  intro B
  by_cases hB : B = fixedFirst
  · subst B
    rw [← split_center]
    rw [splitLaw_at 0]
    rfl
  · rw [if_neg hB]
    by_cases hd : Disjoint fixedFirst.val B.val
    · obtain ⟨i, rfl⟩ := (split_leaves B).mpr hd
      rw [if_pos hd, splitLaw_at i.succ]
      change (if i.succ = 0 then (1 : ℝ) / 3 else 1 / 6) = 1 / 6
      simp
    · rw [if_neg hd]
      apply splitLaw_off
      intro i
      rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, rfl⟩
      · rw [hi, split_center]
        exact fun hh => hB hh.symm
      · exact fun hj => hd ((split_leaves B).mp ⟨j, hj⟩)

private theorem starLaw_support {x : Triple → ℝ} {A B : Triple} (h : StarLaw x A) :
    B ∈ support x ↔ B = A ∨ Disjoint A.val B.val := by
  rw [mem_support, h B]
  by_cases hB : B = A
  · norm_num [hB]
  · by_cases hd : Disjoint A.val B.val <;> norm_num [hB, hd]

private theorem split_eq_of_star {x : Triple → ℝ} (h : StarLaw x fixedFirst) : x = splitLaw := by
  funext B
  exact (h B).trans (split_is_star B).symm

/-- Every prescribed star law has covering probability one third. -/
private theorem probability_of_starLaw {x : Triple → ℝ} {A : Triple} (h : StarLaw x A) :
    probability x = 1 / 3 := by
  obtain ⟨e, he⟩ := exists_relabel_center A
  have heq := split_eq_of_star ((starLaw_relabel e).mpr (he.symm ▸ h))
  rw [← probability_relabel e x, heq]
  exact splitLaw_probability

/-- The scaled split weights used to count ordered covering pairs. -/
private def scaledSplitWeight (i : Fin 5) : ℕ := if i = 0 then 2 else 1

private def scaledCompletion (A : Triple) : ℕ :=
  ∑ i : Fin 5, ∑ j : Fin 5,
    if Covers A (splitTriple i) (splitTriple j) then
      scaledSplitWeight i * scaledSplitWeight j else 0

private theorem splitWeight_scaled (i : Fin 5) :
    splitWeight i = (scaledSplitWeight i : ℝ) / 6 := by
  change (if i = 0 then (1 : ℝ) / 3 else 1 / 6) = (scaledSplitWeight i : ℝ) / 6
  by_cases hi : i = 0 <;> norm_num [scaledSplitWeight, hi]

private theorem split_completion (A : Triple) :
    completionMass splitLaw A = (scaledCompletion A : ℝ) / 36 := by
  let term (B C : Triple) : ℝ := if Covers A B C then splitLaw B * splitLaw C else 0
  change (∑ B, ∑ C, term B C) = _
  rw [split_sum _
    (fun B hB => sum_eq_zero fun C _ => by
      simp [term, splitLaw_off B hB])]
  have hinner (B : Triple) : (∑ C, term B C) = ∑ j : Fin 5, term B (splitTriple j) :=
    split_sum _ (fun C hC => by
      simp [term, splitLaw_off C hC])
  simp_rw [hinner]
  apply (eq_div_iff (by norm_num : (36 : ℝ) ≠ 0)).mpr
  simp only [scaledCompletion, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [term, splitLaw_at]
  rw [splitWeight_scaled i, splitWeight_scaled j]
  split
  · simp_all
    ring
  · simp_all

private theorem scaledCompletion_on : ∀ i : Fin 5, scaledCompletion (splitTriple i) = 12 := by
  decide

private theorem scaledCompletion_off :
    ∀ a : SevenCoupon.Pack, (∀ i : Fin 5, splitTriple i ≠ maskTriple a) →
      scaledCompletion (maskTriple a) ≤ 8 := by
  decide

/-- In ordered-probability normalization the completion mass is one third on
the star, and at most two ninths at every outside triple. -/
private theorem completionMass_starLaw {x : Triple → ℝ} {A B : Triple} (h : StarLaw x A) :
    (B ∈ support x → completionMass x B = 1 / 3) ∧
    (B ∉ support x → completionMass x B ≤ 2 / 9) := by
  obtain ⟨e, he⟩ := exists_relabel_center A
  have hw := split_eq_of_star ((starLaw_relabel e).mpr (he.symm ▸ h))
  obtain ⟨C, rfl⟩ := (relabel e).surjective B
  have hs : C ∈ support splitLaw ↔ relabel e C ∈ support x := by
    rw [← hw, mem_support, mem_support]
    rfl
  rw [← completionMass_relabel e, hw, split_completion]
  constructor
  · intro hC
    rcases (starLaw_support split_is_star).mp (hs.mpr hC) with hc | hc
    · rw [hc, ← split_center, scaledCompletion_on]
      norm_num
    · obtain ⟨i, rfl⟩ := (split_leaves C).mpr hc
      rw [scaledCompletion_on]
      norm_num
  · intro hC
    obtain ⟨a, rfl⟩ := maskEquiv.surjective C
    have hoff (i : Fin 5) : splitTriple i ≠ maskTriple a := by
      intro hi
      apply hC
      apply hs.mp
      apply (starLaw_support split_is_star).mpr
      change splitTriple i = maskEquiv a at hi
      rcases Fin.eq_zero_or_eq_succ i with hi0 | ⟨j, rfl⟩
      · left
        rw [hi0, split_center] at hi
        exact hi.symm
      · exact Or.inr ((split_leaves _).mp ⟨j, hi⟩)
    have hb : scaledCompletion (maskEquiv a) ≤ 8 := scaledCompletion_off a hoff
    have hb' : (scaledCompletion (maskEquiv a) : ℝ) ≤ 8 := by exact_mod_cast hb
    linarith

/-- Moving toward an off-star draw from a supported draw has a linear
coefficient at most `-1/3` in the covering probability. -/
private theorem off_star_directional_gap {x : Triple → ℝ} {A B C : Triple}
    (h : StarLaw x C) (hA : A ∈ support x) (hB : B ∉ support x) :
    3 * (completionMass x B - completionMass x A) ≤ -(1 / 3) := by
  have ha := (completionMass_starLaw h).1 hA
  have hb := (completionMass_starLaw h).2 hB
  linarith

private theorem transfer_reverse (x : Triple → ℝ) (A B : Triple) (t : ℝ) :
    transfer x A B + t • exchange B A =
      x + (x B - t) • exchange A B := by
  funext C
  simp only [transfer, exchange, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  ring

/-- A constant transfer line from a positive uncovered pair cannot enter a star.
Reversing at the endpoint would put positive mass on a draw with a strict
first-order loss. -/
private theorem no_last_transfer {x : Triple → ℝ} {A B C : Triple}
    (hA : A ∈ support x) (hAB : A ≠ B)
    (hs : support (transfer x A B) = (support x).erase B)
    (hv : ∀ t : ℝ, probability (x + t • exchange A B) = probability x)
    (hstar : StarLaw (transfer x A B) C) : False := by
  let y := transfer x A B
  have hAy : A ∈ support y := hs.symm ▸ mem_erase.mpr ⟨hAB, hA⟩
  have hBy : B ∉ support y := by rw [show y = transfer x A B from rfl, hs]; simp
  have hgap := off_star_directional_gap hstar hAy hBy
  have hconst (t : ℝ) : probability (y + t • exchange B A) = probability y := by
    rw [show y = transfer x A B from rfl, transfer_reverse, hv, transfer, hv]
  have hplus := hconst 1
  have hminus := hconst (-1)
  rw [probability_along_transfer] at hplus hminus
  linarith

open SevenCoupon

private theorem star_hasEdge (i j k : Fin 5) :
    ((coverType 4).hasEdge i j k = true) ↔
      (i = 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ j ≠ k) ∨
      (j = 0 ∧ i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k) ∨
      (k = 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) := by
  have h : ∀ i j k : Fin 5,
      ((coverType 4).hasEdge i j k = true) ↔
        (i = 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ j ≠ k) ∨
        (j = 0 ∧ i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k) ∨
        (k = 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) := by
    intro a b c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact h i j k

set_option maxHeartbeats 900000 in
private theorem star_tensor_sos (z : Fin 5 → ℝ) :
    let a := z 0
    let b := z 1
    let c := z 2
    let d := z 3
    let e := z 4
    let s := b + c + d + e
    let q := (b-c)^2 + (b-d)^2 + (b-e)^2 + (c-d)^2 + (c-e)^2 + (d-e)^2
    trilinear (coverType 4).tensor z z z =
      (a - s / 2)^2 * (a + 4*s) + (9/4) * a * q := by
  let a := z 0
  let b := z 1
  let c := z 2
  let d := z 3
  let e := z 4
  let s := b + c + d + e
  let q := (b-c)^2 + (b-d)^2 + (b-e)^2 + (c-d)^2 + (c-e)^2 + (d-e)^2
  change trilinear (coverType 4).tensor z z z =
    (a - s / 2)^2 * (a + 4*s) + (9/4) * a * q
  have hentry (i j k : Fin 5) : (coverType 4).tensor i j k =
      if (i = 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧ j ≠ k) ∨
         (j = 0 ∧ i ≠ 0 ∧ k ≠ 0 ∧ i ≠ k) ∨
         (k = 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) then -2 else 1 := by
    unfold CoverType.tensor
    split <;> rename_i h
    · rw [if_pos ((star_hasEdge i j k).mp h)]
    · rw [if_neg (fun hp => h ((star_hasEdge i j k).mpr hp))]
  change (∑ i : Fin 5, z i * ∑ j : Fin 5, z j *
    ∑ k : Fin 5, z k * ((coverType 4).tensor i j k : ℝ)) = _
  simp only [hentry, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [a, b, c, d, e, s, q, Fin.ext_iff]
  ring

/-- The star tensor is nonnegative throughout the nonnegative orthant. -/
private theorem centered_star_tensor (z : Fin 5 → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ trilinear (coverType 4).tensor z z z := by
  rw [star_tensor_sos]
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  positivity

set_option maxHeartbeats 900000 in
private theorem star_tensor_eq_zero {z : Fin 5 → ℝ} (hz : ∀ i, 0 < z i)
    (hsum : ∑ i, z i = 1)
    (hv : trilinear (coverType 4).tensor z z z = 0) :
    z 0 = 1 / 3 ∧ ∀ i : Fin 4, z i.succ = 1 / 6 := by
  let a := z 0
  let b := z 1
  let c := z 2
  let d := z 3
  let e := z 4
  let s := b + c + d + e
  let q := (b-c)^2 + (b-d)^2 + (b-e)^2 + (c-d)^2 + (c-e)^2 + (d-e)^2
  have ha : 0 < a := hz 0
  have hb : 0 < b := hz 1
  have hc : 0 < c := hz 2
  have hd : 0 < d := hz 3
  have he : 0 < e := hz 4
  have hs : 0 < a + 4*s := by dsimp only [s]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  rw [star_tensor_sos] at hv
  change (a - s / 2)^2 * (a + 4*s) + (9/4) * a * q = 0 at hv
  have hnonneg : 0 ≤ (9/4) * a * q := by positivity
  have h₁ : (a - s / 2)^2 * (a + 4*s) = 0 :=
    le_antisymm (by linarith only [hv, hnonneg]) (by positivity)
  have h₂ : (9/4) * a * q = 0 := by linarith
  have square_zero {u : ℝ} (hu : u ^ 2 = 0) : u = 0 := by
    have hp : u * u = 0 := by simpa only [pow_two] using hu
    exact (mul_eq_zero.mp hp).elim id id
  have ha' : a - s / 2 = 0 :=
    square_zero ((mul_eq_zero.mp h₁).resolve_right hs.ne')
  have hq' : q = 0 :=
    (mul_eq_zero.mp h₂).resolve_left (by positivity)
  dsimp only [q] at hq'
  have hbc : b = c := sub_eq_zero.mp (square_zero (le_antisymm
    (by linarith only [hq', sq_nonneg (b-d), sq_nonneg (b-e), sq_nonneg (c-d),
      sq_nonneg (c-e), sq_nonneg (d-e)]) (sq_nonneg _)))
  have hbd : b = d := sub_eq_zero.mp (square_zero (le_antisymm
    (by linarith only [hq', sq_nonneg (b-c), sq_nonneg (b-e), sq_nonneg (c-d),
      sq_nonneg (c-e), sq_nonneg (d-e)]) (sq_nonneg _)))
  have hbe : b = e := sub_eq_zero.mp (square_zero (le_antisymm
    (by linarith only [hq', sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d),
      sq_nonneg (c-e), sq_nonneg (d-e)]) (sq_nonneg _)))
  have hsum' : a + b + c + d + e = 1 := by
    simpa [Fin.sum_univ_succ, a, b, c, d, e, add_assoc] using hsum
  have hcenter : a = 1 / 3 := by dsimp only [s] at ha'; linarith
  have hleaf : b = 1 / 6 := by linarith
  refine ⟨hcenter, ?_⟩
  intro i
  fin_cases i
  · exact hleaf
  · exact hbc.symm.trans hleaf
  · exact hbd.symm.trans hleaf
  · exact hbe.symm.trans hleaf

private theorem witness_sum {w : Pack → ℝ} (hw : w ∈ stdSimplex ℝ Pack)
    {v : TypeWitness} (hv : v.sound fun a => decide (0 < w a)) :
    (∑ i, w (v.vertices.get i)) = 1 := by
  rw [← sum_on_image v.vertices.get hv.1 w]
  · exact hw.2
  · intro a ha
    refine le_antisymm (le_of_not_gt fun hh => ?_) (hw.1 a)
    obtain ⟨i, hi⟩ := (hv.2.1 a).mp (decide_eq_true hh)
    exact ha i hi

private theorem starLaw_of_fixed_pair
    {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple) (hval : probability x = 1 / 3)
    (hp : PairCompletion (support x)) (hr : ¬ Rectangle (support x))
    (hfirst : fixedFirst ∈ support x) (hsecond : fixedSecond ∈ support x) :
    ∃ A, StarLaw x A := by
  classical
  let w : Pack → ℝ := x ∘ maskEquiv
  have hw : w ∈ stdSimplex ℝ Pack := ⟨fun _ => hx.1 _, (maskEquiv.sum_comp x).trans hx.2⟩
  have ha : Admissible (fun a => decide (0 < w a)) := by
    simpa [w] using mask_admissible hp hr
  have h0 : maskEquiv 0 = fixedFirst := by change maskTriple 0 = fixedFirst; decide
  have h19 : maskEquiv 19 = fixedSecond := by change maskTriple 19 = fixedSecond; decide
  obtain ⟨v, hv⟩ := support_type ha (by simpa [w, h0] using hfirst)
    (by simpa [w, h19] using hsecond)
  have hpw : maskProbability w = probability x := by
    unfold maskProbability probability
    apply Fintype.sum_equiv maskEquiv
    intro a
    apply Fintype.sum_equiv maskEquiv
    intro b
    apply Fintype.sum_equiv maskEquiv
    intro c
    simp only [mask_covers, w, Function.comp_apply]
  have hzero := maskProbability_eq_tensor hw hv
  rw [hpw, hval] at hzero
  have ht : trilinear (coverType v.row).tensor
      (fun i => w (v.vertices.get i)) (fun i => w (v.vertices.get i))
      (fun i => w (v.vertices.get i)) = 0 := by linarith
  have hpos (i : Fin (coverType v.row).order) : 0 < w (v.vertices.get i) :=
    of_decide_eq_true ((hv.2.1 _).mpr ⟨i, rfl⟩)
  have hsum := witness_sum hw hv
  have hrow : v.row = 4 := by
    by_contra hn
    have hne : (fun i => w (v.vertices.get i)) ≠ (0 : Fin (coverType v.row).order → ℝ) := by
      intro h
      simp [h] at hsum
    exact (nonstar_tensor_strict v.row hn _ (fun i => (hpos i).le) hne).ne' ht
  rcases v with ⟨row, V⟩
  change row = 4 at hrow
  subst row
  let T (i : Fin 5) := maskEquiv (V.get i)
  have hweights := star_tensor_eq_zero hpos hsum ht
  have hpair (i j : Fin 4) (hij : i ≠ j) : Covers (T 0) (T i.succ) (T j.succ) := by
    apply (mask_covers _ _ _).mp
    exact (covers_iff_hasEdge hv (0 : Fin 5) i.succ j.succ).trans
      ((star_hasEdge _ _ _).mpr
        (Or.inl ⟨rfl, Fin.succ_ne_zero _, Fin.succ_ne_zero _,
          fun hh => hij (Fin.succ_injective _ hh)⟩))
  have hleaves := leaves_of_pair_covers (T 0) (fun i => T i.succ) hpair
  have hsupport (B : Triple) : B ∈ support x ↔ ∃ i : Fin 5, T i = B := by
    obtain ⟨a, rfl⟩ := maskEquiv.surjective B
    constructor
    · intro hb
      obtain ⟨i, hi⟩ := (hv.2.1 a).mp (decide_eq_true ((mem_support x).mp hb))
      exact ⟨i, congrArg maskEquiv hi⟩
    · rintro ⟨i, hi⟩
      exact (mem_support x).mpr (of_decide_eq_true ((hv.2.1 a).mpr
        ⟨i, maskEquiv.injective hi⟩))
  refine ⟨T 0, fun B => ?_⟩
  by_cases hB : B = T 0
  · subst B
    rw [if_pos rfl]
    exact hweights.1
  · rw [if_neg hB]
    by_cases hd : Disjoint (T 0).val B.val
    · obtain ⟨i, rfl⟩ := (hleaves B).mpr hd
      rw [if_pos hd]
      exact hweights.2 i
    · rw [if_neg hd]
      apply le_antisymm _ (hx.1 B)
      apply le_of_not_gt
      intro hposB
      have hb := (mem_support x).mpr hposB
      obtain ⟨i, hi⟩ := (hsupport B).mp hb
      rcases Fin.eq_zero_or_eq_succ i with hi0 | ⟨j, rfl⟩
      · exact hB (hi0 ▸ hi.symm)
      · exact hd ((hleaves B).mp ⟨j, hi⟩)

private theorem starLaw_of_pairCompletion
    {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    (hm : ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x)
    (hval : probability x = 1 / 3) (hp : PairCompletion (support x)) :
    ∃ A, StarLaw x A := by
  obtain ⟨A, hA, B, hB, hAB⟩ := hasDisjointPair_of_max hx hm (ge_of_eq hval)
  obtain ⟨e, heA, heB⟩ := exists_relabel_disjoint_pair hAB
    (by decide : Disjoint fixedFirst.val fixedSecond.val)
  let r := relabel e
  let w := x ∘ r.symm
  have hw : w ∈ stdSimplex ℝ Triple := ⟨fun _ => hx.1 _, (r.symm.sum_comp x).trans hx.2⟩
  have hsupport : support w = (support x).map r.toEmbedding := by
    ext C
    simp [w, mem_map_equiv]
  have hpw : PairCompletion (support w) := by
    rw [hsupport]
    intro I hI J hJ hIJ
    obtain ⟨I', hI', rfl⟩ := mem_map.mp hI
    obtain ⟨J', hJ', rfl⟩ := mem_map.mp hJ
    obtain ⟨K, hK, hc⟩ := hp I' hI' J' hJ' (r.injective.ne_iff.mp hIJ)
    exact ⟨r K, mem_map.mpr ⟨K, hK, rfl⟩, (covers_relabel e I' J' K).mpr hc⟩
  have hrw : ¬ Rectangle (support w) := by
    intro hh
    apply no_rectangle_of_max hx hm hp
    have hh' := rectangle_relabel e.symm _ hh
    have hback : (support w).map (relabel e.symm).toEmbedding = support x := by
      rw [hsupport]
      ext C
      simp only [mem_map_equiv]
      change r.symm (r C) ∈ support x ↔ C ∈ support x
      rw [Equiv.symm_apply_apply]
    exact hback ▸ hh'
  have hwval : probability w = 1 / 3 :=
    (probability_relabel e.symm x).trans hval
  have hf : fixedFirst ∈ support w := by
    rw [← heA, hsupport]
    exact mem_map.mpr ⟨A, hA, rfl⟩
  have hs : fixedSecond ∈ support w := by
    rw [← heB, hsupport]
    exact mem_map.mpr ⟨B, hB, rfl⟩
  obtain ⟨C, hc⟩ := starLaw_of_fixed_pair hw hwval hpw hrw hf hs
  exact ⟨r.symm C, (starLaw_relabel e.symm).mp hc⟩

set_option maxHeartbeats 800000 in
/-- Any maximizing law with value one third is a star. The induction starts
from an arbitrary maximizing support and eliminates uncovered pairs. -/
private theorem starLaw_of_maximizer
    {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple)
    (hm : ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x)
    (hval : probability x = 1 / 3) :
    ∃ A, StarLaw x A := by
  let P (n : ℕ) : Prop := ∀ (z : Triple → ℝ), (support z).card = n →
    z ∈ stdSimplex ℝ Triple →
    (∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability z) →
    probability z = 1 / 3 → ∃ A, StarLaw z A
  have hall (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z hcard hz hmz hvz
      by_cases hc : PairCompletion (support z)
      · exact starLaw_of_pairCompletion hz hmz hvz hc
      · have hn : ∃ A ∈ support z, ∃ B ∈ support z,
            A ≠ B ∧ ¬ ∃ C ∈ support z, Covers A B C := by
          have h' : ∃ A, ∃ (_ : A ∈ support z), ∃ B, ∃ (_ : B ∈ support z),
              ∃ (_ : A ≠ B), ¬ ∃ C ∈ support z, Covers A B C := by
            simpa only [PairCompletion, not_forall] using hc
          obtain ⟨A, hA, B, hB, hAB, hh⟩ := h'
          exact ⟨A, hA, B, hB, hAB, hh⟩
        obtain ⟨A, hA, B, hB, hAB, hn⟩ := hn
        obtain ⟨hy, hs, hv⟩ := transfer_of_uncovered hz hmz hA hB hAB hn
        let y := transfer z A B
        have hsmaller : (support y).card < n := by
          rw [show y = transfer z A B from rfl, hs, ← hcard]
          exact card_erase_lt_of_mem hB
        have heq : probability y = probability z := hv (z B)
        obtain ⟨C, hc⟩ := ih _ hsmaller y rfl hy
          (fun w hw => heq.symm ▸ hmz w hw) (heq.trans hvz)
        exact False.elim (no_last_transfer hA hAB hs hv hc)
  exact hall _ x rfl hx hm hval

/-- The three-draw optimum for seven coupons in arXiv:2611.38970v1, §8. -/
theorem seven_coupon_three_draw_maximum :
    ∃ x ∈ stdSimplex ℝ Triple, probability x = 1 / 3 ∧
      ∀ y ∈ stdSimplex ℝ Triple, probability y ≤ probability x := by
  obtain ⟨x, hx, hxprob⟩ := exists_attaining_law
  refine ⟨x, hx, hxprob, fun y hy => ?_⟩
  rw [hxprob]
  apply upper_bound_of_mask_certificate _ y hy
  intro w hw ha h0 h19
  obtain ⟨v, hv⟩ := support_type ha (decide_eq_true h0) (decide_eq_true h19)
  let z := fun i => w (v.vertices.get i)
  have hn : 0 ≤ trilinear (coverType v.row).tensor z z z := by
    by_cases hr : v.row = 4
    · rcases v with ⟨row, V⟩
      change row = 4 at hr
      subst row
      exact centered_star_tensor z (fun i => hw.1 _)
    · apply le_of_lt (nonstar_tensor_strict v.row hr z (fun i => hw.1 _) ?_)
      intro hzero
      have hsum := witness_sum hw hv
      change (∑ i, z i) = 1 at hsum
      simp [hzero] at hsum
  change 0 ≤ trilinear (coverType v.row).tensor
    (fun i => w (v.vertices.get i)) (fun i => w (v.vertices.get i))
    (fun i => w (v.vertices.get i)) at hn
  rw [maskProbability_eq_tensor hw hv] at hn
  linarith

/-- The laws attaining the sharp bound are exactly the star laws. -/
theorem seven_coupon_probability_eq_third_iff_starLaw
    {x : Triple → ℝ} (hx : x ∈ stdSimplex ℝ Triple) :
    probability x = 1 / 3 ↔ ∃ A, StarLaw x A := by
  constructor
  · intro hval
    obtain ⟨y, _, hy, hmax⟩ := seven_coupon_three_draw_maximum
    exact starLaw_of_maximizer hx (fun w hw => (hmax w hw).trans_eq (hy.trans hval.symm)) hval
  · rintro ⟨A, hA⟩
    exact probability_of_starLaw hA

end ZderzhikovSupport
