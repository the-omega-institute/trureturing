/- GID: D5/S3/Combinatorics/Permutations/WeightedPermutationFailure
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/WeightedPermutationFailure
   mirror-E: none(waiver:symbolic-permutation-bounds)
   anchors: []
   utility: none
   digest: Failure counts from balanced relabelling and row exchanges in weighted permutation scores. -/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Omega original.

# Failure counts for weighted permutation assignments
-/

open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Combinatorics.Permutations.WeightedPermutationFailure

section Ordered

variable {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Scores for an assignment of labels to rows. -/
def score (a b : I → R) (C : I → I → R) (A : Equiv.Perm I) (k : I) : R :=
  b k + ∑ i, a i * C (A i) k

/-- The label at the distinguished row must strictly beat every other label. -/
def Wins (a b : I → R) (C : I → I → R) (x : I) (A : Equiv.Perm I) : Prop :=
  ∀ k, k ≠ A x → score a b C A k < score a b C A (A x)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_split_two [DecidableEq I] (x j : I) (hxj : x ≠ j) (f : I → R) :
    (∑ i, f i) = (∑ i ∈ (Finset.univ.erase x).erase j, f i) + f j + f x := by
  rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hxj.symm, Finset.mem_univ _⟩),
    Finset.sum_erase_add _ _ (Finset.mem_univ _)]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem swap_contrast [DecidableEq I] (a b : I → R) (C : I → I → R)
    (A : Equiv.Perm I) {x j : I} (hxj : x ≠ j) :
    (score a b C A (A x) - score a b C A (A j)) +
      (score a b C ((Equiv.swap x j).trans A) (A j) -
        score a b C ((Equiv.swap x j).trans A) (A x)) =
      (a x - a j) * (C (A x) (A x) + C (A j) (A j) - C (A x) (A j) - C (A j) (A x)) := by
  have unchanged (k : I) :
      ∑ i ∈ (Finset.univ.erase x).erase j, a i * C (A (Equiv.swap x j i)) k =
        ∑ i ∈ (Finset.univ.erase x).erase j, a i * C (A i) k := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp
      (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1]
  unfold score
  simp only [sum_split_two x j hxj]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [unchanged (A j), unchanged (A x)]
  ring

private theorem good_swap_product [DecidableEq I] (a b : I → R) (C : I → I → R)
    (A : Equiv.Perm I) {x j : I} (hxj : x ≠ j)
    (h : Wins a b C x A) (h' : Wins a b C x ((Equiv.swap x j).trans A)) :
      0 < (a x - a j) * (C (A x) (A x) + C (A j) (A j) - C (A x) (A j) - C (A j) (A x)) := by
  have h₁ := h (A j) (fun e ↦ hxj (A.injective e).symm)
  have h₂ := h' (A x) (by simpa using fun e : A x = A j ↦ hxj (A.injective e))
  rw [← swap_contrast a b C A hxj]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left] at h₂
  exact add_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)

end Ordered

section Balance

variable {S R T : Type*} [Fintype S] [Fintype T] [AddGroup T] [CommRing R]
  [LinearOrder R] [IsStrictOrderedRing R]

private def relabel [DecidableEq S] {pivot : S} (e : {i : S // i ≠ pivot} ≃ T)
    (m : S) (t : T) : Equiv.Perm S :=
  (Equiv.Perm.ofSubtype (e.permCongr.symm (Equiv.addRight t))).trans (Equiv.swap pivot m)

omit [Fintype S] [Fintype T] in
private theorem relabel_pivot [DecidableEq S] {pivot : S}
    (e : {i : S // i ≠ pivot} ≃ T) (m : S) (t : T) : relabel e m t pivot = m := by
  simp [relabel, Equiv.Perm.ofSubtype_apply_of_not_mem]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_off_pivot [DecidableEq S] (m : S) (f : S → R) :
    (∑ i : {i : S // i ≠ m}, f i) + f m = ∑ i, f i := by
  rw [← Finset.sum_subtype (Finset.univ.erase m) (by simp), Finset.sum_erase_add _ _ (Finset.mem_univ m)]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_relabel [DecidableEq S] {pivot : S} (e : {i : S // i ≠ pivot} ≃ T)
    (m : S) (i : {i : S // i ≠ pivot}) (f : S → R) :
    (∑ t, f (relabel e m t i)) + f m = ∑ j, f j := by
  let swapOff : {j : S // j ≠ pivot} ≃ {j : S // j ≠ m} :=
    (Equiv.swap pivot m).subtypeEquiv (fun j ↦ by
      have h : Equiv.swap pivot m j = m ↔ j = pivot := by
        constructor
        · intro hj
          exact (Equiv.swap pivot m).injective (hj.trans (Equiv.swap_apply_left pivot m).symm)
        · rintro rfl
          exact Equiv.swap_apply_left _ _
      exact (not_congr h).symm)
  let perm : T ≃ {j : S // j ≠ m} := ((Equiv.addLeft (e i)).trans e.symm).trans swapOff
  have h : (∑ t, f (relabel e m t i)) = ∑ j : {j : S // j ≠ m}, f j := by
    apply Fintype.sum_equiv perm
    intro t
    unfold relabel
    rw [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_of_mem (a := (i : S)) _ i.property]
    rfl
  rw [h, sum_off_pivot]

private theorem balanced_failure [DecidableEq S] [Nonempty T] {pivot : S}
    (e : {i : S // i ≠ pivot} ≃ T) (σ : Equiv.Perm S)
    (w b : S → R) (C : S → S → R)
    (hw : (∑ i : {i : S // i ≠ pivot}, w i) ≤ (Fintype.card T : R) * w pivot)
    (hC : ∑ m, (C m m - C m (σ m)) ≤ 0) :
    ∃ m t, b m + ∑ i, w i * C (relabel e m t i) m ≤
      b (σ m) + ∑ i, w i * C (relabel e m t i) (σ m) := by
  let D (m i : S) := C i m - C i (σ m)
  let off := ∑ i : {i : S // i ≠ pivot}, w i
  let q : R := Fintype.card T
  let gap (m : S) (t : T) := b m - b (σ m) + ∑ i, w i * D m (relabel e m t i)
  have row (m : S) :
      ∑ t, gap m t = q * (b m - b (σ m)) + q * w pivot * D m m +
        off * ((∑ i, D m i) - D m m) := by
    have hinner (t : T) :
        ∑ i, w i * D m (relabel e m t i) =
          (∑ i : {i : S // i ≠ pivot}, w i * D m (relabel e m t i)) + w pivot * D m m := by
      rw [← sum_off_pivot pivot, relabel_pivot]
    simp only [gap, hinner, ← add_assoc, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_comm]
    have hreindex (i : {i : S // i ≠ pivot}) :
        (∑ t, w i * D m (relabel e m t i)) = w i * ((∑ j, D m j) - D m m) := by
      rw [← Finset.mul_sum, eq_sub_of_add_eq (sum_relabel e m i (D m))]
    rw [Finset.sum_congr rfl (fun i _ ↦ hreindex i), ← Finset.sum_mul]
    ring
  have hb : ∑ m, (b m - b (σ m)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ b, sub_self]
  have hd : ∑ m, ∑ i, D m i = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    dsimp only [D]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (C i), sub_self]
  have total : ∑ m, ∑ t, gap m t ≤ 0 := by
    calc
      _ = ∑ m, (q * (b m - b (σ m)) + off * (∑ i, D m i) + (q * w pivot - off) * D m m) := by
        apply Finset.sum_congr rfl
        intro m _
        rw [row]
        ring
      _ = (q * w pivot - off) * ∑ m, D m m := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hb, hd, mul_zero, zero_add]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw) hC
  by_contra! none
  let : Nonempty S := ⟨pivot⟩
  have hpos : 0 < ∑ m, ∑ t, gap m t := by
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro m _
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro t _
    have h := none m t
    simpa only [gap, D, mul_sub, Finset.sum_sub_distrib, ← sub_add_sub_comm] using sub_pos.mpr h
  exact (not_lt_of_ge total) hpos

end Balance

section Count

variable {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Assignments whose chosen label is in the marked set and fails its designated comparison. -/
noncomputable def contrastFailures (a b : I → R) (C : I → I → R) (x : I)
    (S : Finset I) (σ : Equiv.Perm S) : Finset (Equiv.Perm I) := by
  classical
  exact Finset.univ.filter fun A => ∃ m : S, A x = m ∧
    score a b C A m ≤ score a b C A (σ m)

omit [IsStrictOrderedRing R] in
private theorem mem_contrastFailures (a b : I → R) (C : I → I → R) (x : I)
    (S : Finset I) (σ : Equiv.Perm S) (A : Equiv.Perm I) :
    A ∈ contrastFailures a b C x S σ ↔
      ∃ m : S, A x = m ∧ score a b C A m ≤ score a b C A (σ m) := by
  classical
  simp [contrastFailures]

private theorem anchor_card_le [DecidableEq I] (x y : I) :
    (Fintype.card I - 1).factorial ≤
      Fintype.card {A : Equiv.Perm I // A x = y} := by
  classical
  let P := {i : I // i ≠ x}
  let assign (A : Equiv.Perm P) : {A : Equiv.Perm I // A x = y} :=
    ⟨(Equiv.Perm.ofSubtype A).trans (Equiv.swap x y), by
      simp [Equiv.Perm.ofSubtype_apply_of_not_mem]⟩
  have hinj : Function.Injective assign := by
    intro A B h
    apply Equiv.Perm.ofSubtype_injective
    simpa only [assign, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] using
      congrArg (fun a : {A : Equiv.Perm I // A x = y} ↦ a.val.trans (Equiv.swap x y).symm) h
  have hcard : Fintype.card P = Fintype.card I - 1 := by
    rw [Fintype.card_subtype_compl (· = x), Fintype.card_subtype_eq x]
  simpa only [Fintype.card_perm, hcard] using Fintype.card_le_of_injective assign hinj

private theorem anchor_has_failure (a b : I → R) (C : I → I → R) (x : I)
    (S : Finset I) (σ : Equiv.Perm S)
    (ha : ∀ J : Finset I, x ∉ J → J.card = S.card - 1 →
      ∑ i ∈ J, a i ≤ (J.card : R) * a x)
    (hC : ∑ m : S, (C m m - C m (σ m)) ≤ 0)
    [DecidableEq I] {pivot : S} {T : Type*} [Fintype T] [AddGroup T] [Nonempty T]
    (e : {i : S // i ≠ pivot} ≃ T)
    (A : {A : Equiv.Perm I // A x = (pivot : I)}) :
    ∃ m t, A.val.trans (Equiv.Perm.ofSubtype (relabel e m t)) ∈
      contrastFailures a b C x S σ := by
  let w (i : I) := a (A.val.symm i)
  let B (m : S) (t : T) := A.val.trans (Equiv.Perm.ofSubtype (relabel e m t))
  let b' (k : S) := b k + ∑ i : {i : I // i ∉ S}, w i * C i k
  have score_eq (m k : S) (t : T) :
      score a b C (B m t) k = b' k + ∑ i : S, w i * C (relabel e m t i) k := by
    have pre (i : I) : B m t (A.val.symm i) = Equiv.Perm.ofSubtype (relabel e m t) i := by
      simp [B]
    unfold score
    rw [← Equiv.sum_comp A.val.symm (fun i ↦ a i * C (B m t i) k)]
    simp only [pre]
    have inside : (∑ i : S, w i * C (Equiv.Perm.ofSubtype (relabel e m t) (i : I)) k) =
        ∑ i : S, w i * C (relabel e m t i) k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Equiv.Perm.ofSubtype_apply_of_mem (a := (i : I)) _ i.property]
    have outside :
        (∑ i : {i : I // i ∉ S}, w i * C (Equiv.Perm.ofSubtype (relabel e m t) (i : I)) k) =
          ∑ i : {i : I // i ∉ S}, w i * C i k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem (a := (i : I)) _ i.property]
    have split :
        (∑ i : S, w i * C (Equiv.Perm.ofSubtype (relabel e m t) (i : I)) k) +
          (∑ i : {i : I // i ∉ S}, w i * C (Equiv.Perm.ofSubtype (relabel e m t) (i : I)) k) =
            ∑ i : I, w i * C (Equiv.Perm.ofSubtype (relabel e m t) i) k :=
      by
        let f (i : I) := w i * C (Equiv.Perm.ofSubtype (relabel e m t) i) k
        have hin : (∑ i ∈ S, f i) = ∑ i : S, f i :=
          Finset.sum_subtype S (fun _ ↦ Iff.rfl) f
        have hout : (∑ i ∈ Sᶜ, f i) = ∑ i : {i : I // i ∉ S}, f i :=
          Finset.sum_subtype Sᶜ (fun _ ↦ Finset.mem_compl) f
        exact (congrArg₂ (· + ·) hin.symm hout.symm).trans (Finset.sum_add_sum_compl S f)
    change b k + (∑ i : I, w i * C (Equiv.Perm.ofSubtype (relabel e m t) i) k) = _
    rw [← split, inside, outside]
    simp only [b']
    ac_rfl
  let other (i : {i : S // i ≠ pivot}) : I := A.val.symm (i : S)
  have hinj : Function.Injective other := fun _ _ h ↦
    Subtype.ext (Subtype.ext (A.val.symm.injective h))
  let J := Finset.univ.image other
  have hcard : J.card = Fintype.card T := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_congr e]
  have hsize : J.card = S.card - 1 := by
    rw [hcard, ← Fintype.card_congr e, Fintype.card_subtype_compl (· = pivot),
      Fintype.card_subtype_eq pivot, Fintype.card_coe]
  have hx : A.val.symm pivot = x := by
    exact (congrArg A.val.symm A.property).symm.trans (A.val.symm_apply_apply x)
  have hxJ : x ∉ J := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact i.property (Subtype.ext (A.val.symm.injective (hi.trans hx.symm)))
  have hw : (∑ i : {i : S // i ≠ pivot}, w i) ≤ (Fintype.card T : R) * w pivot := by
    have h := ha J hxJ hsize
    rw [hcard] at h
    dsimp [J] at h
    rw [Finset.sum_image (fun _ _ _ _ he ↦ hinj he)] at h
    dsimp [w]
    rw [hx]
    exact h
  obtain ⟨m, t, hm⟩ := balanced_failure e σ (fun i : S ↦ w i) b'
    (fun i k : S ↦ C i k) hw hC
  refine ⟨m, t, ?_⟩
  apply (mem_contrastFailures a b C x S σ _).mpr
  refine ⟨m, ?_, ?_⟩
  · simp only [Equiv.trans_apply, A.property]
    rw [Equiv.Perm.ofSubtype_apply_of_mem (a := (pivot : I)) _ pivot.property, relabel_pivot]
  · exact (score_eq m m t).trans_le (hm.trans_eq (score_eq m (σ m) t).symm)

private theorem balanced_card [DecidableEq I] {T : Type*} [Fintype T] [AddGroup T]
    [Nonempty T] (a b : I → R) (C : I → I → R) (x : I) (S : Finset I)
    (σ : Equiv.Perm S)
    (ha : ∀ J : Finset I, x ∉ J → J.card = S.card - 1 →
      ∑ i ∈ J, a i ≤ (J.card : R) * a x)
    (hC : ∑ m : S, (C m m - C m (σ m)) ≤ 0)
    (pivot : S) (e : {i : S // i ≠ pivot} ≃ T) :
    (Fintype.card I - 1).factorial ≤
      Fintype.card T * (contrastFailures a b C x S σ).card := by
  classical
  let F := contrastFailures a b C x S σ
  let Anchor := {A : Equiv.Perm I // A x = (pivot : I)}
  let ext (m : S) (t : T) : Equiv.Perm I := Equiv.Perm.ofSubtype (relabel e m t)
  have h (A : Anchor) : ∃ m t, A.val.trans (ext m t) ∈ F :=
    anchor_has_failure a b C x S σ ha hC e A
  choose m t ht using h
  let encode (A : Anchor) : T × ↥F := (t A, ⟨A.val.trans (ext (m A) (t A)), ht A⟩)
  have value (A : Anchor) :
      A.val.trans (ext (m A) (t A)) x = (m A : I) := by
    simp only [Equiv.trans_apply, A.property, ext]
    rw [Equiv.Perm.ofSubtype_apply_of_mem (a := (pivot : I)) _ pivot.property, relabel_pivot]
  have hinj : Function.Injective encode := by
    intro A B hab
    have ht' : t A = t B := congrArg Prod.fst hab
    have h' : A.val.trans (ext (m A) (t A)) = B.val.trans (ext (m B) (t B)) :=
      congrArg (fun z : T × ↥F ↦ z.2.val) hab
    have hm : m A = m B :=
      Subtype.ext ((value A).symm.trans ((congrArg (fun f : Equiv.Perm I ↦ f x) h').trans (value B)))
    rw [ht', hm] at h'
    apply Subtype.ext
    simpa only [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] using
      congrArg (fun f : Equiv.Perm I ↦ f.trans (ext (m B) (t B)).symm) h'
  exact (anchor_card_le x pivot).trans (by
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective encode hinj)

/-- The marked diagonal contrast bounds the number of failed comparisons for a row whose weight
dominates the average weight on every subset of other rows of the requisite size. -/
theorem contrast_failure_bound (a b : I → R) (C : I → I → R) (x : I)
    (S : Finset I) (σ : Equiv.Perm S) (hS : 2 ≤ S.card)
    (ha : ∀ J : Finset I, x ∉ J → J.card = S.card - 1 →
      ∑ i ∈ J, a i ≤ (J.card : R) * a x)
    (hC : ∑ m : S, (C m m - C m (σ m)) ≤ 0) :
    (Fintype.card I - 1).factorial ≤
      (S.card - 1) * (contrastFailures a b C x S σ).card := by
  classical
  obtain ⟨pivot, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let q := S.card - 1
  let pivot' : S := ⟨pivot, hp⟩
  let : NeZero q := ⟨by dsimp [q]; omega⟩
  have hcard : Fintype.card {i : S // i ≠ pivot'} = Fintype.card (ZMod q) := by
    rw [Fintype.card_subtype_compl (· = pivot'), Fintype.card_subtype_eq pivot',
      Fintype.card_coe, ZMod.card]
  let e := Fintype.equivOfCardEq hcard
  simpa only [ZMod.card] using balanced_card a b C x S σ ha hC pivot' e

end Count

/-- Interchange the labels at the two specified rows. -/
noncomputable def swapRows {I : Type*} (x j : I) (A : Equiv.Perm I) : Equiv.Perm I := by
  classical
  exact (Equiv.swap x j).trans A

private theorem swapRows_twice {I : Type*} (x j : I) (A : Equiv.Perm I) :
    swapRows x j (swapRows x j A) = A := by
  classical
  ext i
  simp [swapRows]

private noncomputable def rowPair {I : Type*} (x j : I) (A : Equiv.Perm I) :
    Finset (Equiv.Perm I) := by
  classical
  exact {A, swapRows x j A}

private theorem mem_rowPair {I : Type*} (x j : I) (A B : Equiv.Perm I) :
    B ∈ rowPair x j A ↔ B = A ∨ B = swapRows x j A := by
  classical
  simp [rowPair]

private theorem rowPair_swap {I : Type*} (x j : I) (A : Equiv.Perm I) :
    rowPair x j (swapRows x j A) = rowPair x j A := by
  ext B
  simp [mem_rowPair, swapRows_twice, or_comm]

/-- Unordered exchange pairs with both assignments present in the pool. -/
noncomputable def swapPairs {I : Type*} (x j : I) (P : Finset (Equiv.Perm I)) :
    Finset (Finset (Equiv.Perm I)) := by
  classical
  exact (P.filter fun A ↦ swapRows x j A ∈ P).image (rowPair x j)

/-- Failed assignments tagged by their query row. -/
noncomputable def failureEvents {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (a b C : I → I → R) (queries : Finset I)
    (P : Finset (Equiv.Perm I)) : Finset (Equiv.Perm I × I) := by
  classical
  exact (P ×ˢ queries).filter fun p ↦ ¬Wins (a p.2) (b p.2) C p.2 p.1

section Real

variable {I E : Type*} [Fintype I] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Query-dependent weights given by increasing functions of inner products. -/
def weights (u : I → E) (g : I → ℝ → ℝ) (x i : I) : ℝ :=
  g x (inner ℝ (u x) (u i))


/-- Four strict victories on a row-swap pair force positive contrasts in both
weights and in the common score table. -/
theorem swap_success (u : I → E) (g : I → ℝ → ℝ) (b C : I → I → ℝ)
    {x j : I} (hxj : x ≠ j) (hgx : StrictMono (g x)) (hgj : StrictMono (g j))
    (A : Equiv.Perm I) :
    let A' := swapRows x j A
    Wins (weights u g x) (b x) C x A → Wins (weights u g x) (b x) C x A' →
    Wins (weights u g j) (b j) C j A → Wins (weights u g j) (b j) C j A' →
    weights u g x j < weights u g x x ∧ weights u g j x < weights u g j j ∧
      C (A x) (A j) + C (A j) (A x) < C (A x) (A x) + C (A j) (A j) := by
  classical
  dsimp only
  intro hx hx' hj hj'
  let contrast := C (A x) (A x) + C (A j) (A j) - C (A x) (A j) - C (A j) (A x)
  have hpx : 0 < (weights u g x x - weights u g x j) * contrast :=
    good_swap_product _ _ _ _ hxj hx hx'
  have hpj : 0 < (weights u g j j - weights u g j x) * contrast := by
    have hp := good_swap_product _ _ _ A hxj.symm hj (by simpa only [swapRows, Equiv.swap_comm j x] using hj')
    convert hp using 1
    ring
  rcases mul_pos_iff.mp hpx with ⟨hax, hc⟩ | ⟨hax, hc⟩
  · have haj := pos_of_mul_pos_left hpj hc.le
    exact ⟨sub_pos.mp hax, sub_pos.mp haj, by dsimp [contrast] at hc; linarith⟩
  · have haj := neg_of_mul_pos_left hpj hc.le
    have h₁ := hgx.lt_iff_lt.mp (sub_neg.mp hax)
    have h₂ := hgj.lt_iff_lt.mp (sub_neg.mp haj)
    have hnorm : 0 ≤ inner ℝ (u x - u j) (u x - u j) := real_inner_self_nonneg
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hnorm
    exfalso
    linarith

/-- With a nonpositive self-weight contrast at the first row, each unordered
exchange pair forces a failed strict comparison at one of the two queried rows. -/
theorem pool_failure_bound (u : I → E) (g : I → ℝ → ℝ) (b C : I → I → ℝ)
    {x j : I} (hxj : x ≠ j) (hgx : StrictMono (g x)) (hgj : StrictMono (g j))
    (hweight : weights u g x x ≤ weights u g x j) (P : Finset (Equiv.Perm I)) :
    (swapPairs x j P).card ≤
      (failureEvents (weights u g) b C
        (by classical exact {x, j}) P).card := by
  classical
  let F := failureEvents (weights u g) b C {x, j} P
  have fail (pair : Finset (Equiv.Perm I)) (hp : pair ∈ swapPairs x j P) :
      ∃ p : Equiv.Perm I × I, p.1 ∈ pair ∧ p ∈ F := by
    simp only [swapPairs, Finset.mem_image, Finset.mem_filter] at hp
    obtain ⟨A, ⟨hA, hA'⟩, rfl⟩ := hp
    by_contra! no
    have win (B : Equiv.Perm I) (i : I) (hB : B ∈ rowPair x j A)
        (hBP : B ∈ P) (hi : i ∈ ({x, j} : Finset I)) :
        Wins (weights u g i) (b i) C i B := by
      by_contra hn
      exact no (B, i) hB (by simp [F, failureEvents, hBP, hi, hn])
    have h := swap_success u g b C hxj hgx hgj A
      (win A x (by simp [mem_rowPair]) hA (by simp))
      (win (swapRows x j A) x (by simp [mem_rowPair]) hA' (by simp))
      (win A j (by simp [mem_rowPair]) hA (by simp))
      (win (swapRows x j A) j (by simp [mem_rowPair]) hA' (by simp))
    exact (not_lt_of_ge hweight) h.1
  choose p hp using fail
  let encode (pair : ↥(swapPairs x j P)) : ↥F :=
    ⟨p pair pair.property, (hp pair pair.property).2⟩
  have recover (pair : ↥(swapPairs x j P)) :
      rowPair x j (encode pair).val.1 = pair.val := by
    have h := pair.property
    simp only [swapPairs, Finset.mem_image, Finset.mem_filter] at h
    obtain ⟨A, _, hA⟩ := h
    have inside := (hp pair pair.property).1
    change (encode pair).val.1 ∈ pair.val at inside
    rw [← hA] at inside
    rcases (mem_rowPair x j A _).mp inside with eq | eq
    · exact (congrArg (rowPair x j) eq).trans hA
    · exact (congrArg (rowPair x j) eq).trans ((rowPair_swap x j A).trans hA)
  have hinj : Function.Injective encode := fun _ _ h ↦ Subtype.ext
    ((recover _).symm.trans (h ▸ recover _))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode hinj

end Real

end D5.S3.Combinatorics.Permutations.WeightedPermutationFailure
