/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/SourcePolynomial
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Raising polynomials of bounded shapes and one-row extension. -/

import D5.S3.Combinatorics.Partitions.RaisingOperatorLaurent
import D5.S3.Combinatorics.Partitions.SquarefreeValues
import D5.S3.Combinatorics.Partitions.KPlancherel.WeakCovers

/-! Raising polynomials of bounded shapes and one-row extension. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

section SquarefreeCoefficients

open Omega.SquarefreeValues

def shiftedRow {l : List ℕ} (U : Finset (Fin l.length × Fin l.length))
    (a : Fin l.length) : ℤ :=
  (l.get a : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
    ((U.filter fun p => p.2 = a).card : ℤ)

theorem sum_shiftedRow {l : List ℕ} (U : Finset (Fin l.length × Fin l.length)) :
    (∑ a, shiftedRow U a) = (l.sum : ℤ) := by
  classical
  have hcard (f : Fin l.length × Fin l.length → Fin l.length) :
      ∑ a, ((U.filter fun p => f p = a).card : ℤ) = (U.card : ℤ) := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ (f p))]
  have hs : ∑ a : Fin l.length, l.get a = l.sum := by
    rw [← List.sum_ofFn, List.ofFn_get]
  simp only [shiftedRow, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Nat.cast_sum]
  rw [hs]
  push_cast
  rw [hcard Prod.fst, hcard Prod.snd, add_sub_cancel_right]

theorem rows_sum (m : Multiplicities k) : (rows m).sum = degree m := by
  have h (l : List (Fin k)) :
      (l.flatMap fun i => List.replicate (m i) (i.val + 1)).sum =
        (l.map fun i => (i.val + 1) * m i).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp [List.sum_append, ih, Nat.mul_comm]
  rw [rows, h, List.map_reverse, List.sum_reverse, degree]
  simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

theorem rows_sortedGE (m : Multiplicities k) : (rows m).SortedGE := by
  apply List.Pairwise.sortedGE
  rw [rows, List.pairwise_flatMap]
  refine ⟨fun _ _ => List.pairwise_replicate_of_refl, ?_⟩
  rw [List.pairwise_reverse]
  apply (List.pairwise_le_finRange k).imp
  intro a b hab x hx y hy
  rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
  exact Nat.add_le_add_right hab 1

theorem rows_split_at_width (m : Multiplicities k) (w : ℕ) :
    let A := (rows m).filter fun p => decide (w ≤ p)
    let B := (rows m).filter fun p => decide (p < w)
    rows m = A ++ B := by
  let A := (rows m).filter fun p => decide (w ≤ p)
  let B := (rows m).filter fun p => decide (p < w)
  change rows m = A ++ B
  have hperm : List.Perm (A ++ B) (rows m) := by
    have hp : (fun p => !decide (w ≤ p)) = (fun p => decide (p < w)) := by
      funext p
      by_cases h : w ≤ p <;> simp [h, Nat.lt_of_not_ge]
    simpa only [hp, A, B] using
      (List.filter_append_perm (fun p => decide (w ≤ p)) (rows m))
  refine List.Perm.eq_of_sortedGE (rows_sortedGE m) ?_ hperm.symm
  apply List.Pairwise.sortedGE
  rw [List.pairwise_append]
  refine ⟨(rows_sortedGE m).pairwise.filter _, (rows_sortedGE m).pairwise.filter _, ?_⟩
  intro a ha b hb
  have ha' : w ≤ a := by simpa [A] using (List.mem_filter.mp ha).2
  have hb' : b < w := by simpa [B] using (List.mem_filter.mp hb).2
  omega

theorem rows_add_rectangle_split (m : Multiplicities k) (i : Fin k) :
    let w := i.val + 1
    let A := (rows m).filter fun p => decide (w ≤ p)
    let B := (rows m).filter fun p => decide (p < w)
    rows (fun j => m j + rectangle i j) =
      A ++ List.replicate (k - i.val) w ++ B := by
  classical
  let w := i.val + 1
  let A := (rows m).filter fun p => decide (w ≤ p)
  let B := (rows m).filter fun p => decide (p < w)
  let C := List.replicate (k - i.val) w
  change rows (fun j => m j + rectangle i j) = A ++ C ++ B
  have hA (a : ℕ) (ha : a ∈ A) : w ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
  have hB (b : ℕ) (hb : b ∈ B) : b < w := of_decide_eq_true (List.mem_filter.mp hb).2
  have hC (a : ℕ) (ha : a ∈ C) : a = w := List.eq_of_mem_replicate ha
  have hsorted : (A ++ C ++ B).SortedGE := by
    apply List.Pairwise.sortedGE
    rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨(rows_sortedGE m).pairwise.filter _, List.pairwise_replicate_of_refl, ?_⟩,
      (rows_sortedGE m).pairwise.filter _, ?_⟩
    · intro a ha c hc
      rw [hC c hc]
      exact hA a ha
    · intro a ha b hb
      have hbw := hB b hb
      obtain ha | ha := List.mem_append.mp ha
      · exact hbw.le.trans (hA a ha)
      · rw [hC a ha]
        exact hbw.le
  refine List.Perm.eq_of_sortedGE (rows_sortedGE _) hsorted (List.perm_iff_count.mpr ?_)
  intro p
  have hsplit : rows m = A ++ B := rows_split_at_width m w
  have hold : (rows m).count p = A.count p + B.count p := by
    rw [hsplit, List.count_append]
  simp only [List.count_append]
  have hsum : A.count p + C.count p + B.count p = (rows m).count p + C.count p := by omega
  rw [hsum]
  by_cases hp : 0 < p ∧ p ≤ k
  · let j : Fin k := ⟨p - 1, by omega⟩
    have hj : j.val + 1 = p := by dsimp [j]; omega
    rw [← hj, count_rows, count_rows]
    congr 1
    dsimp only [C, w]
    rw [← rows_rectangle i, count_rows]
  · have hout (m' : Multiplicities k) : p ∉ rows m' := by
      intro hm'
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hm'
      have hval := j.isLt
      have he := List.eq_of_mem_replicate hj
      exact hp ⟨by omega, by omega⟩
    dsimp only [C, w]
    rw [← rows_rectangle i, List.count_eq_zero.mpr (hout _), List.count_eq_zero.mpr (hout _),
      List.count_eq_zero.mpr (hout _), Nat.add_zero]


def leftRow (A B : List ℕ) (u : Fin A.length) : Fin (A ++ B).length :=
  ⟨u.val, by simp; omega⟩

def rightRow (A B : List ℕ) (u : Fin B.length) : Fin (A ++ B).length :=
  ⟨A.length + u.val, by simp⟩

@[simp] theorem get_leftRow (A B : List ℕ) (u : Fin A.length) :
    (A ++ B).get (leftRow A B u) = A.get u :=
  List.getElem_append_left u.isLt

@[simp] theorem get_rightRow (A B : List ℕ) (u : Fin B.length) :
    (A ++ B).get (rightRow A B u) = B.get u :=
  by
    change (A ++ B)[A.length + u.val] = B[u.val]
    rw [List.getElem_append_right (by omega)]
    congr 1
    omega

@[simp] theorem get_rectRow (t w : ℕ) (a : Fin (List.replicate t w).length) :
    (List.replicate t w).get a = w :=
  List.eq_of_mem_replicate (List.get_mem _ _)

def crossThreshold (k : ℕ) (A : List ℕ) (u : Fin A.length) : ℤ :=
  (u.val : ℤ) + k - A.get u - A.length + 1

theorem crossThreshold_strictMono (k : ℕ) {A : List ℕ} (hA : A.SortedGE) :
    StrictMono (crossThreshold k A) := by
  intro u v huv
  have hvu : A.get v ≤ A.get u := hA.pairwise.rel_get_of_lt huv
  have h : u.val < v.val := huv
  unfold crossThreshold
  omega

theorem crossThreshold_le_height (k w t : ℕ) {A : List ℕ}
    (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) (u : Fin A.length) :
    crossThreshold k A u ≤ (t : ℤ) - 1 := by
  have hw := hA (A.get u) (List.get_mem A u)
  have hu := u.isLt
  unfold crossThreshold
  omega

noncomputable def incomingRows (k : ℕ) (A : List ℕ) (a : ℕ) : Finset (Fin A.length) :=
  Finset.univ.filter fun u => (a : ℤ) < crossThreshold k A u

theorem card_incomingRows_lt (k w t : ℕ) {A : List ℕ}
    (hs : A.SortedGE) (hA : ∀ p ∈ A, w ≤ p) (ht : w + t = k + 1) (a : Fin t) :
    (incomingRows k A a.val).card < t - a.val := by
  classical
  have ha := a.isLt
  have hcard :
      (incomingRows k A a.val).card ≤ (Finset.range (t - a.val - 1)).card := by
    apply Finset.card_le_card_of_injOn
      (fun u => (crossThreshold k A u - a.val - 1).toNat)
    · intro u hu
      have hlt : (a.val : ℤ) < crossThreshold k A u :=
        (Finset.mem_filter.mp hu).2
      have hle := crossThreshold_le_height k w t hA ht u
      change (crossThreshold k A u - a.val - 1).toNat ∈ Finset.range _
      apply Finset.mem_range.mpr
      omega
    · intro u hu v hv he
      have hltu : (a.val : ℤ) < crossThreshold k A u :=
        (Finset.mem_filter.mp hu).2
      have hltv : (a.val : ℤ) < crossThreshold k A v :=
        (Finset.mem_filter.mp hv).2
      apply (crossThreshold_strictMono k hs).injective
      change (crossThreshold k A u - a.val - 1).toNat =
        (crossThreshold k A v - a.val - 1).toNat at he
      omega
  rw [Finset.card_range] at hcard
  omega

theorem raisingPairs_append_cross (k : ℕ) (A B : List ℕ)
    (u : Fin A.length) (b : Fin B.length) :
    (leftRow A B u, rightRow A B b) ∈ raisingPairs k (A ++ B) ↔
      (b.val : ℤ) < crossThreshold k A u := by
  have hu := u.isLt
  simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, get_leftRow]
  simp only [Fin.lt_def, leftRow, rightRow, crossThreshold]
  omega

theorem raisingPairs_rectangle_edges (k w t : ℕ) (A B : List ℕ)
    (ht : w + t = k + 1) (hA : ∀ p ∈ A, w ≤ p) :
    let C := List.replicate t w
    let u₀ := fun u : Fin A.length => leftRow (A ++ C) B (leftRow A C u)
    let a₀ := fun a : Fin C.length => leftRow (A ++ C) B (rightRow A C a)
    let b₀ := fun b : Fin B.length => rightRow (A ++ C) B b
    (∀ u a, (u₀ u, a₀ a) ∈ raisingPairs k (A ++ C ++ B) ↔
      (a.val : ℤ) < crossThreshold k A u) ∧
    (∀ a b, (a₀ a, b₀ b) ∈ raisingPairs k (A ++ C ++ B) ↔ b.val < a.val) ∧
    (∀ u b, (u₀ u, b₀ b) ∉ raisingPairs k (A ++ C ++ B)) ∧
    (∀ a a', (a₀ a, a₀ a') ∈ raisingPairs k (A ++ C ++ B) ↔ a < a') := by
  dsimp only
  simp only [raisingPairs, Finset.mem_filter, Finset.mem_univ, true_and, get_leftRow,
    get_rightRow, get_rectRow]
  simp only [List.length_append, List.length_replicate, Fin.lt_def, leftRow, rightRow,
    crossThreshold]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u a
    have hu := u.isLt
    omega
  · intro a b
    have ha := a.isLt
    simp only [List.length_replicate] at ha
    omega
  · intro u b
    have hu := u.isLt
    have hw := hA (A.get u) (List.get_mem A u)
    omega
  · intro a a'
    have ha' := a'.isLt
    simp only [List.length_replicate] at ha'
    omega


variable (σ : Type*) [Fintype σ] [DecidableEq σ]

noncomputable def completeAt (z : ℤ) : MvPolynomial σ ℚ :=
  if z < 0 then 0 else MvPolynomial.hsymm σ ℚ z.toNat

theorem completeAt_hasValue (z : ℤ) :
    HasValue (completeAt σ z) z.toNat (reciprocalFactorial z) := by
  by_cases hz : z < 0
  · simp [completeAt, Omega.RaisingOperatorDeterminant.reciprocalFactorial, hz, HasValue]
  · simpa only [completeAt, Omega.RaisingOperatorDeterminant.reciprocalFactorial,
      ite_eq_right hz] using hasValue_hsymm (σ := σ) z.toNat

noncomputable def raisingPolynomialRows (k : ℕ) (l : List ℕ) : MvPolynomial σ ℚ := by
  classical
  exact ∑ U ∈ (raisingPairs k l).powerset, MvPolynomial.C ((-1 : ℚ) ^ U.card) *
    ∏ a : Fin l.length, completeAt σ (shiftedRow U a)

/-- Eq. (3) in the finite alphabet, with h₀ = 1 and hᵣ = 0 for r < 0. -/
noncomputable def sourcePolynomial (m : Multiplicities k) : MvPolynomial σ ℚ :=
  raisingPolynomialRows σ k (rows m)

/-- The ordinary Schur polynomial of the rectangle, in Jacobi–Trudi form. -/
noncomputable def rectangleSchur (i : Fin k) : MvPolynomial σ ℚ :=
  (Matrix.of fun a b : Fin (k - i.val) =>
    completeAt σ ((i.val : ℤ) + 1 + a.val - b.val)).det

theorem sourcePolynomial_rectangle (i : Fin k) :
    sourcePolynomial σ (rectangle i) = rectangleSchur σ i := by
  classical
  unfold sourcePolynomial raisingPolynomialRows rectangleSchur
  simp only [map_pow, map_neg, map_one]
  exact rectangle_raising_sum_eq_det i (completeAt σ)

open Omega.RaisingOperatorDeterminant

def rowEdge (k : ℕ) (l : List ℕ) (a b : Fin l.length) : Prop :=
  a < b ∧ b.val + l.get a ≤ a.val + k

private instance (k : ℕ) (l : List ℕ) : DecidableRel (rowEdge k l) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

theorem raisingPolynomialRows_eq_exteriorEval
    {α G : Type*} [Fintype α] [AddCommGroup G]
    (k : ℕ) (l : List ℕ) (d : α ≃ Fin l.length) (F : (Fin l.length → ℤ) →+ G)
    (v : α → G) (g : G → MvPolynomial σ ℚ)
    (hv : ∀ a, F (Pi.single (d a) 1) = v a)
    (hg : ∀ δ, g (F δ) = ∏ a : Fin l.length, completeAt σ ((l.get a : ℤ) + δ a)) :
    raisingPolynomialRows σ k l = exteriorEval g
      (rootFactors (fun a b => rowEdge k l (d a) (d b)) v) := by
  classical
  symm
  have he : v = fun a => F (Pi.single (d a) 1) := funext fun a => (hv a).symm
  rw [he, eval_reindexed_rootFactors (rowEdge k l) d F g]
  unfold raisingPolynomialRows
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hg]
  simp only [map_pow, map_neg, map_one, shiftedRow, add_sub_assoc]

def appendRowEquiv (A B : List ℕ) :
    Fin A.length ⊕ Fin B.length ≃ Fin (A ++ B).length :=
  finSumFinEquiv.trans (finCongr (List.length_append (as := A) (bs := B)).symm)

abbrev ExteriorRows (A B : List ℕ) := Fin A.length ⊕ Fin B.length

def appendedWidth (A B : List ℕ) : ExteriorRows A B → ℕ :=
  Sum.elim A.get B.get

private theorem exteriorEval_append_one {R G ι : Type*} [CommRing R] [AddCommGroup G]
    (s : Finset ι) (x : ι → G) (g : G → R) (f : ℤ → R)
    (hzero : f 0 = 1) (hneg : ∀ z < 0, f z = 0) (p : AddMonoidAlgebra R G) :
    exteriorEval (fun e : G × ℤ => g e.1 * f (1 + e.2))
        (AddMonoidAlgebra.mapDomainRingHom R (AddMonoidHom.inl G ℤ) p *
          ∏ a ∈ s, (1 - exponentMonomial (x a, (-1 : ℤ)))) =
      f 1 * exteriorEval g p -
        ∑ a ∈ s, exteriorEval (fun e => g (e + x a)) p := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, mul_add, hp, hq, Finset.sum_add_distrib]
    abel
  | single v c =>
    let C : R →+* AddMonoidAlgebra R (G × ℤ) := AddMonoidAlgebra.singleZeroRingHom
    have hsign (n : ℕ) : (-1 : AddMonoidAlgebra R (G × ℤ)) ^ n =
        AddMonoidAlgebra.single 0 ((-1 : R) ^ n) := by
      change _ = C _
      rw [map_pow, map_neg, map_one]
    change exteriorEval _ (AddMonoidAlgebra.mapDomain (AddMonoidHom.inl G ℤ)
      (AddMonoidAlgebra.single v c) * _) = _
    rw [AddMonoidAlgebra.mapDomain_single, Finset.prod_sub, Finset.mul_sum, map_sum]
    have hfst (U : Finset ι) :
        (∑ a ∈ U, (x a, (-1 : ℤ))).1 = ∑ a ∈ U, x a := by
      change AddMonoidHom.fst G ℤ (∑ a ∈ U, (x a, (-1 : ℤ))) = _
      rw [map_sum]
      rfl
    have hsnd (U : Finset ι) :
        (∑ a ∈ U, (x a, (-1 : ℤ))).2 = -(U.card : ℤ) := by
      change AddMonoidHom.snd G ℤ (∑ a ∈ U, (x a, (-1 : ℤ))) = _
      simp [map_sum, AddMonoidHom.snd, Finset.sum_const]
    simp only [hsign, exponentMonomial, Finset.prod_const_one, AddMonoidAlgebra.prod_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidHom.inl_apply, mul_one,
      exteriorEval, AddMonoidAlgebra.liftNC_single, AddMonoidHom.id_apply,
      Multiplicative.toAdd, Equiv.symm_apply_apply, Prod.fst_add, Prod.snd_add, zero_add,
      hfst, hsnd]
    let term (U : Finset ι) :=
      c * (-1 : R) ^ U.card * (g (v + ∑ a ∈ U, x a) * f (1 - U.card))
    have hsum :
        (∑ U ∈ s.powerset, term U) =
          ∑ U ∈ s.powersetCard 0 ∪ s.powersetCard 1, term U := by
      symm
      apply Finset.sum_subset
      · intro U hU
        rcases Finset.mem_union.mp hU with hU | hU
        · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
        · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1
      · intro U hU hout
        have hcard : 1 < U.card := by
          by_contra! hcard
          have hc : U.card = 0 ∨ U.card = 1 := by omega
          exact hout (Finset.mem_union.mpr (hc.imp
            (fun h => Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hU, h⟩)
            (fun h => Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hU, h⟩)))
        simp [term, hneg _ (by omega : (1 : ℤ) - U.card < 0)]
    change (∑ U ∈ s.powerset, term U) = _
    rw [hsum, Finset.sum_union (Finset.disjoint_powersetCard_of_ne (by decide) s s),
      Finset.powersetCard_zero, Finset.powersetCard_one, Finset.sum_map]
    simp only [term, Finset.sum_singleton, Finset.card_empty, Finset.sum_empty, add_zero,
      Nat.cast_zero, sub_zero, pow_zero, mul_one, Finset.card_singleton, Function.Embedding.coeFn_mk,
      Nat.cast_one, sub_self, hzero, pow_one, mul_neg]
    simp only [neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1
    ring

noncomputable def rowShiftEval (A : List ℕ) (e : Fin A.length → ℤ) :
    MvPolynomial σ ℚ :=
  ∏ a : Fin A.length, completeAt σ ((A.get a : ℤ) + e a)

noncomputable def rowRaisingProduct (k : ℕ) (A : List ℕ) :
    AddMonoidAlgebra (MvPolynomial σ ℚ) (Fin A.length → ℤ) :=
  rootFactors (rowEdge k A) fun a => Pi.single a 1

noncomputable def raisingPolynomialRowsShifted (k : ℕ) (A : List ℕ)
    (e : Fin A.length → ℤ) : MvPolynomial σ ℚ :=
  exteriorEval (fun v => rowShiftEval σ A (v + e)) (rowRaisingProduct σ k A)

private theorem raisingPolynomialRowsShifted_zero (k : ℕ) (A : List ℕ) :
    raisingPolynomialRowsShifted σ k A 0 = raisingPolynomialRows σ k A := by
  simp only [raisingPolynomialRowsShifted, add_zero]
  symm
  exact raisingPolynomialRows_eq_exteriorEval σ k A (Equiv.refl _)
    (AddMonoidHom.id _) (fun a => Pi.single a 1) (rowShiftEval σ A)
    (fun _ => rfl) (fun _ => rfl)

/-- The length-one row selects either no incoming root or one incoming root.
All selections of two or more evaluate to zero at the appended coordinate. -/
theorem raisingPolynomialRows_append_one (k : ℕ) (A : List ℕ) :
    MvPolynomial.hsymm σ ℚ 1 * raisingPolynomialRows σ k A =
      raisingPolynomialRows σ k (A ++ [1]) +
        ∑ a ∈ incomingRows k A 0, raisingPolynomialRowsShifted σ k A (Pi.single a 1) := by
  classical
  let B : List ℕ := [1]
  let : Unique (Fin B.length) := inferInstanceAs (Unique (Fin 1))
  let last : Fin B.length := 0
  let G := Fin A.length → ℤ
  let F : (Fin (A ++ B).length → ℤ) →+ G × ℤ :=
    { toFun := fun e => (fun a => e (leftRow A B a), e (rightRow A B last))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let d := appendRowEquiv A B
  let v : ExteriorRows A B → G × ℤ :=
    Sum.elim (fun a => (Pi.single a 1, 0)) (fun _ => (0, 1))
  let g := rowShiftEval σ A
  let f := completeAt σ
  have hleft (a b : Fin A.length) : leftRow A B a = leftRow A B b ↔ a = b := by
    change d (.inl a) = d (.inl b) ↔ a = b
    rw [d.injective.eq_iff, Sum.inl.injEq]
  have hmix (a : Fin A.length) (b : Fin B.length) : leftRow A B a ≠ rightRow A B b := by
    intro h
    have h' : d (.inl a) = d (.inr b) := h
    exact Sum.inl_ne_inr (d.injective h')
  have hbasis (a : ExteriorRows A B) : F (Pi.single (d a) 1) = v a := by
    cases a with
    | inl a =>
      apply Prod.ext
      · funext b
        change (Pi.single (leftRow A B a) 1 : Fin (A ++ B).length → ℤ) (leftRow A B b) =
          (Pi.single a 1 : G) b
        simp only [Pi.single_apply, hleft]
      · change (Pi.single (leftRow A B a) 1 : Fin (A ++ B).length → ℤ) (rightRow A B last) = 0
        simp [Pi.single_apply, (hmix a last).symm]
    | inr b =>
      have hb : b = last := Subsingleton.elim _ _
      subst b
      apply Prod.ext
      · funext a
        change (Pi.single (rightRow A B last) 1 : Fin (A ++ B).length → ℤ) (leftRow A B a) = 0
        simp [Pi.single_apply, hmix a last]
      · exact Pi.single_eq_same _ _
  have heval (e : Fin (A ++ B).length → ℤ) :
      g (F e).1 * f (1 + (F e).2) =
        ∏ a : Fin (A ++ B).length, completeAt σ (((A ++ B).get a : ℤ) + e a) := by
    rw [← d.prod_comp, Fintype.prod_sum_type]
    have hlast (b : Fin B.length) : b = last := Subsingleton.elim _ _
    change g (F e).1 * f (1 + (F e).2) =
      (∏ a : Fin A.length, f (((A ++ B).get (leftRow A B a) : ℤ) + e (leftRow A B a))) *
        ∏ b : Fin B.length, f (((A ++ B).get (rightRow A B b) : ℤ) + e (rightRow A B b))
    simp only [g, f, rowShiftEval, F, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      get_leftRow, get_rightRow]
    congr 1
    rw [Fintype.prod_unique]
    simp [hlast, B, last]
  have hOld (a b : Fin A.length) :
      rowEdge k (A ++ B) (d (.inl a)) (d (.inl b)) ↔ rowEdge k A a b := by
    change rowEdge k (A ++ B) (leftRow A B a) (leftRow A B b) ↔ rowEdge k A a b
    simp only [rowEdge, get_leftRow, Fin.lt_def]
    rfl
  have hCross (a : Fin A.length) (b : Fin B.length) :
      rowEdge k (A ++ B) (d (.inl a)) (d (.inr b)) ↔ a ∈ incomingRows k A 0 := by
    have hb : b.val = 0 := by have := b.isLt; change b.val < 1 at this; omega
    have ht := raisingPairs_append_cross k A B a b
    change rowEdge k (A ++ B) (leftRow A B a) (rightRow A B b) ↔ a ∈ incomingRows k A 0
    simpa [rowEdge, raisingPairs, incomingRows, hb] using ht
  have hBack (a : Fin B.length) (b : ExteriorRows A B) :
      ¬ rowEdge k (A ++ B) (d (.inr a)) (d b) := by
    intro h
    have hlt := Fin.lt_def.mp h.1
    cases b with
    | inl b =>
      have hb := b.isLt
      change A.length + a.val < b.val at hlt
      omega
    | inr b =>
      have hab : a = b := Subsingleton.elim _ _
      simp [hab] at hlt
  have hGraph :
      rootFactors (R := MvPolynomial σ ℚ) (fun a b => rowEdge k (A ++ B) (d a) (d b)) v =
        AddMonoidAlgebra.mapDomainRingHom _ (AddMonoidHom.inl G ℤ) (rowRaisingProduct σ k A) *
          ∏ a ∈ incomingRows k A 0, (1 - exponentMonomial (Pi.single a 1, (-1 : ℤ))) := by
    have hmap (e : G) :
        AddMonoidAlgebra.mapDomainRingHom (MvPolynomial σ ℚ) (AddMonoidHom.inl G ℤ)
          (exponentMonomial e) = exponentMonomial (e, (0 : ℤ)) := by
      exact AddMonoidAlgebra.mapDomain_single
    conv_lhs => unfold rootFactors
    rw [Fintype.prod_sum_type]
    simp only [hBack, ite_false, Finset.prod_const_one, mul_one]
    simp only [Fintype.prod_sum_type, hOld, hCross, v, Sum.elim_inl, Sum.elim_inr,
      Prod.mk_sub_mk, sub_zero, zero_sub, Fintype.prod_unique]
    rw [Finset.prod_mul_distrib]
    congr 1
    · unfold rowRaisingProduct rootFactors
      rw [map_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun b _ => ?_
      by_cases h : rowEdge k A a b
      · rw [ite_eq_left h, ite_eq_left h, map_sub, map_one, hmap]
      · rw [ite_eq_right h, ite_eq_right h, map_one]
    · rw [← Finset.prod_filter]
      simp
  have hnew := raisingPolynomialRows_eq_exteriorEval σ k (A ++ B) d F v
    (fun e => g e.1 * f (1 + e.2)) hbasis heval
  have hzero : f 0 = 1 := by simp [f, completeAt]
  have hneg (z : ℤ) (hz : z < 0) : f z = 0 := by simp [f, completeAt, hz]
  have hsplit := exteriorEval_append_one (incomingRows k A 0) (fun a => Pi.single a 1)
    g f hzero hneg (rowRaisingProduct σ k A)
  rw [hGraph, hsplit] at hnew
  have hold : exteriorEval g (rowRaisingProduct σ k A) = raisingPolynomialRows σ k A := by
    simpa only [raisingPolynomialRowsShifted, add_zero] using raisingPolynomialRowsShifted_zero σ k A
  have hone : f 1 = MvPolynomial.hsymm σ ℚ 1 := by simp [f, completeAt]
  rw [hold, hone] at hnew
  change raisingPolynomialRows σ k (A ++ [1]) = _ at hnew
  unfold raisingPolynomialRowsShifted
  rw [hnew]
  abel

end SquarefreeCoefficients

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
