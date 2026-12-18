/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/DiamondCapLabelledDeficit
   mirror-E: none(waiver:literal-signed-diamond-sampler)
   anchors: []
   utility: none
   digest: The prescribed labelled cap-set fibre in the literal cyclic diamond model has an exact product deficit polynomial. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondMarkInventory
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open Polynomial DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
namespace DiamondCapLabelledDeficit

private def exteriorHead {n : ℕ} (i : Fin (n+2)) : Fin (n+2) :=
  ⟨(i.val+1) % (n+2), Nat.mod_lt _ (by omega)⟩

private def exteriorTail {n : ℕ} (w : Fin (n+2) → Fin 64) (i : Fin (n+2)) : List (Fin 64) :=
  List.ofFn fun a : Fin n => w ⟨(i.val+2+a.val) % (n+2), Nat.mod_lt _ (by omega)⟩

/-- The literal cyclic readout of the original 64-flag word, with all
exteriors in successor order. -/
noncomputable def literalOwnedMarkTotal {n : ℕ} (w : Fin (n+2) → Fin 64) : ℕ :=
  ∑ i, ownedMarkCount (w i) (rawConsWord (w (exteriorHead i)) (exteriorTail w i))

private theorem exterior_mem {n : ℕ} (w : Fin (n+2) → Fin 64) (i j : Fin (n+2))
    (hji : j ≠ i) : w j ∈ w (exteriorHead i) :: exteriorTail w i := by
  let j' := j - i
  have hj' : j' ≠ 0 := sub_ne_zero.mpr hji
  have hx : i + j' = j := by simp [j', add_comm i]
  obtain ⟨a, ha⟩ : ∃ a : Fin (n+1), a.succ = j' := by
    exact ⟨j'.pred hj', Fin.succ_pred _ _⟩
  have him : i + a.succ = j := ha ▸ hx
  refine Fin.cases ?_ (fun b => ?_) a him
  · intro h0
    apply List.mem_cons.mpr
    left
    congr 1
    exact h0.symm
  · intro hb
    apply List.mem_cons.mpr
    right
    apply List.mem_ofFn.mpr
    refine ⟨b, ?_⟩
    congr 1
    apply Fin.ext
    have hv := congrArg Fin.val hb
    change (i.val+(b.val+1+1)) % (n+2) = j.val at hv
    simpa only [Nat.add_assoc, Nat.add_comm 2 b.val] using hv

private theorem literalOwnedMarkTotal_eq_local_sum {n : ℕ} (w : Fin (n+2) → Fin 64)
    (h : 2 ≤ (Finset.univ.filter fun i => returnType (w i) = 2).card) :
    literalOwnedMarkTotal w = ∑ i, ownedMarkCount (w i) (state 2) := by
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨j,hj,hji⟩ : ∃ j, returnType (w j) = 2 ∧ j ≠ i := by
    by_contra! hn
    have hs : (Finset.univ.filter fun j => returnType (w j) = 2) ⊆ {i} := by
      intro j hj
      exact Finset.mem_singleton.mpr (hn j (Finset.mem_filter.mp hj).2)
    have hc := Finset.card_le_card hs
    rw [Finset.card_singleton] at hc
    omega
  have hmem : 2 ∈ ((w (exteriorHead i) :: exteriorTail w i).map returnType) :=
    List.mem_map.mpr ⟨w j, exterior_mem w i j hji, hj⟩
  have hp : 0 < caps ((w (exteriorHead i) :: exteriorTail w i).map returnType) :=
    List.count_pos_iff.mpr hmem
  rw [ownedMarkCountExact]
  dsimp only [encoded]
  split
  · rename_i hzero
    exact False.elim (hp.ne' hzero)
  · rfl



noncomputable abbrev localLoss (w : Fin 64) : Nat :=
  6 - ownedMarkCount w (state 2)

private theorem typeLoss_table (t : Kind) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => returnType w = t),
      (X : ℕ[X]) ^ localLoss w) =
    if t = 2 then 18*X^5 else 4+8*X^3+4*X^4+7*X^5 := by
  classical
  let f := Finset.univ.filter (fun w : Fin 64 => returnType w = t)
  have hb (w : Fin 64) : ownedMarkCount w (state 2) ≤ 6 := by
    unfold ownedMarkCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 6)
  let d (w : Fin 64) : Fin 7 := ⟨ownedMarkCount w (state 2), Nat.lt_succ_of_le (hb w)⟩
  calc
    _ = ∑ j : Fin 7, ∑ w ∈ f with d w = j, (X : ℕ[X]) ^ (6-j.val) :=
      (Finset.sum_fiberwise' f d (fun j => (X : ℕ[X]) ^ (6-j.val))).symm
    _ = _ := by
      have h (j : Fin 7) :
          (f.filter fun w => d w = j) =
            Finset.univ.filter (fun w : Fin 64 => returnType w = t ∧
                ownedMarkCount w (state 2)=j.val) := by
        ext w
        simp [f,d, Fin.ext_iff]
      have hm := DiamondLiteralMarkTable.inventory_of_exterior t 2 []
      dsimp only at hm
      have hk : encoded (caps ([(2 : Fin 64)].map returnType))
          (swaps ([(2 : Fin 64)].map returnType)) = 2 := by decide
      have hr (w : Fin 64) : ownedMarkCount w (rawConsWord 2 []) = ownedMarkCount w (state 2) :=
        by simpa only [hk] using ownedMarkCountExact w 2 []
      simp only [hr, hk] at hm
      simp only [h, Finset.sum_const, nsmul_eq_mul, hm]
      fin_cases t <;> norm_num [Fin.sum_univ_succ, Fin.val_succ]
      all_goals
        conv_lhs =>
          pattern (occs := *) (↑(_ : ℕ) : ℕ[X])
          all_goals (arg 1; reduce)
        ring

private theorem localLoss_table (wantCap : Bool) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin 64 => (decide (returnType w = 2) = wantCap)),
      (X : ℕ[X]) ^ localLoss w) =
    if wantCap then 18*X^5 else 8+16*X^3+8*X^4+14*X^5 := by
  classical
  cases wantCap
  · have he : (Finset.univ.filter (fun w : Fin 64 => decide (returnType w = 2) = false)) =
        (Finset.univ.filter (fun w : Fin 64 => returnType w = 0)) ∪
        (Finset.univ.filter (fun w : Fin 64 => returnType w = 1)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, decide_eq_false_iff_not]
      generalize returnType w = t
      fin_cases t <;> decide
    have hd : Disjoint (Finset.univ.filter fun w : Fin 64 => returnType w = 0)
        (Finset.univ.filter fun w : Fin 64 => returnType w = 1) := by
      rw [Finset.disjoint_left]
      intro w h0 h1
      have h01 : (0 : Fin 3) = 1 := ((Finset.mem_filter.mp h0).2).symm.trans (Finset.mem_filter.mp h1).2
      exact (by decide : (0 : Fin 3) ≠ 1) h01
    rw [he, Finset.sum_union hd, typeLoss_table, typeLoss_table]
    norm_num
    ring
  · simpa only [decide_eq_true_eq, ite_true] using typeLoss_table (2 : Kind)

private theorem loss_eq_of_many {n : ℕ} (w : Fin (n+2) → Fin 64)
    (h : 2 ≤ (Finset.univ.filter fun i => returnType (w i) = 2).card) :
    6*(n+2) - literalOwnedMarkTotal w = ∑ i, localLoss (w i) := by
  rw [literalOwnedMarkTotal_eq_local_sum w h]
  have hh (i : Fin (n+2)) :
      ownedMarkCount (w i) (state 2) + localLoss (w i) = 6 := by
    have hb : ownedMarkCount (w i) (state 2) ≤ 6 := by
      unfold ownedMarkCount
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 6)
    dsimp only [localLoss]
    omega
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (n+2)))) rfl
    (fun i _ => hh i)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hs
  rw [Nat.mul_comm] at hs
  exact Nat.sub_eq_of_eq_add (hs.symm.trans (Nat.add_comm _ _))

noncomputable def labelledLossPolynomial {n : ℕ} (S : Finset (Fin (n+2))) : ℕ[X] := by
  classical
  exact ∑ w ∈ Finset.univ.filter (fun w : Fin (n+2) → Fin 64 =>
    ∀ i, returnType (w i) = 2 ↔ i ∈ S),
    X ^ (6*(n+2) - literalOwnedMarkTotal w)

/-- The actual cap-labelled deficit law is a direct product, not just exchangeable. -/
theorem labelledLossPolynomial_eq {n : ℕ} (S : Finset (Fin (n+2))) (hS : 2 ≤ S.card) :
    labelledLossPolynomial S =
      (18*X^5)^S.card * (8+16*X^3+8*X^4+14*X^5)^(n+2-S.card) := by
  classical
  let fiber (i : Fin (n+2)) := Finset.univ.filter (fun w : Fin 64 =>
    decide (returnType w = 2) = decide (i ∈ S))
  have hf :
      Finset.univ.filter (fun w : Fin (n+2) → Fin 64 =>
        ∀ i, returnType (w i) = 2 ↔ i ∈ S) = Fintype.piFinset fiber := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber]
    constructor <;> intro hw i <;> specialize hw i
    · by_cases hi : i ∈ S <;> simpa [hi] using hw
    · by_cases hi : i ∈ S <;> simp_all
  rw [labelledLossPolynomial]
  calc
    _ = ∑ w ∈ Fintype.piFinset fiber, ∏ i : Fin (n+2), (X : ℕ[X]) ^ localLoss (w i) := by
      rw [← hf]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw' := (Finset.mem_filter.mp hw).2
      have he : (Finset.univ.filter fun i => returnType (w i) = 2) = S := by
        ext i
        simpa using hw' i
      rw [loss_eq_of_many w (he ▸ hS), Finset.prod_pow_eq_pow_sum]
    _ = _ := by
      rw [← Finset.prod_univ_sum fiber (fun _ w => (X : ℕ[X]) ^ localLoss w)]
      simp only [fiber, localLoss_table, decide_eq_true_eq]
      rw [Finset.prod_ite]
      simp only [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 2
      have he : (Finset.univ.filter (fun i => i ∉ S)) = Finset.univ \ S := by ext i; simp
      rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp

/-- This coefficient counts original cyclic words. -/
theorem labelledLossPolynomial_coeff {n : ℕ} (S : Finset (Fin (n+2))) (d : ℕ) :
    (labelledLossPolynomial S).coeff d =
      (Finset.univ.filter fun w : Fin (n+2) → Fin 64 =>
        (∀ i, returnType (w i) = 2 ↔ i ∈ S) ∧
          6*(n+2) - literalOwnedMarkTotal w = d).card := by
  classical
  rw [labelledLossPolynomial, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Finset.filter_filter]
  simp only [eq_comm (a := d), Nat.cast_id]

/-- At least two fixed literal caps give the exact deficit-ten count law on
the remaining sites. -/
theorem exactPins_deficitTen {n : ℕ} (R A : Finset (Fin (n+2))) (hd : Disjoint R A)
    (hR : 2 ≤ R.card) :
    (labelledLossPolynomial (R ∪ A)).coeff (5*R.card+10) =
      18^(R.card+A.card) *
      (((X : ℕ[X]) ^ (5*A.card)) *
        (8+16*X^3+8*X^4+14*X^5)^(n+2-R.card-A.card)).coeff 10 := by
  classical
  rw [labelledLossPolynomial_eq (R ∪ A) (hR.trans (Finset.card_le_card Finset.subset_union_left)),
    Finset.card_union_of_disjoint hd, mul_pow, ← pow_mul, ← C_ofNat, ← map_pow, mul_assoc, coeff_C_mul]
  rw [show 5*(R.card+A.card) = 5*R.card + 5*A.card by omega, pow_add (X : ℕ[X]) (5*R.card) (5*A.card), mul_assoc]
  rw [Nat.add_comm (5*R.card) 10, coeff_X_pow_mul, Nat.sub_sub]

/-- Exact cardinality of the fibre of original 64-flag words, after any
two or more named caps are pinned. -/
theorem literalExactPinsCount {n : ℕ} (R A : Finset (Fin (n+2))) (hd : Disjoint R A)
    (hR : 2 ≤ R.card) :
      (Finset.univ.filter fun w : Fin (n+2) → Fin 64 =>
        (∀ i, returnType (w i) = 2 ↔ i ∈ R ∪ A) ∧
          6*(n+2) - literalOwnedMarkTotal w = 5*R.card+10).card =
      18^(R.card+A.card) *
      (((X : ℕ[X]) ^ (5*A.card)) *
        (8+16*X^3+8*X^4+14*X^5)^(n+2-R.card-A.card)).coeff 10 := by
  classical
  rw [← labelledLossPolynomial_coeff, exactPins_deficitTen _ _ hd hR]

#print axioms literalExactPinsCount
#print axioms labelledLossPolynomial_coeff
#print axioms exactPins_deficitTen

#print axioms labelledLossPolynomial_eq
end DiamondCapLabelledDeficit
