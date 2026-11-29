/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/AnalyticEightWalsh
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/AnalyticEightWalsh
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Analytic sharp Walsh bound for eight binary labels from actual four- and six-point dependencies. -/

import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.ResidualSpectralTransport
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


open Finset
open scoped BigOperators
namespace DAG.AnalyticWalsh
variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

/-- Equal-sum pairs of an injective labelling form a matching. -/
private theorem matching_of_two_sums (x : I → G) (hx : Function.Injective x)
    {a b : Finset I} (ha : a.card = 2) (hb : b.card = 2)
    (hsum : (∑ i ∈ a, x i) = ∑ i ∈ b, x i) (hab : a ≠ b) : Disjoint a b := by
  rw [Finset.disjoint_left]
  intro z hza hzb
  have expand (s : Finset I) (hs : s.card = 2) (hz : z ∈ s) :
      ∃ y, z ≠ y ∧ s = {z,y} := by
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨j,hij,rfl⟩
    · exact ⟨i,hij.symm,by ext; simp [or_comm]⟩
  obtain ⟨a',ha',rfl⟩ := expand a ha hza
  obtain ⟨b',hb',rfl⟩ := expand b hb hzb
  rw [Finset.sum_insert (by simpa using ha'), Finset.sum_insert (by simpa using hb')] at hsum
  simp only [Finset.sum_singleton,add_right_inj] at hsum
  exact hab (by rw [hx hsum])

/-- The number of unions of two distinct cells of a finite nonempty-cell
matching is exactly the number of unordered pairs: the union remembers its cells. -/
private theorem union_inj_of_partition (S : Finset (Finset I))
    (hne : ∀ a ∈ S, a.Nonempty)
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b) :
    Set.InjOn (fun K : Finset (Finset I) => K.biUnion id) (S.powerset : Set (Finset (Finset I))) := by
  intro A hA B hB hAB
  have hAs := Finset.mem_powerset.mp hA
  have hBs := Finset.mem_powerset.mp hB
  have incl (U V : Finset (Finset I)) (hUs : U ⊆ S) (hVs : V ⊆ S)
      (huv : U.biUnion id = V.biUnion id) : U ⊆ V := by
    intro a ha
    obtain ⟨i,hi⟩ := hne a (hUs ha)
    have hiu : i ∈ U.biUnion id := Finset.mem_biUnion.mpr ⟨a,ha,hi⟩
    rw [huv] at hiu
    obtain ⟨b,hb,hib⟩ := Finset.mem_biUnion.mp hiu
    have he : a = b := by
      by_contra h
      exact Finset.disjoint_left.mp (hd a (hUs ha) b (hVs hb) h) hi hib
    exact he.symm ▸ hb
  exact Finset.Subset.antisymm (incl A B hAs hBs hAB) (incl B A hBs hAs hAB.symm)

variable [Fintype I] [DecidableEq G]

/-- Number of m-element subsets with zero group sum. -/
def relCount (x : I → G) (m : ℕ) : ℕ :=
  ((Finset.univ.powersetCard m : Finset (Finset I)).filter (fun a => (∑ i ∈ a, x i) = 0)).card

/-- Table-free heart of the eight-label Walsh bound. The complementary equal-sum
pairs of six-point relations form a matching, and pairwise unions yield distinct
four-point zero-sum relations. -/
private theorem choose_six_le_four (x : I → G) (hx : Function.Injective x)
    (h8 : Fintype.card I = 8) (h2 : ∀ g : G, g+g=0) :
    (relCount x 6).choose 2 ≤ relCount x 4 := by
  classical
  let t : G := ∑ i : I, x i
  let S : Finset (Finset I) :=
    (Finset.univ.powersetCard 2).filter (fun a => (∑ i ∈ a,x i) = t)
  let R (m : ℕ) : Finset (Finset I) :=
    (Finset.univ.powersetCard m).filter (fun a => (∑ i ∈ a,x i) = 0)
  have hS (a : Finset I) (ha : a ∈ S) : a.card = 2 ∧ (∑ i ∈ a,x i) = t := by
    exact ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp ha).1).2,(Finset.mem_filter.mp ha).2⟩
  have sum_compl (a : Finset I) : (∑ i ∈ aᶜ,x i) + (∑ i ∈ a,x i) = t := by
    have hs : a ⊆ (Finset.univ : Finset I) := Finset.subset_univ a
    exact Finset.sum_sdiff hs
  have card_compl (a : Finset I) : (aᶜ).card = 8 - a.card := by
    change (Finset.univ \ a).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ a), Finset.card_univ, h8]
  have hRS : (R 6).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun a : Finset I => aᶜ)
    · intro a ha
      obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ha
      have hc := (Finset.mem_powersetCard.mp ha).2
      have ht := sum_compl a
      rw [hs,add_zero] at ht
      have ha2 : (aᶜ).card = 2 := by rw [card_compl,hc]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ha2⟩,ht⟩
    · intro a _ b _ h
      exact compl_injective h
  have hdis (a : Finset I) (ha : a ∈ S) (b : Finset I) (hb : b ∈ S) (hn : a ≠ b) :
      Disjoint a b :=
    matching_of_two_sums x hx (hS a ha).1 (hS b hb).1 ((hS a ha).2.trans (hS b hb).2.symm) hn
  have hnz (a : Finset I) (ha : a ∈ S) : a.Nonempty := by
    apply Finset.card_pos.mp
    rw [(hS a ha).1]
    decide
  have hbound : (S.powersetCard 2).card ≤ (R 4).card := by
    apply Finset.card_le_card_of_injOn (fun K : Finset (Finset I) => K.biUnion id)
    · intro U hU
      obtain ⟨hUS,hc⟩ := Finset.mem_powersetCard.mp hU
      obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
      have ha : a ∈ S := hUS (by simp)
      have hb : b ∈ S := hUS (by simp)
      have hd := hdis a ha b hb hab
      have he : ({a,b} : Finset (Finset I)).biUnion id = a ∪ b := by simp
      change ({a,b} : Finset (Finset I)).biUnion id ∈ R 4
      rw [he]
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
          rw [Finset.card_union_of_disjoint hd,(hS a ha).1,(hS b hb).1]⟩
      · rw [Finset.sum_union hd,(hS a ha).2,(hS b hb).2,h2]
    · intro U hU V hV he
      exact union_inj_of_partition S hnz hdis
        (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hU).1)
        (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hV).1) he
  rw [Finset.card_powersetCard] at hbound
  exact (Nat.choose_le_choose 2 hRS).trans hbound

/-- The precise coefficient inequality needed by the eight-point Walsh upper. -/
private theorem six_le_four_add_one (x : I → G) (hx : Function.Injective x)
    (h8 : Fintype.card I = 8) (h2 : ∀ g : G, g+g=0) :
    relCount x 6 ≤ relCount x 4 + 1 := by
  have h := choose_six_le_four x hx h8 h2
  cases hn : relCount x 6 with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [hn] at h
    rw [Nat.choose_succ_succ, Nat.choose_one_right] at h
    exact Nat.succ_le_succ ((Nat.le_add_right n _).trans h)

#print axioms six_le_four_add_one
#print axioms choose_six_le_four
end DAG.AnalyticWalsh

open scoped BigOperators Classical
open Module
namespace DAG.AnalyticWalsh

def bsign (b : Bool) : ℤ := if b then -1 else 1

def elementary (b : Fin 8 → Bool) (k : Nat) : ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard k, ∏ i ∈ S, bsign (b i)

open Polynomial

private noncomputable def signPoly (n : ℕ) : ℤ[X] :=
  (X + C (-1)) ^ n * (X + C 1) ^ (8-n)

private theorem factorByNegativeCount (b : Fin 8 → Bool) :
    let n := (Finset.univ.filter (fun i => b i = true)).card
    (∏ i, (X + C (bsign (b i)))) = signPoly n ∧
    (∑ i, bsign (b i)) = 8-2*(n:ℤ) ∧ n≤8 := by
  dsimp only
  let T := (Finset.univ : Finset (Fin 8))
  let J := T.filter fun i => b i = true
  let L := T.filter fun i => b i ≠ true
  have hcard : J.card + L.card = 8 := by
    change (T.filter (fun i=>b i=true)).card + (T.filter (fun i=>¬ b i=true)).card=8
    rw [Finset.card_filter_add_card_filter_not]
    decide
  have hL : L.card=8-J.card := by omega
  have hneg (i : Fin 8) (hi : i∈J) : bsign (b i)=(-1:ℤ) := by
    have h := (Finset.mem_filter.mp hi).2
    simp [bsign,h]
  have hpos (i : Fin 8) (hi : i∈L) : bsign (b i)=(1:ℤ) := by
    have h := (Finset.mem_filter.mp hi).2
    simp [bsign,h]
  change (∏ i ∈ T, (X + C (bsign (b i))))=signPoly J.card ∧
    (∑ i ∈ T,bsign (b i))=8-2*(J.card:ℤ) ∧ J.card ≤ 8
  refine ⟨?_,?_,by omega⟩
  · rw [← Finset.prod_filter_mul_prod_filter_not T (fun i=>b i=true)]
    change (∏ i ∈ J, _) * (∏ i ∈ L, _) = _
    have Jp : (∏ i ∈ J, (X + C (bsign (b i)))) = (X + C (-1))^J.card := by
      rw [show (∏ i ∈ J, (X + C (bsign (b i)))) = ∏ _i ∈ J, (X + C (-1)) from
        Finset.prod_congr rfl (fun i hi=> by rw [hneg i hi]), Finset.prod_const]
    have Lp : (∏ i ∈ L, (X + C (bsign (b i)))) = (X + C 1)^L.card := by
      rw [show (∏ i ∈ L, (X + C (bsign (b i)))) = ∏ _i ∈ L, (X + C 1) from
        Finset.prod_congr rfl (fun i hi=> by rw [hpos i hi]), Finset.prod_const]
    rw [Jp,Lp,hL]
    rfl
  · rw [← Finset.sum_filter_add_sum_filter_not T (fun i=>b i=true)]
    change (∑ i ∈ J, bsign (b i)) + (∑ i ∈ L, bsign (b i))=_
    rw [Finset.sum_congr rfl (fun i hi=>hneg i hi),
      Finset.sum_congr rfl (fun i hi=>hpos i hi)]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_neg_one,mul_one]
    have hy : (J.card:ℤ)+(L.card:ℤ)=8 := by exact_mod_cast hcard
    linarith

private theorem coeffBinomial (n k : ℕ) :
    (signPoly n).coeff k =
      ∑ i ∈ Finset.range (k+1),
        (-1 : ℤ) ^ (n-i) * (n.choose i : ℤ) * ((8-n).choose (k-i) : ℤ) := by
  rw [signPoly,Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_X_add_C_pow,one_pow,one_mul]

private theorem eightBinomialArithmetic (n : ℕ) (hn : n ≤ 8) :
    (16:ℤ)*|8-2*(n:ℤ)| =
      35 + 5*(signPoly n).coeff 6 - (signPoly n).coeff 4 +
        (signPoly n).coeff 2 - 5*(signPoly n).coeff 0 := by
  simp_rw [coeffBinomial]
  interval_cases n <;> norm_num [Finset.sum_range_succ,Nat.choose]

/-- The Walsh polynomial identity follows from Vieta's formula and the number
of negative signs, not from enumerating the assignments of the eight labels. -/
private theorem pointwise_eight (b : Fin 8 → Bool) :
    (16:ℤ) * |∑ i, bsign (b i)| =
      35 + 5 * elementary b 2 - elementary b 4 + elementary b 6 - 5 * elementary b 8 := by
  let n := (Finset.univ.filter (fun i => b i = true)).card
  obtain ⟨hP,hS,hn⟩ := factorByNegativeCount b
  have hc (k : ℕ) (hk : k ≤ 8) : (signPoly n).coeff k = elementary b (8-k) := by
    rw [← hP]
    have H := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin 8))
      (fun i=>bsign (b i)) (k:=k) (by simpa using hk)
    simpa [elementary] using H
  have H := eightBinomialArithmetic n hn
  rw [hc 6 (by decide), hc 4 (by decide), hc 2 (by decide), hc 0 (by decide)] at H
  rw [hS]
  exact H

end DAG.AnalyticWalsh

namespace DAG.AnalyticWalsh
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure (sign)
local notation "K" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype (Dual K V)] [DecidableEq V]

private theorem cast_bsign (a : K) : (bsign (decide (a = 1)) : ℝ) = sign a := by
  have cover : ∀ a : K, a = 0 ∨ a = 1 := by decide
  rcases cover a with rfl | rfl
  · rw [show decide ((0:K) = 1) = false by decide]
    simp [bsign, D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign]
  · rw [show decide ((1:K) = 1) = true by decide]
    simp [bsign, D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign,
      show (1:K) ≠ 0 by decide]

private theorem char_sum (v : V) :
    (∑ l : Dual K V, sign (l v)) = if v = 0 then (Fintype.card (Dual K V) : ℝ) else 0 := by
  have h : (∀ l : Dual K V, l v = 0) ↔ v=0 := by
    rw [← Module.eval_apply_eq_zero_iff K v]
    constructor
    · intro hz
      ext k
      exact hz k
    · intro hz l
      exact LinearMap.congr_fun hz l
  have hh :=
    D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_sum
      ((Module.Dual.eval K V v).toAddMonoidHom)
  change (∑ l : Dual K V, sign (l v)) = if ∀ l : Dual K V, l v = 0 then
    (Fintype.card (Dual K V) : ℝ) else 0 at hh
  simpa only [h] using hh

omit [FiniteDimensional K V] [Fintype (Dual K V)] [DecidableEq V] in
private theorem prod_eval (x : Fin 8 → V) (l : Dual K V) (s : Finset (Fin 8)) :
   (∏ i ∈ s, sign (l (x i))) = sign (l (∑ i ∈ s, x i)) := by
  induction s using Finset.induction_on with
  | empty => simp [D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, map_add,
      D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure.sign_mul]

private theorem avg_elementary (x : Fin 8 → V) (k : ℕ) :
    (∑ l : Dual K V, ∑ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard k,
       ∏ i ∈ S, sign (l (x i))) =
    (Fintype.card (Dual K V) : ℝ) *
      (((Finset.univ : Finset (Fin 8)).powersetCard k).filter
        (fun a => (∑ i ∈ a, x i) = 0)).card := by
  rw [Finset.sum_comm]
  simp_rw [prod_eval, char_sum]
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem analytic_eight_formula (x : Fin 8 → V) :
    (16:ℝ) * (∑ l : Dual K V, |∑ i, sign (l (x i))|) =
      (Fintype.card (Dual K V) : ℝ) *
      (35 + 5 * ((((Finset.univ : Finset (Fin 8)).powersetCard 2).filter
          (fun a => (∑ i ∈ a,x i)=0)).card : ℝ)
        - ((((Finset.univ : Finset (Fin 8)).powersetCard 4).filter
          (fun a => (∑ i ∈ a,x i)=0)).card : ℝ)
        + ((((Finset.univ : Finset (Fin 8)).powersetCard 6).filter
          (fun a => (∑ i ∈ a,x i)=0)).card : ℝ)
        - 5 * ((((Finset.univ : Finset (Fin 8)).powersetCard 8).filter
          (fun a => (∑ i ∈ a,x i)=0)).card : ℝ)) := by
  have one (l : Dual K V) :
      (16:ℝ) * |∑ i, sign (l (x i))| = 35 +
      5 * (∑ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 2, ∏ i ∈ S, sign (l (x i))) -
      (∑ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 4, ∏ i ∈ S, sign (l (x i))) +
      (∑ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 6, ∏ i ∈ S, sign (l (x i))) -
      5 * (∑ S ∈ (Finset.univ : Finset (Fin 8)).powersetCard 8, ∏ i ∈ S, sign (l (x i))) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (pointwise_eight (fun i => decide (l (x i) = 1)))
    simpa only [Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_sum, Int.cast_prod, Int.cast_abs, elementary, cast_bsign] using h
  rw [Finset.mul_sum]
  simp_rw [one]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  repeat rw [← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg_elementary]
  ring

end DAG.AnalyticWalsh

namespace DAG.AnalyticWalsh
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure (sign)
local notation "K" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype (Dual K V)] [DecidableEq V]

omit [FiniteDimensional K V] [Fintype (Dual K V)] [DecidableEq V] in
private theorem vector_add_self (y : V) : y + y = 0 := by
  rw [← two_smul K, show (2:K)=0 by decide, zero_smul]

omit [FiniteDimensional K V] [Fintype (Dual K V)] in
private theorem relCount_two_zero (x : Fin 8 → V) (hx : Function.Injective x) :
    relCount x 2 = 0 := by
  unfold relCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hz : x a + x b = 0 := by
    simpa [Finset.sum_pair hab] using (Finset.mem_filter.mp hS).2
  apply hab (hx _)
  calc
    x a = (x a + x b) + x b := by rw [add_assoc,vector_add_self,add_zero]
    _ = x b := by rw [hz,zero_add]

/-- Analytic sharp Walsh upper, with no enumeration of point configurations or ranks. -/
theorem analytic_eight_upper (x : Fin 8 → V) (hx : Function.Injective x) :
    (∑ l : Dual K V, |∑ i, sign (l (x i))|) ≤
      (Fintype.card (Dual K V) : ℝ) * (9/4) := by
  have H := analytic_eight_formula x
  change (16:ℝ) * (∑ l : Dual K V, |∑ i, sign (l (x i))|) =
    (Fintype.card (Dual K V) : ℝ) *
      (35 + 5 * (relCount x 2 : ℝ) - (relCount x 4 : ℝ) + (relCount x 6 : ℝ) -
        5 * (relCount x 8 : ℝ)) at H
  have h6 : relCount x 6 ≤ relCount x 4 + 1 :=
    six_le_four_add_one x hx (by decide) vector_add_self
  have h6' : (relCount x 6 : ℝ) ≤ (relCount x 4 : ℝ) + 1 := by exact_mod_cast h6
  rw [relCount_two_zero x hx, Nat.cast_zero, mul_zero, add_zero] at H
  have hr : (35 : ℝ) - (relCount x 4 : ℝ) + (relCount x 6 : ℝ) -
    5*(relCount x 8 : ℝ) ≤ 36 := by
    have : (0:ℝ) ≤ relCount x 8 := by positivity
    linarith
  have hcard : (0:ℝ) ≤ Fintype.card (Dual K V) := by positivity
  have hb := mul_le_mul_of_nonneg_left hr hcard
  linarith

#print axioms analytic_eight_upper
end DAG.AnalyticWalsh
