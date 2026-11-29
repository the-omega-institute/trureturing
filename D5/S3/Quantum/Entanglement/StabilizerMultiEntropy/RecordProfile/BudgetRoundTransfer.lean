/- GID: D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/BudgetRoundTransfer
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/BudgetRoundTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extends the analytical eight-point cutoff to arbitrary stochastic laws and a worst occupied branch. -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile.AnalyticEightWalsh

section PartCount
open scoped BigOperators
namespace DAG.CodimThree
variable {V : Type*} [DecidableEq V]

private theorem containing_eight_count (C : Finset V) (x : V) (hx : x ∈ C) :
    ((C.powersetCard 8).filter (fun S => x ∈ S)).card =
      (C.card-1).choose 7 := by
  have h := Finset.card_filter_powersetCard_subset ({x} : Finset V) C 8
    (Finset.singleton_subset_iff.mpr hx) (by simp)
  simpa only [Finset.singleton_subset_iff, Finset.card_singleton, Nat.reduceSub] using h

end DAG.CodimThree
end PartCount

section PartUniform
open scoped BigOperators
namespace DAG.CodimThree
variable {V A R : Type*} [DecidableEq V]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Divide the Fourier mass by the determinant-free size of the input cell.
    Bounding only eight-element subsets suffices for every larger cell. -/
private theorem eight_to_larger (C : Finset V) (F : Finset A) (χ : A → V → R)
    (hC : 8 ≤ C.card) (c : R)
    (h8 : ∀ S ∈ C.powersetCard 8,
      (∑ a ∈ F, |∑ x ∈ S, χ a x|) ≤ 8*c) :
    (∑ a ∈ F, |∑ x ∈ C, χ a x|) ≤ (C.card:R)*c := by
  classical
  let Q := C.powersetCard 8
  let K : R := ((C.card-1).choose 7 : ℕ)
  have hn : 7 ≤ C.card-1 := by omega
  have hK : 0 < K := by
    dsimp [K]
    exact_mod_cast Nat.choose_pos hn
  have hchooseN : C.card * (C.card-1).choose 7 = C.card.choose 8 * 8 := by
    have hh := Nat.add_one_mul_choose_eq (C.card-1) 7
    have hc : C.card-1+1 = C.card := by omega
    simpa only [hc] using hh
  have hchoose : (C.card:R)*K = (Q.card:R)*8 := by
    dsimp [K,Q]
    rw [Finset.card_powersetCard]
    exact_mod_cast hchooseN
  have lin (a : A) : ∑ S ∈ Q, (∑ x ∈ S, χ a x) = K * ∑ x ∈ C, χ a x := by
    calc
      _ = ∑ S ∈ Q, (∑ x ∈ C, if x ∈ S then χ a x else 0) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [← Finset.sum_filter]
        have hs : C.filter (fun x => x ∈ S) = S :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1)
        rw [hs]
      _ = ∑ x ∈ C, (∑ S ∈ Q, if x ∈ S then χ a x else 0) := Finset.sum_comm
      _ = K * ∑ x ∈ C, χ a x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, containing_eight_count C x hx]
  apply le_of_mul_le_mul_left _ hK
  calc
    K * (∑ a ∈ F, |∑ x ∈ C, χ a x|) = ∑ a ∈ F, |∑ S ∈ Q, ∑ x ∈ S, χ a x| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [lin a, abs_mul, abs_of_pos hK]
    _ ≤ ∑ a ∈ F, ∑ S ∈ Q, |∑ x ∈ S, χ a x| :=
      Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ S ∈ Q, ∑ a ∈ F, |∑ x ∈ S, χ a x| := Finset.sum_comm
    _ ≤ ∑ S ∈ Q, 8*c := Finset.sum_le_sum h8
    _ = K * ((C.card:R)*c) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc, ← hchoose]
      ring

end DAG.CodimThree
end PartUniform

section PartCubeLine
open scoped BigOperators

namespace DAG.StochasticCube
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def feasible (M : Nat) (h : I → ℝ) : Prop :=
  (∀ i, 0 ≤ h i ∧ h i ≤ 1) ∧ (M : ℝ) ≤ ∑ i, h i

def fractional (h : I → ℝ) : Finset I :=
  Finset.univ.filter (fun i => 0 < h i ∧ h i < 1)

def score (w h : I → ℝ) : ℝ := ∑ i, w i * h i

private theorem sum_transfer (h : I → ℝ) (a b : I) (t : ℝ) :
    (∑ i, (h i + (if i=a then t else 0) - (if i=b then t else 0))) = ∑ i, h i := by
  simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem score_transfer (w h : I → ℝ) (a b : I) (t : ℝ) :
    score w (fun i => h i + (if i=a then t else 0) - (if i=b then t else 0)) =
      score w h + (w a-w b)*t := by
  simp [score, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite]
  ring

private theorem fraction_decreases (h k : I → ℝ) (a b j : I) (hj : j=a ∨ j=b)
    (hbase : a ∈ fractional h ∧ b ∈ fractional h)
    (hfix : ∀ i, i ≠ a → i ≠ b → k i = h i)
    (hrest : j ∉ fractional k) :
    (fractional k).card < (fractional h).card := by
  have hsub : fractional k ⊆ fractional h := by
    intro i hi
    by_cases ha : i=a
    · simpa only [ha] using hbase.1
    by_cases hb : i=b
    · simpa only [hb] using hbase.2
    simpa [fractional, hfix i ha hb] using hi
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro h
  apply hrest
  rw [h]
  rcases hj with rfl | rfl
  · exact hbase.1
  · exact hbase.2

private theorem round_two {M : Nat} (w h : I → ℝ) (hh : feasible M h)
    (a b : I) (ha : a ∈ fractional h) (hb : b ∈ fractional h)
    (hab : a ≠ b) (hw : w b ≤ w a) :
    ∃ k, feasible M k ∧ (fractional k).card < (fractional h).card ∧
      score w h ≤ score w k := by
  classical
  have hia : 0 < h a ∧ h a < 1 := by simpa [fractional] using ha
  have hib : 0 < h b ∧ h b < 1 := by simpa [fractional] using hb
  let t := min (1-h a) (h b)
  have ht : 0 < t := lt_min (by linarith [hia.2]) hib.1
  let k (i : I) := h i + (if i=a then t else 0) - (if i=b then t else 0)
  have hka : k a = h a+t := by simp [k,hab]
  have hkb : k b = h b-t := by simp [k,Ne.symm hab]
  have hfix (i : I) (hja : i≠a) (hjb : i≠b) : k i=h i := by simp [k,hja,hjb]
  have ht1 : t ≤ 1-h a := min_le_left _ _
  have ht2 : t ≤ h b := min_le_right _ _
  have hk : feasible M k := by
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hja : i=a
      · rw [hja,hka]; constructor <;> linarith [hia.1]
      by_cases hjb : i=b
      · rw [hjb,hkb]; constructor <;> linarith [hib.2]
      rw [hfix i hja hjb]
      exact hh.1 i
    · change (M:ℝ) ≤ ∑ i, (h i + (if i=a then t else 0) - (if i=b then t else 0))
      rw [sum_transfer]
      exact hh.2
  have hdec : (fractional k).card < (fractional h).card := by
    rcases le_total (1-h a) (h b) with hc|hc
    · apply fraction_decreases h k a b a (Or.inl rfl) ⟨ha,hb⟩ hfix
      have he : k a=1 := by rw [hka]; dsimp [t]; rw [min_eq_left hc]; ring
      simp [fractional,he]
    · apply fraction_decreases h k a b b (Or.inr rfl) ⟨ha,hb⟩ hfix
      have he : k b=0 := by rw [hkb]; dsimp [t]; rw [min_eq_right hc]; ring
      simp [fractional,he]
  refine ⟨k,hk,hdec,?_⟩
  change score w h ≤ score w (fun i => h i + (if i=a then t else 0) - (if i=b then t else 0))
  rw [score_transfer]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hw) ht.le)

private theorem score_monotone_round {M : Nat} (w h : I → ℝ) (hh : feasible M h) :
    ∃ k : I → ℝ, feasible M k ∧ (∀ i, k i = 0 ∨ k i = 1) ∧ score w h ≤ score w k := by
  classical
  generalize hn : (fractional h).card = n
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    have integral (i : I) (hi : i ∉ fractional h) : h i = 0 ∨ h i = 1 := by
      have hb := hh.1 i
      by_contra! hne
      exact hi (by simpa [fractional] using
        (show 0 < h i ∧ h i < 1 from
          ⟨lt_of_le_of_ne hb.1 (Ne.symm hne.1), lt_of_le_of_ne hb.2 hne.2⟩))
    by_cases hz : fractional h = ∅
    · exact ⟨h,hh,fun i => integral i (by simp [hz]),le_rfl⟩
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hz
    have hia : 0 < h a ∧ h a < 1 := by simpa [fractional] using ha
    by_cases hs : ∃ b ∈ fractional h, a ≠ b
    · obtain ⟨b,hb,hab⟩ := hs
      rcases le_total (w b) (w a) with hw|hw
      · obtain ⟨k,hk,hdec,hscore⟩ := round_two w h hh a b ha hb hab hw
        obtain ⟨z,hz,hint,hbound⟩ := ih _ (hn ▸ hdec) k hk rfl
        exact ⟨z,hz,hint,hscore.trans hbound⟩
      · obtain ⟨k,hk,hdec,hscore⟩ := round_two w h hh b a hb ha (Ne.symm hab) hw
        obtain ⟨z,hz,hint,hbound⟩ := ih _ (hn ▸ hdec) k hk rfl
        exact ⟨z,hz,hint,hscore.trans hbound⟩
    · let one : Finset I := Finset.univ.filter (fun i => h i=1)
      let k0 (i : I) : ℝ := if i ∈ one then 1 else 0
      let k1 (i : I) : ℝ := k0 i + if i=a then 1 else 0
      have ha0 : k0 a = 0 := by simp [k0,one,ne_of_lt hia.2]
      have hd (i : I) : h i = k0 i + (if i=a then h a else 0) := by
        by_cases hi : i=a
        · subst i
          simp [ha0]
        have hh := integral i (fun hq => hs ⟨i,hq,Ne.symm hi⟩)
        rcases hh with hh|hh <;> simp [k0,one,hi,hh]
      have hmass : ∑ i, k0 i = (one.card:ℝ) := by
        simp [k0]
      have hm : (M:ℝ) ≤ (one.card:ℝ)+h a := by
        calc
          _ ≤ ∑ i, h i := hh.2
          _ = _ := by
            conv_lhs => enter [2,i]; rw [hd i]
            simp [Finset.sum_add_distrib,hmass]
      have hm0 : (M:ℝ) ≤ one.card := by
        by_contra hlt
        have hN : one.card < M := by exact_mod_cast lt_of_not_ge hlt
        have h1 : (one.card:ℝ)+1 ≤ M := by exact_mod_cast (show one.card+1 ≤ M by omega)
        linarith [hia.2]
      have hbin0 (i : I) : k0 i = 0 ∨ k0 i = 1 := by
        by_cases hi : i ∈ one <;> simp [k0,hi]
      have hbin1 (i : I) : k1 i = 0 ∨ k1 i = 1 := by
        by_cases hi : i=a
        · simp [k1,hi,ha0]
        · simpa [k1,hi] using hbin0 i
      have hk0 : feasible M k0 := by
        refine ⟨fun i => ?_, by rw [hmass]; exact hm0⟩
        rcases hbin0 i with e|e <;> simp [e]
      have hk1 : feasible M k1 := by
        refine ⟨fun i => ?_, ?_⟩
        · rcases hbin1 i with e|e <;> simp [e]
        · simp [k1, Finset.sum_add_distrib, hmass]
          linarith only [hm0]
      have hw0 : score w h = score w k0+w a*h a := by
        unfold score
        conv_lhs => enter [2,i]; rw [hd i]
        simp [mul_add, Finset.sum_add_distrib, mul_ite]
      have hw1 : score w k1 = score w k0+w a := by
        simp [score,k1, mul_add, Finset.sum_add_distrib, mul_ite]
      by_cases hw : 0 ≤ w a
      · refine ⟨k1,hk1,hbin1,?_⟩
        rw [hw0,hw1]
        exact add_le_add_right (by simpa using mul_le_mul_of_nonneg_left hia.2.le hw) _
      · refine ⟨k0,hk0,hbin0,?_⟩
        rw [hw0]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) hia.1.le)

end
end DAG.StochasticCube
end PartCubeLine

section PartFourierSlab
open scoped BigOperators
namespace DAG.StochasticCube

noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]


omit [DecidableEq I] in
private theorem score_dual (χ : A → I → ℝ) (S : A → ℝ) (c : ℝ) (h : I → ℝ) :
    score (fun i => (∑ a, S a*χ a i) - c) h =
      (∑ a, S a*coeff χ h a) - c*(∑ i, h i) := by
  unfold score coeff
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  have hcomm : (∑ i, ∑ a, S a * χ a i * h i) =
      ∑ a, ∑ i, S a * χ a i * h i := Finset.sum_comm
  simp only [mul_assoc] at hcomm
  rw [hcomm]; simp only [Finset.mul_sum]

private theorem spectral_slab (χ : A → I → ℝ) (M : Nat) (c : ℝ)
    (hset : ∀ k : I → ℝ, feasible M k → (∀ i, k i = 0 ∨ k i = 1) →
      ℓ1 χ k ≤ c*(∑ i, k i)) (h : I → ℝ) (hh : feasible M h) :
    ℓ1 χ h ≤ c*(∑ i, h i) := by
  classical
  let S (a : A) : ℝ := if 0 ≤ coeff χ h a then 1 else -1
  let w (i : I) : ℝ := (∑ a, S a*χ a i)-c
  obtain ⟨k,hk,hint,hscore⟩ := score_monotone_round w h hh
  have hs (a : A) : S a*coeff χ h a = |coeff χ h a| := by
    unfold S
    split
    · rename_i hp
      simp [abs_of_nonneg hp]
    · rename_i hp
      simp [abs_of_nonpos (le_of_not_ge hp)]
  have hbound (a : A) : S a*coeff χ k a ≤ |coeff χ k a| := by
    unfold S
    split <;> simp [le_abs_self, neg_le_abs]
  have hsto : ℓ1 χ h - c*(∑ i,h i) ≤ (∑ a, S a*coeff χ k a)-c*(∑ i,k i) := by
    simpa only [w,score_dual,hs,ℓ1] using hscore
  have hfin : (∑ a, S a*coeff χ k a) ≤ c*(∑ i,k i) :=
    (Finset.sum_le_sum (fun a _ => hbound a)).trans (hset k hk hint)
  linarith

private theorem spectral_slab_finset (χ : A → I → ℝ) (M : Nat) (c : ℝ)
    (hset : ∀ C : Finset I, M ≤ C.card →
      (∑ a, |∑ i ∈ C, χ a i|) ≤ c*(C.card:ℝ))
    (h : I → ℝ) (hh : feasible M h) :
    ℓ1 χ h ≤ c*(∑ i, h i) := by
  apply spectral_slab χ M c _ h hh
  intro k hk hbin
  let C : Finset I := Finset.univ.filter (fun i => k i = 1)
  have hi (i : I) : k i = if i ∈ C then 1 else 0 := by
    rcases hbin i with hz|ho
    · simp [C,hz]
    · simp [C,ho]
  have hm : (∑ i,k i) = (C.card:ℝ) := by
    simp [hi]
  have hC : M ≤ C.card := by
    have hhw := hk.2
    rw [hm] at hhw
    exact_mod_cast hhw
  suffices ∀ a, coeff χ k a = ∑ i ∈ C, χ a i by
    simpa only [ℓ1, this, hm] using hset C hC
  intro a
  simp [coeff, hi, mul_ite]

end
end DAG.StochasticCube
end PartFourierSlab

open scoped BigOperators
namespace DAG.AnalyticWalsh
open Module
open D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.MarkedRibbonErasure (sign)
local notation "K" => ZMod 2
variable {V F : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype V] [DecidableEq V] [Fintype (Dual K V)] [Fintype F] [Nonempty F]

private theorem eight_finset (S : Finset V) (hS : S.card = 8) :
    (∑ l : Dual K V, |∑ x ∈ S, sign (l x)|) ≤
      (Fintype.card (Dual K V) : ℝ) * (9/4) := by
  let e : Fin 8 ≃ ↑S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  have hinj : Function.Injective (fun i : Fin 8 => (e i : V)) :=
    Subtype.val_injective.comp e.injective
  convert analytic_eight_upper (fun i : Fin 8 => (e i : V)) hinj using 2 with l
  congr 1
  exact (Finset.sum_attach S (fun x => sign (l x))).symm.trans
    (Equiv.sum_comp e (fun x : S => sign (l x))).symm

private theorem weighted_bound (q : V → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (hm : (8:ℝ) ≤ ∑ v, q v) :
    (∑ l : Dual K V, |∑ v, sign (l v)*q v|) ≤
      (9*(Fintype.card (Dual K V):ℝ)/32) * (∑ v,q v) := by
  apply DAG.StochasticCube.spectral_slab_finset (fun (l : Dual K V) (v : V) => sign (l v)) 8
    (9*(Fintype.card (Dual K V):ℝ)/32) _ q ⟨hq,by exact_mod_cast hm⟩
  intro C hC
  have h := DAG.CodimThree.eight_to_larger C (Finset.univ : Finset (Dual K V))
    (fun l v => sign (l v)) hC (9*(Fintype.card (Dual K V):ℝ)/32) (by
      intro S hS
      linarith only [eight_finset S (Finset.mem_powersetCard.mp hS).2])
  simpa only [mul_comm (C.card:ℝ)] using h

/-- Every admissible stochastic recorder with at most one output per eight
residual labels has an occupied outcome below the analytical Fourier cap. -/
theorem analytic_worst_branch (hsize : Fintype.card F * 8 ≤ Fintype.card V)
    (q : F → V → ℝ) (hq : ∀ f v, 0 ≤ q f v ∧ q f v ≤ 1)
    (hn : ∀ v, ∑ f,q f v=1) :
    ∃ f, 0 < ∑ v,q f v ∧
      (∑ l : Dual K V, |∑ v, sign (l v)*q f v|) /
        (∑ v,q f v) ≤ 9*(Fintype.card (Dual K V):ℝ)/32 := by
  have hm : ∃ f, (8:ℝ) ≤ ∑ v, q f v := by
    by_contra! h
    have hh : (∑ f,∑ v, q f v) < ∑ _ : F,(8:ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    rw [Finset.sum_comm] at hh
    simp only [hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hh
    exact (not_lt_of_ge hsize) (by exact_mod_cast hh)
  obtain ⟨f,hf⟩ := hm
  have hp : 0 < ∑ v,q f v := lt_of_lt_of_le (by norm_num) hf
  exact ⟨f,hp,(div_le_iff₀ hp).mpr (weighted_bound (q f) (hq f) hf)⟩

#print axioms analytic_worst_branch
end DAG.AnalyticWalsh
