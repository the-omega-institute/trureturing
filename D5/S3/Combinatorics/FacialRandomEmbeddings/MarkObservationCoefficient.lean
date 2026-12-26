/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationCoefficient
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationCoefficient
   mirror-E: none(waiver:literal-pinned-mark-observation)
   anchors: []
   utility: none
   digest: Exact actual positive-mark support likelihood in a pinned cap-mask fibre. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.FiniteCategoryHistograms
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationCoefficient
open Polynomial ActualDiamondDecoder DiamondExterior DiamondDirectedJoin
open DiamondLiteralPartition DiamondCapOwnedMarkGluing.CyclicFlags
open UniformFibreDecoder LiteralCategoryHistograms
noncomputable section

def positivePoly : ℕ[X] := 8*X+16*X^2+8*X^5

/-- The positive observation records *literal cyclic* owned marks above
one, rather than an exogenously assumed erasure variable. -/
def positiveSupport {n : ℕ} (w : Fin (n+2) → Fin 64) : Finset (Fin (n+2)) :=
  Finset.univ.filter fun i => cyclicOwnedMarkCount w i ≠ 1

def siteFibre {n : ℕ} (A B : Finset (Fin (n+2))) (i : Fin (n+2)) : Finset (Fin 64) := by
  classical
  exact Finset.univ.filter fun w =>
    (returnType w=2 ↔ i∈A) ∧ (flagExcess w≠0 ↔ i∈B)

private theorem localPoly {n : ℕ} (A B : Finset (Fin (n+2))) (hAB : Disjoint A B)
    (i : Fin (n+2)) :
    (∑ w∈siteFibre A B i,(X : ℕ[X])^flagExcess w) =
      if i∈A then 18 else if i∈B then positivePoly else 14 := by
  classical
  ext d
  rw [finsetSum_coeff]
  have he (w : Fin 64) : (d=flagExcess w) ↔ (flagExcess w=d) := eq_comm
  simp_rw [coeff_X_pow,he]
  rw [Finset.sum_boole]
  by_cases ha : i∈A
  · have hb : i∉B := fun h => Finset.disjoint_left.mp hAB ha h
    have hf : ((siteFibre A B i).filter fun w=>flagExcess w=d)=
        Finset.univ.filter (fun w : Fin 64=>returnType w=2 ∧ flagExcess w=d) := by
      ext w
      simp only [siteFibre,Finset.mem_filter,Finset.mem_univ,true_and,ha,hb,iff_true,iff_false]
      constructor
      · intro h
        exact ⟨h.1.1,h.2⟩
      · intro h
        exact ⟨⟨h.1,by simp [cap_excess_zero w h.1]⟩,h.2⟩
    rw [hf,cap_coeff,if_pos ha]
    rw [show (18:ℕ[X])=C 18 by norm_num,coeff_C]
    simp [eq_comm]
  · by_cases hb : i∈B
    · rw [if_neg ha,if_pos hb]
      by_cases hd : d=0
      · have hz : ((siteFibre A B i).filter fun w=>flagExcess w=d)=∅ := by
          ext w
          simp [siteFibre,ha,hb,hd]
        rw [hz]
        simp [hd,positivePoly]
      · have hf : ((siteFibre A B i).filter fun w=>flagExcess w=d)=
            Finset.univ.filter (fun w : Fin 64=>returnType w≠2 ∧ flagExcess w=d) := by
          ext w
          simp [siteFibre,ha,hb,hd,and_assoc] <;> aesop
        rw [hf,noncap_coeff]
        simp [positivePoly,hd,←Polynomial.C_eq_natCast,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,eq_comm]
    · rw [if_neg ha,if_neg hb]
      by_cases hd : d=0
      · have hf : ((siteFibre A B i).filter fun w=>flagExcess w=d)=
            Finset.univ.filter (fun w : Fin 64=>returnType w≠2 ∧ flagExcess w=d) := by
          ext w
          simp [siteFibre,ha,hb,hd]
        rw [hf,noncap_coeff,hd]
        norm_num
      · have hf : ((siteFibre A B i).filter fun w=>flagExcess w=d)=∅ := by
          ext w
          simp [siteFibre,ha,hb,hd]
          intro _ h0 h
          exact hd (h.symm.trans h0)
        rw [hf,show (14:ℕ[X])=C 14 by norm_num,coeff_C]
        simp [hd]

def observedPolynomial {n : ℕ} (A B : Finset (Fin (n+2))) : ℕ[X] :=
  ∑ w∈Fintype.piFinset (siteFibre A B), (X : ℕ[X])^(∑ i,flagExcess (w i))

/-- The positive mark support itself retains a local positive-excess
polynomial on every revealed site, independently of the remaining zero
excess sites. -/
theorem observedPolynomial_factor {n : ℕ} (A B : Finset (Fin (n+2))) (hAB : Disjoint A B) :
    observedPolynomial A B =
      (18:ℕ[X])^A.card * positivePoly^B.card * (14:ℕ[X])^(n+2-A.card-B.card) := by
  classical
  unfold observedPolynomial
  simp_rw [←Finset.prod_pow_eq_pow_sum]
  rw [←Finset.prod_univ_sum (siteFibre A B) (fun _ w=>(X:ℕ[X])^flagExcess w)]
  simp_rw [localPoly A B hAB]
  have he (i : Fin (n+2)) :
      (if i∈A then (18:ℕ[X]) else if i∈B then positivePoly else 14) =
      (if i∈A then 18 else 1) * (if i∈B then positivePoly else 1) *
      (if i∉A ∧ i∉B then 14 else 1) := by
    by_cases ha : i∈A
    · have hb : i∉B := fun h => Finset.disjoint_left.mp hAB ha h
      simp [ha,hb]
    · by_cases hb : i∈B <;> simp [ha,hb]
  simp_rw [he,Finset.prod_mul_distrib,Finset.prod_ite,Finset.prod_const]
  have hc : (Finset.univ.filter fun i : Fin (n+2) => i∉A ∧ i∉B).card=n+2-A.card-B.card := by
    have hh : (Finset.univ.filter fun i : Fin (n+2) => i∉A ∧ i∉B)=Finset.univ \ (A∪B) := by
      ext i
      simp
    rw [hh,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint hAB,Nat.sub_add_eq]
  simp [hc]

def observedPhysical {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ) :
    Finset (Fin (n+2) → Fin 64) :=
  (fibre (physical R δ) (fun w=>typePositions w 2) A).filter (fun w=>positiveSupport w=B)

/-- The new positional coefficient is the cardinality of the actual
raw-word observation fibre, using the protected pinned physical total
and its exact per-site mark reduction. -/
theorem observedPolynomial_card {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A) :
    (observedPolynomial A B).coeff δ=(observedPhysical R A B δ).card := by
  classical
  unfold observedPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter,Fintype.mem_piFinset,siteFibre,Finset.mem_univ,true_and]
  have ha : (∀ i,returnType (w i)=2 ↔ i∈A) ↔ typePositions w 2=A := by
    constructor
    · intro h
      ext i
      simpa [typePositions] using h i
    · intro h i
      rw [←h]
      simp [typePositions]
  have hb (hm : typePositions w 2=A) :
      (∀ i,flagExcess (w i)≠0 ↔ i∈B) ↔ positiveSupport w=B := by
    have hc : 2≤(typePositions w 2).card := by rw [hm]; exact hR.trans (Finset.card_le_card hRA)
    have hpos (i : Fin (n+2)) : flagExcess (w i)≠0 ↔ cyclicOwnedMarkCount w i≠1 := by
      rw [cyclic_ownedMarkCount_of_two_caps _ _ hc]
      change mark (w i)-1≠0 ↔ mark (w i)≠1
      have hh := mark_pos (w i)
      omega
    constructor
    · intro h
      ext i
      simpa [positiveSupport,←hpos i] using h i
    · intro h i
      rw [←h]
      simpa [positiveSupport] using hpos i
  constructor
  · intro h
    have hm := ha.mp (fun i=>(h.1 i).1)
    have hp := (hb hm).mp (fun i=>(h.1 i).2)
    have hc : 2≤(typePositions w 2).card := by rw [hm]; exact hR.trans (Finset.card_le_card hRA)
    have ht := sum_mark_eq_excess w hc
    have hw : w∈physical R δ := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · rwa [hm]
      · omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw,hm⟩,hp⟩
  · intro h
    have hw := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    have hm : typePositions w 2=A := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have hp := (Finset.mem_filter.mp h).2
    have hc : 2≤(typePositions w 2).card := by rw [hm]; exact hR.trans (Finset.card_le_card hRA)
    have ht := sum_mark_eq_excess w hc
    have hw' := (Finset.mem_filter.mp hw).2.2
    refine ⟨fun i=>⟨ha.mpr hm i,(hb hm).mpr hp i⟩,?_⟩
    omega

/-- Exact actual source count for a disjoint cap mask and observed
positive-mark support, retaining the full fixed excess coefficient. -/
theorem actual_observation_count {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A) (hAB : Disjoint A B) :
    (observedPhysical R A B δ).card =
      18^A.card*14^(n+2-A.card-B.card)*(positivePoly^B.card).coeff δ := by
  rw [←observedPolynomial_card R A B δ hR hRA,observedPolynomial_factor A B hAB]
  rw [show (18:ℕ[X])=C 18 by norm_num,show (14:ℕ[X])=C 14 by norm_num]
  simp only [←map_pow]
  rw [show C (18^A.card)*positivePoly^B.card*C (14^(n+2-A.card-B.card)) =
    C (18^A.card*14^(n+2-A.card-B.card))*positivePoly^B.card by rw [map_mul]; ring]
  rw [coeff_C_mul]

/-- Cap positions never occur in the positive mark observation of an
actual two-pinned fibre. -/
theorem actual_incompatible_observation_empty {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A) (hAB : ¬Disjoint A B) :
    observedPhysical R A B δ=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hm : typePositions w 2=A := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
  have hp := (Finset.mem_filter.mp hw).2
  rw [Finset.disjoint_left] at hAB
  push_neg at hAB
  obtain ⟨i,hiA,hiB⟩ := hAB
  have hc : 2≤(typePositions w 2).card := by rw [hm]; exact hR.trans (Finset.card_le_card hRA)
  have hcap : returnType (w i)=2 := by
    have h := hm.symm ▸ hiA
    exact (Finset.mem_filter.mp h).2
  have he := cap_excess_zero (w i) hcap
  have hpos := mark_pos (w i)
  have hmark : mark (w i)=1 := by unfold flagExcess at he; omega
  have hneq : cyclicOwnedMarkCount w i≠1 := by
    have h := hp.symm ▸ hiB
    exact (Finset.mem_filter.mp h).2
  rw [cyclic_ownedMarkCount_of_two_caps _ _ hc] at hneq
  exact hneq hmark

/-- Actual physical finite channel probability from uniform raw words
in one pinned, nonempty, fixed-excess cap-mask fibre. -/
def observationLikelihood {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ) : ℚ :=
  ((observedPhysical R A B δ).card:ℚ) /
    ((fibre (physical R δ) (fun w=>typePositions w 2) A).card:ℚ)

theorem actual_observation_likelihood {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A)
    (hn : 0<((noncapPoly false)^(n+2-A.card)).coeff δ) :
    observationLikelihood R A B δ =
      if Disjoint A B then
        (14:ℚ)^(n+2-A.card-B.card)*((positivePoly^B.card).coeff δ:ℚ)/
          (((noncapPoly false)^(n+2-A.card)).coeff δ:ℚ)
      else 0 := by
  classical
  unfold observationLikelihood
  have hden := exact_mask_coeff R A δ false hR hRA
  change (fibre (physical R δ) (fun w=>typePositions w 2) A).card =
      18^A.card*((noncapPoly false)^(n+2-A.card)).coeff δ at hden
  rw [hden]
  by_cases hAB : Disjoint A B
  · rw [if_pos hAB,actual_observation_count R A B δ hR hRA hAB]
    push_cast
    have h18 : (18:ℚ)^A.card≠0 := by positivity
    have hZ : (((noncapPoly false)^(n+2-A.card)).coeff δ:ℚ)≠0 := by exact_mod_cast hn.ne'
    field_simp [h18,hZ]
    <;> ring
  · rw [if_neg hAB,actual_incompatible_observation_empty R A B δ hR hRA hAB]
    simp

#print axioms observedPolynomial_factor
#print axioms observedPolynomial_card
#print axioms actual_observation_count
#print axioms actual_incompatible_observation_empty
#print axioms actual_observation_likelihood
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationCoefficient
