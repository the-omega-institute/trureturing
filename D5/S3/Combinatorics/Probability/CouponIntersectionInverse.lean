/- GID: D5/S3/Combinatorics/Probability/CouponIntersectionInverse
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/CouponIntersectionInverse
   mirror-E: none(waiver:actual-iid-intersection-law-inverse)
   anchors: []
   utility: none
   digest: Full iid missing-intersection law refines protected failure mass, identifies input and gives exact top-cardinality atom powers. -/
import D5.S3.Combinatorics.Probability.CouponMissingTripleCounterexample
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Ring.Basic

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.CouponIntersectionInverse
open CouponMissingTripleCounterexample
noncomputable section
set_option autoImplicit false

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Full iid intersection mass with an actual initial missing subset,
using exactly the protected failure recursion's atom intersections. -/
def intersectionMass (A : I → Finset J) (w : I → ℝ) :
    ℕ → Finset J → Finset J → ℝ
  | 0,S,T => if S=T then 1 else 0
  | k+1,S,T => ∑ i : I,w i*intersectionMass A w k (S∩A i) T

private theorem readout_zero (A : I → Finset J) (w : I → ℝ)
    (S : Finset J) (f : Finset J → ℝ) :
    (∑ T,intersectionMass A w 0 S T*f T)=f S := by
  classical
  simp [intersectionMass,ite_mul]

private theorem readout_succ (A : I → Finset J) (w : I → ℝ)
    (k : ℕ) (S : Finset J) (f : Finset J → ℝ) :
    (∑ T,intersectionMass A w (k+1) S T*f T)=
      ∑ i : I,w i*(∑ T,intersectionMass A w k (S∩A i) T*f T) := by
  simp only [intersectionMass,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc,←Finset.mul_sum]

/-- The protected actual nonempty-intersection failure mass is exactly
the event readout of the full finite intersection law. -/
theorem actual_failure_is_full_law_readout (A : I → Finset J) (w : I → ℝ)
    (k : ℕ) (S : Finset J) :
    mass A w k S=∑ T,intersectionMass A w k S T*(if T.Nonempty then 1 else 0) := by
  induction k generalizing S with
  | zero =>
    rw [readout_zero,mass]
  | succ k ih =>
    rw [readout_succ,mass]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun x : ℝ=>w i*x) (ih (S∩A i)))

private theorem law_nonneg (A : I → Finset J) (w : I → ℝ)
    (hw : ∀ i,0≤w i) (k : ℕ) (S T : Finset J) :
    0≤intersectionMass A w k S T := by
  induction k generalizing S with
  | zero => simp only [intersectionMass]; split <;> norm_num
  | succ k ih =>
    simp only [intersectionMass]
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (ih _))

/-- Normalized nonnegative inputs give a genuine full probability law
at every iid intersection horizon, including the empty intersection. -/
theorem actual_full_law_normalized (A : I → Finset J) (w : I → ℝ)
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (k : ℕ) (S : Finset J) :
    (∀ T,0≤intersectionMass A w k S T) ∧
      ∑ T,intersectionMass A w k S T=1 := by
  refine ⟨law_nonneg A w hw k S,?_⟩
  induction k generalizing S with
  | zero =>
    simpa only [mul_one] using readout_zero A w S (fun _=>1)
  | succ k ih =>
    have h:=readout_succ A w k S (fun _=>1)
    simp only [mul_one] at h
    rw [h]
    simp_rw [ih,mul_one]
    exact hW

def containment (f : Finset J → ℝ) (U : Finset J) : ℝ :=
  ∑ T,if U⊆T then f T else 0

def atomContainment (A : I → Finset J) (w : I → ℝ) (U : Finset J) : ℝ :=
  ∑ i : I,if U⊆A i then w i else 0

/-- Exact finite containment zeta power of the actual iid intersection
law; valid even before imposing normalized weights. -/
theorem actual_containment_power (A : I → Finset J) (w : I → ℝ)
    (k : ℕ) (S U : Finset J) :
    containment (intersectionMass A w k S) U=
      if U⊆S then (atomContainment A w U)^k else 0 := by
  induction k generalizing S with
  | zero =>
    have h:=readout_zero A w S (fun T=>if U⊆T then (1:ℝ) else 0)
    simpa only [containment,mul_ite,mul_one,mul_zero,pow_zero] using h
  | succ k ih =>
    have h:=readout_succ A w k S (fun T=>if U⊆T then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    change containment (intersectionMass A w (k+1) S) U=
      ∑ i,w i*containment (intersectionMass A w k (S∩A i)) U at h
    rw [h]
    simp_rw [ih,Finset.subset_inter_iff]
    by_cases hs : U⊆S
    · simp only [hs,true_and,if_true]
      calc
        _ = ∑ i : I,(if U⊆A i then w i else 0)*(atomContainment A w U)^k := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : U⊆A i <;> simp [hi]
        _ = _ := by rw [←Finset.sum_mul,pow_succ'] <;> rfl
    · simp [hs]

def iidLaw (w : Finset J → ℝ) (k : ℕ) : Finset J → ℝ :=
  intersectionMass id w k Finset.univ

private theorem containment_injective (f g : Finset J → ℝ)
    (h : ∀ U, containment f U=containment g U) : f=g := by
  classical
  by_contra hn
  have ex : ∃ T,f T≠g T := by
    by_contra he
    apply hn
    funext T
    by_contra ht
    exact he ⟨T,ht⟩
  let D : Finset (Finset J) := Finset.univ.filter (fun T=>f T≠g T)
  have hD : D.Nonempty := by
    obtain ⟨T,hT⟩:=ex
    exact ⟨T,by simp [D,hT]⟩
  obtain ⟨U,hU,hmax⟩:=D.exists_max_image Finset.card hD
  have hne : f U≠g U := (Finset.mem_filter.mp hU).2
  have hsingle : (∑ T,if U⊆T then f T-g T else 0)=f U-g U := by
    rw [Finset.sum_eq_single U]
    · simp
    · intro T _ hT
      by_cases hsub : U⊆T
      · rw [if_pos hsub]
        have hfg : f T=g T := by
          by_contra hfg
          have hm : T∈D := by simp [D,hfg]
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm hT⟩)
          exact (not_lt_of_ge (hmax T hm)) hlt
        rw [hfg,sub_self]
      · simp [hsub]
    · simp
  have hz : (∑ T,if U⊆T then f T-g T else 0)=containment f U-containment g U := by
    unfold containment
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hT : U⊆T <;> simp [hT]
  rw [hsingle,h U,sub_self] at hz
  exact hne (sub_eq_zero.mp hz)

/-- A single full positive-horizon iid intersection probability law
uniquely identifies its original nonnegative finite missing-set law. -/
theorem actual_full_intersection_identifies (w v : Finset J → ℝ)
    (hw : ∀ T,0≤w T) (hv : ∀ T,0≤v T) (k : ℕ) (hk : 0<k)
    (h : iidLaw w k=iidLaw v k) : w=v := by
  apply containment_injective
  intro U
  have h1:=actual_containment_power id w k (Finset.univ : Finset J) U
  have h2:=actual_containment_power id v k (Finset.univ : Finset J) U
  change containment (iidLaw w k) U=if U⊆Finset.univ then (containment w U)^k else 0 at h1
  change containment (iidLaw v k) U=if U⊆Finset.univ then (containment v U)^k else 0 at h2
  rw [if_pos (Finset.subset_univ U),h,h2,if_pos (Finset.subset_univ U)] at h1
  have hn (f : Finset J → ℝ) (hf : ∀ T,0≤f T) : 0≤containment f U := by
    unfold containment
    exact Finset.sum_nonneg (fun T _=>by split <;> simp [hf T])
  apply le_antisymm
  · by_contra! hlt
    exact (ne_of_lt (pow_lt_pow_left₀ hlt (hn v hv) hk.ne')) h1
  · by_contra! hlt
    exact (ne_of_lt (pow_lt_pow_left₀ hlt (hn w hw) hk.ne')) h1.symm

private theorem outside_initial_zero (A : I → Finset J) (w : I → ℝ)
    (k : ℕ) (S T : Finset J) (h : ¬T⊆S) :
    intersectionMass A w k S T=0 := by
  induction k generalizing S with
  | zero =>
    simp only [intersectionMass]
    refine if_neg ?_
    intro he
    subst S
    exact h (by simp)
  | succ k ih =>
    simp only [intersectionMass]
    apply Finset.sum_eq_zero
    intro i _
    rw [ih (S∩A i) (fun hsub=>h (hsub.trans Finset.inter_subset_left)),mul_zero]

private theorem output_above_card_zero (w : Finset J → ℝ) (b k : ℕ)
    (hs : ∀ T,T.card≠b → w T=0) (T : Finset J) (ht : b<T.card) :
    iidLaw w (k+1) T=0 := by
  unfold iidLaw
  simp only [intersectionMass]
  apply Finset.sum_eq_zero
  intro V _
  by_cases hV : V.card=b
  · rw [outside_initial_zero id w k _ T ?_,mul_zero]
    intro hsub
    have hh:=Finset.card_le_card (hsub.trans Finset.inter_subset_right)
    change T.card≤V.card at hh
    omega
  · rw [hs V hV,zero_mul]

private theorem top_zeta_eq (w : Finset J → ℝ) (b : ℕ) (T : Finset J)
    (ht : T.card=b) (hs : ∀ V,b<V.card → w V=0) :
    containment w T=w T := by
  unfold containment
  rw [Finset.sum_eq_single T]
  · simp
  · intro V _ hV
    by_cases hsub : T⊆V
    · rw [if_pos hsub]
      apply hs
      have hlt:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm hV⟩)
      omega
    · simp [hsub]
  · simp

/-- Literal b-subset output mass is exactly the kth power of its input
mass, since every draw must be that same b-subset. -/
theorem actual_top_layer_power (w : Finset J → ℝ) (b k : ℕ)
    (hs : ∀ T,T.card≠b → w T=0) (T : Finset J) (ht : T.card=b) :
    iidLaw w (k+1) T=(w T)^(k+1) := by
  have h:=actual_containment_power id w (k+1) (Finset.univ : Finset J) T
  change containment (iidLaw w (k+1)) T=
    if T⊆Finset.univ then (containment w T)^(k+1) else 0 at h
  rw [if_pos (Finset.subset_univ T),
    top_zeta_eq _ b T ht (output_above_card_zero w b k hs),
    top_zeta_eq w b T ht (fun V hV=>hs V (by omega))] at h
  exact h

end
end D5.S3.Combinatorics.Probability.CouponIntersectionInverse
