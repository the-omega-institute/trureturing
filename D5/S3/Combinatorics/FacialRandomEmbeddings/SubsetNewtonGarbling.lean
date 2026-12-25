/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/SubsetNewtonGarbling
   mirror-E: none(waiver:finite-subset-blackwell-newton)
   anchors: []
   utility: none
   digest: Complete finite weighted subset transport characterization by nonnegative Newton coefficients. -/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetNewtonGarbling
noncomputable section
open Function

variable {α : Type*} [DecidableEq α]

/-- The actual finite subset zeta sum, including zero weights below
the common minimum observable size. -/
def subsetWeight (a : ℕ → ℝ) (S : Finset α) : ℝ :=
  ∑ U ∈ S.powerset, a U.card

/-- Newton weighted mass on the labelled inclusion relation. -/
def newtonMass (b r : ℕ → ℝ) (U V : Finset α) : ℝ :=
  if V ⊆ U then b V.card * (fwdDiff 1)^[U.card-V.card] r V.card else 0

private theorem zeta_unique (X : Finset α) (f g : Finset α → ℝ)
    (h : ∀ S ⊆ X, (∑ U ∈ S.powerset,f U) = ∑ U ∈ S.powerset,g U) :
    ∀ S ⊆ X, f S = g S := by
  intro S
  induction hs : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hS
    have hz := h S hS
    have hz0 : (∑ U ∈ S.powerset,(f U-g U))=0 := by
      rw [Finset.sum_sub_distrib,hz,sub_self]
    have he : (∑ U ∈ S.powerset, (f U-g U)) = f S-g S := by
      apply Finset.sum_eq_single S
      · intro U hU hne
        have hsub := Finset.mem_powerset.mp hU
        have hlt : U.card < n := by
          have hh := Finset.card_le_card hsub
          by_contra! hn
          exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
        rw [ih U.card hlt U rfl (hsub.trans hS),sub_self]
      · intro hn
        exact False.elim (hn (Finset.mem_powerset.mpr Finset.Subset.rfl))
    rw [he] at hz0
    exact sub_eq_zero.mp hz0

private theorem interval_powerset_sum (S V : Finset α) (hVS : V ⊆ S)
    (f : ℕ → ℝ) :
    (∑ U ∈ S.powerset.filter (fun U => V ⊆ U),f (U.card-V.card)) =
    ∑ C ∈ (S \ V).powerset,f C.card := by
  have hb (U : Finset α) (hU : U ∈ S.powerset.filter (fun U => V ⊆ U)) :
      U⊆S ∧ V⊆U := ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1,
        (Finset.mem_filter.mp hU).2⟩
  apply Finset.sum_bij (fun U _ => U \ V)
  · intro U hU
    apply Finset.mem_powerset.mpr
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiU,hn⟩
    exact Finset.mem_sdiff.mpr ⟨(hb U hU).1 hiU,hn⟩
  · intro U hU W hW he
    ext i
    by_cases hi : i ∈ V
    · exact iff_of_true ((hb U hU).2 hi) ((hb W hW).2 hi)
    · have hh : i ∈ U \ V ↔ i ∈ W \ V := by rw [he]
      simpa [hi] using hh
  · intro C hC
    have hsub := Finset.mem_powerset.mp hC
    refine ⟨V∪C,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      Finset.subset_union_left⟩,?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with hi|hi
      · exact hVS hi
      · exact (Finset.mem_sdiff.mp (hsub hi)).1
    · ext i
      constructor
      · intro hi
        rcases Finset.mem_sdiff.mp hi with ⟨hu,hn⟩
        rcases Finset.mem_union.mp hu with hv|hc
        · exact False.elim (hn hv)
        · exact hc
      · intro hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hi),
          (Finset.mem_sdiff.mp (hsub hi)).2⟩
  · intro U hU
    rw [Finset.card_sdiff_of_subset (hb U hU).2]

private theorem newton_mass_zeta (b r : ℕ → ℝ) (S V : Finset α) :
    (∑ U ∈ S.powerset,newtonMass b r U V) =
      if V⊆S then b V.card*r S.card else 0 := by
  classical
  by_cases hVS : V⊆S
  · rw [if_pos hVS]
    unfold newtonMass
    rw [← Finset.sum_filter]
    rw [← Finset.mul_sum]
    rw [interval_powerset_sum S V hVS (fun j => (fwdDiff 1)^[j] r V.card)]
    rw [Finset.sum_powerset_apply_card (fun j => (fwdDiff 1)^[j] r V.card)]
    rw [Finset.card_sdiff_of_subset hVS]
    congr 1
    have h := shift_eq_sum_fwdDiff_iter 1 r (S.card-V.card) V.card
    simpa [nsmul_eq_mul, Nat.add_sub_of_le (Finset.card_le_card hVS)] using h.symm
  · rw [if_neg hVS]
    apply Finset.sum_eq_zero
    intro U hU
    have hn : ¬ V⊆U := fun hu => hVS (hu.trans (Finset.mem_powerset.mp hU))
    simp [newtonMass,hn]

private theorem newton_shift_nonneg (r : ℕ→ℝ) (T N v j : ℕ)
    (hc : ∀ k≤N-T,0≤(fwdDiff 1)^[k] r T)
    (hv : T≤v) (h : v+j≤N) :
    0≤(fwdDiff 1)^[j] r v := by
  have he := shift_eq_sum_fwdDiff_iter 1 ((fwdDiff 1)^[j] r) (v-T) T
  have hTv : T+(v-T)=v := by omega
  simp only [nsmul_eq_mul, mul_one] at he
  change (fwdDiff 1)^[j] r (T+(v-T)) = _ at he
  rw [hTv] at he
  rw [he]
  apply Finset.sum_nonneg
  intro k hk
  have hkn : k+j≤N-T := by have hh:=Finset.mem_range.mp hk; omega
  rw [← Function.iterate_add_apply]
  exact mul_nonneg (by positivity) (hc (k+j) hkn)

private theorem newton_mass_nonneg (b r : ℕ→ℝ) (T N : ℕ)
    (hb : ∀ v,0≤b v) (hb0 : ∀ v<T,b v=0)
    (hc : ∀ k≤N-T,0≤(fwdDiff 1)^[k] r T)
    (U V : Finset α) (hu : U.card≤N) :
    0≤newtonMass b r U V := by
  unfold newtonMass
  split
  · rename_i hVU
    by_cases hv : T≤V.card
    · apply mul_nonneg (hb _)
      apply newton_shift_nonneg r T N V.card (U.card-V.card) hc hv
      have hcard := Finset.card_le_card hVU
      omega
    · rw [hb0 _ (by omega),zero_mul]
  · exact le_rfl

/-- Unnormalized stochastic transport masses.  Their row mass equals
the source weight, and their column-incidence sum is the rescaled
target weight on every feasible latent mask.  Requiring all submasks
simultaneously makes the triangular constraint exact. -/
def WeightedGarbling (X : Finset α) (a b r : ℕ→ℝ)
    (d : Finset α→Finset α→ℝ) : Prop :=
  (∀ U⊆X,∀ V⊆X,0≤d U V) ∧
  (∀ U⊆X,∀ V⊆X,¬V⊆U→d U V=0) ∧
  (∀ U⊆X,∑ V∈X.powerset,d U V=a U.card) ∧
  (∀ S⊆X,∀ V⊆X,
    (∑ U∈S.powerset,d U V)=if V⊆S then b V.card*r S.card else 0)

/-- Every exact nonnegative labelled transport has forced entries.
This is stronger than uniqueness of a permutation-symmetric ansatz:
triangular labelled incidence identifies all observable masses. -/
theorem weighted_garbling_unique (X : Finset α) (a b r : ℕ→ℝ)
    (d : Finset α→Finset α→ℝ) (hd : WeightedGarbling X a b r d)
    (U V : Finset α) (hU : U⊆X) (hV : V⊆X) :
    d U V=newtonMass b r U V := by
  apply zeta_unique X (fun U => d U V) (fun U => newtonMass b r U V) _ U hU
  intro S hS
  rw [hd.2.2.2 S hS V hV,newton_mass_zeta]

private theorem newton_mass_row (X : Finset α) (a b r : ℕ→ℝ)
    (hrel : ∀ S⊆X,subsetWeight a S=r S.card*subsetWeight b S)
    (U : Finset α) (hU : U⊆X) :
    (∑ V∈X.powerset,newtonMass b r U V)=a U.card := by
  classical
  apply zeta_unique X (fun U => ∑ V∈X.powerset,newtonMass b r U V)
    (fun U=>a U.card) _ U hU
  intro S hS
  rw [Finset.sum_comm]
  simp_rw [newton_mass_zeta]
  rw [← Finset.sum_filter]
  have he : X.powerset.filter (fun V=>V⊆S)=S.powerset := by
    ext V
    simp only [Finset.mem_filter,Finset.mem_powerset]
    exact ⟨fun h=>h.2,fun h=>⟨h.trans hS,h⟩⟩
  rw [he,←Finset.sum_mul]
  have hh := hrel S hS
  unfold subsetWeight at hh
  rw [hh,mul_comm]

/-- Complete finite Newton cone criterion for the unnormalized labelled
subset transport.  The relation between the source and target zeta
weights determines the ratio r on every feasible latent mask; zero
rows and missing observed sizes are explicitly allowed. -/
theorem weighted_subset_garbling_iff (X : Finset α) (a b r : ℕ→ℝ) (T : ℕ)
    (hT : T≤X.card) (hb : ∀ v,0≤b v) (hb0 : ∀ v<T,b v=0) (hbT : 0<b T)
    (hrel : ∀ S⊆X,subsetWeight a S=r S.card*subsetWeight b S) :
    (∃ d : Finset α→Finset α→ℝ,WeightedGarbling X a b r d) ↔
      ∀ k≤X.card-T,0≤(fwdDiff 1)^[k] r T := by
  constructor
  · rintro ⟨d,hd⟩ k hk
    obtain ⟨U,hUX,hUcard⟩ := Finset.exists_subset_card_eq (s:=X)
      (n:=T+k) (by omega : T+k≤X.card)
    obtain ⟨V,hVU,hVcard⟩ := Finset.exists_subset_card_eq (s:=U)
      (n:=T) (by omega : T≤U.card)
    have hV := hVU.trans hUX
    have hn := hd.1 U hUX V hV
    rw [weighted_garbling_unique X a b r d hd U V hUX hV] at hn
    simp only [newtonMass,if_pos hVU,hUcard,hVcard,Nat.add_sub_cancel_left] at hn
    exact nonneg_of_mul_nonneg_right hn hbT
  · intro hc
    refine ⟨newtonMass b r,?_,?_,?_,?_⟩
    · intro U hU V hV
      exact newton_mass_nonneg b r T X.card hb hb0 hc U V (Finset.card_le_card hU)
    · intro U hU V hV h
      simp [newtonMass,h]
    · intro U hU
      exact newton_mass_row X a b r hrel U hU
    · intro S hS V hV
      exact newton_mass_zeta b r S V

/-- Row-stochastic labelled mask postprocessing.  The final condition
is exactly the normalized-channel simulation equation multiplied by
the source normalizer.  For masks below the common minimum both sides
are zero, so it does not impose a spurious conditional law there. -/
def StochasticGarbling (X : Finset α) (a b r : ℕ→ℝ)
    (K : Finset α→Finset α→ℝ) : Prop :=
  (∀ U⊆X,∀ V⊆X,0≤K U V) ∧
  (∀ U⊆X,∑ V∈X.powerset,K U V=1) ∧
  (∀ S⊆X,∀ V⊆X,
    (∑ U∈S.powerset,a U.card*K U V)=if V⊆S then b V.card*r S.card else 0)

/-- Exact Blackwell order of the real labelled subset experiment is
the finite Newton cone, including zero source rows.  No permutation
symmetrization is assumed; the proof uses the forced actual masses
and normalizes them only on observable source rows. -/
theorem subset_stochastic_garbling_iff (X : Finset α) (a b r : ℕ→ℝ) (T : ℕ)
    (hT : T≤X.card) (ha : ∀ u,0≤a u) (hb : ∀ v,0≤b v)
    (hb0 : ∀ v<T,b v=0) (hbT : 0<b T)
    (hrel : ∀ S⊆X,subsetWeight a S=r S.card*subsetWeight b S) :
    (∃ K : Finset α→Finset α→ℝ,StochasticGarbling X a b r K) ↔
      ∀ k≤X.card-T,0≤(fwdDiff 1)^[k] r T := by
  classical
  rw [← weighted_subset_garbling_iff X a b r T hT hb hb0 hbT hrel]
  constructor
  · rintro ⟨K,hK⟩
    let d : Finset α→Finset α→ℝ := fun U V=>a U.card*K U V
    refine ⟨d,?_,?_,?_,hK.2.2⟩
    · intro U hU V hV
      exact mul_nonneg (ha _) (hK.1 U hU V hV)
    · intro U hU V hV hn
      have hz:=hK.2.2 U hU V hV
      rw [if_neg hn] at hz
      have hle : d U V≤∑ W∈U.powerset,d W V :=
        Finset.single_le_sum
          (fun W hW=>mul_nonneg (ha _) (hK.1 W
            ((Finset.mem_powerset.mp hW).trans hU) V hV))
          (Finset.mem_powerset.mpr Finset.Subset.rfl)
      change (∑ W∈U.powerset,d W V)=0 at hz
      rw [hz] at hle
      exact le_antisymm hle (mul_nonneg (ha _) (hK.1 U hU V hV))
    · intro U hU
      change (∑ V∈X.powerset,a U.card*K U V)=a U.card
      rw [←Finset.mul_sum,hK.2.1 U hU,mul_one]
  · rintro ⟨d,hd⟩
    let K : Finset α→Finset α→ℝ := fun U V=>
      if a U.card=0 then (if V=∅ then 1 else 0) else d U V/a U.card
    have hscale (U V : Finset α) (hU : U⊆X) (hV : V⊆X) : a U.card*K U V=d U V := by
      unfold K
      by_cases hzero : a U.card=0
      · have hh : d U V≤∑ W∈X.powerset,d U W :=
          Finset.single_le_sum (fun W hW=>hd.1 U hU W (Finset.mem_powerset.mp hW))
            (Finset.mem_powerset.mpr hV)
        rw [hd.2.2.1 U hU,hzero] at hh
        rw [hzero,zero_mul,le_antisymm hh (hd.1 U hU V hV)]
      · rw [if_neg hzero]
        field_simp [hzero] <;> ring
    refine ⟨K,?_,?_,?_⟩
    · intro U hU V hV
      unfold K
      split
      · split <;> norm_num
      · exact div_nonneg (hd.1 U hU V hV) (ha _)
    · intro U hU
      unfold K
      by_cases hz : a U.card=0
      · simp only [hz,if_true]
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro V _ hne
          simp [hne]
        · intro hn
          exact False.elim (hn (Finset.mem_powerset.mpr (Finset.empty_subset X)))
      · simp only [if_neg hz,←Finset.sum_div,hd.2.2.1 U hU,div_self hz]
    · intro S hS V hV
      calc
        _ = ∑ U∈S.powerset,d U V := by
          apply Finset.sum_congr rfl
          intro U hu
          exact hscale U V ((Finset.mem_powerset.mp hu).trans hS) hV
        _ = _ := hd.2.2.2 S hS V hV

#print axioms subset_stochastic_garbling_iff
#print axioms weighted_subset_garbling_iff
#print axioms weighted_garbling_unique
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetNewtonGarbling
