/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/EqualExcessBudgetDecision
   mirror-E: none(waiver:physical-excess-two-decision-separation)
   anchors: []
   utility: none
   digest: Exact operational separation of split and joint excess-two positional channels. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.EqualExcessBudgetDecision
open ActualDiamondDecoder Polynomial
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The common feasible latent carrier for two excess-one draws
and a single excess-two draw. The two numerical kernels below are
the exact closed coefficient laws of those experiments. -/
abbrev Latent (α : Type*) [DecidableEq α] := {S : Finset α // S.Nonempty}

def budgetKernel (joint : Bool) (S : Latent α) (U : Finset α) : ℝ :=
  if U⊆S.val then
    if U.card=1 then
      if joint then 7/((S.val.card:ℝ)*(S.val.card+6:ℝ)) else 1/(S.val.card:ℝ)^2
    else if U.card=2 then
      if joint then 2/((S.val.card:ℝ)*(S.val.card+6:ℝ)) else 2/(S.val.card:ℝ)^2
    else 0
  else 0

def garbling (K : Finset α→Finset α→ℝ) : Prop :=
  (∀ U V,0≤K U V) ∧ ∀ U,∑ V,K U V=1

def simulates (source target : Bool) (K : Finset α→Finset α→ℝ) : Prop :=
  ∀ S : Latent α,∀ V : Finset α,
    budgetKernel target S V=∑ U,budgetKernel source S U*K U V

private theorem latCard_pos (S : Latent α) : (0:ℝ)<S.val.card := by
  exact_mod_cast Finset.card_pos.mpr S.property

private theorem kernel_nonneg (joint : Bool) (S : Latent α) (U : Finset α) :
    0≤budgetKernel joint S U := by
  have hp := latCard_pos S
  unfold budgetKernel
  split_ifs <;> positivity

private theorem kernel_self_pos (joint : Bool) (U : Finset α)
    (hU : U.card=1 ∨ U.card=2) :
    ∃ S : Latent α,S.val=U ∧ 0<budgetKernel joint S U := by
  have hpos : 0<U.card := by omega
  let S : Latent α:=⟨U,Finset.card_pos.mp hpos⟩
  refine ⟨S,rfl,?_⟩
  have hsubset : U⊆S.val := Finset.Subset.rfl
  have hp : (0:ℝ)<U.card := by exact_mod_cast hpos
  rcases hU with h|h <;> cases joint <;>
    simp [budgetKernel,S,hsubset,h] <;> positivity

private theorem no_false_labels (source target : Bool)
    (K : Finset α→Finset α→ℝ) (hK : garbling K) (hSim : simulates source target K)
    (U V : Finset α) (hU : U.card=1 ∨ U.card=2) (hn : ¬V⊆U) : K U V=0 := by
  obtain ⟨S,hS,hpos⟩ := kernel_self_pos source U hU
  have hz : budgetKernel target S V=0 := by simp [budgetKernel,hS,hn]
  have hsum := hSim S V
  rw [hz] at hsum
  have hh : budgetKernel source S U*K U V≤∑ T,budgetKernel source S T*K T V :=
    Finset.single_le_sum (fun T _=>mul_nonneg (kernel_nonneg source S T) (hK.1 T V))
      (Finset.mem_univ U)
  rw [←hsum] at hh
  have hnK : K U V≤0 := by
    by_contra! hlt
    exact (not_lt_of_ge hh) (mul_pos hpos hlt)
  exact le_antisymm hnK (hK.1 U V)

private theorem kernel_zero_off_pair (source target : Bool)
    (K : Finset α→Finset α→ℝ) (hK : garbling K) (hSim : simulates source target K)
    (S : Latent α) (V U : Finset α) (hV : V.card=2) (hne : U≠V) :
    budgetKernel source S U*K U V=0 := by
  by_cases hu : U.card=1 ∨ U.card=2
  · have hn : ¬V⊆U := by
      intro hh
      have hcard := Finset.card_le_card hh
      have he : U.card=V.card := by omega
      exact hne (Finset.eq_of_subset_of_card_le hh he.le).symm
    rw [no_false_labels source target K hK hSim U V hu hn,mul_zero]
  · have h1 : U.card≠1 := fun h=>hu (Or.inl h)
    have h2 : U.card≠2 := fun h=>hu (Or.inr h)
    simp [budgetKernel,h1,h2]

private theorem pair_simulation (source target : Bool)
    (K : Finset α→Finset α→ℝ) (hK : garbling K) (hSim : simulates source target K)
    (S : Latent α) (V : Finset α) (hV : V.card=2) :
    budgetKernel target S V=budgetKernel source S V*K V V := by
  rw [hSim S V,Finset.sum_eq_single V]
  · intro U _ hne
    exact kernel_zero_off_pair source target K hK hSim S V U hV hne
  · simp

/-- Two literal free sites and one additional free site force different
garbling factors at the same observed pair, so no garbling from the
split closed channel to the joint closed channel exists. -/
theorem split_not_simulates_joint (V T : Finset α)
    (hV : V.card=2) (hT : T.card=3) (hVT : V⊆T) :
    ¬ ∃ K : Finset α→Finset α→ℝ,garbling K ∧ simulates false true K := by
  rintro ⟨K,hK,hSim⟩
  let SV : Latent α:=⟨V,Finset.card_pos.mp (by omega)⟩
  let ST : Latent α:=⟨T,Finset.card_pos.mp (by omega)⟩
  have h1:=pair_simulation false true K hK hSim SV V hV
  have h2:=pair_simulation false true K hK hSim ST V hV
  norm_num [budgetKernel,SV,hV] at h1
  norm_num [budgetKernel,ST,hV,hT,hVT] at h2
  linarith only [h1,h2]

/-- Reverse comparison fails already on a latent pair: the required
pair-to-pair probability exceeds one. -/
theorem joint_not_simulates_split (V : Finset α) (hV : V.card=2) :
    ¬ ∃ K : Finset α→Finset α→ℝ,garbling K ∧ simulates true false K := by
  rintro ⟨K,hK,hSim⟩
  let S : Latent α:=⟨V,Finset.card_pos.mp (by omega)⟩
  have hh:=pair_simulation true false K hK hSim S V hV
  norm_num [budgetKernel,S,hV] at hh
  have hb : K V V≤1 := by
    rw [←hK.2 V]
    exact Finset.single_le_sum (fun U _=>hK.1 V U) (Finset.mem_univ V)
  linarith only [hh,hb]

/-- Exact pair coefficient of the actual physical signed-word experiment
at the two latent sizes used in the noncomparison obstruction.
The split coefficient is the product of two actual excess-one
singleton weights, with the two orders of the distinct sites. -/
private theorem physical_pair_ratio (s : ℕ) (hs : s=2 ∨ s=3) :
    (2*(14:ℚ)^(s-1)*(positiveCoeff 1 1:ℚ)/(totalCoeff s 1:ℚ)*
      ((14:ℚ)^(s-1)*(positiveCoeff 1 1:ℚ)/(totalCoeff s 1:ℚ)))=
      2/(s:ℚ)^2 ∧
    ((14:ℚ)^(s-2)*(positiveCoeff 2 2:ℚ)/(totalCoeff s 2:ℚ))=
      2/((s:ℚ)*(s+6:ℚ)) := by
  have hp1 : positiveCoeff 1 1=8 := by
    norm_num [positiveCoeff, MarkObservationCoefficient.positivePoly, ←Polynomial.C_eq_natCast,
      coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  have hp2 : positiveCoeff 2 2=64 := by
    norm_num [positiveCoeff, MarkObservationCoefficient.positivePoly, pow_succ, coeff_mul,
      Finset.Nat.antidiagonal_succ, ←Polynomial.C_eq_natCast, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
  have ht1 : totalCoeff 2 1=224 := by
    norm_num [totalCoeff, noncapPoly, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      ←Polynomial.C_eq_natCast, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have ht2 : totalCoeff 2 2=512 := by
    norm_num [totalCoeff, noncapPoly, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      ←Polynomial.C_eq_natCast, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have ht3 : totalCoeff 3 1=4704 := by
    norm_num [totalCoeff, noncapPoly, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      ←Polynomial.C_eq_natCast, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have ht4 : totalCoeff 3 2=12096 := by
    norm_num [totalCoeff, noncapPoly, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
      ←Polynomial.C_eq_natCast, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases hs with h|h
  · subst s
    norm_num [hp1,hp2,ht1,ht2]
  · subst s
    norm_num [hp1,hp2,ht3,ht4]

/-- The literal physical pair-probability comparison already forbids
a single same-pair simulation coefficient on the two relevant latent
sizes; this consumes the actual protected count coefficients. -/
theorem actual_physical_pair_garbling_obstruction :
    ¬ ∃ c : ℚ,0≤c ∧ c≤1 ∧
      (∀ s : ℕ,(s=2 ∨ s=3) →
        (14:ℚ)^(s-2)*(positiveCoeff 2 2:ℚ)/(totalCoeff s 2:ℚ)=
        c*(2*(14:ℚ)^(s-1)*(positiveCoeff 1 1:ℚ)/(totalCoeff s 1:ℚ)*
          ((14:ℚ)^(s-1)*(positiveCoeff 1 1:ℚ)/(totalCoeff s 1:ℚ)))) := by
  rintro ⟨c,_,_,h⟩
  have h2:=h 2 (Or.inl rfl)
  have h3:=h 3 (Or.inr rfl)
  have h2':=physical_pair_ratio 2 (Or.inl rfl)
  have h3':=physical_pair_ratio 3 (Or.inr rfl)
  rw [h2'.1,h2'.2] at h2
  rw [h3'.1,h3'.2] at h3
  norm_num at h2 h3
  linarith only [h2,h3]

#print axioms split_not_simulates_joint
#print axioms joint_not_simulates_split
#print axioms actual_physical_pair_garbling_obstruction
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.EqualExcessBudgetDecision
