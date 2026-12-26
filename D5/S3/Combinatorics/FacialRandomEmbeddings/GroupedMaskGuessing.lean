/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing
   mirror-E: none(waiver:actual-grouped-mask-decision)
   anchors: []
   utility: none
   digest: Exact least-favorable weighted-family Bayes success and physical prefix decision certificates. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkUnion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMaskGuessing
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
open D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkUnion
noncomputable section

variable {m δ : ℕ} {R : Finset (Fin (m+2))}

abbrev GuessDecoder (R : Finset (Fin (m+2))) (δ : ℕ) :=
  Finset (Fin (m+2)) → Cols R δ → ℚ

def validDecoder (d : GuessDecoder R δ) : Prop :=
  (∀ U S,0≤d U S) ∧ ∀ U,∑ S,d U S=1

/-- Actual probability of guessing the one fixed hidden through mask.
The union lies in the full physical positional carrier, including
zero mass outcomes; no injectivity of the latent law is assumed. -/
def guessSuccess (r : ℕ) (d : GuessDecoder R δ) (S : Cols R δ) : ℚ :=
  ∑ U : Finset (Fin (m+2)),unionLaw r U S*d U S

def matchingMasks (P : Finset (Cols R δ)) (U : Finset (Fin (m+2))) :
    Finset (Cols R δ) := P.filter fun S=>U⊆S.val

def reachedUnions (P : Finset (Cols R δ)) : Finset (Finset (Fin (m+2))) :=
  Finset.univ.filter fun U=>(matchingMasks P U).Nonempty

def familyWeight (r : ℕ) (P : Finset (Cols R δ)) : ℚ :=
  ∑ S∈P,(trueWeight S)^r

def familySupply (r : ℕ) (P : Finset (Cols R δ)) : ℚ :=
  ∑ U∈reachedUnions P,unionWeight (R:=R) (δ:=δ) r U

/-- Unnormalized joint success for the prior putting mass proportional
to the actual coefficient power on the chosen finite family. -/
def weightedGuess (r : ℕ) (P : Finset (Cols R δ)) (d : GuessDecoder R δ) : ℚ :=
  ∑ S∈P,(trueWeight S)^r*guessSuccess r d S

private theorem familyWeight_pos (r : ℕ) (P : Finset (Cols R δ)) (hP : P.Nonempty) :
    0<familyWeight r P := by
  unfold familyWeight
  exact Finset.sum_pos (fun S _=>pow_pos (trueWeight_pos S) r) hP

private theorem weight_nonneg (r : ℕ) (U : Finset (Fin (m+2))) :
    0≤unionWeight (R:=R) (δ:=δ) r U := by
  unfold unionWeight
  exact Finset.sum_nonneg (fun z _=>(historyWeight_pos z).le)

private theorem weighted_entry (hR : 2≤R.card) (r : ℕ) (d : GuessDecoder R δ)
    (U : Finset (Fin (m+2))) (S : Cols R δ) :
    (trueWeight S)^r*(unionLaw r U S*d U S)=
      if U⊆S.val then unionWeight (R:=R) (δ:=δ) r U*d U S else 0 := by
  rw [actual_grouped_union_likelihood hR]
  by_cases h : U⊆S.val
  · rw [if_pos h,if_pos h]
    have hv : (trueWeight S)^r≠0 := pow_ne_zero _ (trueWeight_pos S).ne'
    field_simp [hv] <;> ring
  · simp [h]

private theorem weighted_guess_exchange (hR : 2≤R.card) (r : ℕ)
    (P : Finset (Cols R δ)) (d : GuessDecoder R δ) :
    weightedGuess r P d =
      ∑ U∈reachedUnions P,unionWeight (R:=R) (δ:=δ) r U*
        ∑ S∈matchingMasks P U,d U S := by
  classical
  unfold weightedGuess guessSuccess
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ U : Finset (Fin (m+2)),∑ S∈P,
        if U⊆S.val then unionWeight (R:=R) (δ:=δ) r U*d U S else 0 := by
      apply Finset.sum_congr rfl
      intro U _
      apply Finset.sum_congr rfl
      intro S _
      exact weighted_entry hR r d U S
    _ = ∑ U : Finset (Fin (m+2)),unionWeight (R:=R) (δ:=δ) r U*
        ∑ S∈matchingMasks P U,d U S := by
      apply Finset.sum_congr rfl
      intro U _
      rw [Finset.mul_sum,matchingMasks,Finset.sum_filter]
    _ = _ := by
      symm
      simp_rw [←Finset.mul_sum]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro U _ hU
      have hN : ¬(matchingMasks P U).Nonempty :=
        fun h=>hU (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp [Finset.not_nonempty_iff_eq_empty.mp hN]

private theorem weighted_family_upper (hR : 2≤R.card) (r : ℕ)
    (P : Finset (Cols R δ)) (d : GuessDecoder R δ) (hd : validDecoder d) :
    weightedGuess r P d≤familySupply r P := by
  rw [weighted_guess_exchange hR]
  unfold familySupply
  apply Finset.sum_le_sum
  intro U _
  have hh : (∑ S∈matchingMasks P U,d U S)≤1 := by
    rw [←hd.2 U]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun S _ _=>hd.1 U S)
  simpa using mul_le_mul_of_nonneg_left hh (weight_nonneg r U)

private theorem weighted_family_attain (hR : 2≤R.card) (r : ℕ)
    (P : Finset (Cols R δ)) (hP : P.Nonempty) :
    ∃ d : GuessDecoder R δ,validDecoder d ∧
      weightedGuess r P d=familySupply r P := by
  classical
  let S0 : Cols R δ := hP.choose
  let pick (U : Finset (Fin (m+2))) : Cols R δ :=
    if h : (matchingMasks P U).Nonempty then h.choose else S0
  let d : GuessDecoder R δ := fun U S=>if S=pick U then 1 else 0
  have hd : validDecoder d := by
    refine ⟨?_,?_⟩
    · intro U S
      by_cases h : S=pick U <;> simp [d,h]
    · intro U
      rw [Finset.sum_eq_single (pick U)]
      · simp [d]
      · intro S _ hS
        simp [d,hS]
      · simp
  refine ⟨d,hd,?_⟩
  rw [weighted_guess_exchange hR]
  unfold familySupply
  apply Finset.sum_congr rfl
  intro U hU
  have hh : (matchingMasks P U).Nonempty := (Finset.mem_filter.mp hU).2
  have hm : pick U∈matchingMasks P U := by
    unfold pick
    rw [dif_pos hh]
    exact hh.choose_spec
  have hsum : (∑ S∈matchingMasks P U,d U S)=1 := by
    rw [Finset.sum_eq_single (pick U)]
    · simp [d]
    · intro S _ hS
      simp [d,hS]
    · exact fun hn=>(hn hm).elim
  rw [hsum,mul_one]

/-- Exact optimal Bayes success for the actual grouped physical
experiment, for any nonempty family prior with weight proportional
to the actual coefficient powers. No identifiability assumption is
needed. The deterministic maximizer chooses an eligible superset of
the observed union, whereas arbitrary decoders cannot exceed the
same exact supply-to-weight ratio. -/
theorem actual_weighted_family_bayes_exact (hR : 2≤R.card) (r : ℕ)
    (P : Finset (Cols R δ)) (hP : P.Nonempty) :
    (∀ d : GuessDecoder R δ,validDecoder d →
      weightedGuess r P d/familyWeight r P≤familySupply r P/familyWeight r P) ∧
    ∃ d : GuessDecoder R δ,validDecoder d ∧
      weightedGuess r P d/familyWeight r P=familySupply r P/familyWeight r P := by
  have hh := familyWeight_pos r P hP
  constructor
  · intro d hd
    exact (div_le_div_iff_of_pos_right hh).2 (weighted_family_upper hR r P d hd)
  · obtain ⟨d,hd,he⟩ := weighted_family_attain hR r P hP
    exact ⟨d,hd,by rw [he]⟩

/-- The actual size cutoff family, whose physical joint coefficient
prior yields the prefix obstruction to guessing a single hidden mask. -/
def prefixMasks (k : ℕ) : Finset (Cols R δ) :=
  Finset.univ.filter fun S=>S.val.card≤k

/-- Every guaranteed success of a randomized decoder is bounded by
the exact physical prefix ratio at every nonempty cutoff. This
uses the actual Bayes theorem rather than a generic LP duality
assumption. The reverse inequality by accumulated nested supply is
a separate constructive theorem. -/
theorem actual_prefix_guess_upper (hR : 2≤R.card) (r k : ℕ)
    (hP : (prefixMasks (R:=R) (δ:=δ) k).Nonempty)
    (d : GuessDecoder R δ) (hd : validDecoder d) (v : ℚ)
    (hv : ∀ S : Cols R δ,v≤guessSuccess r d S) :
    v≤familySupply r (prefixMasks (R:=R) (δ:=δ) k)/
      familyWeight r (prefixMasks (R:=R) (δ:=δ) k) := by
  let P := prefixMasks (R:=R) (δ:=δ) k
  have hW := familyWeight_pos r P hP
  have hb : v*familyWeight r P≤weightedGuess r P d := by
    unfold familyWeight weightedGuess
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    rw [mul_comm v ((trueWeight S)^r)]
    exact mul_le_mul_of_nonneg_left (hv S) (pow_pos (trueWeight_pos S) r).le
  have hq : v≤weightedGuess r P d/familyWeight r P := (le_div_iff₀ hW).2 hb
  exact hq.trans ((actual_weighted_family_bayes_exact hR r P hP).1 d hd)

/-- A compatible physical union-to-mask allocation certifies an
actual decoder attaining the corresponding guaranteed success.
Rows carry exactly the physical union mass, and each target demand
is scaled by its actual coefficient power. This is the operational
bridge for nested prefix filling; no minimax or flow theorem is
assumed. -/
theorem actual_union_allocation_guarantee (hR : 2≤R.card) (r : ℕ)
    (S0 : Cols R δ) (x : GuessDecoder R δ) (v : ℚ)
    (hx : ∀ U S,0≤x U S)
    (hcompat : ∀ U S,¬U⊆S.val → x U S=0)
    (hrow : ∀ U,∑ S,x U S=unionWeight (R:=R) (δ:=δ) r U)
    (hdemand : ∀ S : Cols R δ,
      v*(trueWeight S)^r≤∑ U : Finset (Fin (m+2)),x U S) :
    ∃ d : GuessDecoder R δ,validDecoder d ∧
      ∀ S : Cols R δ,v≤guessSuccess r d S := by
  classical
  let W := unionWeight (R:=R) (δ:=δ) r
  let d : GuessDecoder R δ := fun U S=>
    if W U=0 then (if S=S0 then 1 else 0) else x U S/W U
  have hpos (U : Finset (Fin (m+2))) (h : W U≠0) : 0<W U :=
    lt_of_le_of_ne (weight_nonneg r U) (Ne.symm h)
  have hd : validDecoder d := by
    refine ⟨?_,?_⟩
    · intro U S
      dsimp [d]
      by_cases h : W U=0
      · by_cases he : S=S0 <;> simp [h,he]
      · rw [if_neg h]
        exact div_nonneg (hx U S) (hpos U h).le
    · intro U
      by_cases h : W U=0
      · simp_rw [show ∀ S, d U S=(if S=S0 then 1 else 0) from fun S=>by simp [d,h]]
        rw [Finset.sum_eq_single S0]
        · simp
        · intro S _ hS
          simp [hS]
        · simp
      · simp_rw [show ∀ S, d U S=x U S/W U from fun S=>by simp [d,h]]
        rw [←Finset.sum_div,hrow]
        exact div_self h
  refine ⟨d,hd,?_⟩
  have he (U : Finset (Fin (m+2))) (S : Cols R δ) :
      (trueWeight S)^r*(unionLaw r U S*d U S)=x U S := by
    rw [weighted_entry hR]
    by_cases hsub : U⊆S.val
    · rw [if_pos hsub]
      change W U*d U S=x U S
      by_cases h : W U=0
      · have hzero : x U S=0 := by
          have hh : x U S≤∑ T,x U T :=
            Finset.single_le_sum (fun T _=>hx U T) (Finset.mem_univ S)
          rw [hrow] at hh
          change x U S≤W U at hh
          rw [h] at hh
          exact le_antisymm hh (hx U S)
        rw [h,hzero,zero_mul]
      · simp only [d,h,if_false]
        field_simp [h] <;> ring
    · rw [if_neg hsub,hcompat U S hsub]
  intro S
  have hS : (trueWeight S)^r*guessSuccess r d S=
      ∑ U : Finset (Fin (m+2)),x U S := by
    unfold guessSuccess
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    exact he U S
  have h := hdemand S
  rw [←hS] at h
  exact (mul_le_mul_iff_right₀ (pow_pos (trueWeight_pos S) r)).1 (by
    simpa [mul_comm] using h)

#print axioms actual_weighted_family_bayes_exact
#print axioms actual_prefix_guess_upper
#print axioms actual_union_allocation_guarantee
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMaskGuessing
