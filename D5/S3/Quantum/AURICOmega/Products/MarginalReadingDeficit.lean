/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingDeficit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weights with nonnegative flip values: deficits c empty - c S add up along a code span. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds

/-! Deficits of weights with nonnegative flip values along the span of a family of sets.

The deficit of a set `S` under weights `c` is `c ∅ - c S`; it is nonnegative when all flip values
`∑ S, c S * (-1) ^ |S ∩ A|` are nonnegative. In that case the deficit is subadditive under
symmetric difference: `c S + c T ≤ c ∅ + c (S ∆ T)`.

The code span of a family `F` of sets of cells is the family of the symmetric differences of all
subfamilies of `F`. It is the smallest family that contains the empty set and the members of `F`
and is closed under symmetric difference. Every member of the code span has deficit at most the
sum of the deficits of the members of `F`. So if this sum is less than `c ∅`, every member of the
code span has positive weight. -/

noncomputable section

open scoped symmDiff

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds

variable {N : ℕ} {c : Finset (Fin N) → ℝ}

/-- The sign `(-1) ^ |(S ∆ T) ∩ A|` is the product of the signs `(-1) ^ |S ∩ A|` and
`(-1) ^ |T ∩ A|`. -/
private theorem neg_one_pow_symmDiff (S T A : Finset (Fin N)) :
    (-1 : ℝ) ^ ((S ∆ T) ∩ A).card = (-1) ^ (S ∩ A).card * (-1) ^ (T ∩ A).card := by
  have h : ∀ S : Finset (Fin N), (-1 : ℝ) ^ (S ∩ A).card = ∏ a ∈ A, if a ∈ S then -1 else 1 :=
    fun S => by rw [Finset.prod_ite_mem, Finset.prod_const, Finset.inter_comm]
  simp only [h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [Finset.mem_symmDiff, hS, hT]

/-- The pair inequality. If all flip values `∑ S, c S * (-1) ^ |S ∩ A|` are nonnegative, the
weights of two sets add up to at most the weight of the empty set plus the weight of their
symmetric difference. -/
theorem add_le_empty_add_symmDiff (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    (S T : Finset (Fin N)) : c S + c T ≤ c ∅ + c (S ∆ T) := by
  have key : 2 ^ N * (c ∅ + c (S ∆ T) - (c S + c T)) = ∑ A : Finset (Fin N),
      (1 - (-1) ^ (S ∩ A).card) * (1 - (-1) ^ (T ∩ A).card) * mixture c 1 (signFlip A) := by
    rw [mul_sub, mul_add, mul_add, ← sum_mixture_one_flip c ∅, ← sum_mixture_one_flip c (S ∆ T),
      ← sum_mixture_one_flip c S, ← sum_mixture_one_flip c T]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [neg_one_pow_symmDiff, Finset.empty_inter, Finset.card_empty]
    ring
  have hsign : ∀ n : ℕ, 0 ≤ 1 - (-1 : ℝ) ^ n := fun n => by
    rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
  have h : 0 ≤ 2 ^ N * (c ∅ + c (S ∆ T) - (c S + c T)) := key.symm ▸
    Finset.sum_nonneg fun A _ => mul_nonneg (mul_nonneg (hsign _) (hsign _)) (hf A)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity)).mp h)

/-- The symmetric difference of all members of a family `G` of sets of cells: the cells that lie
in an odd number of members of `G`. -/
def symmDiffSum (G : Finset (Finset (Fin N))) : Finset (Fin N) := {a | Odd {S ∈ G | a ∈ S}.card}

/-- The symmetric difference of the members of the empty family is the empty set. -/
@[simp]
theorem symmDiffSum_empty : symmDiffSum (∅ : Finset (Finset (Fin N))) = ∅ := by
  simp [symmDiffSum]

/-- Adding a new member `S` to a family changes the symmetric difference of its members by `S`. -/
theorem symmDiffSum_insert {G : Finset (Finset (Fin N))} {S : Finset (Fin N)} (hS : S ∉ G) :
    symmDiffSum (insert S G) = S ∆ symmDiffSum G := by
  ext a
  by_cases ha : a ∈ S
  · simp [symmDiffSum, Finset.mem_symmDiff, Finset.filter_insert, ha, hS, Nat.odd_add_one]
  · simp [symmDiffSum, Finset.mem_symmDiff, Finset.filter_insert, ha]

/-- The code span of a family `F` of sets of cells: the symmetric differences of all subfamilies
of `F`, where the empty subfamily gives the empty set. -/
def codeSpan (F : Finset (Finset (Fin N))) : Finset (Finset (Fin N)) :=
  F.powerset.image symmDiffSum

/-- A set lies in the code span of `F` exactly when it is the symmetric difference of the members
of a subfamily of `F`. -/
theorem mem_codeSpan {F : Finset (Finset (Fin N))} {g : Finset (Fin N)} :
    g ∈ codeSpan F ↔ ∃ G ⊆ F, symmDiffSum G = g := by
  simp [codeSpan]

/-- The empty set lies in every code span. -/
theorem empty_mem_codeSpan (F : Finset (Finset (Fin N))) : ∅ ∈ codeSpan F :=
  mem_codeSpan.mpr ⟨∅, F.empty_subset, symmDiffSum_empty⟩

/-- The symmetric difference of a member of `F` with a member of the code span of `F` lies in
the code span of `F`. -/
private theorem symmDiff_mem_codeSpan_of_mem {F : Finset (Finset (Fin N))} {S g : Finset (Fin N)}
    (hS : S ∈ F) (hg : g ∈ codeSpan F) : S ∆ g ∈ codeSpan F := by
  obtain ⟨G, hG, rfl⟩ := mem_codeSpan.mp hg
  by_cases hSG : S ∈ G
  · refine mem_codeSpan.mpr ⟨G.erase S, (G.erase_subset S).trans hG, ?_⟩
    conv_rhs => rw [← Finset.insert_erase hSG, symmDiffSum_insert (Finset.notMem_erase S G)]
    exact (symmDiff_symmDiff_cancel_left _ _).symm
  · exact mem_codeSpan.mpr
      ⟨insert S G, Finset.insert_subset hS hG, symmDiffSum_insert hSG⟩

/-- Every member of `F` lies in the code span of `F`. -/
theorem subset_codeSpan (F : Finset (Finset (Fin N))) : F ⊆ codeSpan F := fun S hS => by
  have h := symmDiff_mem_codeSpan_of_mem hS (empty_mem_codeSpan F)
  rwa [← Finset.bot_eq_empty, symmDiff_bot] at h

/-- The code span of `F` lies in every family that contains the empty set and the members of `F`
and is closed under symmetric difference. -/
theorem codeSpan_subset {F K : Finset (Finset (Fin N))} (hK0 : ∅ ∈ K)
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) (hF : F ⊆ K) : codeSpan F ⊆ K := by
  intro g hg
  obtain ⟨G, hG, rfl⟩ := mem_codeSpan.mp hg
  clear hg
  induction G using Finset.induction_on with
  | empty => rwa [symmDiffSum_empty]
  | insert S G hSG ih =>
    obtain ⟨hSF, hGF⟩ := Finset.insert_subset_iff.mp hG
    rw [symmDiffSum_insert hSG]
    exact hK S (hF hSF) _ (ih hGF)

/-- Code spans are closed under symmetric difference. -/
theorem symmDiff_mem_codeSpan (F : Finset (Finset (Fin N))) :
    ∀ S ∈ codeSpan F, ∀ T ∈ codeSpan F, S ∆ T ∈ codeSpan F := by
  intro S hS T hT
  obtain ⟨G, hG, rfl⟩ := mem_codeSpan.mp hS
  clear hS
  induction G using Finset.induction_on with
  | empty => rwa [symmDiffSum_empty, ← Finset.bot_eq_empty, bot_symmDiff]
  | insert S G hSG ih =>
    obtain ⟨hSF, hGF⟩ := Finset.insert_subset_iff.mp hG
    rw [symmDiffSum_insert hSG, symmDiff_assoc]
    exact symmDiff_mem_codeSpan_of_mem hSF (ih hGF)

/-- If all flip values are nonnegative, the deficit `c ∅ - c g` of the symmetric difference `g`
of the members of a family `G` is at most the sum of the deficits of the members of `G`. -/
theorem empty_sub_symmDiffSum_le (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    (G : Finset (Finset (Fin N))) :
    c ∅ - c (symmDiffSum G) ≤ ∑ S ∈ G, (c ∅ - c S) := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert S G hSG ih =>
    rw [symmDiffSum_insert hSG, Finset.sum_insert hSG]
    linarith [add_le_empty_add_symmDiff hf S (symmDiffSum G)]

/-- If all flip values are nonnegative, every member `g` of the code span of `F` has deficit
`c ∅ - c g` at most the sum of the deficits of the members of `F`. -/
theorem empty_sub_le_of_mem_codeSpan (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    {F : Finset (Finset (Fin N))} {g : Finset (Fin N)} (hg : g ∈ codeSpan F) :
    c ∅ - c g ≤ ∑ S ∈ F, (c ∅ - c S) := by
  obtain ⟨G, hG, rfl⟩ := mem_codeSpan.mp hg
  exact (empty_sub_symmDiffSum_le hf G).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hG fun S _ _ => sub_nonneg.mpr (le_empty hf S))

/-- If all flip values are nonnegative and the deficits `c ∅ - c S` of the members of `F` add up
to less than `c ∅`, every member of the code span of `F` has positive weight. -/
theorem pos_of_mem_codeSpan (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    {F : Finset (Finset (Fin N))} (hF : ∑ S ∈ F, (c ∅ - c S) < c ∅) {g : Finset (Fin N)}
    (hg : g ∈ codeSpan F) : 0 < c g := by
  linarith [empty_sub_le_of_mem_codeSpan hf hg]

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit
