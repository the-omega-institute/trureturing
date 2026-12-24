/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24/MatchingUpper
   generality: I
   mirror-B: none(waiver:covered-by-lewis-won-conjecture-2-4-blueprint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Bound the weighted special-matching sum by a product of degrees. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

open scoped BigOperators

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

section FiniteMatchings

variable {ι ε α β : Type*} [Fintype ι] [Fintype ε] [Fintype α] [Fintype β]
  [DecidableEq ε] [DecidableEq α] [DecidableEq β]

/-- Unmatched vertices contribute their ordinary-line capacities. -/
noncomputable def unmatchedProduct (endpoint : ε → α) (x : α → ℝ)
    (M : Finset ε) : ℝ :=
  ∏ a ∈ Finset.univ \ M.image endpoint, x a

/-- The number of allowed edges at a vertex, counting the actual edges. -/
def intersectionDegree (allowed : Finset ε) (endpoint : ε → α) (a : α) : ℕ :=
  (allowed.filter fun e => endpoint e = a).card

private noncomputable def edgeAt (endpoint : ε → α) (M : Finset ε) (a : α) : Option ε :=
  if h : ∃ e ∈ M, endpoint e = a then some (Classical.choose h) else none

omit [Fintype ε] [Fintype α] [DecidableEq ε] in
private theorem edgeAt_eq_some {endpoint : ε → α} {M : Finset ε} {e : ε} {a : α}
    (hinj : Set.InjOn endpoint (↑M : Set ε)) :
    edgeAt endpoint M a = some e ↔ e ∈ M ∧ endpoint e = a := by
  unfold edgeAt
  split_ifs with h
  · obtain ⟨hm, ha⟩ := Classical.choose_spec h
    constructor
    · intro he
      cases Option.some.inj he
      exact ⟨hm, ha⟩
    · rintro ⟨he, hea⟩
      exact congrArg some (hinj hm he (ha.trans hea.symm))
  · simp only [false_iff]
    exact fun he => h ⟨e, he⟩

private noncomputable def optionWeight (allowed : Finset ε) (endpoint : ε → α)
    (x : α → ℝ) (q : ℝ) (a : α) : Option ε → ℝ
  | none => x a
  | some e => if e ∈ allowed ∧ endpoint e = a then Real.sqrt q else 0

omit [Fintype ε] in
private theorem prod_optionWeight_edgeAt (allowed : Finset ε) (endpoint : ε → α)
    (x : α → ℝ) (q : ℝ) (M : Finset ε) (hsub : M ⊆ allowed)
    (hinj : Set.InjOn endpoint (↑M : Set ε)) :
    (∏ a, optionWeight allowed endpoint x q a (edgeAt endpoint M a)) =
      (Real.sqrt q) ^ M.card * unmatchedProduct endpoint x M := by
  classical
  have hsplit : M.image endpoint ∪ (Finset.univ \ M.image endpoint) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  rw [← hsplit, Finset.prod_union (Finset.disjoint_sdiff), unmatchedProduct]
  congr 1
  · rw [← Finset.card_image_of_injOn hinj, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro a ha
    obtain ⟨e, he, hea⟩ := Finset.mem_image.mp ha
    rw [(edgeAt_eq_some hinj).mpr ⟨he, hea⟩, optionWeight, ite_eq_left ⟨hsub he, hea⟩]
  · apply Finset.prod_congr rfl
    intro a ha
    have h : ¬ ∃ e ∈ M, endpoint e = a :=
      fun he => (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr he)
    simp [edgeAt, h, optionWeight]

private theorem sum_sq_side_le (M : ι → Finset ε) (hM : Function.Injective M)
    (allowed : Finset ε) (endpoint : ε → α) (x : α → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (hsub : ∀ i, M i ⊆ allowed)
    (hinj : ∀ i, Set.InjOn endpoint (↑(M i) : Set ε)) :
    (∑ i, ((Real.sqrt q) ^ (M i).card * unmatchedProduct endpoint x (M i)) ^ 2) ≤
      ∏ a, (x a ^ 2 + q * intersectionDegree allowed endpoint a) := by
  classical
  let f (a : α) (o : Option ε) := optionWeight allowed endpoint x q a o ^ 2
  have hemb : Function.Injective (fun i => edgeAt endpoint (M i)) := by
    intro i j hij
    apply hM
    ext e
    constructor
    · intro he
      have h := (edgeAt_eq_some (hinj i)).mpr ⟨he, rfl⟩
      rw [show edgeAt endpoint (M i) (endpoint e) =
        edgeAt endpoint (M j) (endpoint e) from congrFun hij _] at h
      exact ((edgeAt_eq_some (hinj j)).mp h).1
    · intro he
      have h := (edgeAt_eq_some (hinj j)).mpr ⟨he, rfl⟩
      rw [show edgeAt endpoint (M j) (endpoint e) =
        edgeAt endpoint (M i) (endpoint e) from congrFun hij.symm _] at h
      exact ((edgeAt_eq_some (hinj i)).mp h).1
  calc
    _ = ∑ i, ∏ a, f a (edgeAt endpoint (M i) a) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← prod_optionWeight_edgeAt allowed endpoint x q (M i) (hsub i) (hinj i),
        Finset.prod_pow]
    _ ≤ ∑ g : α → Option ε, ∏ a, f a (g a) := by
      let g (a : α → Option ε) := ∏ v, f v (a v)
      rw [← Finset.sum_image (f := g) (s := Finset.univ) (fun _ _ _ _ h => hemb h)]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro a _ _
      exact Finset.prod_nonneg fun v _ => sq_nonneg (optionWeight allowed endpoint x q v (a v))
    _ = ∏ a, ∑ o : Option ε, f a o := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro a _
      rw [Fintype.sum_option]
      simp only [f, optionWeight, apply_ite (fun z : ℝ => z ^ 2), Real.sq_sqrt hq,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hfilter : (Finset.univ.filter fun e => e ∈ allowed ∧ endpoint e = a) =
          allowed.filter (fun e => endpoint e = a) := by
        ext e
        simp
      rw [hfilter, intersectionDegree]

/-- Apply Cauchy–Schwarz to the two ordinary-line factors of each matching.
The squared sum on each side is bounded by independent choices of an incident
edge or no edge at each vertex. -/
private theorem matching_sum_le_degree_product
    (M : ι → Finset ε) (hM : Function.Injective M) (allowed : Finset ε)
    (left : ε → α) (right : ε → β) (x : α → ℝ) (y : β → ℝ) (q : ℝ)
    (hq : 0 ≤ q)
    (hsub : ∀ i, M i ⊆ allowed)
    (hl : ∀ i, Set.InjOn left (↑(M i) : Set ε))
    (hr : ∀ i, Set.InjOn right (↑(M i) : Set ε)) :
    (∑ i, q ^ (M i).card * unmatchedProduct left x (M i) * unmatchedProduct right y (M i)) ≤
      (∏ a, Real.sqrt (x a ^ 2 + q * intersectionDegree allowed left a)) *
      (∏ b, Real.sqrt (y b ^ 2 + q * intersectionDegree allowed right b)) := by
  let L i := (Real.sqrt q) ^ (M i).card * unmatchedProduct left x (M i)
  let R i := (Real.sqrt q) ^ (M i).card * unmatchedProduct right y (M i)
  have hterm : ∀ i, L i * R i =
      q ^ (M i).card * unmatchedProduct left x (M i) * unmatchedProduct right y (M i) := by
    intro i
    have hs : (Real.sqrt q) ^ (M i).card * (Real.sqrt q) ^ (M i).card = q ^ (M i).card := by
      rw [← mul_pow, Real.mul_self_sqrt hq]
    dsimp [L, R]
    rw [mul_mul_mul_comm, hs, mul_assoc]
  simp_rw [← hterm]
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ L R).trans ?_
  rw [← Real.sqrt_prod _ (fun a _ => by positivity),
    ← Real.sqrt_prod _ (fun b _ => by positivity)]
  apply mul_le_mul
  · exact Real.sqrt_le_sqrt (sum_sq_side_le M hM allowed left x q hq hsub hl)
  · exact Real.sqrt_le_sqrt (sum_sq_side_le M hM allowed right y q hq hsub hr)
  · positivity
  · positivity

end FiniteMatchings

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
