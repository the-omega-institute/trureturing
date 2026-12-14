/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/UniformWords
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform native gate words induce the Hurwitz side law. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw

/-!
Omega original.

A word consists of one initial native gate and finitely many subsequent gates.
The product of the associated rotors is classified up to sign. Counting uniform
words with a specified class yields the one-side law for any positive depth.
-/

open Finset
open scoped Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw

/-- A positive-depth word, indexed by the number of letters after its first gate. -/
def Word : ℕ → Type
  | 0 => Fin 8
  | n+1 => Word n × Fin 8

instance (n : ℕ) : Fintype (Word n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 8))
  | succ n h =>
    letI := h
    exact inferInstanceAs (Fintype (Word n × Fin 8))

/-- Compose the sampled rotors with the newest gate acting last. -/
def wordRotor : (n : ℕ) → Word n → ℍ[ℚ]
  | 0, w => trigram w
  | n+1, w => trigram w.2 * wordRotor n w.1

private def advanceClass (j : Side) (a : Fin 8) : Side :=
  Classical.choose (all_products_unique (j,.inr a)).exists

private theorem advanceClass_eq_iff (j : Side) (a : Fin 8) (k : Side) :
    advanceClass j a = k ↔ sameProjectiveClass (trigram a * projectiveHurwitz j)
      (projectiveHurwitz k) := by
  let P (k : Side) := sameProjectiveClass (trigram a * projectiveHurwitz j) (projectiveHurwitz k) = true
  have hk : P (advanceClass j a) := Classical.choose_spec (all_products_unique (j,.inr a)).exists
  constructor
  · intro he
    exact he ▸ hk
  · intro he
    exact (all_products_unique (j,.inr a)).unique hk he

/-- Record the projective class of the rotor of a word. -/
def wordClass : (n : ℕ) → Word n → Side
  | 0, w => .inr w
  | n+1, w => advanceClass (wordClass n w.1) w.2

theorem wordRotor_classified (n : ℕ) (w : Word n) :
    sameProjectiveClass (wordRotor n w) (projectiveHurwitz (wordClass n w)) := by
  induction n with
  | zero =>
    exact decide_eq_true (Or.inl rfl)
  | succ n h =>
    rcases w with ⟨w,a⟩
    have inductionSign : wordRotor n w = projectiveHurwitz (wordClass n w) ∨
        wordRotor n w = -projectiveHurwitz (wordClass n w) := of_decide_eq_true (h w)
    have nextSign : trigram a * projectiveHurwitz (wordClass n w) =
        projectiveHurwitz (advanceClass (wordClass n w) a) ∨
        trigram a * projectiveHurwitz (wordClass n w) =
          -projectiveHurwitz (advanceClass (wordClass n w) a) :=
      of_decide_eq_true ((advanceClass_eq_iff _ _ _).mp rfl)
    apply decide_eq_true
    change trigram a * wordRotor n w = projectiveHurwitz (advanceClass (wordClass n w) a) ∨
      trigram a * wordRotor n w = -projectiveHurwitz (advanceClass (wordClass n w) a)
    rcases inductionSign with h₁ | h₁ <;> rcases nextSign with h₂ | h₂ <;>
      simp [h₁,h₂]

/-- Every word of depth n+1 is sampled with probability (1/8)^(n+1). -/
def uniformWordWeight (n : ℕ) : ℝ := (1/8)^(n+1)

private theorem uniformWordWeight_succ (n : ℕ) :
    uniformWordWeight (n+1) = uniformWordWeight n / 8 := by
  rw [uniformWordWeight,uniformWordWeight,pow_succ]
  ring

/-- The class law equals the probability of the corresponding collection of words. -/
theorem uniform_word_class_law (n : ℕ) (j : Side) :
    (∑ w : Word n, if wordClass n w = j then uniformWordWeight n else 0) =
      sideLawAfterMore n j := by
  classical
  induction n generalizing j with
  | zero =>
    change (∑ w : Fin 8, if (Sum.inr w : Side) = j then uniformWordWeight 0 else 0) =
      oneStepSideLaw j
    cases j <;> norm_num [uniformWordWeight,oneStepSideLaw]
  | succ n ih =>
    change (∑ w : Word n × Fin 8,
        if advanceClass (wordClass n w.1) w.2 = j then uniformWordWeight (n+1) else 0) =
      sideAdvance (sideLawAfterMore n) j
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    unfold sideAdvance
    apply sum_congr rfl
    intro a _
    rw [← Finset.sum_fiberwise (univ : Finset (Word n)) (wordClass n)]
    apply sum_congr rfl
    intro s _
    have hg := ih s
    rw [← Finset.sum_filter] at hg
    rw [← hg, Finset.sum_div]
    simp only [← advanceClass_eq_iff]
    calc
      _ = ∑ _w ∈ univ.filter (fun w : Word n => wordClass n w = s),
          if advanceClass s a = j then uniformWordWeight n / 8 else 0 := by
        apply sum_congr rfl
        intro w hw
        change (if advanceClass (wordClass n w) a = j then uniformWordWeight (n+1) else 0) = _
        rw [(mem_filter.mp hw).2,uniformWordWeight_succ]
      _ = _ := by split_ifs <;> simp

private theorem sum_uniform_word (n : ℕ) (v : Side → ℝ) :
    (∑ w : Word n, uniformWordWeight n * v (wordClass n w)) =
      ∑ j : Side, sideLawAfterMore n j * v j := by
  classical
  rw [← Finset.sum_fiberwise (univ : Finset (Word n)) (wordClass n)]
  refine sum_congr rfl fun j _ => ?_
  rw [← uniform_word_class_law,← Finset.sum_filter,Finset.sum_mul]
  apply sum_congr rfl
  intro w hw
  rw [(mem_filter.mp hw).2]

/-- Uniform independent left and right words induce the product of the two side laws. -/
theorem uniform_bilateral_word_expectation (n : ℕ) (v : Side × Side → ℝ) :
    (∑ w : Word n × Word n,
      uniformWordWeight n ^ 2 * v (wordClass n w.1,wordClass n w.2)) =
    ∑ j : Side × Side, independentLaw (sideLawAfterMore n) j * v j := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  calc
    _ = ∑ x : Word n, uniformWordWeight n *
        ∑ y : Word n, uniformWordWeight n * v (wordClass n x,wordClass n y) := by
      apply sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x : Word n, uniformWordWeight n *
        ∑ j : Side, sideLawAfterMore n j * v (wordClass n x,j) := by
      apply sum_congr rfl
      intro x _
      exact congrArg (uniformWordWeight n * ·) (sum_uniform_word n fun j => v (wordClass n x,j))
    _ = ∑ j : Side, ∑ x : Word n,
        uniformWordWeight n * (sideLawAfterMore n j * v (wordClass n x,j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ j : Side, ∑ i : Side,
        sideLawAfterMore n i * (sideLawAfterMore n j * v (i,j)) := by
      apply sum_congr rfl
      intro j _
      exact sum_uniform_word n fun i => sideLawAfterMore n j * v (i,j)
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp [independentLaw,mul_assoc]

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
