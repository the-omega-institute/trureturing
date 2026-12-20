/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/EndpointObservation
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Real projective observation of a shared bilateral Hurwitz gate word. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformWords

/-!
Omega original.

A run applies the same left and right gate words to every preparation.
Its projective endpoints depend only on the two side classes. The sign
quotient represents true projective lines for comparisons at fixed nonzero norm.
-/

open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided)

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation

/-- A quaternion sign class, valid at either rational or real coordinates. -/
def signSetoid (R : Type*) [CommRing R] : Setoid ℍ[R] where
  r a b := a = b ∨ a = -b
  iseqv := {
    refl := fun a => Or.inl rfl
    symm := by
      rintro a b (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (by simp only [h,neg_neg])
    trans := by
      rintro a b c (rfl | h) (rfl | h')
      · exact Or.inl rfl
      · exact Or.inr h'
      · exact Or.inr h
      · exact Or.inl (by simp only [h,h',neg_neg]) }

abbrev ProjectiveReadout (R : Type*) [CommRing R] := Quotient (signSetoid R)

def signQuotient {R : Type*} [CommRing R] (q : ℍ[R]) : ProjectiveReadout R := Quotient.mk _ q

/-- Inclusion of rational coordinates into real quaternion coordinates. -/
def realify (q : ℍ[ℚ]) : ℍ[ℝ] := ⟨q.re,q.imI,q.imJ,q.imK⟩

private theorem realify_neg (q : ℍ[ℚ]) : realify (-q) = -realify q := by
  ext <;> simp [realify]

private theorem realify_mul (p q : ℍ[ℚ]) : realify (p*q) = realify p * realify q := by
  ext <;> simp [realify, sub_eq_add_neg]

private theorem realify_star (q : ℍ[ℚ]) : realify (star q) = star (realify q) := by
  ext <;> simp [realify]

private theorem realify_injective : Function.Injective realify := by
  intro p q h
  apply Quaternion.ext p q
  · exact Rat.cast_injective (congrArg (fun x : ℍ[ℝ] => x.re) h)
  · exact Rat.cast_injective (congrArg (fun x : ℍ[ℝ] => x.imI) h)
  · exact Rat.cast_injective (congrArg (fun x : ℍ[ℝ] => x.imJ) h)
  · exact Rat.cast_injective (congrArg (fun x : ℍ[ℝ] => x.imK) h)

/-- Rational sign classes embed into real sign classes. -/
def realReadoutInclusion : ProjectiveReadout ℚ ↪ ProjectiveReadout ℝ where
  toFun := Quotient.lift (fun q => signQuotient (realify q)) (by
    intro a b h
    apply Quotient.sound
    change a = b ∨ a = -b at h
    change realify a = realify b ∨ realify a = -realify b
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (realify_neg b))
  inj' := by
    intro a b h
    revert h
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    have he : realify x = realify y ∨ realify x = -realify y := Quotient.exact h
    apply Quotient.sound
    change x = y ∨ x = -y
    rcases he with h | h
    · exact Or.inl (realify_injective h)
    · exact Or.inr (realify_injective (h.trans (realify_neg y).symm))

/-- Signed-projective class of the rational representative applied to the probe. -/
def rationalEndpoint (p : Side × Side) (q : ℍ[ℚ]) : ProjectiveReadout ℚ :=
  signQuotient (twoSided (projectiveHurwitz p.1) (projectiveHurwitz p.2) q)

/-- Real action of the classified bilateral rotation. -/
def realEndpoint (p : Side × Side) (q : ℍ[ℝ]) : ProjectiveReadout ℝ :=
  signQuotient (realify (projectiveHurwitz p.1) * q * star (realify (projectiveHurwitz p.2)))

theorem realEndpoint_on_rational (p : Side × Side) (q : ℍ[ℚ]) :
    realEndpoint p (realify q) = realReadoutInclusion (rationalEndpoint p q) := by
  change signQuotient _ = signQuotient (realify (twoSided _ _ q))
  rw [twoSided,realify_mul,realify_mul,realify_star]

/-- Composition of the sampled left and right rotations on the real quaternion probe. -/
def wordOutput (n : ℕ) (w : Word n × Word n) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  realify (wordRotor n w.1) * q * star (realify (wordRotor n w.2))

/-- A physical experiment reuses these same sampled words across its input preparations. -/
def wordEndpoint (n : ℕ) (w : Word n × Word n) (q : ℍ[ℝ]) : ProjectiveReadout ℝ :=
  signQuotient (wordOutput n w q)

/-- The physical word observation coincides with the classified action on every probe. -/
theorem wordEndpoint_eq_classified (n : ℕ) (w : Word n × Word n) :
    wordEndpoint n w = realEndpoint (wordClass n w.1,wordClass n w.2) := by
  have hl : wordRotor n w.1 = projectiveHurwitz (wordClass n w.1) ∨
      wordRotor n w.1 = -projectiveHurwitz (wordClass n w.1) :=
    of_decide_eq_true (wordRotor_classified n w.1)
  have hr : wordRotor n w.2 = projectiveHurwitz (wordClass n w.2) ∨
      wordRotor n w.2 = -projectiveHurwitz (wordClass n w.2) :=
    of_decide_eq_true (wordRotor_classified n w.2)
  funext q
  apply Quotient.sound (s := signSetoid ℝ)
  change let a := realify (projectiveHurwitz (wordClass n w.1))
    let b := realify (projectiveHurwitz (wordClass n w.2))
    let F := realify (wordRotor n w.1) * q * star (realify (wordRotor n w.2))
    F = a*q*star b ∨ F = -(a*q*star b)
  rcases hl with hl | hl <;> rcases hr with hr | hr <;> simp [hl,hr,realify_neg]

/-- Equal nonzero squared norm reduces scalar equivalence to equality up to sign. -/
theorem sign_readout_iff_sameLine {a b : ℍ[ℝ]} (hN : Quaternion.normSq a = Quaternion.normSq b)
    (hb : b ≠ 0) : signQuotient a = signQuotient b ↔ ∃ c : ℝ, c ≠ 0 ∧ a = c • b := by
  constructor
  · intro h
    have he : a = b ∨ a = -b := Quotient.exact h
    rcases he with rfl | he
    · exact ⟨1,one_ne_zero,by simp⟩
    · exact ⟨-1,by norm_num,by simpa using he⟩
  · rintro ⟨c,_,hc⟩
    rw [hc,Quaternion.normSq_smul] at hN
    have hs : c^2 = 1 := by
      apply mul_right_cancel₀ (Quaternion.normSq_ne_zero.mpr hb)
      simpa using hN
    have hz : (c-1)*(c+1) = 0 := by nlinarith only [hs]
    apply Quotient.sound
    change a = b ∨ a = -b
    rcases mul_eq_zero.mp hz with h | h
    · have he : c = 1 := by linarith
      exact Or.inl (by simpa [he] using hc)
    · have he : c = -1 := by linarith
      exact Or.inr (by simpa [he] using hc)

private theorem real_wordRotor_unit (n : ℕ) (w : Word n) :
    Quaternion.normSq (realify (wordRotor n w)) = 1 := by
  have hunit : ∀ k : Side, Quaternion.normSq (projectiveHurwitz k) = 1 := by
    decide +kernel
  have hs : wordRotor n w = projectiveHurwitz (wordClass n w) ∨
      wordRotor n w = -projectiveHurwitz (wordClass n w) :=
    of_decide_eq_true (wordRotor_classified n w)
  have hc (q : ℍ[ℚ]) : Quaternion.normSq (realify q) = ((Quaternion.normSq q : ℚ) : ℝ) := by
    simp [Quaternion.normSq_def',realify]
  rw [hc]
  rcases hs with h | h <;> simp [h,hunit]

private theorem wordOutput_norm (n : ℕ) (w : Word n × Word n) (q : ℍ[ℝ]) :
    Quaternion.normSq (wordOutput n w q) = Quaternion.normSq q := by
  simp [wordOutput,map_mul,real_wordRotor_unit]

/-- With fixed nonzero input, equality of the physical word readings is exactly equality
of their real projective lines. -/
theorem wordEndpoint_eq_iff_sameLine {n m : ℕ} (u : Word n × Word n) (v : Word m × Word m)
    {q : ℍ[ℝ]} (hq : q ≠ 0) :
    wordEndpoint n u q = wordEndpoint m v q ↔
      ∃ c : ℝ, c ≠ 0 ∧ wordOutput n u q = c • wordOutput m v q := by
  have hne : wordOutput m v q ≠ 0 := by
    intro h
    have hn := wordOutput_norm m v q
    rw [h,map_zero] at hn
    exact hq (Quaternion.normSq_eq_zero.mp hn.symm)
  exact sign_readout_iff_sameLine ((wordOutput_norm n u q).trans (wordOutput_norm m v q).symm) hne

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
