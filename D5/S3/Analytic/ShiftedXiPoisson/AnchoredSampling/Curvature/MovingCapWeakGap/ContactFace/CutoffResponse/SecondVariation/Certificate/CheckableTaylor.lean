/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CheckableTaylor
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Checkable Taylor for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CheckedSqrtCandidate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ActualStationaryJetBounds

namespace NymanTaylor

structure CheckableTaylor (ι : Type*) (n : ℕ) where
  expression : TaylorExpression ι
  enclosure : Option (JetBounds ι)
  sound : ∀ I, enclosure = some I → I.Encloses expression.series n

namespace CheckableTaylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

def literal (x : ℝ) (I : Bounds) (h : I.Holds x) : CheckableTaylor ι n where
  expression := .const x
  enclosure := some (.constant I)
  sound I' hI := by
    cases Option.some.inj hI
    exact JetBounds.constant_sound h n

def coordinate (i : ι) : CheckableTaylor ι n where
  expression := .coord i
  enclosure := some (.coordinate i)
  sound I hI := by
    cases Option.some.inj hI
    exact JetBounds.coordinate_sound i n

def dyadic (a : CheckableTaylor ι n) (bits : ℕ) : CheckableTaylor ι n where
  expression := a.expression
  enclosure := a.enclosure.map fun I => I.dyadic bits
  sound J hJ := by
    obtain ⟨I, hI, rfl⟩ := Option.map_eq_some_iff.mp hJ
    exact JetBounds.dyadic_sound (a.sound I hI) bits

def binary (f : TaylorExpression ι → TaylorExpression ι → TaylorExpression ι)
    (bounds : JetBounds ι → JetBounds ι → JetBounds ι)
    (hf : ∀ {a b : TaylorExpression ι} {I J : JetBounds ι},
      I.Encloses a.series n → J.Encloses b.series n → (bounds I J).Encloses (f a b).series n)
    (a b : CheckableTaylor ι n) : CheckableTaylor ι n where
  expression := f a.expression b.expression
  enclosure := a.enclosure.bind fun I => b.enclosure.map (bounds I)
  sound K hK := by
    obtain ⟨I, hI, hRest⟩ := Option.bind_eq_some_iff.mp hK
    obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.mp hRest
    exact hf (a.sound I hI) (b.sound J hJ)

def add (a b : CheckableTaylor ι n) (bits : ℕ) : CheckableTaylor ι n :=
  (binary .add JetBounds.add JetBounds.add_sound a b).dyadic bits

def sub (a b : CheckableTaylor ι n) (bits : ℕ) : CheckableTaylor ι n :=
  (binary .sub JetBounds.sub JetBounds.sub_sound a b).dyadic bits

def mul (a b : CheckableTaylor ι n) (bits : ℕ) : CheckableTaylor ι n :=
  (binary .mul JetBounds.mul JetBounds.mul_sound a b).dyadic bits

def inv (a : CheckableTaylor ι n) (hn : 0 < n) (bits : ℕ) : CheckableTaylor ι n where
  expression := .inv a.expression
  enclosure := a.enclosure.bind fun I =>
    if (I 0).avoidsZero then some ((I.inverseSeries n).dyadic bits) else none
  sound K hK := by
    obtain ⟨I, hI, hRest⟩ := Option.bind_eq_some_iff.mp hK
    split at hRest
    · next hZero =>
      cases Option.some.inj hRest
      exact JetBounds.dyadic_sound (JetBounds.inverseSeries_sound (a.sound I hI) hn hZero) bits
    · contradiction

def sqrt (a : CheckableTaylor ι n) (hn : 0 < n) (bits : ℕ) : CheckableTaylor ι n where
  expression := .sqrt a.expression
  enclosure := a.enclosure.bind fun I =>
    if (I 0).avoidsZero then
      (checkedSqrtCandidate (I 0) bits).map fun root => (I.squareRootSeries root n).dyadic bits
    else none
  sound K hK := by
    obtain ⟨I, hI, hRest⟩ := Option.bind_eq_some_iff.mp hK
    split at hRest
    · next hZero =>
      obtain ⟨root, hRoot, rfl⟩ := Option.map_eq_some_iff.mp hRest
      have hCheck : (I 0).sqrtCheck root = true := by
        simp only [checkedSqrtCandidate] at hRoot
        split at hRoot
        · rename_i h
          cases Option.some.inj hRoot
          exact h
        · contradiction
      exact JetBounds.dyadic_sound (JetBounds.squareRootSeries_sound (a.sound I hI) hn hZero hCheck) bits
    · contradiction

end CheckableTaylor
end NymanTaylor
