/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.IntervalSteps
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.TruncatedTaylor

open Finset Finsupp

namespace NymanTaylor
abbrev JetBounds (ι : Type*) := (ι →₀ ℕ) → Bounds

def JetBounds.Encloses {ι : Type*} (I : JetBounds ι) (p : MvPowerSeries ι ℝ) (n : ℕ) : Prop :=
  ∀ m, m.degree < n → (I m).Holds (p.coeff m)

def boundedSum {ι : Type*} (s : Finset ι) (I : ι → Bounds) : Bounds :=
  ⟨∑ i ∈ s, (I i).lo, ∑ i ∈ s, (I i).hi⟩

theorem boundedSum_sound {ι : Type*} {s : Finset ι} {I : ι → Bounds} {x : ι → ℝ}
    (h : ∀ i ∈ s, (I i).Holds (x i)) :
    (boundedSum s I).Holds (∑ i ∈ s, x i) := by
  unfold boundedSum Bounds.Holds
  push_cast
  exact ⟨sum_le_sum fun i hi => (h i hi).1, sum_le_sum fun i hi => (h i hi).2⟩

def JetBounds.add {ι : Type*} (I J : JetBounds ι) : JetBounds ι :=
  fun m => (I m).add (J m)

def JetBounds.sub {ι : Type*} (I J : JetBounds ι) : JetBounds ι :=
  fun m => (I m).sub (J m)

theorem JetBounds.add_sound {ι : Type*} {I J : JetBounds ι} {p q : MvPowerSeries ι ℝ} {n : ℕ}
    (hp : I.Encloses p n) (hq : J.Encloses q n) : (I.add J).Encloses (p+q) n := by
  intro m hm
  rw [map_add]
  exact Bounds.add_sound (hp m hm) (hq m hm)

theorem JetBounds.sub_sound {ι : Type*} {I J : JetBounds ι} {p q : MvPowerSeries ι ℝ} {n : ℕ}
    (hp : I.Encloses p n) (hq : J.Encloses q n) : (I.sub J).Encloses (p-q) n := by
  intro m hm
  rw [map_sub]
  exact Bounds.sub_sound (hp m hm) (hq m hm)

def ofCoordinates {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) : ι →₀ ℕ where
  support := Finset.univ.filter fun i => f i ≠ 0
  toFun := f
  mem_support_toFun := by simp

@[simp] theorem ofCoordinates_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) (i : ι) : ofCoordinates f i = f i := rfl

private def splitEmbedding {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι →₀ ℕ) :
    (ι → ℕ) ↪ (ι →₀ ℕ) × (ι →₀ ℕ) where
  toFun f := (ofCoordinates f, ofCoordinates (fun i => m i-f i))
  inj' := by
    intro f g h
    funext i
    simpa using congrArg (fun p : (ι →₀ ℕ) × (ι →₀ ℕ) => p.1 i) h

def coefficientSplits {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι →₀ ℕ) :
    Finset ((ι →₀ ℕ) × (ι →₀ ℕ)) :=
  (Fintype.piFinset fun i => Finset.range (m i+1)).map (splitEmbedding m)

theorem coefficientSplits_eq_antidiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι →₀ ℕ) : coefficientSplits m = antidiagonal m := by
  apply Finset.ext
  intro p
  rcases p with ⟨a,b⟩
  simp only [coefficientSplits,Finset.mem_map,Fintype.mem_piFinset,Finset.mem_range,Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨f,h,hPair⟩
    have ha : ofCoordinates f = a := congrArg Prod.fst hPair
    have hb : ofCoordinates (fun i => m i-f i) = b := congrArg Prod.snd hPair
    rw [← ha,← hb]
    apply Finsupp.ext
    intro i
    change (ofCoordinates f) i + (ofCoordinates (fun j => m j-f j)) i = m i
    simp only [ofCoordinates_apply]
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (h i))
  · intro h
    refine ⟨fun i => a i, ?_, ?_⟩
    · intro i
      change a i < m i + 1
      have hi := DFunLike.congr_fun h i
      change a i+b i = m i at hi
      omega
    · apply Prod.ext <;> apply Finsupp.ext <;> intro i
      · exact ofCoordinates_apply _ _
      · have hi := DFunLike.congr_fun h i
        change a i+b i = m i at hi
        change ofCoordinates (fun j => m j-a j) i = b i
        rw [ofCoordinates_apply]
        omega

def JetBounds.mul {ι : Type*} [Fintype ι] [DecidableEq ι] (I J : JetBounds ι) : JetBounds ι :=
  fun m => boundedSum (coefficientSplits m) (fun (a,b) => (I a).mul (J b))

theorem JetBounds.mul_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I J : JetBounds ι} {p q : MvPowerSeries ι ℝ} {n : ℕ}
    (hp : I.Encloses p n) (hq : J.Encloses q n) : (I.mul J).Encloses (p*q) n := by
  intro m hm
  rw [MvPowerSeries.coeff_mul]
  change (boundedSum (coefficientSplits m) _).Holds _
  rw [coefficientSplits_eq_antidiagonal]
  apply boundedSum_sound
  intro ij hij
  have hsum : ij.1+ij.2 = m := mem_antidiagonal.mp hij
  have hi : ij.1 ≤ m := by rw [← hsum]; exact le_add_of_nonneg_right (by simp)
  have hj : ij.2 ≤ m := by rw [← hsum]; exact le_add_of_nonneg_left (by simp)
  exact Bounds.mul_sound (hp _ ((degree_mono hi).trans_lt hm)) (hq _ ((degree_mono hj).trans_lt hm))


end NymanTaylor
