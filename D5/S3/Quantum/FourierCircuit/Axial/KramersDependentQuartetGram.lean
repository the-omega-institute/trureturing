/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Planar reflected Gram reconstruction by literal Example 5.6 plus components. -/
import D5.S3.Quantum.FourierCircuit.KramersCommonPhaseAutocorrelation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersDependentQuartetGram

open KramersCommonPhaseAutocorrelation

def firstGram (a b c d : Fin 3 → ℂ) : ℂ :=
  firstRelative a b c d 1 1 1 1 0 + firstRelative a b c d 1 1 1 1 1

def secondGram (a b c d : Fin 3 → ℂ) : ℂ :=
  secondRelative a b c d 1 1 1 1 0 + secondRelative a b c d 1 1 1 1 1

def baseA : Fin 3 → ℂ := fun i => if i = 0 then 1 else 0
def baseB : Fin 3 → ℂ := fun _ => 0

def fourierA (r t : ℝ) : Fin 3 → ℂ := fun i => if i = 0 then ⟨0,r⟩ else if i = 1 then ⟨0,-t⟩ else 0
def fourierB : Fin 3 → ℂ := fun _ => 0

/-- The complex and transverse component rows of an actual plus - complement
vector in the published three - parameter family, with planar axis (a,b)
and planar cubic - root axis (p,q). The third slot is zero padding. -/
def exampleA (r t s a b p q : ℝ) : Fin 3 → ℂ :=
  fun i => if i = 0 then ⟨0,r * a⟩ else if i = 1 then ⟨t * s * (p * a + q * b),t * a / 2⟩ else 0

def exampleB (r t s a b p q : ℝ) : Fin 3 → ℂ :=
  fun i => if i = 0 then ⟨r * b,0⟩ else if i = 1 then ⟨t * b / 2,-t * s * (p * b - q * a)⟩ else 0

private theorem base_edges (r t s a b p q : ℝ) :
    firstGram baseA baseB (exampleA r t s a b p q) (exampleB r t s a b p q) =
      ⟨0,r * a⟩ ∧
    secondGram baseA baseB (exampleA r t s a b p q) (exampleB r t s a b p q) =
      ⟨r * b,0⟩ := by
  constructor <;> simp [firstGram,secondGram,firstRelative,secondRelative,baseA,baseB,exampleA,exampleB]

private theorem fourier_edge (r t s a b p q : ℝ)
    (hr : r ^ 2 = 1 / 3) (ht : t ^ 2 = 2 / 3) (hrel : t ^ 2 * s = r) :
    firstGram (fourierA r t) fourierB (exampleA r t s a b p q) (exampleB r t s a b p q) =
      ⟨0,r * (p * a + q * b)⟩ ∧
    secondGram (fourierA r t) fourierB (exampleA r t s a b p q) (exampleB r t s a b p q) =
      ⟨r * (p * b - q * a),0⟩ := by
  constructor <;> apply Complex.ext <;>
    simp [firstGram,secondGram,firstRelative,secondRelative,fourierA,fourierB,
      exampleA,exampleB,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im]
  · linear_combination a * hr - a / 2 * ht
  · linear_combination (p * a + q * b) * hrel
  · linear_combination (p * b - q * a) * hrel
  · linear_combination -(b * hr - b / 2 * ht)

private theorem opposite_edge (r t s a b c d p q : ℝ)
    (hr : r ^ 2 = 1 / 3) (ht : t ^ 2 = 2 / 3) (hs : s ^ 2 = 3 / 4)
    (hrel : t ^ 2 * s = r) (hpq : p ^ 2 + q ^ 2 = 1) :
    firstGram (exampleA r t s a b p q) (exampleB r t s a b p q)
      (exampleA r t s c d (-p) (-q)) (exampleB r t s c d (-p) (-q)) =
      ⟨0,r * ((a * p + b * q) * c + (a * q - b * p) * d)⟩ ∧
    secondGram (exampleA r t s a b p q) (exampleB r t s a b p q)
      (exampleA r t s c d (-p) (-q)) (exampleB r t s c d (-p) (-q)) =
      ⟨r * ((a * p + b * q) * d - (a * q - b * p) * c),0⟩ := by
  constructor <;> apply Complex.ext <;>
    simp [firstGram,secondGram,firstRelative,secondRelative,exampleA,exampleB,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im]
  · linear_combination (a * c + b * d) * hr - (a * c + b * d) / 2 * ht -
      (a * c + b * d) * t ^ 2 * hs - (a * c + b * d) * t ^ 2 * s ^ 2 * hpq
  · linear_combination ((a * p + b * q) * c + (a * q - b * p) * d) * hrel
  · linear_combination ((a * p + b * q) * d - (a * q - b * p) * c) * hrel
  · linear_combination -(a * d - b * c) * hr + (a * d - b * c) / 2 * ht +
      (a * d - b * c) * t ^ 2 * hs + (a * d - b * c) * t ^ 2 * s ^ 2 * hpq

/-- Actual six plus - Gram edge entries of the published reflected
three - axis family, computed with the protected relative components. -/
theorem example56_plus_gram (r t s a b c d p q : ℝ)
    (hr : r ^ 2 = 1 / 3) (ht : t ^ 2 = 2 / 3) (hs : s ^ 2 = 3 / 4)
    (hrel : t ^ 2 * s = r) (hpq : p ^ 2 + q ^ 2 = 1) :
    firstGram baseA baseB (fourierA r t) fourierB = ⟨0,r⟩ ∧
    secondGram baseA baseB (fourierA r t) fourierB = 0 ∧
    firstGram baseA baseB (exampleA r t s a b p q) (exampleB r t s a b p q) = ⟨0,r * a⟩ ∧
    secondGram baseA baseB (exampleA r t s a b p q) (exampleB r t s a b p q) = ⟨r * b,0⟩ ∧
    firstGram baseA baseB (exampleA r t s c d (-p) (-q))
      (exampleB r t s c d (-p) (-q)) = ⟨0,r * c⟩ ∧
    secondGram baseA baseB (exampleA r t s c d (-p) (-q))
      (exampleB r t s c d (-p) (-q)) = ⟨r * d,0⟩ ∧
    firstGram (fourierA r t) fourierB (exampleA r t s a b p q)
      (exampleB r t s a b p q) = ⟨0,r * (p * a + q * b)⟩ ∧
    secondGram (fourierA r t) fourierB (exampleA r t s a b p q)
      (exampleB r t s a b p q) = ⟨r * (p * b - q * a),0⟩ ∧
    firstGram (fourierA r t) fourierB (exampleA r t s c d (-p) (-q))
      (exampleB r t s c d (-p) (-q)) = ⟨0,r * (-(p * c) - q * d)⟩ ∧
    secondGram (fourierA r t) fourierB (exampleA r t s c d (-p) (-q))
      (exampleB r t s c d (-p) (-q)) = ⟨r * (-(p * d) + q * c),0⟩ ∧
    firstGram (exampleA r t s a b p q) (exampleB r t s a b p q)
      (exampleA r t s c d (-p) (-q)) (exampleB r t s c d (-p) (-q)) =
      ⟨0,r * ((a * p + b * q) * c + (a * q - b * p) * d)⟩ ∧
    secondGram (exampleA r t s a b p q) (exampleB r t s a b p q)
      (exampleA r t s c d (-p) (-q)) (exampleB r t s c d (-p) (-q)) =
      ⟨r * ((a * p + b * q) * d - (a * q - b * p) * c),0⟩ := by
  obtain ⟨h1,h2⟩ := base_edges r t s a b p q
  obtain ⟨h3,h4⟩ := base_edges r t s c d (-p) (-q)
  obtain ⟨h5,h6⟩ := fourier_edge r t s a b p q hr ht hrel
  obtain ⟨h7,h8⟩ := fourier_edge r t s c d (-p) (-q) hr ht hrel
  obtain ⟨h9,h10⟩ := opposite_edge r t s a b c d p q hr ht hs hrel hpq
  have h7' : _ := h7
  have h8' : _ := h8
  simp only [neg_mul,←sub_eq_add_neg,sub_neg_eq_add] at h7' h8'
  refine ⟨?_,?_,h1,h2,h3,h4,h5,h6,h7',h8',h9,h10⟩ <;>
    simp [firstGram,secondGram,firstRelative,secondRelative,baseA,baseB,fourierA,fourierB]


/-- The two off - diagonal Gram - square identities force the three remaining
planar axes from the first row and one free planar cubic - root direction. -/
theorem forced_planar_gram (a b c d e f g h j k : ℝ)
    (ha : a ^ 2 + b ^ 2 = 1) (hc : c ^ 2 + d ^ 2 = 1) (he : e ^ 2 + f ^ 2 = 1)
    (h01r : a * e + b * f + c * g + d * h = 0)
    (h01i : a * f - b * e + c * h - d * g = 0)
    (h02r : c * j + d * k = e) (h02i : c * k - d * j = f) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧
      e = p * a + q * b ∧ f = p * b - q * a ∧
      g=-(p * c) - q * d ∧ h=-(p * d) + q * c ∧
      j = (a * p + b * q) * c + (a * q - b * p) * d ∧
      k = (a * p + b * q) * d - (a * q - b * p) * c := by
  refine ⟨a * e + b * f,b * e - a * f,?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination (e ^ 2 + f ^ 2) * ha + he
  · linear_combination -e * ha
  · linear_combination -f * ha
  · linear_combination c * h01r - d * h01i - g * hc
  · linear_combination d * h01r + c * h01i - h * hc
  · linear_combination c * h02r - d * h02i - j * hc - (c * e - d * f) * ha
  · linear_combination d * h02r + c * h02i - k * hc - (d * e + c * f) * ha

/-- Reconstruction of the full supplied normalized planar Gram by the
literal plus - component rows of Example 5.6, using protected relative
component multiplication for all six edges. -/
theorem reconstruct_planar_gram (r t s a b c d e f g h j k : ℝ)
    (hr : r ^ 2 = 1 / 3) (ht : t ^ 2 = 2 / 3) (hs : s ^ 2 = 3 / 4) (hrel : t ^ 2 * s = r)
    (ha : a ^ 2 + b ^ 2 = 1) (hc : c ^ 2 + d ^ 2 = 1) (he : e ^ 2 + f ^ 2 = 1)
    (h01r : a * e + b * f + c * g + d * h = 0) (h01i : a * f - b * e + c * h - d * g = 0)
    (h02r : c * j + d * k = e) (h02i : c * k - d * j = f) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧
      firstGram baseA baseB (fourierA r t) fourierB = ⟨0,r⟩ ∧
      secondGram baseA baseB (fourierA r t) fourierB = 0 ∧
      firstGram baseA baseB (exampleA r t s a b p q) (exampleB r t s a b p q) = ⟨0,r * a⟩ ∧
      secondGram baseA baseB (exampleA r t s a b p q) (exampleB r t s a b p q) = ⟨r * b,0⟩ ∧
      firstGram baseA baseB (exampleA r t s c d (-p) (-q))
        (exampleB r t s c d (-p) (-q)) = ⟨0,r * c⟩ ∧
      secondGram baseA baseB (exampleA r t s c d (-p) (-q))
        (exampleB r t s c d (-p) (-q)) = ⟨r * d,0⟩ ∧
      firstGram (fourierA r t) fourierB (exampleA r t s a b p q)
        (exampleB r t s a b p q) = ⟨0,r * e⟩ ∧
      secondGram (fourierA r t) fourierB (exampleA r t s a b p q)
        (exampleB r t s a b p q) = ⟨r * f,0⟩ ∧
      firstGram (fourierA r t) fourierB (exampleA r t s c d (-p) (-q))
        (exampleB r t s c d (-p) (-q)) = ⟨0,r * g⟩ ∧
      secondGram (fourierA r t) fourierB (exampleA r t s c d (-p) (-q))
        (exampleB r t s c d (-p) (-q)) = ⟨r * h,0⟩ ∧
      firstGram (exampleA r t s a b p q) (exampleB r t s a b p q)
        (exampleA r t s c d (-p) (-q)) (exampleB r t s c d (-p) (-q)) = ⟨0,r * j⟩ ∧
      secondGram (exampleA r t s a b p q) (exampleB r t s a b p q)
        (exampleA r t s c d (-p) (-q)) (exampleB r t s c d (-p) (-q)) = ⟨r * k,0⟩ := by
  obtain ⟨p,q,hpq,he',hf,hg,hh,hj,hk⟩ :=
    forced_planar_gram a b c d e f g h j k ha hc he h01r h01i h02r h02i
  refine ⟨p,q,hpq,?_⟩
  rw [he',hf,hg,hh,hj,hk]
  exact example56_plus_gram r t s a b c d p q hr ht hs hrel hpq

#print axioms forced_planar_gram
#print axioms reconstruct_planar_gram

#print axioms example56_plus_gram

end D5.S3.Quantum.FourierCircuit.Axial.KramersDependentQuartetGram
