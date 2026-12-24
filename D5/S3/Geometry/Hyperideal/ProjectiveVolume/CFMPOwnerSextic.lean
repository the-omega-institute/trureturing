/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPOwnerSextic
   mirror-E: none(waiver:corrected-carrier-finite-sextic-deficit)
   anchors: []
   utility: none
   digest: Symmetric sector cubics contract after actual owner averaging, and exact angle series give the regular corrected-carrier sextic coefficient. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPOwnerSextic
open scoped BigOperators

section Finite
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq E]

def cubic (K : S → S → ℝ) (x : S → ℝ) (i : S) : ℝ :=
  x i * ∑ j, K i j * x j ^ 2

def cubicLinear (K : S → S → ℝ) (x v : S → ℝ) (i : S) : ℝ :=
  v i * (∑ j, K i j * x j ^ 2) + 2 * x i * ∑ j, K i j * x j * v j

theorem cubic_euler (K : S → S → ℝ) (x : S → ℝ) (i : S) :
    cubicLinear K x x i = 3 * cubic K x i := by
  have H : (∑ j, K i j * x j * x j) = ∑ j, K i j * x j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [cubicLinear, cubic, H]
  ring

theorem cubic_weightedTranspose (K : S → S → ℝ) (hK : ∀ i j, K i j = K j i)
    (x u v : S → ℝ) :
    (∑ i, u i * cubicLinear K x v i) = ∑ i, v i * cubicLinear K x u i := by
  simp only [cubicLinear, mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hK j i]
    ring

def ownerSum (owner : S → E) (f : S → ℝ) (e : E) : ℝ :=
  ∑ i, if owner i = e then f i else 0

def ownerWeight (owner : S → E) (e : E) : ℝ := ownerSum owner (fun _ => 1) e

theorem ownerSum_transpose (owner : S → E) (f : S → ℝ) (v : E → ℝ) :
    (∑ e, v e * ownerSum owner f e) = ∑ i, v (owner i) * f i := by
  simp only [ownerSum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- No injectivity premise: distinct local slots can have the same owner.
The fixed owner weights are the actual masses of the fibers. -/
theorem owner_inverse_derivative_eliminated (owner : S → E)
    (K : S → S → ℝ) (hK : ∀ i j, K i j = K j i)
    (z A : E → ℝ)
    (hA : ∀ e, ownerWeight owner e * A e = ownerSum owner (cubic K (z ∘ owner)) e) :
    (∑ e, z e * ownerSum owner (cubicLinear K (z ∘ owner) (A ∘ owner)) e) =
      3 * ∑ e, ownerWeight owner e * A e ^ 2 := by
  rw [ownerSum_transpose]
  change (∑ i, (z ∘ owner) i * cubicLinear K (z ∘ owner) (A ∘ owner) i) = _
  rw [cubic_weightedTranspose K hK]
  simp only [cubic_euler]
  calc
    (∑ i, (A ∘ owner) i * (3 * cubic K (z ∘ owner) i)) =
        3 * ∑ i, A (owner i) * cubic K (z ∘ owner) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Function.comp_apply]
      ring
    _ = 3 * ∑ e, A e * ownerSum owner (cubic K (z ∘ owner)) e := by
      rw [ownerSum_transpose]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      rw [← hA]
      ring

/-- The wrong order of squaring and owner averaging has a sign:
the overestimate is exactly the within-owner squared residual. -/
theorem owner_square_defect (owner : S → E) (f : S → ℝ) (A : E → ℝ)
    (hA : ∀ e, ownerWeight owner e * A e = ownerSum owner f e) :
    (∑ i, f i ^ 2) - (∑ e, ownerWeight owner e * A e ^ 2) =
      ∑ i, (f i - A (owner i)) ^ 2 := by
  have h1 : (∑ i, A (owner i) * f i) = ∑ e, ownerWeight owner e * A e ^ 2 := by
    rw [← ownerSum_transpose owner f A]
    apply Finset.sum_congr rfl
    intro e _
    rw [← hA]
    ring
  have h2 : (∑ i, A (owner i)^2) = ∑ e, ownerWeight owner e * A e ^ 2 := by
    have H := ownerSum_transpose owner (fun _ => (1:ℝ)) (fun e => A e^2)
    simp only [mul_one, ownerWeight] at H ⊢
    rw [← H]
    apply Finset.sum_congr rfl
    intro e _
    ring
  calc
    _ = (∑ i, f i ^ 2) - 2 * (∑ i, A (owner i) * f i) +
        (∑ i, A (owner i)^2) := by
      rw [h1,h2]
      ring
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem owner_square_overestimates (owner : S → E) (f : S → ℝ) (A : E → ℝ)
    (hA : ∀ e, ownerWeight owner e * A e = ownerSum owner f e) :
    (∑ e, ownerWeight owner e * A e ^ 2) ≤ ∑ i, f i ^ 2 := by
  apply sub_nonneg.mp
  rw [owner_square_defect owner f A hA]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (f i - A (owner i)))

/-- Algebraic sextic consumer of the straight-ray Schläfli coefficient.
The analytic inverse, volume variation and realization are separate. -/
theorem owner_deficit_six (owner : S → E)
    (K : S → S → ℝ) (hK : ∀ i j, K i j = K j i)
    (z A B : E → ℝ)
    (hA : ∀ e, ownerWeight owner e * A e = ownerSum owner (cubic K (z ∘ owner)) e) :
    ((∑ e, z e * ownerSum owner (cubicLinear K (z ∘ owner) (A ∘ owner)) e) -
      ∑ e, ownerWeight owner e * z e * B e) / 12 =
      (∑ e, ownerWeight owner e * A e ^ 2) / 4 -
      (∑ e, ownerWeight owner e * z e * B e) / 12 := by
  rw [owner_inverse_derivative_eliminated owner K hK z A hA]
  ring
end Finite

/-- Converting the degree-four logarithmic prefactor of the physical
sine formula to the cubic and quintic angle coefficients. The equalities
compare the finite coefficients, not analytic error terms. -/
theorem local_sine_quintic_coefficients (l u₂ u₄ : ℝ) :
    let a := l * (u₂ + l^2/3)
    let b := l * (u₄ + u₂^2/2 + (2/3)*l^2*u₂ + l^4/6)
    a - l^3/6 = l*u₂ + l^3/6 ∧
      b - l^2*a/2 + l^5/120 = l*(u₄+u₂^2/2) + l^3*u₂/6 + l^5/120 := by
  dsimp
  constructor <;> ring

/-- Check the finite sine-square equation without logarithms. Inputs are
degree two and four coefficients normalized by the constant determinant
of the cell and by the two constant face determinants. -/
theorem local_sineSquared_sextic (l f₂ f₄ q₂ q₄ r₂ r₄ : ℝ) :
    let R₂ := f₂-q₂-r₂
    let R₄ := f₄-q₄-r₄-q₂*r₂-(q₂+r₂)*R₂
    let u₂ := R₂/2
    let u₄ := R₄/2-R₂^2/4
    let a := l*(u₂+l^2/3)
    let b := l*(u₄+u₂^2/2+(2/3)*l^2*u₂+l^4/6)
    let s₃ := a-l^3/6
    let s₅ := b-l^2*a/2+l^5/120
    2*l*s₃+l^2*(q₂+r₂) = l^4/3+f₂*l^2 ∧
      s₃^2+2*l*s₅+2*l*s₃*(q₂+r₂)+l^2*(q₄+r₄+q₂*r₂) =
        2*l^6/45+f₂*l^4/3+f₄*l^2 := by
  dsimp
  constructor <;> ring

/-- Independent scalar check: cos(angle) is cosh(length)/(2 cosh(length)−1)
on a regular cell. After substituting cosh of t+p t³+q t⁵, these are its
fourth and sixth coefficient equations, with no division of series needed. -/
theorem regular_coefficients_unique (p q : ℝ)
    (h4 : 2*p - 3/8 = p + 1/24)
    (h6 : 2*q + p^2 - (2/3)*p + 1/720 = q + p^2/2 + p/6 + 1/720) :
    p = 5/12 ∧ q = 25/96 := by
  have hp : p = 5/12 := by linarith
  constructor
  · exact hp
  · simp only [hp] at h6
    linarith

/-- Coefficients from the literal squared-cosh and three-cosh face factors. -/
theorem face_cosh_jet (x y z : ℝ) :
    (x^2+y^2+z^2) + 2*(x^2/2+y^2/2+z^2/2) =
      2*(x^2+y^2+z^2) ∧
    x^4/3+y^4/3+z^4/3 +
      2*(x^4/24+y^4/24+z^4/24+(x^2*y^2+y^2*z^2+z^2*x^2)/4) =
      5*(x^4+y^4+z^4)/12+(x^2*y^2+y^2*z^2+z^2*x^2)/2 := by
  constructor <;> ring

/-- The degree ledger read from the 25 corrected incidence cycles. -/
def correctedDegreeLedger : List ℕ :=
  [6,154,130,10,10,10,6,120,14,6,14,12,68,12,68,42,20,18,60,20,6,64,10,6,74]

theorem corrected_degree_mass :
    correctedDegreeLedger.length = 25 ∧ correctedDegreeLedger.sum = 960 := by
  decide

/-- The finite regular-angle readout uses the 960 sector occurrences. -/
theorem regular_deficit_fixture :
    (960 : ℝ) / (2*2) = 240 ∧
    (960 : ℝ) * (5/12) / (2*4) = 50 ∧
    (960 : ℝ) * (25/96) / (2*6) = 125/6 := by
  norm_num

/-- Coefficients of degrees zero, two and four of an even series. -/
abbrev Jet := ℚ × ℚ × ℚ

def jadd (x y : Jet) : Jet := (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)
def jscale (a : ℚ) (x : Jet) : Jet := (a*x.1,a*x.2.1,a*x.2.2)
def jmul (x y : Jet) : Jet :=
  (x.1*y.1, x.1*y.2.1+x.2.1*y.1, x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)
def jsum (l : List Jet) : Jet := l.foldl jadd (0,0,0)
def jprod (l : List Jet) : Jet := l.foldl jmul (1,0,0)
def coshJet (x : ℚ) : Jet := (1,x^2/2,x^4/24)

/-- The explicit negative cell determinant uses the six cosh entries
01,02,03,12,13,23 in that order. -/
def negativeGramJet (a b c d e f : Jet) : Jet :=
  jsum [(-1,0,0), jsum ([a,b,c,d,e,f].map (fun x => jmul x x)),
    jscale 2 (jsum ([ [a,b,d], [a,c,e], [b,c,f], [d,e,f],
      [a,d,f,c], [a,e,f,b], [b,d,e,c] ].map jprod)),
    jscale (-1) (jsum ([[a,a,f,f],[b,b,e,e],[c,c,d,d]].map jprod))]

def faceJet (a b c : Jet) : Jet :=
  jsum [(-1,0,0), jmul a a, jmul b b, jmul c c, jscale 2 (jprod [a,b,c])]

/-- Evaluate the actual opposite and face slots at the selected edge 01.
The determinants of its two incident faces are not indexed by its endpoints. -/
def edge01Jet (a b c d e f : ℚ) : ℚ × ℚ :=
  let ja := coshJet a; let jb := coshJet b; let jc := coshJet c
  let jd := coshJet d; let je := coshJet e; let jf := coshJet f
  let F := negativeGramJet ja jb jc jd je jf
  let Q := jmul (faceJet ja jb jd) (faceJet ja jc je)
  let R₂ := (F.2.1-Q.2.1)/16
  let R₄ := (F.2.2-Q.2.2-Q.2.1*R₂)/16
  let u₂ := R₂/2
  let u₄ := R₄/2-R₂^2/4
  (a*(u₂+a^2/3), a*(u₄+u₂^2/2+(2/3)*a^2*u₂+a^4/6))

def anisotropicLocalJets : List (ℚ × ℚ) :=
  let e : ℚ := 1/100
  [edge01Jet e e e e e e, edge01Jet e e e e e 1,
   edge01Jet e 1 e e e e, edge01Jet e 1 e e 1 e,
   edge01Jet 1 e e e e e, edge01Jet 1 e e e e 1]

/-- An independently replayed tally from the corrected carrier: no high
slot, one high opposite, one high adjacent, two high adjacent, one high
selected, and two opposite high with the selected slot high. -/
def anisotropicOwnerLedger : List (List ℕ) := [[6, 0, 0, 0, 0, 0], [0, 0, 0, 0, 80, 74], [6, 0, 70, 54, 0, 0], [0, 0, 10, 0, 0, 0], [0, 0, 0, 10, 0, 0], [0, 0, 0, 10, 0, 0], [2, 0, 4, 0, 0, 0], [4, 0, 60, 56, 0, 0], [0, 0, 14, 0, 0, 0], [0, 0, 2, 4, 0, 0], [0, 0, 0, 14, 0, 0], [2, 0, 10, 0, 0, 0], [4, 0, 64, 0, 0, 0], [0, 0, 4, 8, 0, 0], [0, 0, 2, 66, 0, 0], [4, 0, 38, 0, 0, 0], [2, 0, 18, 0, 0, 0], [0, 0, 18, 0, 0, 0], [0, 0, 6, 54, 0, 0], [0, 0, 0, 20, 0, 0], [1, 5, 0, 0, 0, 0], [5, 59, 0, 0, 0, 0], [0, 10, 0, 0, 0, 0], [0, 6, 0, 0, 0, 0], [0, 0, 0, 0, 0, 74]]

theorem anisotropic_owner_ledger_degrees :
    anisotropicOwnerLedger.map List.sum = correctedDegreeLedger := by
  decide

def tallyPair (r : List ℕ) : ℚ × ℚ :=
  (r.zipWith (fun (n : ℕ) (ab : ℚ × ℚ) => ((n:ℚ)*ab.1,(n:ℚ)*ab.2))
     anisotropicLocalJets).foldl (fun x y => (x.1+y.1,x.2+y.2)) (0,0)

def sexticTally (r : List ℕ) : ℚ :=
  let z : ℚ := if r[4]?.getD 0 + r[5]?.getD 0 > 0 then 1 else 1/100
  let ab := tallyPair r
  ab.1^2 / (4*(r.sum:ℚ)) - z*ab.2/12

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem anisotropic_deficit_fixture :
    (anisotropicOwnerLedger.map sexticTally).sum =
      -1579641146876098979 / 380190720000000000000 := by
  decide +kernel


end D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPOwnerSextic
