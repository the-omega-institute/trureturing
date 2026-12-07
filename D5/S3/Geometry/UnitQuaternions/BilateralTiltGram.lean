/- GID: D5/S3/Geometry/UnitQuaternions/BilateralTiltGram
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/BilateralTiltGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coincidences of scalar images of distinct signed or projective native bilateral gates give exactly seven squared difference forms on real imaginary inputs, with sharp unit scalar gap otherwise. -/
import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import Mathlib.Tactic

noncomputable section
open scoped Quaternion
namespace D5.S3.Geometry.UnitQuaternions.BilateralTiltGram
open D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment

/-- Compare the real outputs of two gates, allowing a chosen global readout sign. -/
def compareGates (negative : Bool) (g h : Gate) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  if negative then run [g] q + run [h] q else run [g] q - run [h] q

def dot (p q : ℍ[ℝ]) : ℝ := p.re*q.re + p.imI*q.imI + p.imJ*q.imJ + p.imK*q.imK

def sqLength (p : ℍ[ℝ]) : ℝ := dot p p

inductive Shape where
  | axisX | axisY | axisZ | diagonalPPP | diagonalPPN | diagonalPNP | diagonalPNN
  deriving DecidableEq

private instance : Fintype Shape where
  elems := {.axisX,.axisY,.axisZ,.diagonalPPP,.diagonalPPN,.diagonalPNP,.diagonalPNN}
  complete := by intro s; cases s <;> decide

abbrev Row := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

/-- The Gram entries of sixteen times the normalized imaginary difference form. -/
def row : Shape → Row
  | .axisX => (0,64,64,0,0,0)
  | .axisY => (64,0,64,0,0,0)
  | .axisZ => (64,64,0,0,0,0)
  | .diagonalPPP => (32,32,32,-16,-16,-16)
  | .diagonalPPN => (32,32,32,-16,16,16)
  | .diagonalPNP => (32,32,32,16,-16,16)
  | .diagonalPNN => (32,32,32,16,16,-16)

def form (s : Shape) (x y z : ℝ) : ℝ :=
  let (a,b,c,h,i,j) := row s
  (a*x^2 + b*y^2 + c*z^2 + 2*(h*x*y+i*x*z+j*y*z))/16

private def zsign (b : Bool) : ℤ := if b then 1 else -1
private def zu (a : Address) : ℍ[ℤ] := ⟨1,zsign a.1,zsign a.2.1,zsign a.2.2⟩
private def za (g : Gate) (q : ℍ[ℤ]) := zu g.1*q*star (zu g.2)
private def zd (n : Bool) (g h : Gate) (q : ℍ[ℤ]) :=
  if n then za g q + za h q else za g q - za h q
private def zp (p q : ℍ[ℤ]) := p.re*q.re + p.imI*q.imI + p.imJ*q.imJ + p.imK*q.imK
private def scalar (n : Bool) (g h : Gate) : ℤ := let v := zd n g h 1; zp v v
private def ex : ℍ[ℤ] := ⟨0,1,0,0⟩
private def ey : ℍ[ℤ] := ⟨0,0,1,0⟩
private def ez : ℍ[ℤ] := ⟨0,0,0,1⟩
private def gram (n : Bool) (g h : Gate) : Row :=
  let p := zd n g h ex
  let q := zd n g h ey
  let r := zd n g h ez
  (zp p p,zp q q,zp r r,zp p q,zp p r,zp q r)

private def among (n : Bool) (g h : Gate) : Bool :=
  decide (g ≠ h → (16 ≤ scalar n g h ∨
    (scalar n g h = 0 ∧ ∃ s : Shape, gram n g h = row s)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem allComparisons : ∀ n g h, among n g h = true := by decide +kernel

private def promote (q : ℍ[ℤ]) : ℍ[ℝ] := ⟨q.re,q.imI,q.imJ,q.imK⟩

private theorem promote_mul (q r : ℍ[ℤ]) : promote (q*r) = promote q * promote r := by
  ext <;> simp [promote] <;> ring

private theorem promote_star (q : ℍ[ℤ]) : promote (star q) = star (promote q) := by
  ext <;> simp [promote]

private theorem promote_unit (a : Address) : promote (zu a) = (2:ℝ) • unit a := by
  have cast (b : Bool) : (zsign b : ℝ) = sign b := by cases b <;> norm_num [sign,zsign]
  ext <;> simp [zu,promote,unit,cast] <;> ring

private theorem promote_gate (g : Gate) (q : ℍ[ℤ]) :
    promote (za g q) = (4 : ℝ) • run [g] (promote q) := by
  simp only [za,promote_mul,promote_star,promote_unit,run,List.foldl_cons,List.foldl_nil,
    smul_mul_assoc]
  ext <;> simp <;> ring

private theorem promote_diff (n : Bool) (g h : Gate) (q : ℍ[ℤ]) :
    promote (zd n g h q) = (4 : ℝ) • compareGates n g h (promote q) := by
  have add (p q : ℍ[ℤ]) : promote (p+q) = promote p + promote q := by
    ext <;> simp [promote]
  have sub (p q : ℍ[ℤ]) : promote (p-q) = promote p - promote q := by
    ext <;> simp [promote]
  cases n <;> simp [zd,compareGates,add,sub,promote_gate,smul_add,smul_sub]

private theorem gram_entry (n : Bool) (g h : Gate) (q r : ℍ[ℤ]) :
    (zp (zd n g h q) (zd n g h r) : ℝ) =
    16 * dot (compareGates n g h (promote q)) (compareGates n g h (promote r)) := by
  have cast (u v : ℍ[ℤ]) : (zp u v : ℝ) = dot (promote u) (promote v) := by
    simp [zp,dot,promote]
  rw [cast,promote_diff,promote_diff]
  simp [dot]
  ring

private theorem scalar_entry (n : Bool) (g h : Gate) :
    (scalar n g h : ℝ) = 16*sqLength (compareGates n g h 1) := by
  have one : promote 1 = 1 := by ext <;> norm_num [promote]
  simpa only [scalar,one,sqLength] using gram_entry n g h 1 1

private def evalRow (v : Row) (x y z : ℝ) : ℝ :=
  let (a,b,c,h,i,j) := v
  (a*x^2 + b*y^2 + c*z^2 + 2*(h*x*y+i*x*z+j*y*z))/16

private theorem direction (n : Bool) (g h : Gate) (x y z : ℝ) :
    sqLength (compareGates n g h ⟨0,x,y,z⟩) = evalRow (gram n g h) x y z := by
  have basis : (⟨0,x,y,z⟩ : ℍ[ℝ]) = x • promote ex + y • promote ey + z • promote ez := by
    ext <;> simp [promote,ex,ey,ez]
  have lin : compareGates n g h (x • promote ex + y • promote ey + z • promote ez) =
      x • compareGates n g h (promote ex) + y • compareGates n g h (promote ey) +
        z • compareGates n g h (promote ez) := by
    cases n <;> simp [compareGates,run,mul_add,add_mul,
      smul_add,smul_sub] <;> abel
  rw [basis,lin]
  simp only [evalRow,gram,gram_entry]
  generalize compareGates n g h (promote ex) = p
  generalize compareGates n g h (promote ey) = q
  generalize compareGates n g h (promote ez) = r
  simp [sqLength,dot]
  ring

private def word (k : ℕ) : Gate :=
  ((!(k.testBit 0),!(k.testBit 1),!(k.testBit 2)),
   (!(k.testBit 3),!(k.testBit 4),!(k.testBit 5)))

private def index : Shape → ℕ
  | .axisX => 27 | .axisY => 54 | .axisZ => 45
  | .diagonalPPP => 63 | .diagonalPPN => 18 | .diagonalPNP => 9 | .diagonalPNN => 36

private theorem signedWitness (s : Shape) :
    word 0 ≠ word (index s) ∧ scalar false (word 0) (word (index s)) = 0 ∧
      gram false (word 0) (word (index s)) = row s := by
  cases s <;> decide +kernel

/-- The observed difference vector of a pair of addresses, sampled on an input. -/
abbrev Input := Gate × Gate × ℍ[ℝ]
def read (negative : Bool) (p : Input) : ℍ[ℝ] := compareGates negative p.1 p.2.1 p.2.2

/-- Distinct gate pairs on the chosen sign sheet have a unit squared gap at one, or
agree at one and give one of seven exact real quadratic forms on every imaginary input.
Each shape and the unit scalar gap are already attained on the signed sheet. -/
def comparisonLaw (negative : Bool) (observe : Input → ℍ[ℝ]) : Prop :=
  (∀ g h : Gate, g ≠ h →
    1 ≤ sqLength (observe (g,h,1)) ∨
      (sqLength (observe (g,h,1)) = 0 ∧ ∃ shape : Shape, ∀ x y z : ℝ,
        sqLength (observe (g,h,⟨0,x,y,z⟩)) = form shape x y z)) ∧
  (∀ s : Shape, ∃ g h : Gate, g ≠ h ∧ sqLength (compareGates false g h 1) = 0 ∧
    ∀ x y z : ℝ, sqLength (compareGates false g h ⟨0,x,y,z⟩) = form s x y z) ∧
  (negative = false → ∃ g h : Gate, g ≠ h ∧ sqLength (observe (g,h,1)) = 1)

/-- Classify squared distances of real signed or projective bilateral gate outputs under
arbitrary imaginary tilts, including attainable forms and a sharp scalar gap. -/
theorem bilateral_tilt_gram (negative : Bool) : comparisonLaw negative (read negative) := by
  refine ⟨?_,?_,?_⟩
  · intro g h hg
    have table : g ≠ h → (16 ≤ scalar negative g h ∨
        (scalar negative g h = 0 ∧ ∃ s : Shape, gram negative g h = row s)) :=
      of_decide_eq_true (allComparisons negative g h)
    have scalarIdentity := scalar_entry negative g h
    rcases table hg with gap | ⟨zero,s,hs⟩
    · have realGap : (16 : ℝ) ≤ (scalar negative g h : ℝ) := by exact_mod_cast gap
      left
      change 1 ≤ sqLength (compareGates negative g h 1)
      linarith
    · right
      rw [zero,Int.cast_zero] at scalarIdentity
      refine ⟨?_,s,?_⟩
      · change sqLength (compareGates negative g h 1) = 0
        linarith
      · intro x y z
        change sqLength (compareGates negative g h ⟨0,x,y,z⟩) = _
        rw [direction,hs]
        rfl
  · intro s
    obtain ⟨hne,hz,hrow⟩ := signedWitness s
    refine ⟨_,_,hne,?_,?_⟩
    · have scalarIdentity := scalar_entry false (word 0) (word (index s))
      rw [hz,Int.cast_zero] at scalarIdentity
      linarith
    · intro x y z
      rw [direction,hrow]
      rfl
  · rintro rfl
    refine ⟨word 0,word 1,by decide,?_⟩
    change sqLength (compareGates false (word 0) (word 1) 1) = 1
    have gap : scalar false (word 0) (word 1) = 16 := by decide +kernel
    have h := scalar_entry false (word 0) (word 1)
    rw [gap] at h
    norm_num at h
    linarith

end D5.S3.Geometry.UnitQuaternions.BilateralTiltGram
