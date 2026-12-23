/- GID: D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation
   mirror-E: none(waiver:exact-readout-obstruction)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.claim; result=D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.result; claim=D5/S3/Quantum/Measurement/Clock/HarmonicClockCenterRefutation.claim
   digest: No single flat sign preparation produces the harmonic square center forced by alternating extremal controlled clock rates at any nonzero physical coherence. -/
import Init

set_option autoImplicit false

namespace D5.S3.Quantum.Measurement.Clock.HarmonicClockCenterRefutation
open Lean.Grind Std

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Fix the first and third bits, then index the middle bit. -/
abbrev Seed := Bool → Bool → Bool → Bool

private def sign {R : Type} [Field R] (b : Bool) : R := if b then -1 else 1

/-- The middle-bit principal block of the pinched flat state at fixed spectator bits. -/
def block (η : R) (s : Seed) (a c i j : Bool) : R :=
  ((if i = j then η else 0) + (1-η)*sign (s a c i)*sign (s a c j))/8

private def rowWeight {R : Type} [Field R] (b : Bool) : R := if b then 4/5 else 3/5

private def bitSum {R : Type} [Field R] (f : Bool → R) := f false + f true

/-- Twice the probability of a zero middle bit after the coherent (3Z+4X)/5 gate. -/
def rate (η : R) (s : Seed) : R :=
  2 * bitSum fun a => bitSum fun c => bitSum fun i => bitSum fun j =>
    rowWeight i * block η s a c i j * rowWeight j

/-- A transverse harmonic quadratic with arbitrary affine terms. -/
def profile (c l m A B x y : R) := c+l*x+m*y+A*(x^2-y^2)+2*B*x*y

private def aligned : Seed := fun _ _ _ => false
private def alternating : Seed := fun _ _ b => b

/-- A single center seed fits all five calibrated sites at a physical coherent rate. -/
def claim : Prop := ∃ (R : Type) (_ : Field R) (_ : LE R) (_ : LT R) (_ : IsLinearOrder R)
    (_ : LawfulOrderLT R) (_ : OrderedRing R) (η c l m A B : R) (s : Seed),
    0 ≤ η ∧ η < 1 ∧
    (∀ x y : Bool, 1-profile c l m A B (sign x) (sign y) =
      (rate η (if x = y then aligned else alternating))^2) ∧
    1-profile c l m A B 0 0 = (rate η s)^2

private theorem pair_readout (η : R) (s : Seed) (a c : Bool) :
    (bitSum fun i => bitSum fun j => rowWeight i * block η s a c i j * rowWeight j) =
    1/8 + (3/25)*(1-η)*(if s a c false = s a c true then 1 else -1) := by
  simp [bitSum, rowWeight, block]
  cases s a c false <;> cases s a c true <;> simp [sign] <;> grind

private theorem rate_formula (η : R) (s : Seed) :
    rate η s = 1 + (6/25)*(1-η)*(bitSum fun a => bitSum fun c =>
      if s a c false = s a c true then (1:R) else -1) := by
  unfold rate
  simp only [pair_readout]
  simp only [bitSum]
  grind

private theorem gap (d z : R) (hp : 0 < d) (hu : d < 4/3)
    (hz : z = -4 ∨ z = -2 ∨ z = 0 ∨ z = 2 ∨ z = 4) :
    (1 + d*z/4)^2 ≠ 1+d^2 := by
  have h1 : 0 < d*d := OrderedRing.mul_pos hp hp
  have h2 : 0 < d*(4-3*d) := OrderedRing.mul_pos hp (by grind)
  have h3 : 0 < d*(4+3*d) := OrderedRing.mul_pos hp (by grind)
  rcases hz with h|h|h|h|h <;> rw [h] <;> intro e
  · grind
  · have he : d*(4+3*d)=0 := by grind
    grind
  · grind
  · have he : d*(4-3*d)=0 := by grind
    grind
  · grind

private theorem corner_mean (p n v c l m A B d : R)
    (hp : p=(1+d)^2) (hn : n=(1-d)^2)
    (h1 : 1-profile c l m A B 1 1 = p)
    (h2 : 1-profile c l m A B 1 (-1) = n)
    (h3 : 1-profile c l m A B (-1) 1 = n)
    (h4 : 1-profile c l m A B (-1) (-1) = p)
    (hc : 1-profile c l m A B 0 0 = v) : v=1+d^2 := by
  have hsum : 4*v = p+n+n+p := calc
    _ = (1-profile c l m A B 1 1)+(1-profile c l m A B 1 (-1))+
        (1-profile c l m A B (-1) 1)+(1-profile c l m A B (-1) (-1)) := by rw [← hc]; unfold profile; grind
    _ = _ := by rw [h1,h2,h3,h4]
  rw [hp,hn] at hsum
  grind

private theorem four_signs (b c d e : Bool) :
    let k := fun a => if a then (1:R) else -1
    let z := (k b+k c)+(k d+k e)
    z = -4 ∨ z = -2 ∨ z = 0 ∨ z = 2 ∨ z = 4 := by
  cases b <;> cases c <;> cases d <;> cases e <;> simp <;> grind

/-- At every coherent physical pinching rate the center excludes every individual sign seed. -/
theorem result : ¬ claim := by
  rintro ⟨R,f,le,lt,o,lo,ord,η,c,l,m,A,B,s,hη,hη',corners,center⟩
  let d := (24/25:R)*(1-η)
  have hplus : rate η aligned = 1+d := by rw [rate_formula]; simp [aligned,bitSum,d]; grind
  have hminus : rate η alternating = 1-d := by rw [rate_formula]; simp [alternating,bitSum,d]; grind
  have hpp := corners false false
  have hpm := corners false true
  have hmp := corners true false
  have hmm := corners true true
  simp [sign, hplus, hminus] at hpp hpm hmp hmm
  have hsq := corner_mean _ _ _ _ _ _ _ _ d rfl rfl hpp hpm hmp hmm center
  let same := fun a c => s a c false == s a c true
  let z := bitSum fun a => bitSum fun c => if same a c then (1:R) else -1
  have hz : z = -4 ∨ z = -2 ∨ z = 0 ∨ z = 2 ∨ z = 4 :=
    four_signs (same false false) (same false true) (same true false) (same true true)
  have hr : rate η s = 1+d*z/4 := by
    rw [rate_formula]
    have hk : (bitSum fun a => bitSum fun c => if s a c false = s a c true then (1:R) else -1) = z := by
      simp only [z,same,beq_iff_eq]
    rw [hk]
    show 1+6/25*(1-η)*z = 1+(24/25*(1-η))*z/4
    grind
  rw [hr] at hsq
  exact gap d z (by dsimp [d]; grind) (by dsimp [d]; grind) hz hsq

end D5.S3.Quantum.Measurement.Clock.HarmonicClockCenterRefutation
