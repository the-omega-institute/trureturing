/- GID: D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation
   mirror-E: none(waiver:exact-rational-counterexample)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.claim; result=D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.result; claim=D5/S3/Quantum/Entanglement/Witness/FlatSignPinchingReadoutRefutation.claim
   digest: Two flat signed seeds agree on every diagonal entry and trace purity after half pinching but disagree on positivity of the first partial transpose. -/

import Init

set_option autoImplicit false

namespace D5.S3.Quantum.Entanglement.Witness.FlatSignPinchingReadoutRefutation

/-- Split the three binary coordinates after the first bit. -/
abbrev Site := Bool × (Bool × Bool)

private def sumBit (f : Bool → Rat) := f false + f true

private def sumSites (f : Site → Rat) :=
  sumBit fun a => sumBit fun b => sumBit fun c => f (a, b, c)

private def signValue (b : Bool) : Rat := if b then -1 else 1

/-- Computational-basis entries of (I + ssᵀ)/16, with each sign encoded as a bit. -/
def world (s : Site → Bool) (i j : Site) : Rat :=
  ((if i = j then 1 else 0) + signValue (s i) * signValue (s j)) / 16

/-- Trace of the square, computed by contracting the two matrix indices. -/
def purity (M : Site → Site → Rat) : Rat := sumSites fun i => sumSites fun j => M i j * M j i

/-- Exchange the row and column indices of the first qubit. -/
def firstTranspose (M : Site → Site → Rat) (i j : Site) : Rat := M (j.1, i.2) (i.1, j.2)

private def quadratic (M : Site → Site → Rat) (x : Site → Rat) : Rat :=
  sumSites fun i => x i * sumSites fun j => M i j * x j

/-- Positivity tested on all rational vectors in the three-bit computational basis. -/
def positiveCut (s : Site → Bool) : Prop :=
  ∀ x : Site → Rat, 0 ≤ quadratic (firstTranspose (world s)) x

/-- Identical diagonals and trace purities would determine first-cut positivity. -/
def claim : Prop := ∀ s t : Site → Bool,
  (∀ i, world s i i = world t i i) → purity (world s) = purity (world t) →
  (positiveCut s ↔ positiveCut t)

private def constantSeed (_ : Site) := false

private def orthogonalRows (i : Site) := i.1 && i.2.1

private def witness (i : Site) : Rat := if i.1 || i.2.1 then -1 else 1

private theorem constant_positive : positiveCut constantSeed := by
  intro x
  have hform : quadratic (firstTranspose (world constantSeed)) x =
      (1 / 16 : Rat) * ((sumSites x)^2 + sumSites (fun i => (x i)^2)) := by
    simp [quadratic, firstTranspose, world, constantSeed, signValue, sumSites, sumBit]
    grind
  rw [hform]
  apply Rat.mul_nonneg (by decide +kernel)
  apply Rat.add_nonneg Lean.Grind.OrderedRing.sq_nonneg
  have hb (f : Bool → Rat) (hf : ∀ b, 0 ≤ f b) : 0 ≤ sumBit f :=
    Rat.add_nonneg (hf false) (hf true)
  exact hb _ fun _ => hb _ fun _ => hb _ fun _ => Lean.Grind.OrderedRing.sq_nonneg

/-- Equal readouts admit opposite results of the partial-transpose positivity test. -/
theorem result : ¬ claim := by
  intro h
  have hd (i : Site) : world constantSeed i i = world orthogonalRows i i := by
    obtain ⟨a, b, c⟩ := i
    cases a <;> cases b <;> cases c <;> decide +kernel
  have hp : purity (world constantSeed) = purity (world orthogonalRows) := by decide +kernel
  have hn := ((h constantSeed orthogonalRows hd hp).mp constant_positive) witness
  have hv : quadratic (firstTranspose (world orthogonalRows)) witness = -3 / 2 := by decide +kernel
  rw [hv] at hn
  exact (by decide +kernel : ¬ (0 : Rat) ≤ -3 / 2) hn

end D5.S3.Quantum.Entanglement.Witness.FlatSignPinchingReadoutRefutation
