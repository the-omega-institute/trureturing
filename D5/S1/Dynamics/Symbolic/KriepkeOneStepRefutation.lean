/- GID: D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation
   generality: I
   mirror-B: D5/B/S1/Dynamics/Symbolic/KriepkeOneStepRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.claim; result=D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.result; claim=D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.claim
   digest: A conserved two-sided landscape satisfies the one-step identity. -/
import Init

/-! # Kriepke’s one-step quasi-conservation equivalence
A finite list represents the support. Repetitions leave the indicator unchanged.
The bit labels outside the support are immaterial. All input configurations are
bi-infinite. The witness is the conserved landscape `01*01` at shift two.
-/

namespace KriepkeOneStepRefutation

private abbrev Sequence := Int → Bool

private def hit (offsets : List Int) (pattern : Sequence) (x : Sequence) (i : Int) : Bool :=
  offsets.all fun j => x (i + j) == pattern j

private theorem hit_iff {offsets : List Int} {pattern x : Sequence} {i : Int} :
    hit offsets pattern x i = true ↔ ∀ j ∈ offsets, x (i + j) = pattern j := by
  simp [hit, List.all_eq_true]

private def shortened (offsets : List Int) (q : Int) : List Int :=
  offsets.filter (fun j => j != q)

private def perturb (offsets : List Int) (pattern x : Sequence) (i : Int) : Bool :=
  xor (x i) (hit offsets pattern x i)

private def StepIdentity (offsets : List Int) (pattern : Sequence) (q : Int) : Prop :=
  ∀ x i, hit offsets pattern (perturb offsets pattern x) i =
    xor (hit offsets pattern x i)
      (hit (shortened offsets q) pattern x i && hit offsets pattern x (i + q))

private def OverlapOnly (offsets : List Int) (pattern : Sequence) (q : Int) : Prop :=
  ∀ (x : Sequence) (i r : Int), r ∈ offsets →
    hit offsets pattern x i = true → hit offsets pattern x (i + r) = true → r = q

private def Conserved (offsets : List Int) (pattern : Sequence) : Prop :=
  ∀ (x : Sequence) (i r : Int), r ∈ offsets →
    hit offsets pattern x i = true → hit offsets pattern x (i + r) = false

private def QuasiConservedAt (offsets : List Int) (pattern : Sequence) (q : Int) : Prop :=
  ¬ Conserved offsets pattern ∧ q ∈ offsets ∧ OverlapOnly offsets pattern q

/-- The universal equivalence in Open Problem 5.19, with positive shift in the support
and quasi-conservation as in Definition 3.1. -/
def claim : Prop :=
  ∀ (offsets : List Int) (pattern : Sequence) (q : Int),
    0 < q → q ∈ offsets →
    (QuasiConservedAt offsets pattern q ↔ StepIdentity offsets pattern q)

private def witnessOffsets : List Int := [-2, -1, 1, 2]

private def witnessPattern (j : Int) : Bool := j == -1 || j == 2

-- These are the conflicting pairs of offsets in the two copies of the witness.
private theorem witness_conflict (r : Int) (hr : r ∈ witnessOffsets) :
    ∃ t ∈ witnessOffsets, r + t ∈ witnessOffsets ∧
      witnessPattern (r + t) ≠ witnessPattern t := by
  simp only [witnessOffsets, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by decide, by decide⟩
  · exact ⟨-1, by decide, by decide, by decide⟩
  · exact ⟨-2, by decide, by decide, by decide⟩
  · exact ⟨-1, by decide, by decide, by decide⟩

private theorem witness_conserved : Conserved witnessOffsets witnessPattern := by
  intro x i r hr center
  apply Bool.of_not_eq_true
  intro shifted
  obtain ⟨t, ht, hrt, conflict⟩ := witness_conflict r hr
  apply conflict
  have atCenter := hit_iff.mp center (r + t) hrt
  have atShift := hit_iff.mp shifted t ht
  rw [Int.add_assoc] at atShift
  exact atCenter.symm.trans atShift

private theorem witness_identity : StepIdentity witnessOffsets witnessPattern 2 := by
  intro x i
  have unchanged {j : Int} (matched : hit witnessOffsets witnessPattern x j = true)
      (r : Int) (hr : r ∈ witnessOffsets) :
      perturb witnessOffsets witnessPattern x (j + r) = x (j + r) := by
    simp [perturb, witness_conserved x j r hr matched, Bool.xor]
  have preserved : hit witnessOffsets witnessPattern (perturb witnessOffsets witnessPattern x) i =
      hit witnessOffsets witnessPattern x i := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro matched
      apply hit_iff.mpr
      intro r hr
      have noFlip : hit witnessOffsets witnessPattern x (i + r) = false := by
        apply Bool.of_not_eq_true
        intro fires
        obtain ⟨t, ht, hrt, conflict⟩ := witness_conflict r hr
        have before := hit_iff.mp fires t ht
        have after := hit_iff.mp matched (r + t) hrt
        rw [← Int.add_assoc, unchanged fires t ht] at after
        exact conflict (after.symm.trans before)
      simpa [perturb, noFlip, Bool.xor] using hit_iff.mp matched r hr
    · intro matched
      exact hit_iff.mpr fun r hr => (unchanged matched r hr).trans (hit_iff.mp matched r hr)
  have productZero :
      (hit (shortened witnessOffsets 2) witnessPattern x i &&
        hit witnessOffsets witnessPattern x (i + 2)) = false := by
    apply Bool.of_not_eq_true
    intro both
    obtain ⟨short, shifted⟩ := Bool.and_eq_true_iff.mp both
    have zero : x (i + 1) = false :=
      hit_iff.mp short 1 (by decide)
    have one : x (i + 1) = true := by
      rw [← show i + 2 + (-1) = i + 1 by omega]
      exact hit_iff.mp shifted (-1) (by decide)
    exact Bool.noConfusion (zero.symm.trans one)
  rw [preserved, productZero]
  cases hit witnessOffsets witnessPattern x i <;> rfl

/-- The conserved landscape `01*01` satisfies the identity with `q = 2`. -/
theorem result : Not claim := by
  intro proposed
  have equivalence := proposed witnessOffsets witnessPattern 2 (by decide) (by decide)
  exact (equivalence.mpr witness_identity).1 witness_conserved

end KriepkeOneStepRefutation
