/- GID: D5/S3/Observer/Conditioning/TwoSignGateImage
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/TwoSignGateImage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Randomized Boolean readouts of two signs fill an explicit coefficient polytope with exact offset fibers. -/
import D5.S3.Quantum.Information.RecordWriting.TwoRegister
import Mathlib.Tactic

namespace D5.S3.Observer.Conditioning.TwoSignGateImage

/-- The four Walsh values of the detector lie in the unit interval. -/
def admissible (m a b c : ℝ) : Prop :=
  m+a+b+c ∈ Set.Icc 0 1 ∧ m+a-b-c ∈ Set.Icc 0 1 ∧
  m-a+b-c ∈ Set.Icc 0 1 ∧ m-a-b+c ∈ Set.Icc 0 1

def floorOffset (a b c : ℝ) := max (-a-b-c) (max (-a+b+c) (max (a-b+c) (a+b-c)))

def ceilingOffset (a b c : ℝ) := min (1-a-b-c) (min (1-a+b+c) (min (1+a-b+c) (1+a+b-c)))

def body (a b c : ℝ) : Prop := |a|+|b|≤1/2 ∧ |a|+|c|≤1/2 ∧ |b|+|c|≤1/2

private lemma fiber (m a b c : ℝ) :
    admissible m a b c ↔ m ∈ Set.Icc (floorOffset a b c) (ceilingOffset a b c) := by
  simp only [admissible, Set.mem_Icc, floorOffset, ceilingOffset, max_le_iff, le_min_iff]
  grind

open _root_.D5.S3.Quantum.Information.RecordWriting.TwoRegister in
private lemma region (a b c : ℝ) : floorOffset a b c ≤ ceilingOffset a b c ↔ body a b c := by
  let p : Mass := fun x => (a * sign x.1 + b * sign x.2 + c * (sign x.1 * sign x.2)) / 4
  have ha : momentA p = a := by simp [momentA, p, sign]; ring
  have hb : momentB p = b := by simp [momentB, p, sign]; ring
  have hc : momentC p = c := by simp [momentC, p, sign]; ring
  have hbody : potential p ≤ 1 / 2 ↔ body a b c := by
    simp [potential, ha, hb, hc, body]
  have scaled (u : ℝ) : 2*|u| ≤ 1/2 ↔ -1/4 ≤ u ∧ u ≤ 1/4 := by
    rw [show (-1:ℝ)/4 = -(1/4) by ring, ← abs_le]
    constructor <;> intro h <;> linarith
  rw [← hbody, potential_le_iff]
  simp only [scaled]
  simp [Prod.forall, Bool.forall_bool, p, sign, floorOffset, ceilingOffset]
  constructor <;> intro h <;> (repeat' apply And.intro) <;> linarith

def bitValue (v : ℝ) : Prop := v=0 ∨ v=1

def deterministic (m a b c : ℝ) : Prop :=
  bitValue (m+a+b+c) ∧ bitValue (m+a-b-c) ∧ bitValue (m-a+b-c) ∧ bitValue (m-a-b+c)

def hasSize (a r : ℝ) : Prop := a=r ∨ a= -r

/-- The constants, the six pure characters, and the eight signed corners. -/
def binaryParameters (m a b c : ℝ) : Prop :=
  (a=0 ∧ b=0 ∧ c=0 ∧ bitValue m) ∨
  (m=1/2 ∧ ((hasSize a (1/2) ∧ b=0 ∧ c=0) ∨ (a=0 ∧ hasSize b (1/2) ∧ c=0) ∨
    (a=0 ∧ b=0 ∧ hasSize c (1/2)))) ∨
  (hasSize a (1/4) ∧ hasSize b (1/4) ∧ hasSize c (1/4) ∧ m=1/2-16*a*b*c)

private lemma binary_forward (x y z w : ℝ) (hx : bitValue x) (hy : bitValue y)
    (hz : bitValue z) (hw : bitValue w) :
    binaryParameters ((x+y+z+w)/4) ((x+y-z-w)/4) ((x-y+z-w)/4) ((x-y-z+w)/4) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    rcases hw with rfl|rfl <;> norm_num [binaryParameters, hasSize, bitValue]

private lemma binary (m a b c : ℝ) :
    deterministic m a b c ↔ binaryParameters m a b c := by
  constructor
  · rintro ⟨hx, hy, hz, hw⟩
    have h := binary_forward _ _ _ _ hx hy hz hw
    convert h using 1 <;> ring
  · rintro (⟨rfl, rfl, rfl, hm⟩ | ⟨rfl, haxis⟩ | ⟨ha, hb, hc, rfl⟩)
    · rcases hm with rfl|rfl <;> norm_num [deterministic, bitValue]
    · rcases haxis with ⟨ha, rfl, rfl⟩|⟨rfl, hb, rfl⟩|⟨rfl, rfl, hc⟩
      · rcases ha with rfl|rfl <;> norm_num [deterministic, bitValue]
      · rcases hb with rfl|rfl <;> norm_num [deterministic, bitValue]
      · rcases hc with rfl|rfl <;> norm_num [deterministic, bitValue]
    · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
        norm_num [deterministic, bitValue]

/-- The attainable Walsh coefficient triples have all pairwise absolute sums at most one half.
Each triple has the indicated offset fiber, and deterministic outputs give exactly the listed parameters. -/
theorem coefficient_body (m a b c : ℝ) :
    ((∃ z, admissible z a b c) ↔ body a b c) ∧
    (admissible m a b c ↔ m ∈ Set.Icc (floorOffset a b c) (ceilingOffset a b c)) ∧
    (deterministic m a b c ↔ binaryParameters m a b c) := by
  refine ⟨⟨?_, ?_⟩, fiber m a b c, binary m a b c⟩
  · rintro ⟨z, hz⟩
    obtain ⟨hl, hu⟩ := (fiber z a b c).mp hz
    exact (region a b c).mp (hl.trans hu)
  · intro h
    exact ⟨floorOffset a b c, (fiber _ _ _ _).mpr ⟨le_rfl, (region a b c).mpr h⟩⟩

end D5.S3.Observer.Conditioning.TwoSignGateImage
