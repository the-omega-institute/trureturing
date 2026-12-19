/- GID: D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition
   mirror-E: none(waiver:nondegenerate-common-c3-physical-chart)
   anchors: []
   utility: none
   digest: All active global Bargmann edge characters coincide, including repeated Born data. -/
import D5.S3.Quantum.FourierCircuit.BargmannSquareClassIsolation
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.BargmannGlobalFlipPartition

variable {V Q B : Type*} [Zero Q]

/-- Triangle dimension at most one implies equality of any two incident
nonzero labels. Together with no singleton, it propagates across every edge. -/
theorem unique_nonzero_class (L : V → V → Q)
    (symm : ∀ x y, L x y = L y x)
    (noSingle : ∀ a b x, L a x = 0 → L b x = 0 → L a b = 0)
    (adjacent : ∀ x y z, L x y ≠ 0 → L x z ≠ 0 → L x y = L x z)
    (a b x y : V) (ab : L a b ≠ 0) (xy : L x y ≠ 0) :
    L x y = L a b := by
  by_cases ax : L a x = 0
  · have bx : L b x ≠ 0 := fun e => ab (noSingle a b x ax e)
    have xb : L x b ≠ 0 := by rwa [symm]
    have ba : L b a ≠ 0 := by rwa [symm]
    calc
      L x y = L x b := adjacent x y b xy xb
      _ = L b x := symm x b
      _ = L b a := adjacent b x a bx ba
      _ = L a b := symm b a
  · have xa : L x a ≠ 0 := by rwa [symm]
    calc
      L x y = L x a := adjacent x y a xy xa
      _ = L a x := symm x a
      _ = L a b := adjacent a x b ax ab

/-- Zero labels partition the vertices. Nonzero edges form the complement
of the disjoint union of the within-block cliques. -/
theorem zero_partition (L : V → V → Q)
    (diag : ∀ x, L x x = 0) (symm : ∀ x y, L x y = L y x)
    (noSingle : ∀ a b x, L a x = 0 → L b x = 0 → L a b = 0) :
    Equivalence (fun x y => L x y = 0) where
  refl := diag
  symm := fun {x y} h => (symm y x).trans h
  trans := fun {x y z} h1 h2 => noSingle x z y h1 ((symm z y).trans h2)

/-- The exactly-two-flips law forces ordered Born data to be constant
across each unordered pair of distinct blocks. -/
theorem cross_block_born_constant (L : V → V → Q) (P : V → V → B)
    (symm : ∀ x y, L x y = L y x) (bsymm : ∀ x y, P x y = P y x)
    (noSingle : ∀ a b x, L a x = 0 → L b x = 0 → L a b = 0)
    (pair : ∀ x y z, L y z = 0 → L x y ≠ 0 → L x z ≠ 0 → P x y = P x z)
    (a a' b b' : V) (ha : L a a' = 0) (hb : L b b' = 0)
    (hab : L a b ≠ 0) : P a b = P a' b' := by
  have h1 : L a' b ≠ 0 := fun h => hab (noSingle a b a' ha ((symm b a').trans h))
  have h2 : L a' b' ≠ 0 := fun h => h1 (noSingle a' b b' h hb)
  have hb1 : L b a ≠ 0 := by rwa [symm]
  have hb2 : L b a' ≠ 0 := by rwa [symm]
  calc
    P a b = P b a := bsymm a b
    _ = P b a' := pair b a a' ha hb1 hb2
    _ = P a' b := bsymm b a'
    _ = P a' b' := pair a' b b' hb h1 h2

/-- A common nonzero class and constant cross-block Born profiles describe
the global support whenever the corresponding local triangle laws hold. -/
theorem global_flip_partition (L : V → V → Q) (P : V → V → B)
    (diag : ∀ x, L x x = 0) (symm : ∀ x y, L x y = L y x)
    (bsymm : ∀ x y, P x y = P y x)
    (noSingle : ∀ a b x, L a x = 0 → L b x = 0 → L a b = 0)
    (adjacent : ∀ x y z, L x y ≠ 0 → L x z ≠ 0 → L x y = L x z)
    (pair : ∀ x y z, L y z = 0 → L x y ≠ 0 → L x z ≠ 0 → P x y = P x z) :
    (∀ a b x y, L a b ≠ 0 → L x y ≠ 0 → L x y = L a b) ∧
    Equivalence (fun x y => L x y = 0) ∧
    (∀ a a' b b', L a a' = 0 → L b b' = 0 → L a b ≠ 0 → P a b = P a' b') := by
  exact ⟨unique_nonzero_class L symm noSingle adjacent,
    zero_partition L diag symm noSingle, cross_block_born_constant L P symm bsymm noSingle pair⟩

#print axioms unique_nonzero_class
#print axioms zero_partition
#print axioms cross_block_born_constant

section Triple
variable {K : Type*} [Field K] [CharZero K]

/-- Opposite imaginary orientations of a repeated Born edge pair leave an
unchanged nonzero real factor; the third edge then cannot flip. -/
theorem opposite_pair_prevents_triple
    (i h k g l T : K) (hi2 : i * i = -1) (hi : i ≠ 0)
    (hl : l ≠ 0) (hn : h^2+k^2 ≠ 0)
    (e : (h+i*k)*(h+i*(-k))*(g+i*l)=T)
    (e' : (h+i*(-k))*(h+i*k)*(g+i*(-l))=T) : False := by
  have hp : (h+i*k)*(h+i*(-k)) = h^2+k^2 := by
    calc
      (h+i*k)*(h+i*(-k)) = h^2-(i*i)*k^2 := by ring
      _ = h^2+k^2 := by rw [hi2]; ring
  rw [hp] at e
  rw [mul_comm (h+i*(-k)) (h+i*k), hp] at e'
  rw [mul_comm (h^2+k^2)] at e e'
  exact BargmannSquareClassIsolation.singleFlipImpossible i g l
    (h^2+k^2) 1 T hi hl hn one_ne_zero
    (by simpa [BargmannSquareClassIsolation.edge] using e)
    (by simpa [BargmannSquareClassIsolation.edge] using e')

/-- A tournament on four sites cannot orient all four triangles cyclically.
The booleans are ordered edge orientations i<j. -/
theorem not_all_cyclic (a b c d e f : Bool)
    (h1 : a = d ∧ d = !b) (h2 : a = e ∧ e = !c)
    (h3 : b = f ∧ f = !c) : False := by
  have u : (!b) = (!c) := (h1.1.trans h1.2).symm.trans (h2.1.trans h2.2)
  have v : b = !c := h3.1.trans h3.2
  cases b <;> cases c <;> contradiction

#print axioms opposite_pair_prevents_triple
#print axioms not_all_cyclic
end Triple
end D5.S3.Quantum.FourierCircuit.BargmannGlobalFlipPartition
