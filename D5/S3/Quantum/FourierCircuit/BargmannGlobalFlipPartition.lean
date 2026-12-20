/- GID: D5/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BargmannGlobalFlipPartition
   mirror-E: none(waiver:nondegenerate-common-c3-physical-chart)
   anchors: []
   utility: none
   digest: Conditional common-class and multipartite profile laws, and the four-site uniform oriented-loop obstruction. -/
import D5.S3.Quantum.FourierCircuit.BargmannZeroRadicands
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.FourierCircuit.BargmannGlobalFlipPartition

variable {V Q B : Type*} [Zero Q]

/-- Triangle dimension at most one implies equality of any two incident
nonzero labels. Together with no singleton, it propagates across every edge. -/
private theorem unique_nonzero_class (L : V → V → Q)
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
private theorem zero_partition (L : V → V → Q)
    (diag : ∀ x, L x x = 0) (symm : ∀ x y, L x y = L y x)
    (noSingle : ∀ a b x, L a x = 0 → L b x = 0 → L a b = 0) :
    Equivalence (fun x y => L x y = 0) where
  refl := diag
  symm := fun {x y} h => (symm y x).trans h
  trans := fun {x y z} h1 h2 => noSingle x z y h1 ((symm z y).trans h2)

/-- The exactly-two-flips law forces ordered Born data to be constant
across each unordered pair of distinct blocks. -/
private theorem cross_block_born_constant (L : V → V → Q) (P : V → V → B)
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

/-- A tournament on four sites cannot orient all four triangles cyclically.
The booleans are ordered edge orientations i<j. -/
private theorem not_all_cyclic (a b c d e f : Bool)
    (h1 : a = d ∧ d = !b) (h2 : a = e ∧ e = !c)
    (h3 : b = f ∧ f = !c) : False := by
  have u : (!b) = (!c) := (h1.1.trans h1.2).symm.trans (h2.1.trans h2.2)
  have v : b = !c := h3.1.trans h3.2
  cases b <;> cases c <;> contradiction

open scoped ComplexConjugate
open BargmannZeroRadicands (c d transport_factor_nonzero singleton_flip_impossible)

def oriented (z : ℂ) (flag : Bool) : ℂ :=
  if flag then z else conj z

private theorem mixed_loop_impossible (z : ℂ) (hn : z ≠ 0) (hi : z.im ≠ 0)
    (h : z * z * conj z = conj z * conj z * z) : False := by
  apply singleton_flip_impossible z z (conj z) hi hn (by simpa using hn)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

private theorem uniform_loop_cyclic (z : ℂ) (hn : z ≠ 0) (hi : z.im ≠ 0)
    (a b c : Bool)
    (h : oriented z a * oriented z b * oriented z c =
      conj (oriented z a) * conj (oriented z b) * conj (oriented z c)) :
    a = b ∧ b = c := by
  cases a <;> cases b <;> cases c <;>
    simp [oriented] at h ⊢
  all_goals
    first | exact ⟨rfl,rfl⟩ | exact True.intro |
      exact (mixed_loop_impossible z hn hi
        (by first
          | simpa only [mul_assoc, mul_left_comm, mul_comm] using h
          | simpa only [mul_assoc, mul_left_comm, mul_comm] using h.symm)).elim

/-- On a four-site chart with a single common cyclic transport factor,
opposite traversals conjugate it. Requiring all three edge flips to
preserve the loops 012, 013 and 023 is impossible when the factor has
nonzero imaginary part. -/
theorem uniform_four_site_flip_impossible (u v w : ℂ)
    (hu : Complex.normSq u ≤ 1) (hv : Complex.normSq v ≤ 1)
    (hw : Complex.normSq w ≤ 1)
    (hn : Complex.normSq u + Complex.normSq v + Complex.normSq w = 3/2)
    (hc : c u v + c v w + c w u = 0)
    (hi : (d u v w).im ≠ 0)
    (a b c₁ e f g : Bool)
    (h012 : oriented (d u v w) a * oriented (d u v w) e * oriented (d u v w) (!b) =
      conj (oriented (d u v w) a) * conj (oriented (d u v w) e) *
        conj (oriented (d u v w) (!b)))
    (h013 : oriented (d u v w) a * oriented (d u v w) f * oriented (d u v w) (!c₁) =
      conj (oriented (d u v w) a) * conj (oriented (d u v w) f) *
        conj (oriented (d u v w) (!c₁)))
    (h023 : oriented (d u v w) b * oriented (d u v w) g * oriented (d u v w) (!c₁) =
      conj (oriented (d u v w) b) * conj (oriented (d u v w) g) *
        conj (oriented (d u v w) (!c₁))) : False := by
  have hne := transport_factor_nonzero u v w hu hv hw hn hc
  exact not_all_cyclic a b c₁ e f g
    (uniform_loop_cyclic _ hne hi _ _ _ h012)
    (uniform_loop_cyclic _ hne hi _ _ _ h013)
    (uniform_loop_cyclic _ hne hi _ _ _ h023)

end D5.S3.Quantum.FourierCircuit.BargmannGlobalFlipPartition
