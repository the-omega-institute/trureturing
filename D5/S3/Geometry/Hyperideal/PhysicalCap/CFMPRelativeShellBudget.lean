/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPRelativeShellBudget
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPRelativeShellBudget
   mirror-E: none(waiver:literal-relative-shell-certificate)
   anchors: []
   utility: none
   digest: Compressed dual diagram curvature shell bound and literal omitted-meridian shell exclusion for nine connected carrier cores. -/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Tactic

/-! Literal meridian exclusions and compressed dual diagram shell curvature. -/

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPRelativeShellBudget

open scoped BigOperators
open CFMPMixedSplice (orbitRows faceMove)

set_option autoImplicit false

private def basePatch : List ℕ :=
  [0,1,2,3,4,5,6,80,81,82,83,84,106,110]

/-- The size-fifteen core and the eight new connected size-sixteen
two-core supports, in literal tetrahedron indices. -/
def coreSupport (s : Fin 9) : List ℕ :=
  basePatch ++ ([[30],[9,117],[10,87],[10,90],[16,90],
    [19,86],[19,99],[20,100],[20,117]] : List (List ℕ))[s.val]!

/-- The actual simple alternating owner-meridian word.  The rows in
the protected carrier are ordered by the step through face b then a. -/
def meridianWord (o : ℕ) : List ℕ :=
  let (_, b, r) := orbitRows[o]!
  r.flatMap fun t => [t,faceMove b t]

/-- An exterior arc of at least d-3 original edges has at least d-2
successive vertices of its d-gon in the chosen induced support.
This tests that necessary prefix along the cyclic actual meridian. -/
def shellPrefixFits (s : Fin 9) (o z : ℕ) : Bool :=
  let w := meridianWord o
  (List.range (w.length - 2)).all fun k =>
    (coreSupport s).contains w[(z+k) % w.length]!

private def omittedCheck (s : Fin 9) : Bool :=
  (List.range 25).all fun o =>
    if o = 0 ∨ o = 6 ∨ o = 20 then true
    else (List.range (meridianWord o).length).all fun z =>
      !(shellPrefixFits s o z)

set_option maxRecDepth 8192 in
private theorem allOmittedChecks : ∀ s : Fin 9, omittedCheck s = true := by
  intro s
  fin_cases s <;> decide +kernel

/-- In each of the nine actual cores, no omitted owner-meridian has
a cyclic exterior prefix of the length required by a diagram shell. -/
theorem literal_omitted_shell_prefix_false
    (s : Fin 9) (o z : ℕ) (ho : o < 25)
    (hz : z < (meridianWord o).length)
    (h0 : o ≠ 0) (h6 : o ≠ 6) (h20 : o ≠ 20) :
    shellPrefixFits s o z = false := by
  have h := List.all_eq_true.mp (allOmittedChecks s) o (List.mem_range.mpr ho)
  have hnot : ¬ (o = 0 ∨ o = 6 ∨ o = 20) := by simp [h0,h6,h20]
  rw [if_neg hnot] at h
  have hz' := List.all_eq_true.mp h z (List.mem_range.mpr hz)
  cases he : shellPrefixFits s o z <;> simp [he] at hz' ⊢

/-- Numerical dual-curvature core of the compressed disk-diagram shell
argument. The exterior vertex has degree equal to the sum of exterior
arc counts; every remaining dual vertex corresponds to a diagram face.
The Euler, face-degree, and total-degree equalities are stated as the
diagram interface, not inferred here from a topological CW structure. -/
private theorem compressedShell {ι : Type*} [Fintype ι]
    (k m : ι → ℕ) (E F : ℤ)
    (hEuler : (Fintype.card ι : ℤ) + 1 - E + F = 2)
    (hFaces : 3 * F ≤ 2 * E)
    (hDegree : 2 * E = (∑ i, (k i : ℤ)) + ∑ i, ((k i : ℤ) + (m i : ℤ)))
    (hInterior : ∀ i, k i = 0 → 6 ≤ m i)
    (hMultiple : ∀ i, 2 ≤ k i → k i ≤ m i) :
    ∃ i, k i = 1 ∧ m i ≤ 3 := by
  classical
  by_contra h
  have hBound : ∀ i : ι, (6 : ℤ) ≤ 2 * (k i : ℤ)+(m i : ℤ) := by
    intro i
    by_cases h0 : k i = 0
    · have hi := hInterior i h0
      omega
    by_cases h1 : k i = 1
    · have hi : 3 < m i := by
        by_contra hh
        exact h ⟨i, h1, by omega⟩
      omega
    have hi := hMultiple i (by omega)
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hBound i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_add_distrib] at hDegree
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hs : (Fintype.card ι : ℤ) * 6 ≤
      2 * (∑ i, (k i : ℤ)) + ∑ i, (m i : ℤ) := by
    simpa [mul_comm] using hsum
  omega

/-- If a reduced compressed disk diagram satisfies its numerical dual
Euler/degree constraints and its shell exterior prefixes map into one
of the nine actual carrier cores, some shell belongs to an included
owner (0,6,20).  This is the arithmetic/geometric boundary interface:
the map from a topological disk diagram to these inputs is a separate
written argument. -/
theorem literal_relative_shell_included_owner
    {ι : Type*} [Fintype ι] (s : Fin 9)
    (k m : ι → ℕ) (owner : ι → Fin 25) (start : ι → ℕ) (E F : ℤ)
    (hEuler : (Fintype.card ι : ℤ) + 1 - E + F = 2)
    (hFaces : 3 * F ≤ 2 * E)
    (hDegree : 2 * E = (∑ i, (k i : ℤ)) + ∑ i, ((k i : ℤ) + (m i : ℤ)))
    (hInterior : ∀ i, k i = 0 → 6 ≤ m i)
    (hMultiple : ∀ i, 2 ≤ k i → k i ≤ m i)
    (hStart : ∀ i, start i < (meridianWord (owner i).val).length)
    (hPrefix : ∀ i, k i = 1 → m i ≤ 3 →
      shellPrefixFits s (owner i).val (start i) = true) :
    ∃ i, k i = 1 ∧ m i ≤ 3 ∧
      ((owner i).val = 0 ∨ (owner i).val = 6 ∨ (owner i).val = 20) := by
  classical
  obtain ⟨i, hi, hm⟩ := compressedShell k m E F hEuler hFaces hDegree hInterior hMultiple
  refine ⟨i, hi, hm, ?_⟩
  by_contra hn
  have h0 : (owner i).val ≠ 0 := fun h => hn (Or.inl h)
  have h6 : (owner i).val ≠ 6 := fun h => hn (Or.inr (Or.inl h))
  have h20 : (owner i).val ≠ 20 := fun h => hn (Or.inr (Or.inr h))
  have hf := literal_omitted_shell_prefix_false s (owner i).val (start i)
    (owner i).isLt (hStart i) h0 h6 h20
  have ht := hPrefix i hi hm
  rw [hf] at ht
  contradiction

end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPRelativeShellBudget
