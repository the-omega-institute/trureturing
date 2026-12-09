/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPairWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPairWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Among 594 ordered-by-vertex color observations, six preserve both Boolean states, 120 retain one, and 468 retain none. Repeating the same pair at every occurrence of a nonempty formula either preserves every weight or annihilates the polynomial. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsObserved

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPairWeights
open KleinOctantThirdsLink KleinOctantThirdsSupport KleinOctantOccurrencePins KleinOctantUniformFormula ExactOneRookBlocks
set_option autoImplicit false
abbrev Pair := (Vertex × Color) × (Vertex × Color)
def reads (p : Pair) (b : Bool) :=
  bits b (coord p.1.1 p.1.2) && bits b (coord p.2.1 p.2.2)
def both (p : Pair) := reads p false && reads p true
def pairs := Finset.univ.filter (fun p : Pair => p.1.1<p.2.1)

set_option maxHeartbeats 2000000 in
theorem counts : pairs.card=594 ∧ (pairs.filter (fun p => both p=true)).card=6 ∧
    (pairs.filter (fun p => reads p false ≠ reads p true)).card=120 ∧
    (pairs.filter (fun p => reads p false=false ∧ reads p true=false)).card=468 := by decide +kernel

def query (m : ℕ) (p : Pair) : Query m 83 := fun _ r j =>
  (r=vertexRow p.1.1 ∧ j=p.1.2) ∨ (r=vertexRow p.2.1 ∧ j=p.2.2)

private theorem on_occurrence {v m : ℕ} (F : Formula v m) (p : Pair) (o : KleinOctantOccurrenceCopy.Occ m) (b : Bool) :
    allowed F copier (query m p) (F o.1 o.2) b ↔ reads p b=true := by
  constructor
  · intro h
    exact Bool.and_eq_true_iff.mpr ⟨by simpa [copier,rows,vertexRow] using h o _ _ rfl (Or.inl ⟨rfl,rfl⟩),
      by simpa [copier,rows,vertexRow] using h o _ _ rfl (Or.inr ⟨rfl,rfl⟩)⟩
  · intro h _ _ _ _
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp h
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simpa [copier,rows,vertexRow] using one
    · simpa [copier,rows,vertexRow] using two

theorem dichotomy {v m : ℕ} (F : Formula v m) (hm : 0 < m) (p : Pair) {R : Type*} [CommSemiring R]
    (W : Fin v → Bool → R) :
    value (expanded F) (observed F copier (query m p) W)=if both p then value F W else 0 := by
  classical
  rw [show expanded F=KleinOctantOccurrenceCopy.formula F copier by rfl,KleinOctantOccurrencePins.weighted]
  by_cases ok : both p=true
  · rw [ite_eq_left ok]
    congr 1; funext x b
    have h : allowed F copier (query m p) x b := by
      intro o r j eq q
      have yes : reads p b=true := by cases b <;> first | exact (Bool.and_eq_true_iff.mp ok).1 | exact (Bool.and_eq_true_iff.mp ok).2
      exact (on_occurrence F p o b).mpr yes o r j rfl q
    simp [reduced,h]
  · rw [ite_eq_right ok,KleinOctantUniformFormula.weighted]
    apply Finset.sum_eq_zero
    intro a _
    have missing : ∃ b, reads p b=false := by
      by_contra! h
      exact ok (Bool.and_eq_true_iff.mpr ⟨by simpa using h false,by simpa using h true⟩)
    obtain ⟨b,hb⟩ := missing
    let c : Fin m := ⟨0,hm⟩
    have allBits : ∀ f : Fin 3 → Bool, (∃! t, f t=true) → ∀ b : Bool, ∃ j, f j=b := by
      unfold ExistsUnique; decide +kernel
    obtain ⟨j,hj⟩ := allBits (a.val ∘ F c) (a.property c) b
    change a.val (F c j)=b at hj
    have denied : ¬allowed F copier (query m p) (F c j) (a.val (F c j)) := by
      intro h
      have yes := (on_occurrence F p (c,j) _).mp h
      rw [hj,hb] at yes
      contradiction
    exact Finset.prod_eq_zero (Finset.mem_univ (F c j)) (by simp [reduced,denied])

end D5.S3.Geometry.AngularReadouts.KleinOctantPairWeights
