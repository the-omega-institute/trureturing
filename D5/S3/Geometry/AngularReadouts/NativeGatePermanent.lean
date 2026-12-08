/- GID: D5/S3/Geometry/AngularReadouts/NativeGatePermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NativeGatePermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native ordered-gate witness polynomial with a variable per frame and unordered slot projects to the generic rational permanent with one dyadic scalar value. -/
import D5.S3.Geometry.AngularReadouts.SerialRootWeights

namespace D5.S3.Geometry.AngularReadouts.NativeGatePermanent
open SerialRootWeights SerialNativeReduction SerialSlotReadout CanonicalGatePaths IntervalSlotReader
open IntervalTape FreeSlotPolynomial MvPolynomial ThreeLiteralPositiveRook BicliqueUnlistedSAT
open BicliqueRootedPermanent BicliqueReferenceWindows UnitBicliqueWindows ThreeLiteralWireContraction
set_option autoImplicit false
variable {m n : ℕ} {R : Type} [CommSemiring R] [Algebra ℚ R]

open scoped Classical in
/-- Each accepted ordered word contributes one monomial in the slot labels it displays. -/
noncomputable def polynomial (T : ℕ) (ws : List Window) : MvPolynomial (Fin T × Name) ℚ :=
  ∑ a : Fin T → Gate, if SlotCompletion.tests (List.ofFn a) ws then ∏ i, X (i,name (slot (a i))) else 0

abbrev Frames (n m : ℕ) := 6*((n+m+9)*(m*6+9)*5)
def images (F : Formula n m) (w : Fin n → R) (p : Fin (Frames n m) × Name) :=
  slots (instanceLabels F) (by omega) (by omega) (weight F w) p.1 p.2

theorem formula_projection (F : Formula n m) (w : Fin n → R) :
    aeval (images F w) (polynomial (Frames n m) (checks (n+m+9) (m*6+9))) =
      aeval w (ThreeLiteralWitnessPolynomial.witnesses F) := by
  classical
  refine Eq.trans ?_ (serial F w)
  rw [polynomial,map_sum]
  exact Finset.sum_congr (by ext; simp) (fun a _ => by split <;> simp [images])

private theorem old_range (w : Fin n → R) (v : Leaf n m) (h : v≠root) (x : Z) :
    assignment w (v,x)=1 ∨ ∃ i, assignment w (v,x)=w i := by
  cases v with
  | inr j =>
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective j
    cases s <;> exact Or.inl (by simp [assignment,orbitMark])
  | inl i =>
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inr k =>
      have hk : k≠0 := by rintro rfl; exact h rfl
      exact Or.inl (by simp [assignment,hk])
    | inl a =>
      obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective a
      cases u with
      | inr => exact Or.inl (by simp [assignment,orbitMark])
      | inl v =>
        simp only [assignment,orbitMark,Equiv.symm_apply_apply,Sum.elim_inl]
        split
        · exact Or.inr ⟨v,rfl⟩
        · exact Or.inl rfl

theorem range (F : Formula n m) (w : Fin n → R) (p : Fin (Frames n m) × Name) :
    images F w p=0 ∨ images F w p=1 ∨ images F w p=algebraMap ℚ R (normal (exponent F)) ∨ ∃ i, images F w p=w i := by
  unfold images slots slotWeight
  split
  · rcases entry (L _ _) (U _ _) (coverage (by omega) (by omega)) (wide (weight F w)) p.1 _ with h|⟨v,h⟩
    · exact Or.inr (Or.inl h)
    · rw [h]
      cases v with
      | inr => exact Or.inr (Or.inl rfl)
      | inl v =>
        simp only [wide,weight]
        split
        · split <;> tauto
        · rename_i hv
          rcases old_range w v hv _ with h|h <;> tauto
  · exact Or.inl rfl

theorem generic_projection (d : ℕ) :
    let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
    let F := formula d
    let σ := images F (inputWeight A)
    (∀ p, σ p=0 ∨ σ p=1 ∨ σ p=C (normal (exponent F)) ∨ ∃ ij, σ p=X ij) ∧
    aeval σ (polynomial (Frames (Vars d) (Count d)) (checks (Vars d+Count d+9) (Count d*6+9))) = A.permanent := by
  dsimp only
  let A := Matrix.of (fun i j : Fin d => (X (i,j) : MvPolynomial _ ℚ))
  refine ⟨?_,(formula_projection _ (inputWeight A)).trans (positive_permanent A)⟩
  intro p
  rcases range (formula d) (inputWeight A) p with zero|one|q|⟨v,h⟩
  · exact Or.inl zero
  · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inr (Or.inl q))
  · rw [h]
    unfold inputWeight
    cases finSumFinEquiv.symm v with
    | inl i => exact Or.inr (Or.inr (Or.inr ⟨finProdFinEquiv.symm i,rfl⟩))
    | inr => exact Or.inr (Or.inl rfl)

end D5.S3.Geometry.AngularReadouts.NativeGatePermanent
