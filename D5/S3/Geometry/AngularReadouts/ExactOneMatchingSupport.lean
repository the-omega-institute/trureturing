/- GID: D5/S3/Geometry/AngularReadouts/ExactOneMatchingSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneMatchingSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean edge table embedded in the native slot mask of the disjoint-cell permutation formula gives one coordinate per allowed perfect matching, with a Hall certificate for infeasibility. -/
import D5.S3.Geometry.AngularReadouts.ExactOneVariableMask
import D5.S3.Geometry.AngularReadouts.ExactOnePermanentProjection

namespace D5.S3.Geometry.AngularReadouts.ExactOneMatchingSupport
open ExactOnePermutationFormula ExactOneDisjointCells ExactOneDisjointWeights
open SlabRookBooleanMatching BlueprintRayAddress
set_option autoImplicit false

abbrev Edges (n : ℕ) := Fin n → Fin n → Bool
def active {n : ℕ} (E : Edges n) : Var n → Bool
  | .inr (.inl (i,j)) => E i j
  | _ => true

def allowed {n : ℕ} (E : Edges n) := active E ∘ (varIndex n).symm
def Feasible {n : ℕ} (E : Edges n) := ExactOneVariableMask.Feasible (formula n) (allowed E)
def Supported {n : ℕ} (E : Edges n) (σ : Equiv.Perm (Fin n)) := ∀ j, E (σ j) j=true

/-- Recover one entry from a single indexed frame-and-slot query in the published native mask. -/
theorem probe_edge {n : ℕ} (E : Edges n) (i j : Fin n) :
    matrixMask (ExactOneVariableMask.restricted (clauses n) (allowed E))
      (ExactOneVariableMask.trueSlot (clauses n) (varIndex n (cell (i,j)))) = E i j := by
  rw [ExactOneVariableMask.probe]
  simp [allowed,cell,active]

noncomputable def unmasked (n : ℕ) := (assignments n).trans (reduction (formula n))

theorem on_matching {n : ℕ} (E : Edges n) (σ : Equiv.Perm (Fin n)) :
    Feasible E (unmasked n σ).val ↔ Supported E σ := by
  rw [Feasible,unmasked,Equiv.trans_apply,ExactOneVariableMask.on_assignment]
  constructor
  · intro h j
    have yes := h (varIndex n (cell (σ j,j)))
    simpa [assignments,allowed,active,Function.comp_def,cell,assign] using yes
  · intro ok x
    obtain ⟨u,rfl⟩ := (varIndex n).surjective x
    change assign σ ((varIndex n).symm (varIndex n u))=true →
      active E ((varIndex n).symm (varIndex n u))=true
    simp only [Equiv.symm_apply_apply]
    rcases u with b|⟨i,j⟩|s
    · simp [active]
    · simp only [assign,decide_eq_true_eq,active]
      rintro rfl
      exact ok j
    · simp [active]

noncomputable def supportedEquiv {n : ℕ} (E : Edges n) :
    {σ // Supported E σ} ≃ {p // Feasible E p} :=
  ((unmasked n).subtypeEquiv (p:=Supported E) (q:=fun p => Feasible E p.val)
    (fun σ => (on_matching E σ).symm)).trans
      (Equiv.subtypeSubtypeEquivSubtype (p:=Instance (formula n)) (q:=Feasible E)
        (fun h => ExactOneVariableMask.forget h))

theorem decision {n : ℕ} (E : Edges n) : (∃ p, Feasible E p) ↔ ∃ σ, Supported E σ := by
  simpa only [nonempty_subtype] using (supportedEquiv E).symm.nonempty_congr

theorem hall {n : ℕ} (E : Edges n) : (¬ ∃ p, Feasible E p) ↔ ∃ S : Finset (Fin n),
    (S.biUnion (fun j => Finset.univ.filter (fun i => E i j))).card<S.card := by
  rw [decision,←SlabRookBooleanMatching.hall_obstruction,matrix_decision]
  rfl

theorem count {n : ℕ} (E : Edges n) :
    Nat.card {p // Feasible E p} = Matrix.permanent (fun i j => (E i j).toNat) := by
  rw [←SlabRookBooleanMatching.count_eq_permanent,←Nat.card_congr (supportedEquiv E),
    ←Nat.card_congr (SlabRookBooleanMatching.matchingEquiv E)]
  rfl

end D5.S3.Geometry.AngularReadouts.ExactOneMatchingSupport
