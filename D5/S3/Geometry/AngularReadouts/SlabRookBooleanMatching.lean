/- GID: D5/S3/Geometry/AngularReadouts/SlabRookBooleanMatching
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookBooleanMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Specializing actual slot labels by a Boolean adjacency matrix gives exactly one geometric coordinate per perfect matching. The support decision has the corresponding Hall negative certificates in the original matrix. -/
import D5.S3.Geometry.AngularReadouts.SlabRookMaskGraph
import D5.S3.Geometry.AngularReadouts.SlabRookPermanentProjection

namespace D5.S3.Geometry.AngularReadouts.SlabRookBooleanMatching
open SlabRookMaskedCoordinates SlabRookFrameProduct SlabRookIncidences SlabRookTapeEquiv
open SlabRookPathReadback SlabRookTransitions IntervalSlotReader FreeSlotPolynomial
set_option autoImplicit false

def matrixMask {k : ℕ} (E : Fin k → Fin k → Bool) : Mask k :=
  fun v => decide (substitution (fun i j => (E i j).toNat) v≠0)

theorem row_selected {k : ℕ} (σ : Equiv.Perm (Fin k)) (i j : Fin k) :
    (row (symbols σ) i j 1).1=true ↔ i=σ j := by
  unfold symbols
  rw [((encode_aligned (ofPerm σ)) i j 1).1]
  change decide (mode (σ.symm i) j=1)=true ↔ _
  simpa [Equiv.eq_symm_apply] using (eq_comm (a:=σ j) (b:=i))

theorem matrix_permits {k : ℕ} (E : Fin k → Fin k → Bool) (σ : Equiv.Perm (Fin k)) :
    permits (matrixMask E) (stream σ) ↔ ∀ j, E (σ j) j=true := by
  let A := Matrix.of fun i j => (E i j).toNat
  have factor (j : Fin k) :
      (∏ i, if (row (symbols σ) i j 1).1 then A i j else 1)=A (σ j) j := by
    simp_rw [row_selected]
    simp
  change (∀ i, decide (substitution A (i,name (slot (stream σ i)))≠0)=true) ↔ _
  simp only [decide_eq_true_eq]
  have nz (f : Fin (frames k) → ℕ) : (∀ i, f i≠0) ↔ (∏ i, f i)≠0 := by simp [Finset.prod_ne_zero_iff]
  rw [nz]
  change (∏ i, substitution A (i,name (slot (gates (symbols σ) i))))≠0 ↔ _
  rw [frame_product A _ (accepted σ)]
  simp_rw [factor]
  simp [A,Finset.prod_ne_zero_iff]

noncomputable def matchingEquiv {k : ℕ} (E : Fin k → Fin k → Bool) :
    {σ : Equiv.Perm (Fin k) // ∀ j, E (σ j) j=true} ≃ {p // Feasible (matrixMask E) p} :=
  coordinateEquiv _ _ (fun σ => (matrix_permits E σ).symm)

theorem matrix_decision {k : ℕ} (E : Fin k → Fin k → Bool) :
    (∃ p, Feasible (matrixMask E) p) ↔ ∃ σ : Equiv.Perm (Fin k), ∀ j, E (σ j) j=true := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨σ,_,ok⟩ := (feasible_iff _ _).mp h
    exact ⟨σ,(matrix_permits E σ).mp ok⟩
  · rintro ⟨σ,edges⟩
    exact ⟨_,(feasible_iff _ _).mpr ⟨σ,rfl,(matrix_permits E σ).mpr edges⟩⟩

theorem hall_obstruction {k : ℕ} (E : Fin k → Fin k → Bool) : (¬∃ p, Feasible (matrixMask E) p) ↔
    ∃ S : Finset (Fin k), (S.biUnion (fun j => Finset.univ.filter (fun i => E i j))).card<S.card := by
  rw [matrix_decision,←PermutationTiles.partition_boolean_pos_iff,←PermutationTiles.partition_boolean_zero_iff]
  omega

theorem count_eq_permanent {k : ℕ} (E : Fin k → Fin k → Bool) :
    Nat.card {p // Feasible (matrixMask E) p}=Matrix.permanent (fun i j => (E i j).toNat) := by
  classical
  rw [←Nat.card_congr (matchingEquiv E),Nat.card_eq_fintype_card,Fintype.card_subtype,
    ←PermutationTiles.partition_boolean_eq_card,PermutationTiles.partition_eq_permanent]
  rfl

theorem evaluation_eq_count {k : ℕ} (E : Fin k → Fin k → Bool) :
    MvPolynomial.aeval (substitution (fun i j => ((E i j).toNat : ℚ))) (family.poly k)=
      (Nat.card {p // Feasible (matrixMask E) p} : ℚ) := by
  rw [count_eq_permanent,SlabRookPermanentProjection.permanent (fun i j : Fin k => ((E i j).toNat : ℚ))]
  simp [Matrix.permanent]

end D5.S3.Geometry.AngularReadouts.SlabRookBooleanMatching
