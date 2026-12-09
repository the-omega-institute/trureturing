/- GID: D5/S3/Geometry/AngularReadouts/SlabRookMaskGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookMaskGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For arbitrary unary restrictions on the fixed rook layout the surviving coordinates are exactly the perfect matchings of a derived bipartite graph, subject to three fixed tail slots. Failure has a Hall certificate or a forbidden tail slot. -/
import D5.S3.Geometry.AngularReadouts.SlabRookMaskedCoordinates
import D5.S3.Geometry.AngularReadouts.PermutationTiles

namespace D5.S3.Geometry.AngularReadouts.SlabRookMaskGraph
open SlabRookMaskedCoordinates SlabRookIncidences SlabRookFrameLabels SlabRookFrameProduct
open SlabRookTapeEquiv SlabRookTransitions IntervalSlotReader FreeSlotPolynomial
set_option autoImplicit false

/-- All nine slot queries for one side of a cell in a specified mode. -/
def cell {k : ℕ} (M : Mask k) (i j : Fin k) (side : Fin 2) (m : Fin 3) : Bool :=
  decide (∀ r a : Fin 3, M (pos ((i,j),side,r) a,name (slot (letter (bitAt r m,m) a)))=true)

def tailOK {k : ℕ} (M : Mask k) := ∀ a, M (tailPos k a,name (slot (tailGate a)))=true

/-- Edge (i,j) checks row i with its unique hit at j and column j with its hit at i. -/
def edge {k : ℕ} (M : Mask k) (i j : Fin k) : Bool :=
  decide ((∀ t, cell M i t 0 (mode j t)=true) ∧ (∀ t, cell M t j 1 (mode i t)=true))

private theorem site_stream {k : ℕ} (σ : Equiv.Perm (Fin k)) (p : Site k) (a : Fin 3) :
    stream σ (pos p a)=letter (symbol (ofPerm σ) p) a := by
  change gates (encode (ofPerm σ)) (pos p a)=_
  rw [gates_pos _ (encode_length _)]
  exact congrArg (fun v => letter v a) (encode_site _ p)

theorem permits_iff {k : ℕ} (M : Mask k) (σ : Equiv.Perm (Fin k)) :
    permits M (stream σ) ↔ tailOK M ∧ ∀ j, edge M (σ j) j=true := by
  constructor
  · intro mask
    have side (i j : Fin k) (s : Fin 2) :
        cell M i j s (if s=0 then mode (σ.symm i) j else mode (σ j) i)=true := by
      apply decide_eq_true
      intro r a
      have h := mask (pos ((i,j),s,r) a)
      rw [site_stream] at h
      exact h
    constructor
    · intro a
      have h := mask (tailPos k a)
      change M (tailPos k a,name (slot (gates (symbols σ) (tailPos k a))))=true at h
      rwa [gates_tail _ (accepted σ).1] at h
    · intro j
      apply decide_eq_true
      exact ⟨fun t => by simpa using side (σ j) t 0,fun t => by simpa using side t j 1⟩
  · rintro ⟨tail,edges⟩ i
    obtain ⟨u,rfl⟩ := (layout k).surjective i
    rcases u with ⟨⟨⟨i,j⟩,s,r⟩,a⟩|a
    · change M (_,name (slot (stream σ (pos ((i,j),s,r) a))))=true
      rw [site_stream]
      have lines (z : Fin k) := of_decide_eq_true (edges z)
      fin_cases s
      · have h : cell M i j 0 (mode (σ.symm i) j)=true := by simpa using (lines (σ.symm i)).1 j
        exact of_decide_eq_true h r a
      · exact of_decide_eq_true ((lines j).2 i) r a
    · change M (tailPos k a,name (slot (gates (symbols σ) (tailPos k a))))=true
      rw [gates_tail _ (accepted σ).1]
      exact tail a

theorem decision {k : ℕ} (M : Mask k) :
    (∃ p, Feasible M p) ↔ tailOK M ∧ ∃ σ : Equiv.Perm (Fin k), ∀ j, edge M (σ j) j=true := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨σ,_,ok⟩ := (feasible_iff M p).mp h
    obtain ⟨tail,edges⟩ := (permits_iff M σ).mp ok
    exact ⟨tail,σ,edges⟩
  · rintro ⟨tail,σ,edges⟩
    exact ⟨_,(feasible_iff M _).mpr ⟨σ,rfl,(permits_iff ..).mpr ⟨tail,edges⟩⟩⟩

noncomputable def perfectEquiv {k : ℕ} (M : Mask k) (tail : tailOK M) :
    {σ : Equiv.Perm (Fin k) // ∀ j, edge M (σ j) j=true} ≃ {p // Feasible M p} :=
  coordinateEquiv M _ (fun σ => by rw [permits_iff,and_iff_right tail])

theorem obstruction {k : ℕ} (M : Mask k) : (¬∃ p, Feasible M p) ↔
    (∃ a, M (tailPos k a,name (slot (tailGate a)))=false) ∨
    ∃ S : Finset (Fin k), (S.biUnion (fun j => Finset.univ.filter (fun i => edge M i j))).card<S.card := by
  classical
  rw [decision,←PermutationTiles.partition_boolean_pos_iff,
    ←PermutationTiles.partition_boolean_zero_iff]
  rw [not_and_or]
  simp [tailOK]

end D5.S3.Geometry.AngularReadouts.SlabRookMaskGraph
