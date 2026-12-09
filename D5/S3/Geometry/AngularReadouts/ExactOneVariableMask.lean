/- GID: D5/S3/Geometry/AngularReadouts/ExactOneVariableMask
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneVariableMask
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Deleting the true diagonal of a variable block from the native slot matrix restricts the existing coordinate bijection to assignments supported on the permitted variables. -/
import D5.S3.Geometry.AngularReadouts.ExactOneDisjointWeights

namespace D5.S3.Geometry.AngularReadouts.ExactOneVariableMask
open ExactOneRookBlocks (Formula Satisfies)
open ExactOneDisjointCells ExactOneFourCellBlocks SlabRookSelectionLinks SlabRookMaskedCoordinates
open BlueprintRayAddress ExactOneDisjointWeights
set_option autoImplicit false

/-- Only the occupied diagonal at row zero of a variable block can veto its truth bit. -/
def diagonal {v : ℕ} (m : ℕ) (D : Fin v → Bool) (i j : Fin (order v m)) : Bool :=
  if i=j then
    match (pack v m).symm j with
    | .inl (x,r) => if r=0 then D x else true
    | .inr _ => true
  else true

def restricted {v : ℕ} (m : ℕ) (D : Fin v → Bool) (i j : Fin (order v m)) :=
  matrix v m i j && diagonal m D i j

def Feasible {v m : ℕ} (F : Formula v m) (D : Fin v → Bool) (p : Ray) :=
  Linked (restricted m D) (links F) p

open SlabRookFrameLabels SlabRookIncidences SlabIncidenceTile FreeSlotPolynomial IntervalSlotReader

def trueSlot {v : ℕ} (m : ℕ) (x : Fin v) : AxisFramePolynomial.Var (frames (order v m)) :=
  (pos (varCell m x,0,1) 1,name (slot (middle (true,1))))

theorem probe {v m : ℕ} (D : Fin v → Bool) (x : Fin v) :
    SlabRookBooleanMatching.matrixMask (restricted m D) (trueSlot m x)=D x := by
  have label_eq : label _ (trueSlot m x) = .entry (varCell m x).1 (varCell m x).2 := by
    exact (middle_label (varCell m x,0,1) (true,1)).trans (by rfl)
  simp only [SlabRookBooleanMatching.matrixMask,substitution,label_eq]
  simp [restricted,diagonal,matrix,varCell,adjacent]

theorem diagonal_iff {v m : ℕ} (D : Fin v → Bool) (σ : Equiv.Perm (Fin (order v m))) :
    (∀ j, diagonal m D (σ j) j=true) ↔ ∀ x, occupiedCell σ (varCell m x) → D x=true := by
  constructor
  · intro all x hx
    change pack v m (.inl (x,0))=σ (pack v m (.inl (x,0))) at hx
    simpa [diagonal,←hx] using all (pack v m (.inl (x,0)))
  · intro all j
    by_cases eq : σ j=j
    · obtain ⟨u,rfl⟩ := (pack v m).surjective j
      cases u with
      | inl p =>
        obtain ⟨x,r⟩ := p
        by_cases zero : r=0
        · subst r
          simpa [diagonal,eq] using all x eq.symm
        · simp [diagonal,eq,zero]
      | inr p => simp [diagonal,eq]
    · simp [diagonal,eq]

theorem forget {v m : ℕ} {F : Formula v m} {D : Fin v → Bool} {p : Ray} (h : Feasible F D p) :
    Instance F p := by
  obtain ⟨σ,eq,ok,ag⟩ := (linked_iff ..).mp h
  exact (linked_iff ..).mpr ⟨σ,eq,fun j => (Bool.and_eq_true_iff.mp (ok j)).1,ag⟩

theorem on_assignment {v m : ℕ} (F : Formula v m) (D : Fin v → Bool) (a : {a // Satisfies F a}) :
    Feasible F D ((reduction F) a).val ↔ ∀ x, a.val x=true → D x=true := by
  let z := (satisfyingChoices F a).val
  let σ := convertPerm v m (assemble z)
  change Linked (restricted m D) (links F) (point σ) ↔ _
  obtain ⟨τ,same,ed,ag⟩ := (linked_iff ..).mp ((reduction F a).property)
  have eq : τ=σ := injective _ same
  subst τ
  rw [linked_iff]
  have criterion := diagonal_iff D σ
  have reads (x : Fin v) : occupiedCell σ (varCell m x) ↔ a.val x=true := read_variable z x
  simp_rw [reads] at criterion
  constructor
  · rintro ⟨π,e,ok,_⟩
    obtain rfl := injective _ e
    exact criterion.mp (fun j => (Bool.and_eq_true_iff.mp (ok j)).2)
  · intro h
    exact ⟨σ,rfl,fun j => Bool.and_eq_true_iff.mpr ⟨ed j,criterion.mpr h j⟩,ag⟩

theorem readback {v m : ℕ} (F : Formula v m) (D : Fin v → Bool) (p : Ray) :
    Feasible F D p ↔ Instance F p ∧ ∀ x, readBit m p x=true → D x=true := by
  constructor
  · intro h
    have base := forget h
    obtain ⟨a,e⟩ := (reduction F).surjective ⟨p,base⟩
    have eq : ((reduction F) a).val = p := congrArg Subtype.val e
    rw [←eq] at h ⊢
    exact ⟨(reduction F a).property,fun x hx =>
      (on_assignment F D a).mp h x ((bit_recovery F a x) ▸ hx)⟩
  · rintro ⟨base,ok⟩
    obtain ⟨a,e⟩ := (reduction F).surjective ⟨p,base⟩
    have eq : ((reduction F) a).val = p := congrArg Subtype.val e
    rw [←eq]
    apply (on_assignment F D a).mpr
    intro x hx
    apply ok x
    rw [←eq,bit_recovery]
    exact hx

end D5.S3.Geometry.AngularReadouts.ExactOneVariableMask
