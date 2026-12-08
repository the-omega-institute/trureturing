/- GID: D5/S3/Geometry/AngularReadouts/NativeTableSchedule
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NativeTableSchedule
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A nonuniform schedule of at most d squared plus thirty-eight reusable native slot tables admits an ordinary rational projection to the generic d by d permanent. -/
import D5.S3.Geometry.AngularReadouts.NativeGatePermanent
import D5.S3.Geometry.AngularReadouts.PrimitiveGateReduction
import D5.S3.Combinatorics.AlgebraicComplexity.Statement

namespace D5.S3.Geometry.AngularReadouts.NativeTableSchedule
open SerialRootWeights SerialNativeReduction SerialSlotReadout CanonicalGatePaths IntervalSlotReader
open IntervalTape FreeSlotPolynomial MvPolynomial ThreeLiteralPositiveRook BicliqueUnlistedSAT
open BicliqueRootedPermanent BicliqueReferenceWindows UnitBicliqueWindows ThreeLiteralWireContraction
open NativeGatePermanent SerialEdgeWindows GapStarEdges
set_option autoImplicit false

/-- An unweighted frame uses a native mask. The selected frames use
    the open mask and carry either the root normalization or one cell. -/
abbrev Kind (d : ℕ) := Option Name ⊕ Option (Fin d × Fin d)

theorem count (d : ℕ) : Fintype.card (Kind d)=d*d+38 := by
  simp [Kind,names]; omega

variable {d : ℕ}
private abbrev P (d : ℕ) := MvPolynomial (Fin d × Fin d) ℚ
private noncomputable def matrix (d : ℕ) : Matrix (Fin d) (Fin d) (P d) := Matrix.of fun i j => X (i,j)
private abbrev F (d : ℕ) := formula d
private noncomputable abbrev W (d : ℕ) := inputWeight (matrix d)

private noncomputable def values (k : Option (Option (Fin d × Fin d))) (o : Fin 5) : P d :=
  match k with
  | none => 1
  | some none => if o=0 then C (normal (exponent (F d))) else 0
  | some (some cell) => if o=2 then X cell else 1

noncomputable def table (k : Kind d) (s : Name) : MvPolynomial (Fin d × Fin d) ℚ :=
  match k with
  | .inl frameMask => slotWeight frameMask (values (d:=d) none) s
  | .inr mark => slotWeight none (values (some mark)) s

theorem ordinary (k : Kind d) (s : Name) :
    table k s=0 ∨ table k s=1 ∨ table k s=C (normal (exponent (F d))) ∨ ∃ cell, table k s=X cell := by
  cases k with
  | inl mask => simp only [table,slotWeight,values]; split <;> tauto
  | inr mark =>
    simp only [table,slotWeight]
    split
    · cases mark with
      | none => simp only [values]; split <;> tauto
      | some cell => simp only [values]; split <;> tauto
    · exact Or.inl rfl

private theorem shot_mask {n : ℕ} (s : Fin n → Names) (p : Fin n × Bool) :
    SerialEdgeWindows.mask s (shot p)=none := by
  obtain ⟨i,b⟩ := p
  cases b <;> simp [SerialEdgeWindows.mask,shot,frame,tape]

private theorem leaf_profile (v : Leaf (Vars d) (Count d)) :
    ∃ k, ∀ o, weight (F d) (W d) v o = values k o := by
  by_cases rootEq : v=root
  · exact ⟨some none,fun o => by simp [weight,rootEq,values]⟩
  have two : ∀ o : Fin 5, SerialRootWeights.repr o=2 ∨ SerialRootWeights.repr o=7 ↔ o=2 := by decide
  simp only [weight,ite_eq_right rootEq]
  cases v with
  | inr j =>
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective j
    exact ⟨none,fun o => by cases s <;> simp [assignment,orbitMark,values]⟩
  | inl i =>
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inr k =>
      have hk : k≠0 := by rintro rfl; exact rootEq rfl
      exact ⟨none,fun o => by simp [assignment,hk,values]⟩
    | inl a =>
      obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective a
      cases s with
      | inr k => exact ⟨none,fun o => by simp [assignment,orbitMark,values]⟩
      | inl v =>
        obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective v
        cases u with
        | inr k => exact ⟨none,fun o => by simp [assignment,orbitMark,W,inputWeight,values]⟩
        | inl k =>
          exact ⟨some (some (finProdFinEquiv.symm k)),fun o => by
            simp [assignment,orbitMark,W,inputWeight,values,two,matrix]⟩

private theorem at_frame (i : Fin (Frames (Vars d) (Count d))) :
    ∃ k : Kind d, ∀ s, images (F d) (W d) (i,s) = table k s := by
  let g := instanceLabels (F d)
  let mask := maskFor g i
  let w := weight (F d) (W d)
  let l := L (Vars d+Count d+9) (Count d*6+9)
  let r := U (Vars d+Count d+9) (Count d*6+9)
  let h := coverage (by omega : 0<Vars d+Count d+9) (by omega : 0<Count d*6+9)
  have plain (eq : ∀ o, readout l r h (wide w) i o=values (d:=d) none o) :
      ∀ s, images (F d) (W d) (i,s) = table (.inl mask) s := by
    intro s
    change slotWeight mask (readout l r h (wide w) i) s=slotWeight mask (values _) s
    rw [funext eq]
  rcases frame_weights l r h (wide w) i with one|⟨v,atShot,read⟩
  · exact ⟨.inl mask,plain one⟩
  · have openMask : mask=none := by
      change SerialEdgeWindows.mask _ i=none
      rw [atShot]; exact shot_mask _ _
    cases v with
    | inr _ => exact ⟨.inl mask,plain read⟩
    | inl v =>
      obtain ⟨k,eq⟩ := leaf_profile v
      have weights := funext (fun o => (read o).trans (eq o))
      cases k with
      | none => exact ⟨.inl mask,plain (congrFun weights)⟩
      | some mark =>
        refine ⟨.inr mark,fun s => ?_⟩
        change slotWeight mask (readout l r h (wide w) i) s=slotWeight none (values _) s
        rw [openMask,weights]

noncomputable def schedule (d : ℕ) (i : Fin (Frames (Vars d) (Count d))) : Kind d :=
  Classical.choose (at_frame i)

noncomputable def shared (d : ℕ) : MvPolynomial (Kind d × Name) ℚ :=
  rename (fun p => (schedule d p.1,p.2))
    (PrimitiveGateReduction.polynomial (Frames (Vars d) (Count d)) (checks (Vars d+Count d+9) (Count d*6+9)))

theorem native_box (n : ℕ) (ws : List Window) :
    PrimitiveGateReduction.polynomial n ws=NativeGatePermanent.polynomial n ws := by
  classical
  rw [PrimitiveGateReduction.polynomial,PrimitiveGateReduction.sum_tapes,NativeGatePermanent.polynomial]
  apply Finset.sum_congr rfl
  intro a _
  simp only [List.map_ofFn,FreeSlotPrefixSum.term_fn,Function.comp_apply]

theorem permanent (d : ℕ) : aeval (fun p : Kind d × Name => table p.1 p.2) (shared d)=Statement.perm ℚ d := by
  rw [shared,native_box,aeval_rename]
  have eq : (fun p : Fin (Frames (Vars d) (Count d)) × Name => table (schedule d p.1) p.2)=
      images (F d) (W d) := by
    funext p
    exact ((Classical.choose_spec (at_frame p.1)) p.2).symm
  exact (congrArg (fun σ => aeval σ (polynomial (Frames (Vars d) (Count d))
    (checks (Vars d+Count d+9) (Count d*6+9)))) eq).trans (NativeGatePermanent.generic_projection d).2

end D5.S3.Geometry.AngularReadouts.NativeTableSchedule
