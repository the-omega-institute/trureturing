/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantUniformFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantUniformFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each node carries the same five-terminal chart. Zero pins and terminal gluings alone implement the copy and clause behaviors and preserve every positive one-in-three assignment and its root weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFivePorts
import D5.S3.Geometry.AngularReadouts.KleinOctantFormulaReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantUniformFormula
open KleinOctantFivePorts KleinOctantFormulaSignals KleinOctantFormulaPorts ExactOneRookBlocks
open TriangularPortCollar
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)
abbrev Station := Σ x, Fin (degree F x+1)
abbrev Block := Node F ⊕ Station F
abbrev Placement := Bool → Block F → Word × Chart

def data (z : Placement F) : Signals F := fun n i s => (z n (.inl i)).1 (some s)
def extend (b : Signals F) (n : Bool) : Block F → Word
  | .inl i => fun p => p.elim (mode F i) (b n i)
  | .inr _ => fun p => p.isNone

def assemble (b : Signals F) : Placement F := fun n i => (extend F b n i,fill n (extend F b n i))

def Fits (z : Placement F) :=
  (∀ n i, fits n (z n i).1 (z n i).2) ∧
  (∀ n c, let k := (z n (.inl (.inl c))).2
          lid k (some spare)=code 0 ∧ lid k none=code 0) ∧
  (∀ n (s : Station F) t, lid (z n (.inr s)).2 (some t)=code 0) ∧
  (∀ n (s : Station F), lid (z n (.inl (.inr s))).2 none=reverse (lid (z (!n) (.inr s)).2 none)) ∧
  ∀ p : Live F, let l := address F p; let r := address F (partner F p)
                lid (z false (.inl l.1)).2 (some l.2)=reverse (lid (z true (.inl r.1)).2 (some r.2))

private theorem opposite {n : Bool} {a b : Word} {l r : Chart} (hl : fits n a l) (hr : fits (!n) b r) :
    lid l none=reverse (lid r none) ↔ a none=b none := by
  rw [lid_read hl,lid_read hr]
  cases n <;> cases a none <;> cases b none <;> decide

theorem forget_valid {z : Placement F} (h : Fits F z) :
    Admits F (data F z) ∧ z=assemble F (data F z) := by
  obtain ⟨ok,cp,sp,links,old⟩ := h
  have good (n i) := ((unique_fill ..).mp (ok n i)).1
  have src (n s) : (z n (.inr s)).1=fun p => p.isNone :=
    (source _).mp ⟨good ..,fun t => (pin (ok n _) _).mp (sp n s t)⟩
  have ctrl (n i) : (z n (.inl i)).1 none=mode F i := by
    rcases i with c|s
    · exact (pin (ok n _) _).mp (cp n c).2
    · exact ((opposite (ok n _) (ok (!n) _)).mp (links n s)).trans (congrFun (src (!n) s) none)
  have words (n i) : (z n i).1=extend F (data F z) n i := by
    rcases i with i|s
    · funext p
      cases p
      · exact ctrl n i
      · rfl
    · exact src n s
  refine ⟨⟨?_,fun n c => (pin (ok n _) _).mp (cp n c).1,
    fun p => (seam (ok false _) (ok true _) ..).mp (old p)⟩,?_⟩
  · intro n i
    have a := (control _).mp (good n (.inl i))
    rw [ctrl] at a
    exact a
  · funext n i
    exact Prod.ext (words n i) (((unique_fill ..).mp (ok n i)).2.trans (congrArg (fill n) (words n i)))

theorem realize {b : Signals F} (h : Admits F b) : Fits F (assemble F b) := by
  obtain ⟨acc,pins,seams⟩ := h
  have good (n i) : fits n (extend F b n i) (fill n (extend F b n i)) := by
    apply (unique_fill ..).mpr
    refine ⟨?_,rfl⟩
    rcases i with i|s
    · exact (control _).mpr (acc n i)
    · exact ((source _).mpr rfl).1
  exact ⟨good,fun n c => ⟨(pin (good n _) _).mpr (pins n c),(pin (good n _) _).mpr rfl⟩,
    fun n s t => (pin (good n _) _).mpr rfl,
    fun n s => (opposite (good n _) (good (!n) _)).mpr rfl,
    fun p => (seam (good false _) (good true _) ..).mpr (seams p)⟩

abbrev Config := {z : Placement F // Fits F z}

def signals : Config F ≃ {b // Admits F b} where
  toFun z := ⟨data F z.val,(forget_valid F z.property).1⟩
  invFun b := ⟨assemble F b.val,realize F b.property⟩
  left_inv z := Subtype.ext (forget_valid F z.property).2.symm
  right_inv _ := rfl

def assignments := (solutions F).trans (signals F).symm

theorem feasible : Nonempty (Config F) ↔ ∃ a, Satisfies F a := by
  rw [←(assignments F).nonempty_congr]
  exact nonempty_subtype

noncomputable local instance assnType : Fintype {a // Satisfies F a} := Fintype.ofFinite _
noncomputable local instance chartType : Fintype (Config F) := Fintype.ofEquiv _ (assignments F)

noncomputable def value {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :=
  ∑ z : Config F, ∏ x, W x (read F (data F z.val) x)

theorem weighted {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    value F W=∑ a : {a // Satisfies F a}, ∏ x, W x (a.val x) :=
  (assignments F).symm.sum_comp (fun a => ∏ x, W x (a.val x))

end D5.S3.Geometry.AngularReadouts.KleinOctantUniformFormula
