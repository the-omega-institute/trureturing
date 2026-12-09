/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFormulaReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFormulaReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-mode bounded-port chart table represents positive one-in-three SAT parsimoniously. Actual terminal triangles are reversed along seams. Weighting root ports preserves the complete assignment enumerator. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFormulaSignals

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFormulaReduction
open KleinOctantCopyChart KleinOctantFormulaSignals KleinOctantFormulaPorts ExactOneRookBlocks
open TriangularPortCollar
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)

abbrev Fields := Bool → Node F → Chart

def fillAll (b : Signals F) : Fields F := fun n i => fill (mode F i) n (b n i)

def Fits (b : Signals F) (z : Fields F) :=
  (∀ n i, fits (mode F i) n (b n i) (z n i)) ∧
  (∀ n c, lid (z n (.inl c)) spare=code 0) ∧
  ∀ p : Live F, let l := address F p; let r := address F (partner F p)
                lid (z false l.1) l.2=reverse (lid (z true r.1) r.2)

private theorem pin {n : Bool} {p : Bool} {a : Word} {z : Chart} (h : fits p n a z) (i : KleinOctantExactOne.Site) :
    lid z i=code 0 ↔ a i=false := by
  rw [lid_read h]
  cases n <;> cases a i <;> decide

theorem full_iff (b : Signals F) (z : Fields F) : Fits F b z ↔ Admits F b ∧ z=fillAll F b := by
  constructor
  · rintro ⟨localFits,pins,wires⟩
    exact ⟨⟨fun n i => ((unique_fill ..).mp (localFits n i)).1,
      fun n c => (pin (localFits n (.inl c)) spare).mp (pins n c),
      fun p => (seam_iff (localFits false _) (localFits true _) ..).mp (wires p)⟩,
      funext (fun n => funext (fun i => ((unique_fill ..).mp (localFits n i)).2))⟩
  · rintro ⟨⟨ok,pins,wires⟩,rfl⟩
    have good (n i) : fits (mode F i) n (b n i) (fillAll F b n i) := (unique_fill ..).mpr ⟨ok n i,rfl⟩
    exact ⟨good,fun n c => (pin (good n _) spare).mpr (pins n c),
      fun p => (seam_iff (good false _) (good true _) ..).mpr (wires p)⟩

abbrev Config := {z : Signals F × Fields F // Fits F z.1 z.2}

def forget : Config F ≃ {b // Admits F b} where
  toFun z := ⟨z.val.1,((full_iff ..).mp z.property).1⟩
  invFun b := ⟨(b.val,fillAll F b.val),(full_iff ..).mpr ⟨b.property,rfl⟩⟩
  left_inv z := Subtype.ext (Prod.ext rfl ((full_iff ..).mp z.property).2.symm)
  right_inv _ := rfl

def assignments : {a // Satisfies F a} ≃ Config F := (solutions F).trans (forget F).symm

theorem feasible : Nonempty (Config F) ↔ ∃ a, Satisfies F a := by
  rw [←(assignments F).nonempty_congr]
  exact nonempty_subtype

noncomputable local instance assnType : Fintype {a // Satisfies F a} := Fintype.ofFinite _
noncomputable local instance chartType : Fintype (Config F) := Fintype.ofEquiv _ (assignments F)

theorem weighted {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    (∑ z : Config F, ∏ x, W x (read F z.val.1 x)) =
      ∑ a : {a // Satisfies F a}, ∏ x, W x (a.val x) :=
  (assignments F).symm.sum_comp (fun a => ∏ x, W x (a.val x))

end D5.S3.Geometry.AngularReadouts.KleinOctantFormulaReduction
