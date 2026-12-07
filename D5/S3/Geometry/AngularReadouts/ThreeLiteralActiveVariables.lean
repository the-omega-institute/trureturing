/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralActiveVariables
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralActiveVariables
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Renumber only occurring variables, factor the free choices in the exact count and bound the decoded decision file in terms of the clause list. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralAngularComparison
import Mathlib.Data.Finset.Sort

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralActiveVariables
open ThreeLiteralWireContraction ThreeLiteralAngularComparison
set_option autoImplicit false
variable {n m : Nat}

/-- Only occurrence positions are enumerated. -/
def active (F : Formula n m) : Finset (Fin n) := Finset.univ.image (fun o => (F o).1)

theorem active_bound (F : Formula n m) : (active F).card ≤ 3*m := by
  simpa [active, Nat.mul_comm] using
    (Finset.card_image_le (s := (Finset.univ : Finset (Occ m))) (f := fun o => (F o).1))

private def names (F : Formula n m) := ((active F).orderIsoOfFin rfl).toEquiv

private theorem occurs (F : Formula n m) (o : Occ m) : (F o).1 ∈ active F :=
  Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩

def compact (F : Formula n m) : Formula (active F).card m := fun o =>
  ((names F).symm ⟨(F o).1,occurs F o⟩,(F o).2)

private def restrict (F : Formula n m) (a : Assignment n) : Assignment (active F).card :=
  fun i => a ((names F i).val)

private theorem eval_restrict (F : Formula n m) (a : Assignment n) :
    (toCNF (compact F)).eval (restrict F a) = true ↔ (toCNF F).eval a = true := by
  rw [eval_iff,eval_iff]
  simp [satisfies,reads,restrict,compact]

private def splitAssignments (F : Formula n m) : Assignment n ≃
    Assignment (active F).card × ({v : Fin n // v ∉ active F} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun v => v ∈ active F) (fun _ => Bool)).trans
    (Equiv.prodCongr ((names F).symm.arrowCongr (Equiv.refl Bool)) (Equiv.refl _))

private def splitSat (F : Formula n m) :
    {a : Assignment n // (toCNF F).eval a = true} ≃
    {a : Assignment (active F).card // (toCNF (compact F)).eval a = true} ×
      ({v : Fin n // v ∉ active F} → Bool) where
  toFun a := (⟨(splitAssignments F a.val).1,(eval_restrict F a.val).mpr a.property⟩,
    (splitAssignments F a.val).2)
  invFun pair :=
    let a := (splitAssignments F).symm (pair.1.val,pair.2)
    ⟨a,(eval_restrict F a).mp (by
      have h : restrict F a = pair.1.val :=
        congrArg Prod.fst ((splitAssignments F).apply_symm_apply (pair.1.val,pair.2))
      simpa only [h] using pair.1.property)⟩
  left_inv a := Subtype.ext ((splitAssignments F).symm_apply_apply a.val)
  right_inv pair := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst ((splitAssignments F).apply_symm_apply (pair.1.val,pair.2)))
    · have h := congrArg Prod.snd ((splitAssignments F).apply_symm_apply (pair.1.val,pair.2))
      exact h

theorem count_compact (F : Formula n m) :
    satCount F = satCount (compact F) * 2^(n - (active F).card) := by
  classical
  simpa [satCount,Fintype.card_fun,Fintype.card_subtype_compl] using Fintype.card_congr (splitSat F)

theorem sat_compact (F : Formula n m) :
    (∃ a, (toCNF F).eval a = true) ↔ ∃ a, (toCNF (compact F)).eval a = true := by
  rw [← nonempty_subtype,← nonempty_subtype]
  exact ⟨fun ⟨a⟩ => ⟨((splitSat F) a).1⟩,fun ⟨a⟩ => ⟨(splitSat F).symm (a,fun _ => false)⟩⟩

/-- A file for the decision problem whose order and cell width are bounded entirely by
    the clause count, even when the declared variable universe is given in binary. -/
theorem compact_file (F : Formula n m) :
    ∃ (s w : Nat) (P : OneRowBinaryInstance.Payload s w),
      2*s ≤ 2+orderBound (10*m)+orderBound 15 ∧ w ≤ width (3*m) m 1 2 ∧
      OneRowBinaryInstance.readFile P.file = some ⟨s,w,P⟩ ∧
      (0 < value P ↔ ∃ a, (toCNF F).eval a = true) := by
  obtain ⟨s,P,hs,hr,hv⟩ := sat_file (compact F)
  have ha := active_bound F
  have hd : (active F).card+7*m ≤ 10*m := by omega
  have hb : orderBound ((active F).card+7*m) ≤ orderBound (10*m) := by
    unfold orderBound
    gcongr
  refine ⟨s,_,P,by omega,?_,hr,hv.trans (sat_compact F).symm⟩
  unfold width
  omega

end D5.S3.Geometry.AngularReadouts.ThreeLiteralActiveVariables
