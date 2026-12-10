/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATOneHotModelCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATOneHotModelCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Give a bijection between finite-domain solutions and satisfying assignments on precisely the names appearing in their one-hot CNF. The variables form the entire rectangular cell-value array. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMajorityHardness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATOneHotModelCount
open Complexity Complexity.SAT Complexity.CSPSAT Complexity.Constraints
open KleinOctantSATClauseFreeVariables (names Var assign)
open KleinOctantSATFirstTrueVertexNumbers (occursName occurs_iff)
open KleinOctantSATFirstTrueBijection (Sat)
set_option autoImplicit false

variable {m d : ℕ} (p : Instance m d)

private theorem positive_mem (xs : List ℕ) (n : ℕ) (h : n∈xs) : (⟨n,true⟩ : Literal)∈positiveClause xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem atom_mem (a : Atom m d) : atomIndex a∈names (CSPSAT.encode p) := by
  apply (occurs_iff ..).mp
  simp only [occursName,List.any_eq_true,beq_iff_eq]
  refine ⟨positiveClause (rowVariables d a.1),List.mem_append_left _ ?_,⟨atomIndex a,true⟩,?_,rfl⟩
  · exact List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,List.mem_cons_self⟩
  · exact positive_mem _ _ (List.mem_map.mpr ⟨a.2,List.mem_finRange _,rfl⟩)

private theorem index_surj {n : ℕ} (h : n < m*(d+1)) : ∃ a : Atom m d,atomIndex a=n := by
  let i : Fin (m*(d+1)) := ⟨n,h⟩
  let a := finProdFinEquiv.symm i
  refine ⟨a,?_⟩
  have eq := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
  change a.2.val+(d+1)*a.1.val=n at eq
  simpa [atomIndex,Nat.mul_comm,Nat.add_comm] using eq

theorem name_range (n : ℕ) : n∈names (CSPSAT.encode p) ↔ n < m*(d+1) := by
  constructor
  · intro h
    have occurs := (occurs_iff _ _).mpr h
    simp only [occursName,List.any_eq_true,beq_iff_eq] at occurs
    obtain ⟨c,hc,l,hl,rfl⟩ := occurs
    exact encode_variables_lt p hc hl
  · intro h; obtain ⟨a,rfl⟩ := index_surj h; exact atom_mem p a

theorem variable_count : Fintype.card (Var (CSPSAT.encode p))=m*(d+1) := by
  have h : names (CSPSAT.encode p)=Finset.range (m*(d+1)) := by
    ext n; simp [name_range]
  simp [KleinOctantSATClauseFreeVariables.Var,h]

private def bits (v : Valuation m d) : Var (CSPSAT.encode p) → Bool := fun i => assignmentOf v i.val
private theorem extended (v : Valuation m d) : assign (CSPSAT.encode p) (bits p v)=assignmentOf v := by
  funext n
  by_cases mem : n∈names (CSPSAT.encode p)
  · simp [assign,mem,bits]
  · rw [assign,dite_eq_right mem]
    symm; apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨i,_,rfl⟩ := (by simpa [assignmentOf,List.any_eq_true] using yes :
      ∃ i∈List.finRange m,atomIndex (i,v i)=n)
    exact mem (atom_mem p _)

def toModel (v : {v : Valuation m d // Satisfied v p}) : Sat (CSPSAT.encode p) :=
  ⟨bits p v.val,by rw [extended]; exact valuation_satisfies_encode v.val p v.property⟩

private noncomputable def fromModel (a : Sat (CSPSAT.encode p)) : {v : Valuation m d // Satisfied v p} := by
  let b := assign (CSPSAT.encode p) a.val
  obtain ⟨h,h'⟩ := (encode_correct b p).mp a.property
  refine ⟨valuationOf b h,?_⟩
  intro tuple mem
  obtain ⟨v,hv,hb⟩ := h' tuple mem
  exact ⟨v,hv,fun eq => by have := (valuationOf_atom b h v).mpr eq; simp_all⟩

noncomputable def models : {v : Valuation m d // Satisfied v p} ≃ Sat (CSPSAT.encode p) where
  toFun := toModel p
  invFun := fromModel p
  left_inv v := by
    apply Subtype.ext; funext i
    let a := toModel p v
    let b := assign (CSPSAT.encode p) a.val
    have ok := ((encode_correct b p).mp a.property).1
    change valuationOf b ok i=v.val i
    apply (valuationOf_atom b ok (i,v.val i)).mp
    change assign (CSPSAT.encode p) (bits p v.val) _=true
    rw [extended,assignmentOf_atom]
  right_inv a := by
    apply Subtype.ext; funext i
    obtain ⟨k,hk⟩ := index_surj ((name_range p i.val).mp i.property)
    let b := assign (CSPSAT.encode p) a.val
    have ok := ((encode_correct b p).mp a.property).1
    change assignmentOf (valuationOf b ok) i.val=a.val i
    have restriction : b i.val=a.val i := by simp [b,assign,i.property]
    rw [←restriction,←hk]
    apply Bool.eq_iff_iff.mpr
    exact (assignmentOf_atom ..).trans (valuationOf_atom b ok k).symm

end D5.S3.Geometry.AngularReadouts.KleinOctantSATOneHotModelCount
