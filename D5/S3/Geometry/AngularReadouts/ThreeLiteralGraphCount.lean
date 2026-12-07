/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralGraphCount
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralGraphCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual signed adjacency permanent of the variable rings and seven-node clauses is twelve to the clause count times the standard CNF satisfying count. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralClauseFactors

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralGraphCount
open ThreeLiteralWireContraction ThreeLiteralSourceMatrix ThreeLiteralResidualMatching
open ThreeLiteralEndpoints ThreeLiteralClauseFactors Finset
open scoped Classical
set_option autoImplicit false
variable {n m : ℕ}

private theorem column_cases (L : Layout n m) (x : Edges L) (i j : Vertex n m)
    (nz : selected L x i j ≠ 0) :
    (byDestination L x j = ∅ ∧ internal i j ≠ 0) ∨
    ∃ e : At L j, byDestination L x j = {e} ∧ src L e.val = i := by
  by_cases h : byDestination L x j = ∅
  · exact Or.inl ⟨h,by simpa [selected,column,h] using nz⟩
  · right
    simp only [selected,Matrix.of_apply,column,ite_eq_right h,zero_add] at nz
    obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero nz
    by_cases alone : byDestination L x j = {e}
    · exact ⟨e,alone,by by_contra bad; simp [alone,bad] at he⟩
    · simp [alone] at he

private theorem selected_member (L : Layout n m) (x : Edges L) {j} (e : At L j) :
    e ∈ byDestination L x j ↔ x e.val.1 e.val.2 = true := by
  change e ∈ univ.filter _ ↔ _
  simp

theorem rootOK_of_nonzero (L : Layout n m) (x : Edges L) (h : (selected L x).permanent ≠ 0) :
    rootOK L x := by
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero h
  have live (j : Vertex n m) := column_cases L x (p j) j (prod_ne_zero_iff.mp hp j (mem_univ j))
  have only (e : Used L x) : byDestination L x (toCol L x e) = {⟨e.val,rfl⟩} ∧
      fromRow L x e = p (toCol L x e) := by
    let f : At L (toCol L x e) := ⟨e.val,rfl⟩
    have mem : f ∈ byDestination L x (toCol L x e) := (selected_member L x f).mpr e.property
    rcases live (toCol L x e) with ⟨empty,_⟩ | ⟨g,eq,row⟩
    · simp [empty] at mem
    · rw [eq,mem_singleton] at mem
      subst g
      exact ⟨eq,row⟩
  have cinj : Function.Injective (toCol L x) := by
    intro e f eq
    let g : At L (toCol L x e) := ⟨f.val,eq.symm⟩
    have mem := (selected_member L x g).mpr f.property
    rw [(only e).1,mem_singleton] at mem
    exact Subtype.ext (congrArg (fun a : At L (toCol L x e) => a.val) mem).symm
  have rinj : Function.Injective (fromRow L x) := by
    intro e f eq
    exact cinj (p.injective ((only e).2.symm.trans (eq.trans (only f).2)))
  let asUsed (j : Vertex n m) (e : At L j) (eq : byDestination L x j = {e}) : Used L x :=
    ⟨e.val,(selected_member L x e).mp (by simp [eq])⟩
  have coversCol (v : Fin n) : Sum.inl v ∈ Set.range (toCol L x) := by
    rcases live (.inl v) with ⟨_,bad⟩ | ⟨e,eq,_⟩
    · cases hpv : p (.inl v) <;> simp [hpv,internal] at bad
    · exact ⟨asUsed _ e eq,e.property⟩
  have coversRow (v : Fin n) : Sum.inl v ∈ Set.range (fromRow L x) := by
    rcases live (p.symm (.inl v)) with ⟨_,bad⟩ | ⟨e,eq,row⟩
    · simp [internal] at bad
    · exact ⟨asUsed _ e eq,row.trans (p.apply_symm_apply _)⟩
  have hr := (balanced_iff .row L x).mpr ⟨rinj,coversRow⟩
  have hc := (balanced_iff .col L x).mpr ⟨cinj,coversCol⟩
  exact fun v => ⟨hr v,hc v⟩

theorem selected_mass (L : Layout n m) (x : Edges L) : (selected L x).permanent = mass L x := by
  by_cases h : rootOK L x
  · exact selected_of_rootOK L x h
  · rw [show mass L x = 0 by simp [mass,h]]
    exact not_ne_iff.mp (fun nz => h (rootOK_of_nonzero L x nz))

theorem graph_contraction (L : Layout n m) : (adjacency L).permanent = contraction L := by
  simp only [permanent_expansion,selected_mass,contraction]

theorem graph_count (F : Formula n m) :
    (adjacency (arrange F)).permanent =
      (12 : ℤ)^m * Fintype.card {a : Assignment n // (toCNF F).eval a = true} :=
  (graph_contraction _).trans (formula_contraction F)

end D5.S3.Geometry.AngularReadouts.ThreeLiteralGraphCount
