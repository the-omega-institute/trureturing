/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralSymbolicPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralSymbolicPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marking one physical edge per variable gives a polynomial adjacency permanent equal to the scaled satisfying-assignment generating polynomial. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralGraphCount
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWitnessPolynomial

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralSymbolicPermanent
open ThreeLiteralWireContraction ThreeLiteralSourceMatrix ThreeLiteralGraphCount ThreeLiteralWitnessPolynomial
open Finset MvPolynomial
open scoped Classical
set_option autoImplicit false
variable {n m : ℕ}

/-- The first edge of the positive ring carries its variable, including when it is a loop. -/
noncomputable def edgeWeight (L : Layout n m) (e : Wire L) : Poly n :=
  if e.1.2 = true ∧ e.2 = 0 then X e.1.1 else 1

noncomputable def symbolic (L : Layout n m) : Matrix (Vertex n m) (Vertex n m) (Poly n) :=
  Matrix.of fun i j => (internal i j : Poly n) +
    ∑ e : At L j, if src L e.val = i then edgeWeight L e.val else 0

private noncomputable def localWeight (L : Layout n m) (j : Vertex n m) (S : Finset (At L j)) :=
  ∏ e ∈ S, edgeWeight L e.val

private theorem weighted_column (L : Layout n m) (i j : Vertex n m) :
    symbolic L i j = ∑ S, (column L i j S : Poly n) * localWeight L j S := by
  classical
  simp only [column,Int.cast_add,Int.cast_sum,add_mul,Finset.sum_add_distrib,Finset.sum_mul,
    apply_ite (fun z : ℤ => (z : Poly n)),Int.cast_zero,ite_mul,zero_mul]
  rw [Finset.sum_comm (f := fun (S : Finset (At L j)) (e : At L j) =>
    if S = {e} then (if src L e.val = i then ((1 : ℤ) : Poly n) * localWeight L j S else 0) else 0)]
  simp [symbolic,localWeight]

private theorem marking_product (L : Layout n m) (x : Edges L) :
    (∏ j, localWeight L j (byDestination L x j)) =
      ∏ v : Fin n, if x (v,true) 0 then (X v : Poly n) else 1 := by
  let f (e : Wire L) := if x e.1 e.2 then edgeWeight L e else 1
  calc
    _ = ∏ j, ∏ e : At L j, f e.val := by
      apply prod_congr rfl
      intro j _
      change (∏ e ∈ univ.filter (fun e : At L j => x e.val.1 e.val.2 = true), edgeWeight L e.val) = _
      rw [prod_filter]
    _ = ∏ e : Wire L, f e := by
      rw [← Fintype.prod_sigma (fun z : (j : Vertex n m) × At L j => f z.2.val)]
      exact (Equiv.sigmaFiberEquiv (dst L)).prod_comp f
    _ = _ := by
      rw [Fintype.prod_sigma,Fintype.prod_prod_type]
      apply prod_congr rfl
      intro v _
      rw [Fintype.prod_bool]
      simp [Fin.prod_univ_succ,f,edgeWeight]

theorem symbolic_contraction (L : Layout n m) : (symbolic L).permanent = marked L := by
  classical
  rw [Matrix.permanent]
  simp_rw [weighted_column,Fintype.prod_sum]
  rw [Finset.sum_comm]
  rw [← (byDestination L).sum_comp]
  unfold marked
  apply sum_congr rfl
  intro x _
  simp only [prod_mul_distrib,← Finset.sum_mul,marking_product]
  apply congrArg (· * (∏ v : Fin n, if x (v,true) 0 then (X v : Poly n) else 1))
  rw [← selected_mass]
  simp only [Matrix.permanent,Int.cast_sum,Int.cast_prod,selected,Matrix.of_apply]

theorem symbolic_witnesses (F : Formula n m) :
    (symbolic (arrange F)).permanent = (12 : Poly n)^m * witnesses F :=
  (symbolic_contraction _).trans (marked_eq F)

def positiveEdge (L : Layout n m) (v : Fin n) : Wire L := ⟨(v,true),0⟩

/-- For a clause row all entries are integer constants. In a variable row there is
one marked destination, where just one unit is replaced by X. -/
theorem entry_formula (L : Layout n m) (i j : Vertex n m) :
    symbolic L i j = (adjacency L i j : Poly n) + match i with
      | .inl v => if dst L (positiveEdge L v) = j then X v - 1 else 0
      | .inr _ => 0 := by
  classical
  simp only [symbolic,adjacency,Matrix.of_apply,Int.cast_add,Int.cast_sum,
    apply_ite (fun z : ℤ => (z : Poly n)),Int.cast_zero,Int.cast_one,add_assoc]
  apply congrArg ((internal i j : Poly n) + ·)
  cases i with
  | inr u =>
    rw [add_zero]
    apply sum_congr rfl
    rintro ⟨⟨⟨v,b⟩,k⟩,he⟩ _
    by_cases h : b = true ∧ k = 0
    · obtain ⟨rfl,rfl⟩ := h
      simp [src]
    · simp [edgeWeight,h]
  | inl v =>
    let e := positiveEdge L v
    have single (f : At L j) : (if src L f.val = .inl v then edgeWeight L f.val else 0) =
        (if src L f.val = .inl v then (1 : Poly n) else 0) +
        (if f.val = e then X v - 1 else 0) := by
      obtain ⟨⟨⟨w,b⟩,k⟩,hf⟩ := f
      by_cases h : b = true ∧ k = 0
      · obtain ⟨rfl,rfl⟩ := h
        by_cases eq : w = v
        · subst w
          simp [e,positiveEdge,src,edgeWeight]
        · have ne : (⟨(w,true),0⟩ : Wire L) ≠ e := fun eq' =>
            eq (congrArg (fun z : Wire L => z.1.1) eq')
          simp [ne,src,eq]
      · have ne : (⟨(w,b),k⟩ : Wire L) ≠ e := by
          intro same
          exact h ⟨congrArg (fun z : Wire L => z.1.2) same,
            Fin.ext (congrArg (fun z : Wire L => z.2.val) same)⟩
        simp [ne,edgeWeight,h]
    simp only [single,sum_add_distrib]
    congr 1
    by_cases h : dst L e = j
    · let f : At L j := ⟨e,h⟩
      have same (g : At L j) : g.val = e ↔ g = f := by
        change g.val = f.val ↔ g = f
        exact Subtype.ext_iff.symm
      simp only [same]
      simp [show dst L (positiveEdge L v) = j from h]
    · have ne (f : At L j) : f.val ≠ e := fun eq => h (eq ▸ f.property)
      simp [ne,show dst L (positiveEdge L v) ≠ j from h]

end D5.S3.Geometry.AngularReadouts.ThreeLiteralSymbolicPermanent
