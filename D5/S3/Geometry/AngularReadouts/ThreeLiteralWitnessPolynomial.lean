/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralWitnessPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralWitnessPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marking true variables in the ring contraction gives the rational generating polynomial for satisfying assignments. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWireContraction
import Mathlib.Algebra.MvPolynomial.Eval
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralWitnessPolynomial
open ThreeLiteralWireContraction Finset MvPolynomial
open scoped Classical
set_option autoImplicit false
variable {n m : ℕ}
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

private noncomputable def mark (a : Assignment n) : Poly n := ∏ i : Fin n, if a i then X i else 1

/-- Each satisfying assignment contributes the squarefree monomial of its true variables. -/
noncomputable def witnesses (F : Formula n m) : Poly n :=
  ∑ a : {a : Assignment n // (toCNF F).eval a = true}, mark a.val

noncomputable def marked (L : Layout n m) : Poly n :=
  ∑ x : Edges L, (mass L x : Poly n) * mark (fun v => x (v,true) 0)

theorem marked_layout (L : Layout n m) :
    marked L = (12 : Poly n)^m * witnesses (fun o => (L.slot o).1) := by
  classical
  let F : Formula n m := fun o => (L.slot o).1
  let e := (activeEquiv L).trans (Equiv.subtypeEquivRight fun a => (eval_iff F a).symm)
  let weight (x : Edges L) := (12 : Poly n)^m * mark (fun v => x (v,true) 0)
  have summand (x : Edges L) :
      (mass L x : Poly n) * mark (fun v => x (v,true) 0) = if active L x then weight x else 0 := by
    by_cases h : active L x <;> simp [mass_eq,h,weight]
  unfold marked
  change (∑ x : Edges L, (mass L x : Poly n) * _) = _
  simp_rw [summand]
  rw [← sum_filter, sum_subtype (p := active L) (F := inferInstance) _ (fun _ => by simp)]
  unfold witnesses
  rw [mul_sum]
  exact e.sum_comp (fun a => (12 : Poly n)^m * mark a.val)

theorem marked_eq (F : Formula n m) :
    marked (arrange F) = (12 : Poly n)^m * witnesses F := marked_layout _

theorem eval_at_one (F : Formula n m) :
    MvPolynomial.eval (fun _ => (1 : ℚ)) (witnesses F) =
      Fintype.card {a : Assignment n // (toCNF F).eval a = true} := by
  have h (a : Assignment n) : MvPolynomial.eval (fun _ => (1 : ℚ)) (mark a) = 1 := by
    simp only [mark,map_prod]
    apply prod_eq_one
    intro i _
    cases a i <;> simp
  simp [witnesses,h]

theorem nonzero_iff_sat (F : Formula n m) :
    contraction (arrange F) ≠ 0 ↔ ∃ a : Assignment n, (toCNF F).eval a = true := by
  rw [formula_contraction]
  simp [← Nat.pos_iff_ne_zero,Fintype.card_pos_iff,nonempty_subtype]

abbrev Expr (n : ℕ) := BooleanLookupFormula.Formula (Fin n ⊕ Fin n)
open BooleanLookupFormula.Formula (gates degree eval_product product_bounds)
private def product {k : ℕ} (f : Fin k → Expr n) := BooleanLookupFormula.Formula.product (List.ofFn f)

theorem eval_witness {q m : ℕ} {R : Type*} [CommSemiring R] [Algebra ℚ R] (F : Formula q m) (w : Fin q → R) :
    aeval w (witnesses F) =
      ∑ a : {a : Assignment q // (toCNF F).eval a = true}, ∏ i, if a.val i then w i else 1 := by
  classical
  change aeval w (∑ a : {a : Assignment q // (toCNF F).eval a = true},
    ∏ i, if a.val i then X i else 1) = _
  simp [apply_ite]

/-- The false-literal indicator is 1-Y for a positive occurrence and Y for a negative one. -/
def miss (p : Lit n) : Expr n :=
  if p.2 then .sub (.scalar 1) (.var (.inr p.1)) else .var (.inr p.1)

def clause (F : Formula n m) (c : Fin m) : Expr n :=
  .sub (.scalar 1) (product fun i => miss (F (c,i)))

def marker (i : Fin n) : Expr n :=
  .add (.sub (.scalar 1) (.var (.inr i))) (.mul (.var (.inr i)) (.var (.inl i)))

/-- The left inputs are indeterminates X and the right inputs are witness bits Y. -/
def verifier (F : Formula n m) : Expr n :=
  .mul (product (clause F)) (product (marker (n := n)))

private theorem product_cost {k : ℕ} (f : Fin k → Expr n) (g d : ℕ)
    (h : ∀ i, (f i).gates ≤ g ∧ (f i).degree ≤ d) :
    (product f).gates ≤ (g+1)*k ∧ (product f).degree ≤ d*k := by
  simpa only [product,List.length_ofFn] using product_bounds (List.ofFn f) g d
    (fun _ hx => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact h i)

/-- Division-free binary gates with free leaves, counting the products' terminal ones. -/
theorem verifier_cost (F : Formula n m) :
    (verifier F).gates ≤ 8*m+4*n+1 ∧ (verifier F).degree ≤ 3*m+2*n := by
  have missing (p : Lit n) : (miss p).gates ≤ 1 ∧ (miss p).degree ≤ 1 := by
    cases h : p.2 <;> simp [miss,h,gates,degree]
  have cc (c : Fin m) : (clause F c).gates ≤ 7 ∧ (clause F c).degree ≤ 3 := by
    have h := product_cost (fun i => miss (F (c,i))) 1 1 (fun i => missing _)
    simp only [clause,gates,degree,zero_add,Nat.zero_max]
    omega
  have hc := product_cost (clause F) 7 3 cc
  have hm := product_cost (marker (n := n)) 3 2 (fun i => by simp [marker,gates,degree])
  simp only [verifier,gates,degree]
  omega

noncomputable def inputs (a : Assignment n) : Fin n ⊕ Fin n → Poly n :=
  Sum.elim X fun i => if a i then 1 else 0

private theorem product_value {k : ℕ} (f : Fin k → Expr n) (a : Assignment n) :
    (product f).eval MvPolynomial.C (inputs a) = ∏ i, (f i).eval MvPolynomial.C (inputs a) := by
  simp only [product,eval_product,List.map_ofFn,List.prod_ofFn,Function.comp_apply]

private theorem clause_value (F : Formula n m) (a : Assignment n) (c : Fin m) :
    (clause F c).eval MvPolynomial.C (inputs a) =
      if ∃ i, reads a (F (c,i)) = true then 1 else 0 := by
  have literal (p : Lit n) : (miss p).eval MvPolynomial.C (inputs a) =
      if reads a p then 0 else 1 := by
    obtain ⟨v,b⟩ := p
    cases b <;> cases h : a v <;> simp [miss,reads,inputs,BooleanLookupFormula.Formula.eval,h]
  simp only [clause,BooleanLookupFormula.Formula.eval,map_one,product_value,literal]
  split_ifs with ok
  · obtain ⟨i,hi⟩ := ok
    rw [prod_eq_zero (f := fun t => if reads a (F (c,t)) then (0 : Poly n) else 1) (mem_univ i) (ite_eq_left hi),sub_zero]
  · rw [prod_eq_one (fun i _ => ite_eq_right (fun hi => ok ⟨i,hi⟩)),sub_self]

private theorem verifier_value (F : Formula n m) (a : Assignment n) :
    (verifier F).eval MvPolynomial.C (inputs a) =
      if (toCNF F).eval a = true then mark a else 0 := by
  have marks (i : Fin n) : (marker i).eval MvPolynomial.C (inputs a) =
      if a i then X i else 1 := by cases h : a i <;> simp [marker,BooleanLookupFormula.Formula.eval,inputs,h]
  simp only [verifier,BooleanLookupFormula.Formula.eval,product_value,marks,clause_value,mark,eval_iff]
  by_cases h : satisfies F a
  · rw [ite_eq_left h,prod_eq_one (fun i _ => ite_eq_left (h i)),one_mul]
  · obtain ⟨c,hc⟩ := not_forall.mp h
    rw [ite_eq_right h,prod_eq_zero (mem_univ c) (ite_eq_right hc),zero_mul]

theorem witnesses_eq_boolean_sum (F : Formula n m) :
    witnesses F = ∑ a : Assignment n, (verifier F).eval MvPolynomial.C (inputs a) := by
  simp only [verifier_value]
  rw [← sum_filter]
  exact (sum_subtype _ (fun _ => by simp) mark).symm

end D5.S3.Geometry.AngularReadouts.ThreeLiteralWitnessPolynomial
