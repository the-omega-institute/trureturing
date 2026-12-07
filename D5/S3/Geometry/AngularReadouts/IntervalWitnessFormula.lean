/- GID: D5/S3/Geometry/AngularReadouts/IntervalWitnessFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalWitnessFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weighted difference-window polynomial is a Boolean sum of division-free arithmetic formulas with explicit gate and formal degree bounds. -/
import D5.S3.Geometry.AngularReadouts.IntervalRookPermanent
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula

namespace D5.S3.Geometry.AngularReadouts.IntervalWitnessFormula
open IntervalDifferenceCompiler IntervalTerminalWeight IntervalWeightedSum IntervalRayColoring
open BooleanLookupFormula
open BooleanLookupFormula.Formula
set_option autoImplicit false
variable {n : ℕ}
abbrev Expr (n : ℕ) := Formula (Option (Fin n) ⊕ Fin n)

private def endpoints (e : Ban n) : Fin 2 → Fin n := ![e.left,e.right]

private def check (e : Ban n) : Expr n :=
  lookup 2 (fun i => .var (.inr (endpoints e i)))
    (fun b => .scalar (if bit (b 1)-bit (b 0)=e.diff then 0 else 1))

private def weight (i : Fin n) : Expr n :=
  .add (.sub (.scalar 1) (.var (.inr i))) (.mul (.var (.inr i)) (.var (.inl (some i))))

def verifier (es : List (Ban n)) : Expr n :=
  .mul (.mul (.scalar ((2:ℚ)^(n+es.length))) (.add (.scalar 1) (.var (.inl none))))
    (.mul (product (es.map check)) (product (List.ofFn (weight (n:=n)))))

theorem cost (es : List (Ban n)) : (verifier es).gates ≤ 13*es.length+4*n+4 ∧
    (verifier es).degree ≤ 2*es.length+2*n+1 := by
  have single (e : Ban n) : (check e).gates ≤ 12 ∧ (check e).degree ≤ 2 := by
    have h := lookup_bounds 2 (fun i => (Formula.var (.inr (endpoints e i)) : Expr n))
      (fun b => .scalar (if bit (b 1)-bit (b 0)=e.diff then 0 else 1)) 0 0
      (by simp [gates,degree]) (by simp [gates,degree])
    change (check e).gates + 4 ≤ 16 ∧ (check e).degree ≤ 2 at h
    omega
  have hs := product_bounds (es.map check) 12 2 (fun v hv => by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
    exact single e)
  have hw := product_bounds (List.ofFn (weight (n:=n))) 3 2 (fun v hv => by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    simp [weight,gates,degree])
  simp only [List.length_map,List.length_ofFn] at hs hw
  simp only [verifier,gates,degree]
  omega

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def inputs (w : Fin n → R) (t : R) (a : Fin n → Bool) : Option (Fin n) ⊕ Fin n → R :=
  Sum.elim (fun o => o.elim t w) (fun i => if a i then 1 else 0)

private theorem value (es : List (Ban n)) (w : Fin n → R) (t : R) (a : Fin n → Bool) :
    (verifier es).eval (algebraMap ℚ R) (inputs w t a) =
    if Valid a es then (2:R)^(n+es.length)*(1+t)*monomial w a else 0 := by
  classical
  let V := eval (algebraMap ℚ R) (inputs w t a)
  have clause (e : Ban n) : V (check e) = if Allows a e then 1 else 0 := by
    unfold check V
    rw [eval_lookup _ _ _ _ _ (fun i => a (endpoints e i)) (fun _ => rfl)]
    by_cases h : bit (a e.right)-bit (a e.left)=e.diff <;> simp [eval,endpoints,h,Allows]
  have indicator (l : List (Ban n)) :
      ((l.map check).map V).prod = if Valid a l then 1 else 0 := by
    induction l with
    | nil => simp [Valid]
    | cons e l ih =>
      simp only [List.map_cons,List.prod_cons,clause,ih]
      have next : Valid a (e::l) ↔ Allows a e ∧ Valid a l := by simp [Valid]
      by_cases h : Allows a e <;> by_cases h' : Valid a l <;> simp [next,h,h']
  have marker (i : Fin n) : V (weight i) = if a i then w i else 1 := by
    cases h : a i <;> simp [V,weight,eval,inputs,h]
  have prodWeight : ((List.ofFn (weight (n:=n))).map V).prod = monomial w a := by
    simp only [List.map_ofFn,Function.comp_apply,marker,List.prod_ofFn,monomial]
  simp only [verifier,eval,map_pow,map_ofNat,map_one,eval_product]
  change (2:R)^(n+es.length)*(1+t)*(((es.map check).map V).prod*((List.ofFn weight).map V).prod)=_
  rw [indicator,prodWeight]
  split_ifs <;> simp

/-- Summands are evaluated on exactly n Boolean witness bits. -/
theorem boolean_sum (es : List (Ban n)) (w : Fin n → R) (t : R) :
    padded es w t = ∑ a : Fin n → Bool, (verifier es).eval (algebraMap ℚ R) (inputs w t a) := by
  classical
  rw [padded_eq,weighted]
  simp only [value]
  rw [← Finset.sum_filter,← Finset.mul_sum]
  have h : (∑ a ∈ (Finset.univ.filter (fun a : Fin n → Bool => Valid a es)), monomial w a) =
      ∑ a : {a : Fin n → Bool // Valid a es}, monomial w a.val :=
    Finset.sum_subtype _ (by simp) _
  rw [h]
  ring

/-- The same source family whose projection is the generic permanent has a
    Boolean witness formula with the displayed gate and formal degree bounds. -/
theorem family_witness (k : ℕ) :
    let q := ThreeLiteralRookClauses.Area k+k
    let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k)
    let f := verifier es
    IntervalRookPermanent.family k =
        ∑ a : Fin (q+q) → Bool, f.eval (algebraMap ℚ _)
          (inputs (fun i => MvPolynomial.X (some i)) (MvPolynomial.X none) a) ∧
      f.gates ≤ 13*(q+(ThreeLiteralRookClauses.Clauses k+ThreeLiteralRookClauses.Area k))+4*(q+q)+4 ∧
      f.degree ≤ 2*(q+(ThreeLiteralRookClauses.Clauses k+ThreeLiteralRookClauses.Area k))+2*(q+q)+1 := by
  refine ⟨boolean_sum _ _ _,?_⟩
  simpa only [IntervalLiteralProjection.ban_count] using
    cost (IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard k))

end D5.S3.Geometry.AngularReadouts.IntervalWitnessFormula
