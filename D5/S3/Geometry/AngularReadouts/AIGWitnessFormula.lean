/- GID: D5/S3/Geometry/AngularReadouts/AIGWitnessFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AIGWitnessFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Summing a bounded-degree arithmetic formula over the internal bits of an and-inverter graph gives its Boolean output with multiplicity one. -/
import Std.Sat.AIG.Lemmas
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula
import Mathlib.Algebra.BigOperators.Fin

namespace D5.S3.Geometry.AngularReadouts.AIGWitnessFormula
open Std.Sat BooleanLookupFormula
set_option autoImplicit false
variable {I σ R : Type} [DecidableEq I] [Hashable I]

abbrev Wire (a : AIG I) := Fin a.decls.size

def scalarBit [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

private def negateIf (b : Bool) (x : Formula σ) := if b then .sub (.scalar 1) x else x

private def index (a : AIG I) (k : ℕ) : Wire a := ⟨k % a.decls.size,Nat.mod_lt _ a.hzero⟩

private def rhs (a : AIG I) (input : I → σ) (wire : Wire a → σ) (i : Wire a) : Formula σ :=
  match a.decls[i.val] with
  | .false => .scalar 0
  | .atom x => .var (input x)
  | .gate l r =>
    .mul (negateIf l.invert (.var (wire (index a l.gate))))
      (negateIf r.invert (.var (wire (index a r.gate))))

private def expected (a : AIG I) (x : I → Bool) (t : Wire a → Bool) (i : Wire a) : Bool :=
  match a.decls[i.val] with
  | .false => false
  | .atom p => x p
  | .gate l r =>
    (t (index a l.gate) ^^ l.invert) && (t (index a r.gate) ^^ r.invert)

def trace (a : AIG I) (x : I → Bool) (i : Wire a) : Bool :=
  AIG.denote.go i.val a.decls x i.isLt a.hdag

private theorem equation (a : AIG I) (x : I → Bool) (i : Wire a) :
    trace a x i = expected a x (trace a x) i := by
  rw [trace,AIG.denote.go]
  split
  · rename_i h; simp [expected,h]
  · rename_i p h; simp [expected,h]
  · rename_i l r h
    have lt := a.hdag i.isLt h
    have left := lt.1.trans i.isLt
    have right := lt.2.trans i.isLt
    simp [expected,h,trace,index,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right]

theorem unique (a : AIG I) (x : I → Bool) (t : Wire a → Bool) :
    (∀ i, t i = expected a x t i) ↔ t = trace a x := by
  constructor
  · intro h
    funext i
    induction i using WellFounded.induction (wellFounded_lt (α := Fin a.decls.size)) with
    | h i ih =>
      rw [h i,equation a x i]
      cases eq : a.decls[i.val] with
      | false => simp [expected,eq]
      | atom p => simp [expected,eq]
      | gate l r =>
        have lt := a.hdag i.isLt eq
        have smaller (k : ℕ) (h : k < i.val) : index a k < i := by
          simpa [Fin.lt_def,index,Nat.mod_eq_of_lt (h.trans i.isLt)] using h
        simp [expected,eq,ih _ (smaller _ lt.1),ih _ (smaller _ lt.2)]
  · rintro rfl
    exact equation a x

private def equalBit (z t : Formula σ) : Formula σ :=
  .add (.mul z t) (.mul (.sub (.scalar 1) z) (.sub (.scalar 1) t))

private def row (a : AIG I) (input : I → σ) (wire : Wire a → σ) (i : Wire a) :=
  equalBit (.var (wire i)) (rhs a input wire i)

def indicator (o : AIG.Entrypoint I) (input : I → σ) (wire : Wire o.aig → σ) : Formula σ :=
  .mul (negateIf o.ref.invert (.var (wire ⟨o.ref.gate,o.ref.hgate⟩)))
    (Formula.product (List.ofFn (row o.aig input wire)))

private theorem eval_neg [CommRing R] (c : ℚ →+* R) (v : σ → R) (p b : Bool) (f : Formula σ)
    (h : f.eval c v = scalarBit b) : (negateIf p f).eval c v = scalarBit (b ^^ p) := by
  cases p <;> cases b <;> simp_all [negateIf,Formula.eval,scalarBit]

private theorem eval_rhs [CommRing R] (a : AIG I) (input : I → σ) (wire : Wire a → σ)
    (c : ℚ →+* R) (v : σ → R) (x : I → Bool) (t : Wire a → Bool)
    (hin : ∀ j, v (input j) = scalarBit (x j)) (hw : ∀ j, v (wire j) = scalarBit (t j)) (i : Wire a) :
    (rhs a input wire i).eval c v = scalarBit (expected a x t i) := by
  have neg (p : Bool) (j : Wire a) : (negateIf p (.var (wire j))).eval c v = scalarBit (t j ^^ p) :=
    eval_neg c v p (t j) (.var (wire j)) (hw j)
  have mul (b d : Bool) : (scalarBit b : R) * scalarBit d = scalarBit (b && d) := by
    cases b <;> cases d <;> simp [scalarBit]
  cases eq : a.decls[i.val] with
  | false => simp [rhs,expected,eq,Formula.eval,scalarBit]
  | atom p => simp [rhs,expected,eq,Formula.eval,hin]
  | gate l r => simp [rhs,expected,eq,Formula.eval,neg,mul]

private theorem eval_row [CommRing R] (a : AIG I) (input : I → σ) (wire : Wire a → σ)
    (c : ℚ →+* R) (v : σ → R) (x : I → Bool) (t : Wire a → Bool)
    (hin : ∀ j, v (input j) = scalarBit (x j)) (hw : ∀ j, v (wire j) = scalarBit (t j)) (i : Wire a) :
    (row a input wire i).eval c v = if t i = expected a x t i then 1 else 0 := by
  simp only [row,equalBit,Formula.eval,hw,eval_rhs _ _ _ _ _ _ _ hin hw]
  cases t i <;> cases expected a x t i <;> simp [scalarBit]

theorem eval_indicator [CommRing R] (o : AIG.Entrypoint I) (input : I → σ) (wire : Wire o.aig → σ)
    (c : ℚ →+* R) (v : σ → R) (x : I → Bool) (t : Wire o.aig → Bool)
    (hin : ∀ j, v (input j) = scalarBit (x j)) (hw : ∀ j, v (wire j) = scalarBit (t j)) :
    (indicator o input wire).eval c v = if t = trace o.aig x then scalarBit (AIG.denote x o) else 0 := by
  rw [indicator,Formula.eval,eval_neg c v o.ref.invert _ (.var _) (hw _),Formula.eval_product,List.map_ofFn,List.prod_ofFn]
  simp only [Function.comp_apply]
  simp_rw [eval_row _ _ _ _ _ _ _ hin hw]
  by_cases ok : t = trace o.aig x
  · have h := (unique o.aig x t).mpr ok
    have one (i : Wire o.aig) : (if t i = expected o.aig x t i then (1:R) else 0) = 1 := by rw [ite_eq_left (h i)]
    rw [Finset.prod_eq_one (fun i _ => one i),mul_one,ite_eq_left ok,ok]
    rfl
  · obtain ⟨i,hi⟩ := not_forall.mp (fun h => ok ((unique ..).mp h))
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),mul_zero,ite_eq_right ok]

private theorem neg_bounds (p : Bool) (i : σ) :
    (negateIf p (.var i)).gates ≤ 1 ∧ (negateIf p (.var i)).degree ≤ 1 := by
  cases p <;> simp [negateIf,Formula.gates,Formula.degree]

private theorem row_bounds (a : AIG I) (input : I → σ) (wire : Wire a → σ) (i : Wire a) :
    (row a input wire i).gates ≤ 11 ∧ (row a input wire i).degree ≤ 3 := by
  have h : (rhs a input wire i).gates ≤ 3 ∧ (rhs a input wire i).degree ≤ 2 := by
    unfold rhs
    split
    · simp [Formula.gates,Formula.degree]
    · simp [Formula.gates,Formula.degree]
    · rename_i l r eq
      have hl := neg_bounds l.invert (wire (index a l.gate))
      have hr := neg_bounds r.invert (wire (index a r.gate))
      simp only [Formula.gates,Formula.degree]
      omega
  simp only [row,equalBit,Formula.gates,Formula.degree]
  omega

theorem bounds (o : AIG.Entrypoint I) (input : I → σ) (wire : Wire o.aig → σ) :
    (indicator o input wire).gates ≤ 12*o.aig.decls.size+2 ∧
      (indicator o input wire).degree ≤ 3*o.aig.decls.size+1 := by
  have p := Formula.product_bounds (List.ofFn (row o.aig input wire)) 11 3
    (List.forall_mem_ofFn_iff.mpr (row_bounds o.aig input wire))
  simp only [List.length_ofFn] at p
  have h := neg_bounds o.ref.invert (wire ⟨o.ref.gate,o.ref.hgate⟩)
  simp only [indicator,Formula.gates,Formula.degree]
  omega

end D5.S3.Geometry.AngularReadouts.AIGWitnessFormula
