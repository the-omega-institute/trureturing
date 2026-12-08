/- GID: D5/S3/Geometry/AngularReadouts/SlotCircuitWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotCircuitWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean complete-slot recognizer yields a linear-size arithmetic summand for the original rational visible-word polynomial with one trace per accepting word. -/
import D5.S3.Geometry.AngularReadouts.AIGWitnessFormula
import D5.S3.Geometry.AngularReadouts.MixedStarSolver

namespace D5.S3.Geometry.AngularReadouts.SlotCircuitWitness
open Std.Sat BooleanLookupFormula AIGWitnessFormula FreeSlotPolynomial PartialSlotFeasibility
open FixedSlotColoring MixedStarGaps IntervalTape MvPolynomial
set_option autoImplicit false
variable {n : ℕ} {V : Type}

abbrev InputBit (n : ℕ) := Fin n × Fin 6
abbrev SlotVar (n : ℕ) := Fin n × Name
abbrev Recognizer (n : ℕ) := AIG.Entrypoint (InputBit n)
abbrev Guess (o : Recognizer n) := InputBit n ⊕ Wire o.aig
abbrev Variable (o : Recognizer n) := SlotVar n ⊕ Guess o

def bits (s : Name) (j : Fin 6) : Bool :=
  if j.val < 3 then s.val.1.val.testBit j.val else s.val.2.val.testBit (j.val-3)

private def triple (a b c : Bool) : Fin 8 := Fin.ofNat 8 (a.toNat + 2*b.toNat + 4*c.toNat)

def decode (b : Fin 6 → Bool) : Option Name :=
  let l := triple (b 0) (b 1) (b 2)
  let r := triple (b 3) (b 4) (b 5)
  if h : l ≤ r then some ⟨(l,r),h⟩ else none

theorem decode_bits : ∀ s : Name, decode (bits s) = some s := by decide

private theorem bits_decode : ∀ b : Fin 6 → Bool, ∀ s : Name, decode b = some s → bits s = b := by
  decide

def encode (s : Fin n → Name) (j : InputBit n) : Bool := bits (s j.1) j.2

private def block (x : InputBit n → Bool) (i : Fin n) := fun j => x (i,j)
private def input (o : Recognizer n) (i : InputBit n) : Variable o := .inr (.inl i)
private def wire (o : Recognizer n) (i : Wire o.aig) : Variable o := .inr (.inr i)

private def selector (o : Recognizer n) (i : Fin n) : Formula (Variable o) :=
  Formula.lookup 6 (fun j => .var (input o (i,j))) fun b =>
    match decode b with
    | none => .scalar 0
    | some s => .var (.inl (i,s))

def body (o : Recognizer n) : Formula (Variable o) :=
  .mul (indicator o (input o) (wire o)) (Formula.product (List.ofFn (selector o)))

private theorem selector_bounds (o : Recognizer n) (i : Fin n) :
    (selector o i).gates ≤ 252 ∧ (selector o i).degree ≤ 7 := by
  let leaf (b : Fin 6 → Bool) : Formula (Variable o) :=
    match decode b with | none => .scalar 0 | some s => .var (.inl (i,s))
  have h := Formula.lookup_bounds 6 (fun j => Formula.var (input o (i,j))) leaf 0 1
    (fun _ => by simp [Formula.gates,Formula.degree]) (fun b => by
      unfold leaf
      split <;> simp [Formula.gates,Formula.degree])
  change (selector o i).gates + 4 ≤ 256 ∧ (selector o i).degree ≤ 7 at h
  omega

theorem bounds (o : Recognizer n) :
    (body o).gates ≤ 12*o.aig.decls.size+253*n+3 ∧
    (body o).degree ≤ 3*o.aig.decls.size+7*n+1 := by
  have a := AIGWitnessFormula.bounds o (input o) (wire o)
  have b := Formula.product_bounds (List.ofFn (selector o)) 252 7
    (List.forall_mem_ofFn_iff.mpr (selector_bounds o))
  simp only [List.length_ofFn] at b
  simp only [body,Formula.gates,Formula.degree]
  omega

theorem guess_count (o : Recognizer n) : Fintype.card (Guess o) = 6*n+o.aig.decls.size := by
  simp [Guess,InputBit,Wire,Nat.mul_comm]

noncomputable def specialize (o : Recognizer n) (b : Guess o → Bool) :
    Variable o → MvPolynomial (SlotVar n) ℚ := Sum.elim X (fun j => scalarBit (b j))

private noncomputable def frameValue (i : Fin n) (b : Fin 6 → Bool) : MvPolynomial (SlotVar n) ℚ :=
  match decode b with | none => 0 | some s => X (i,s)

private theorem eval_selector (o : Recognizer n) (x : InputBit n → Bool) (t : Wire o.aig → Bool) (i : Fin n) :
    (selector o i).eval C (specialize o (Sum.elim x t)) = frameValue i (block x i) := by
  unfold selector
  rw [Formula.eval_lookup _ _ _ _ _ (block x i) (fun _ => rfl)]
  unfold frameValue
  cases decode (block x i) <;> simp [Formula.eval,specialize]

private theorem contract (o : Recognizer n) :
    (∑ b : Guess o → Bool, (body o).eval C (specialize o b)) =
      ∑ x : InputBit n → Bool, scalarBit (AIG.denote x o) * ∏ i, frameValue i (block x i) := by
  classical
  rw [← (Equiv.sumArrowEquivProdArrow (InputBit n) (Wire o.aig) Bool).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  change (∑ t : Wire o.aig → Bool, (body o).eval C (specialize o (Sum.elim x t))) = _
  have atTrace (t : Wire o.aig → Bool) :=
    eval_indicator o (input o) (wire o) C (specialize o (Sum.elim x t)) x t (fun _ => rfl) (fun _ => rfl)
  simp only [body,Formula.eval,Formula.eval_product,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    atTrace,eval_selector]
  simp [ite_mul]

/-- The recognizer's behavior is required only on canonical, sorted slot encodings. -/
theorem sum_boolean (o : Recognizer n) (ws : List Window)
    (correct : ∀ s : Fin n → Name, AIG.denote (encode s) o = true ↔ feasible (fun i => some (s i)) ws) :
    (∑ b : Guess o → Bool, (body o).eval C (specialize o b)) = unrestricted n ws := by
  classical
  rw [contract,LaminarSlotPolynomial.visible_of_test n ws (fun s => AIG.denote (encode s) o) correct]
  let mass (x : InputBit n → Bool) := scalarBit (AIG.denote x o) * ∏ i, frameValue i (block x i)
  have recover (s : Fin n → Name) (i : Fin n) : decode (block (encode s) i) = some (s i) := decode_bits _
  have inj : Function.Injective (@encode n) := by
    intro a b h
    funext i
    exact Option.some.inj ((recover a i).symm.trans ((congrArg (fun x => decode (block x i)) h).trans (recover b i)))
  have off (x : InputBit n → Bool) (_ : x ∈ Finset.univ) (hx : x ∉ Finset.univ.image (@encode n)) :
      mass x = 0 := by
    have bad : ∃ i : Fin n, decode (block x i) = none := by
      by_contra! ok
      have allSome (i : Fin n) : ∃ s, decode (block x i) = some s := by
        cases h : decode (block x i) with
        | none => exact False.elim (ok i h)
        | some s => exact ⟨s,rfl⟩
      choose s hs using allSome
      apply hx
      refine Finset.mem_image.mpr ⟨s,Finset.mem_univ _,?_⟩
      funext ⟨i,j⟩
      exact congrFun (bits_decode _ _ (hs i)) j
    obtain ⟨i,h⟩ := bad
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [frameValue,h]))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (@encode n))) off,
    Finset.sum_image (fun _ _ _ _ h => inj h)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  cases h : AIG.denote (encode s) o <;> simp [mass,scalarBit,frameValue,recover,h]

theorem star_sum [DecidableEq V] (ss : List (Spoke V)) (o : Recognizer (3*(ss.map ends).length))
    (recognizes : ∀ s, AIG.denote (encode s) o =
      MixedStarSolver.test (fun j => some (if h : j<3*(ss.map ends).length then s ⟨j,h⟩ else ⟨(0,0),by decide⟩)) ss) :
    (∑ b : Guess o → Bool, (body o).eval C (specialize o b)) =
      unrestricted _ (compile threeSlot (ss.map ends)) := by
  apply sum_boolean
  intro s
  rw [recognizes]
  simpa only [dite_eq_left (Fin.isLt _)] using MixedStarSolver.complete
    (fun j => if h : j<3*(ss.map ends).length then s ⟨j,h⟩ else ⟨(0,0),by decide⟩) ss

end D5.S3.Geometry.AngularReadouts.SlotCircuitWitness
