/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATRationalDecoderCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATRationalDecoderCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simulate a shared rational-literal arithmetic DAG by a single integer circuit, with separate bounds for arithmetic operations and literal payload bits. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBinaryRationalLiteral
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalGateClearing

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalDecoderCircuit
open Polynomial
open KleinOctantSATIntegerDecoderCircuit (Program Op)
open KleinOctantSATRationalGateClearing (Represents carry)
set_option autoImplicit false

/-- The index counts additional wires, including each literal definition. -/
inductive Circuit : ℕ → Type where
  | start : Circuit 0
  | literal {n : ℕ} (A : Circuit n) (a : ℚ) : Circuit (n+1)
  | gate {n : ℕ} (A : Circuit n) (op : Op) (i j : Fin (n+2)) : Circuit (n+1)

noncomputable def value {n : ℕ} (A : Circuit n) : Fin (n+2) → ℚ[X] :=
  match A with
  | .start => ![1,X]
  | .literal A a => Fin.cons (C a) (value A)
  | .gate A op i j => Fin.cons (op.apply (value A i) (value A j)) (value A)

def ops {n : ℕ} : Circuit n → ℕ
  | .start => 0
  | .literal A _ => ops A
  | .gate A _ _ _ => ops A+1

def payload {n : ℕ} : Circuit n → ℕ
  | .start => 0
  | .literal A a => payload A+KleinOctantSATBinaryRationalLiteral.bits a
  | .gate A _ _ _ => payload A

theorem simulate {n : ℕ} (A : Circuit n) :
    ∃ (u : ℕ) (T : Program u), u≤4*ops A+2*payload A ∧ ∀ i,Represents T (value A i) := by
  induction A with
  | start =>
    refine ⟨0,.start,by decide,?_⟩
    have startInputs := KleinOctantSATIntegerDecoderCircuit.inputs Program.start
    intro i
    fin_cases i
    · exact ⟨1,1,by decide,startInputs.1,by simpa using startInputs.1,by simp [value,KleinOctantSATScalarIntegerRoots.liftQ]⟩
    · exact ⟨X,1,by decide,startInputs.2,by simpa using startInputs.1,by simp [value,KleinOctantSATScalarIntegerRoots.liftQ]⟩
  | literal A a ih =>
    obtain ⟨u,T,bound,wires⟩ := ih
    obtain ⟨v,U,cost,keep,num,den⟩ := KleinOctantSATBinaryRationalLiteral.literal T a
    refine ⟨v,U,by simp only [ops,payload]; omega,fun i => Fin.cases ?_ (fun j => carry keep (wires j)) i⟩
    refine ⟨_,_,a.den_pos,num,den,?_⟩
    change KleinOctantSATScalarIntegerRoots.liftQ (C a.num)=C a*C (a.den:ℚ)
    have e := (div_eq_iff (by exact_mod_cast a.den_ne_zero : (a.den:ℚ)≠0)).mp a.num_div_den
    rw [←map_mul]
    exact (Polynomial.map_C (Int.castRingHom ℚ)).trans (congrArg (C : ℚ → ℚ[X]) e)
  | gate A op i j ih =>
    obtain ⟨u,T,bound,wires⟩ := ih
    obtain ⟨v,U,cost,keep,newWire⟩ := KleinOctantSATRationalGateClearing.ringGate T op (wires i) (wires j)
    exact ⟨v,U,by simp only [ops,payload]; omega,fun a => Fin.cases newWire (fun k => carry keep (wires k)) a⟩

/-- Count multiplication gates along the longest path to the selected wire. -/
def depth {n : ℕ} (A : Circuit n) : Fin (n+2) → ℕ :=
  match A with
  | .start => fun _ => 0
  | .literal A _ => Fin.cons 0 (depth A)
  | .gate A op i j =>
    let k := max (depth A i) (depth A j)
    Fin.cons (if op = .mul then k+1 else k) (depth A)

theorem degree {n : ℕ} (A : Circuit n) (i : Fin (n+2)) : (value A i).natDegree≤2^(depth A i) := by
  induction A with
  | start => fin_cases i <;> simp [value,depth]
  | literal A a ih => exact Fin.cases (by simp [value,depth]) (fun j => ih j) i
  | gate A op u v ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    let k := max (depth A u) (depth A v)
    have a : (value A u).natDegree≤2^k := (ih u).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have b : (value A v).natDegree≤2^k := (ih v).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    cases op with
    | add => exact (natDegree_add_le _ _).trans (max_le a b)
    | sub => exact (natDegree_sub_le _ _).trans (max_le a b)
    | mul =>
      change ((value A u)*(value A v)).natDegree≤2^(k+1)
      exact natDegree_mul_le.trans (by rw [pow_succ]; omega)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATRationalDecoderCircuit
