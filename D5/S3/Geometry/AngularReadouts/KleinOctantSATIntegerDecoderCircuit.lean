/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATIntegerDecoderCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATIntegerDecoderCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Use a shared constant-free straight-line program with exact gate count, starting from one and the answer variable. Extend any decoder circuit by b doublings and four binary gates to compute its integer residual. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalLower

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegerDecoderCircuit
open Polynomial
set_option autoImplicit false

inductive Op where
  | add | sub | mul
  deriving DecidableEq, Repr

def Op.apply {R : Type*} [Ring R] : Op → R → R → R
  | .add,a,b => a+b
  | .sub,a,b => a-b
  | .mul,a,b => a*b

/-- Both outputs may use any earlier gate. The input wires 1 and X cost zero gates. -/
inductive Program : ℕ → Type where
  | start : Program 0
  | gate {s : ℕ} (p : Program s) (op : Op) (i j : Fin (s+2)) : Program (s+1)

def run {R : Type*} [Ring R] {s : ℕ} (p : Program s) (x : R) : Fin (s+2) → R :=
  match p with
  | .start => ![1,x]
  | .gate p op i j => let w := run p x; Fin.cons (op.apply (w i) (w j)) w

def Has {s : ℕ} (p : Program s) (f : ℤ[X]) : Prop := ∃ i,run p X i=f

theorem inputs {s : ℕ} (p : Program s) : Has p 1 ∧ Has p X := by
  induction p with
  | start => exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
  | gate p op i j ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    exact ⟨⟨u.succ,by simpa only [run,Fin.cons_succ] using hu⟩,
      ⟨v.succ,by simpa only [run,Fin.cons_succ] using hv⟩⟩

/-- Wires are indexed newest first. Old wire i moves up by d positions after d gates. -/
def older {s : ℕ} (d : ℕ) (i : Fin (s+2)) : Fin (s+d+2) := ⟨i.val+d,by omega⟩

private def powerWire {s : ℕ} (one : Fin (s+2)) : (b : ℕ) → Fin (s+b+2)
  | 0 => one
  | _+1 => 0

private def double {s : ℕ} (p : Program s) (one : Fin (s+2)) : (b : ℕ) → Program (s+b)
  | 0 => p
  | b+1 => .gate (double p one b) .add (powerWire one b) (powerWire one b)

private theorem double_old {s : ℕ} (p : Program s) (one i : Fin (s+2)) (b : ℕ) :
    run (double p one b) (X : ℤ[X]) (older b i)=run p X i := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change run (.gate (double p one b) .add _ _) X (older b i).succ=_
    exact ih

private theorem double_value {s : ℕ} (p : Program s) (one : Fin (s+2)) (h : run p (X : ℤ[X]) one=1) (b : ℕ) :
    run (double p one b) X (powerWire one b)=C ((2:ℤ)^b) := by
  induction b with
  | zero => simpa [double,powerWire] using h
  | succ b ih =>
    change run (double p one b) X (powerWire one b)+run (double p one b) X (powerWire one b)=_
    rw [ih,pow_succ,mul_two,map_add]

/-- Shared wire references survive each appended operation. -/
def Preserves {s t : ℕ} (A : Program s) (T : Program t) := ∀ f,Has A f → Has T f

theorem append {s : ℕ} (A : Program s) (op : Op) {a b : ℤ[X]} (ha : Has A a) (hb : Has A b) :
    ∃ T : Program (s+1),Preserves A T ∧ Has T (op.apply a b) := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  exact ⟨.gate A op i j,fun _ ⟨v,hv⟩ => ⟨v.succ,by simpa only [run,Fin.cons_succ] using hv⟩,⟨0,rfl⟩⟩

theorem power {s : ℕ} (A : Program s) (b : ℕ) :
    ∃ T : Program (s+b),Preserves A T ∧ Has T (C ((2:ℤ)^b)) := by
  obtain ⟨one,h1⟩ := (inputs A).1
  exact ⟨double A one b,fun _ ⟨i,hi⟩ => ⟨older b i,(double_old A one i b).trans hi⟩,
    powerWire one b,double_value A one h1 b⟩

noncomputable def residual (b : ℕ) (p q : ℤ[X]) := p-((X-1)-C ((2:ℤ)^b))*q

/-- Continue the same circuit. Wire zero of the result holds the residual. -/
def emit {s : ℕ} (A : Program s) (b : ℕ) (one var num den : Fin (s+2)) : Program (s+b+4) :=
  let T := double A one b
  let U := T.gate .sub (older b var) (older b one)
  let V := U.gate .sub 0 (powerWire one b).succ
  let W := V.gate .mul 0 (older b den).succ.succ
  W.gate .sub (older b num).succ.succ.succ 0

theorem emit_value {s : ℕ} (A : Program s) (b : ℕ) (one var num den : Fin (s+2))
    (h1 : run A (X : ℤ[X]) one=1) (hx : run A (X : ℤ[X]) var=X) :
    run (emit A b one var num den) X 0=residual b (run A X num) (run A X den) := by
  simp only [emit,run,Fin.cons_zero,Fin.cons_succ,Op.apply,double_old,double_value A one h1,h1,hx,residual]

theorem extend {s : ℕ} (A : Program s) (b : ℕ) {p q : ℤ[X]} (hp : Has A p) (hq : Has A q) :
    ∃ T : Program (s+b+4),Has T (residual b p q) := by
  obtain ⟨⟨one,h1⟩,⟨var,hx⟩⟩ := inputs A
  obtain ⟨num,rfl⟩ := hp
  obtain ⟨den,rfl⟩ := hq
  exact ⟨emit A b one var num den,0,emit_value A b one var num den h1 hx⟩

theorem degree_le {s : ℕ} (p : Program s) (i : Fin (s+2)) :
    (run p (X : ℤ[X]) i).natDegree≤2^s := by
  induction p with
  | start => fin_cases i <;> simp [run]
  | @gate s p op u v ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [run,Fin.cons_zero]
      have a := ih u
      have b := ih v
      cases op with
      | add => exact (natDegree_add_le _ _).trans (by rw [pow_succ]; omega)
      | sub => exact (natDegree_sub_le _ _).trans (by rw [pow_succ]; omega)
      | mul => exact natDegree_mul_le.trans (by rw [pow_succ]; omega)
    · simp only [run,Fin.cons_succ]; exact (ih j).trans (by rw [pow_succ]; omega)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATIntegerDecoderCircuit
