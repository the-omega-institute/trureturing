/- GID: D5/S3/Geometry/AngularReadouts/PackedQuotientCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PackedQuotientCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An unrolled Boolean shift-subtract divider computes the quotient and remainder together with an exact count of elementary Boolean gates. -/
import D5.S3.Geometry.AngularReadouts.PackedRayBitBounds
import Init.Data.BitVec.Bitblast

namespace D5.S3.Geometry.AngularReadouts.PackedQuotientCircuit
set_option autoImplicit false
variable {w : ℕ}

/-- NOT, AND, OR and XOR cost one. Constants, copying wires and fixed shifts are free. -/
private def gate (v : Bool) : StateM ℕ Bool := fun s => (v,s+1)

private def addBit (a b carry : Bool) : StateM ℕ (Bool × Bool) := do
  let u ← gate (a ^^ b)
  let v ← gate (a && b)
  let t ← gate (u && carry)
  let c ← gate (v || t)
  let d ← gate (u ^^ carry)
  return (c,d)

private theorem add_bit (a b c : Bool) (s : ℕ) :
    (addBit a b c).run s=(BitVec.adcb a b c,s+5) := by
  cases a <;> cases b <;> cases c <;> rfl

def addWord (a b : BitVec w) (s : ℕ) :=
  BitVec.iunfoldr (fun (i : Fin w) (state : Bool × ℕ) =>
    let (out,cost) := (addBit a[i.val] b[i.val] state.1).run state.2
    ((out.1,cost),out.2)) (false,s)

theorem add_word (a b : BitVec w) (s : ℕ) :
    addWord a b s=((BitVec.carry w a b false,s+5*w),a+b) := by
  let state (i : ℕ) := (BitVec.carry i a b false,s+5*i)
  apply BitVec.iunfoldr_replace state
  · simp [state]
  · intro i
    simpa [state,add_bit,BitVec.adcb,BitVec.carry_succ,Nat.mul_add,Nat.add_assoc] using
      congrArg (fun v : Bool => ((BitVec.carry (i.val+1) a b false,s+5*(i.val+1)),v))
        (BitVec.getElem_add_add_bool (x:=a) (y:=b) (c:=false) (i:=i.val) (i_lt:=i.isLt)).symm

private def subtractBit (a b carry : Bool) : StateM ℕ (Bool × Bool) := do
  let nb ← gate (!b)
  addBit a nb carry

private theorem subtract_bit (a b c : Bool) (s : ℕ) :
    (subtractBit a b c).run s=(BitVec.adcb a (!b) c,s+6) := by
  cases a <;> cases b <;> cases c <;> rfl

def subtractWord (a b : BitVec w) (s : ℕ) :=
  BitVec.iunfoldr (fun (i : Fin w) (state : Bool × ℕ) =>
    let (out,cost) := (subtractBit a[i.val] b[i.val] state.1).run state.2
    ((out.1,cost),out.2)) (true,s)

theorem subtract_word (a b : BitVec w) (s : ℕ) :
    subtractWord a b s=((b.ule a,s+6*w),a-b) := by
  let state (i : ℕ) := (BitVec.carry i a (~~~b) true,s+6*i)
  have e := BitVec.iunfoldr_replace (f:=fun (i : Fin w) (st : Bool × ℕ) =>
    let (out,cost) := (subtractBit a[i.val] b[i.val] st.1).run st.2
    ((out.1,cost),out.2)) state (a + ~~~b + (BitVec.ofBool true).setWidth w) (true,s)
    (by simp [state]) (by
      intro i
      simp only [state,subtract_bit,BitVec.adcb,BitVec.carry_succ,BitVec.getElem_add_add_bool,
        BitVec.getLsbD_eq_getElem i.isLt,BitVec.getElem_not,Nat.mul_add,Nat.mul_one,Nat.add_assoc])
  rw [BitVec.ule_eq_carry,BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add,← BitVec.add_assoc]
  have one : (BitVec.ofBool true).setWidth w=1#w := by apply BitVec.eq_of_toNat_eq; simp
  simpa only [subtractWord,state,one] using e

private def selectBit (t x y : Bool) : StateM ℕ Bool := do
  let d ← gate (x ^^ y)
  let m ← gate (t && d)
  gate (y ^^ m)

private theorem select_bit (t x y : Bool) (s : ℕ) :
    (selectBit t x y).run s=(if t then x else y,s+3) := by
  cases t <;> cases x <;> cases y <;> rfl

private def selectWord (t : Bool) (x y : BitVec w) (s : ℕ) :=
  BitVec.iunfoldr (fun (i : Fin w) z =>
    let (b,z') := (selectBit t x[i] y[i]).run z
    (z',b)) s

private theorem select_word (t : Bool) (x y : BitVec w) (s : ℕ) :
    selectWord t x y s=(s+3*w,if t then x else y) := by
  apply BitVec.iunfoldr_replace (fun i => s+3*i)
  · simp
  · intro i; cases t <;> simp [select_bit,Nat.mul_add,Nat.add_assoc]

/-- The two counters in DivModState index fixed wires at each unrolled layer. -/
def round (args : BitVec.DivModArgs w) (qr : BitVec.DivModState w) (s : ℕ) :=
  let shifted := qr.r.shiftConcat (args.n.getLsbD (qr.wn-1))
  let ((take,z),diff) := subtractWord shifted args.d s
  let (z',r) := selectWord take diff shifted z
  (({q := qr.q.shiftConcat take, r, wn := qr.wn-1, wr := qr.wr+1} : BitVec.DivModState w),z')

theorem round_spec (args : BitVec.DivModArgs w) (qr : BitVec.DivModState w) (s : ℕ) :
    round args qr s=(BitVec.divSubtractShift args qr,s+9*w) := by
  simp only [round,subtract_word,select_word]
  obtain ⟨n,d⟩ := args
  unfold BitVec.divSubtractShift
  dsimp only
  by_cases h : qr.r.shiftConcat (n.getLsbD (qr.wn-1)) < d
  · have z : d.ule (qr.r.shiftConcat (n.getLsbD (qr.wn-1)))=false := by
      rw [BitVec.ule,decide_eq_false_iff_not]; exact Nat.not_le_of_gt (BitVec.lt_def.mp h)
    simp [z,h,show s+6*w+3*w=s+9*w by omega]
  · have z : d.ule (qr.r.shiftConcat (n.getLsbD (qr.wn-1)))=true := by
      exact decide_eq_true (Nat.le_of_not_gt (fun t => h (BitVec.lt_def.mpr t)))
    simp [z,h,show s+6*w+3*w=s+9*w by omega]

private def layers (args : BitVec.DivModArgs w) : ℕ → BitVec.DivModState w → ℕ → BitVec.DivModState w × ℕ
  | 0,qr,s => (qr,s)
  | m+1,qr,s =>
    let (out,z) := round args qr s
    layers args m out z

private theorem layers_spec (args : BitVec.DivModArgs w) (m : ℕ) (qr : BitVec.DivModState w) (s : ℕ) :
    layers args m qr s=(BitVec.divRec m args qr,s+(9*w)*m) := by
  induction m generalizing qr s with
  | zero => simp [layers]
  | succ m ih => simp [layers,round_spec,ih,BitVec.divRec_succ,Nat.mul_succ]; omega

def divide (x d : BitVec w) :=
  let (out,gates) := layers ⟨x,d⟩ w (BitVec.DivModState.init w) 0
  (out.q,out.r,gates)

theorem divide_spec (x d : BitVec w) (positive : 0<d) :
    divide x d=(x/d,x%d,9*w^2) := by
  simp only [divide,layers_spec,Nat.zero_add,BitVec.udiv_eq_divRec positive,BitVec.umod_eq_divRec positive]
  congr 2; ring

end D5.S3.Geometry.AngularReadouts.PackedQuotientCircuit
