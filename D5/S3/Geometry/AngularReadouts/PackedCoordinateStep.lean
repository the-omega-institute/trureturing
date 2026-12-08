/- GID: D5/S3/Geometry/AngularReadouts/PackedCoordinateStep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PackedCoordinateStep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-width ripple arithmetic selects a corner, a central step, a positive diagonal or a rejection and returns all coordinates needed by the selected inverse. -/
import D5.S3.Geometry.AngularReadouts.PackedQuotientCircuit

namespace D5.S3.Geometry.AngularReadouts.PackedCoordinateStep
open BlueprintRayAddress ProjectiveRayTerminal PackedQuotientCircuit
set_option autoImplicit false

inductive Move where
  | reject
  | diagonal
  | child (digit : Fin 4) (ray : Ray)
  deriving DecidableEq, Repr

def reference (p : Ray) : Move :=
  if balanced p then .diagonal else
    match peel p with
    | none => .reject
    | some (d,r) => .child d r

/-- Return the no-borrow flag and the natural difference. Only the selected data path is evaluated. -/
def sub (w a b : ℕ) : StateM ℕ (Bool × ℕ) := fun s =>
  let ((ge,z),diff) := subtractWord (BitVec.ofNat w a) (BitVec.ofNat w b) s
  ((ge,if ge then diff.toNat else 0),z)

def plus (w a b : ℕ) : StateM ℕ ℕ := fun s =>
  let ((_,z),out) := addWord (BitVec.ofNat w a) (BitVec.ofNat w b) s
  (out.toNat,z)

theorem sub_spec (w a b s : ℕ) (ha : a < 2^w) (hb : b < 2^w) :
    (sub w a b).run s = ((decide (b≤a),a-b),s+6*w) := by
  have ofa := Nat.mod_eq_of_lt ha
  have ofb := Nat.mod_eq_of_lt hb
  simp only [sub,StateT.run,subtract_word,BitVec.ule,BitVec.toNat_ofNat,ofa,ofb]
  by_cases le : b ≤ a
  · have h : BitVec.ofNat w b ≤ BitVec.ofNat w a := by
      simpa only [BitVec.le_def,BitVec.toNat_ofNat,ofa,ofb] using le
    simp [le,BitVec.toNat_sub_of_le h,BitVec.toNat_ofNat,ofa,ofb]
  · simp [le,Nat.sub_eq_zero_of_le (by omega : a≤b)]

theorem plus_spec (w a b s : ℕ) (h : a+b < 2^w) :
    (plus w a b).run s = (a+b,s+5*w) := by
  simp [plus,StateT.run,add_word,BitVec.toNat_ofNat,BitVec.toNat_add,Nat.mod_eq_of_lt h]

private structure Axis where
  outside : Bool
  inside : Bool
  outward : ℕ
  inward : ℕ

private def axis (w a b c : ℕ) : StateM ℕ Axis := do
  let sum ← plus w b c
  let (ge,outer) ← sub w a sum
  let (le,inner) ← sub w sum a
  return ⟨!le,!ge,outer,inner⟩

private theorem axis_spec (w a b c s : ℕ) (h : a+b+c < 2^w) :
    (axis w a b c).run s =
      (⟨decide (b+c<a),decide (a<b+c),a-(b+c),b+c-a⟩,s+17*w) := by
  have sum := plus_spec w b c s (by omega)
  have outer := sub_spec w a (b+c) (s+5*w) (by omega) (by omega)
  have inner := sub_spec w (b+c) a (s+5*w+6*w) (by omega) (by omega)
  simp only [axis,StateT.run,Bind.bind,StateT.bind,Pure.pure,StateT.pure] at sum outer inner ⊢
  simp [sum,outer,inner,← decide_not,show s+5*w+6*w+6*w=s+17*w by omega]

/-- The three cycle comparisons recognize equality without taking a maximum or a minimum. -/
def classify (w : ℕ) (p : Ray) : StateM ℕ Move := do
  let (x,y,z) := p
  let zx ← sub w 0 x
  let zy ← sub w 0 y
  let zz ← sub w 0 z
  let xy ← sub w y x
  let yz ← sub w z y
  let zx' ← sub w x z
  let a ← axis w x y z
  let b ← axis w y z x
  let c ← axis w z x y
  if zx.1 || zy.1 || zz.1 then return .reject
  if xy.1 && yz.1 && zx'.1 then return .diagonal
  if a.outside then return .child 1 (a.outward,y,z)
  if b.outside then return .child 2 (b.outward,z,x)
  if c.outside then return .child 3 (c.outward,x,y)
  if a.inside && b.inside && c.inside then return .child 0 (c.inward,a.inward,b.inward)
  return .reject

/-- The count covers the ripple adders and subtractors before routing by their flags. -/
theorem classify_spec (w : ℕ) (p : Ray) (s : ℕ) (bound : mass p < 2^w) :
    (classify w p).run s = (reference p,s+87*w) := by
  obtain ⟨x,y,z⟩ := p
  change x+y+z < _ at bound
  have hx : x < 2^w := by omega
  have hy : y < 2^w := by omega
  have hz : z < 2^w := by omega
  have zero : 0 < 2^w := by positivity
  have subs (a b j : ℕ) (ha : a < 2^w) (hb : b < 2^w) := sub_spec w a b j ha hb
  simp only [StateT.run] at subs
  have axes (a b c j : ℕ) (ha : a+b+c < 2^w) := axis_spec w a b c j ha
  simp only [StateT.run] at axes
  simp only [classify,StateT.run,Bind.bind,StateT.bind,Pure.pure,
    subs 0 x _ zero hx,subs 0 y _ zero hy,subs 0 z _ zero hz,subs y x _ hy hx,
    subs z y _ hz hy,subs x z _ hx hz,axes x y z _ bound,
    axes y z x _ (by omega),axes z x y _ (by omega),Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Nat.le_zero,reference,balanced,peel]
  have cost : s+6*w+6*w+6*w+6*w+6*w+6*w+17*w+17*w+17*w=s+87*w := by omega
  rw [cost]
  simp only [or_assoc,and_assoc]
  by_cases bad : x=0 ∨ y=0 ∨ z=0
  · have off : ¬(0<x ∧ x=y ∧ y=z) := by omega
    simp only [bad,off,ite_true,ite_false]; rfl
  · by_cases diag : 0<x ∧ x=y ∧ y=z
    · obtain ⟨pos,rfl,rfl⟩ := diag
      simp [pos,pos.ne']; rfl
    · have cycle : ¬(x≤y ∧ y≤z ∧ z≤x) := by omega
      simp only [bad,diag,cycle,ite_false]
      split_ifs <;> rfl

end D5.S3.Geometry.AngularReadouts.PackedCoordinateStep
