import Std

namespace NativeWords

structure Q where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def mul (x y : Q) : Q :=
  ⟨x.a*y.a-x.b*y.b-x.c*y.c-x.d*y.d, x.a*y.b+x.b*y.a+x.c*y.d-x.d*y.c,
   x.a*y.c-x.b*y.d+x.c*y.a+x.d*y.b, x.a*y.d+x.b*y.c-x.c*y.b+x.d*y.a⟩

def dot (x y : Q) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d

def A : Q := ⟨1,-1,-1,-1⟩
def B : Q := ⟨1,-1,-1,1⟩
def C : Q := ⟨1,-1,1,-1⟩
def D : Q := ⟨1,1,-1,1⟩

def gate : Nat → Q × Q
  | 1 => (A,B)
  | 2 => (A,C)
  | 8 => (B,A)
  | 9 => (B,B)
  | 45 => (D,D)
  | _ => (⟨0,0,0,0⟩,A)

def raw (n : Nat) (x : Q) : Q :=
  let (l,r) := gate n
  mul (mul l x) ⟨r.a,-r.b,-r.c,-r.d⟩

def step (n : Nat) (x : Q) : Q :=
  let t := raw n x
  ⟨t.a/4,t.b/4,t.c/4,t.d/4⟩

def exactStep (n : Nat) (x : Q) : Bool :=
  let y := step n x
  decide (raw n x = ⟨4*y.a,4*y.b,4*y.c,4*y.d⟩)

structure Frame where
  a : Q
  b : Q
  c : Q
  d : Q

def start : Frame := ⟨⟨2,0,0,0⟩,⟨0,2,0,0⟩,⟨0,0,2,0⟩,⟨0,0,0,2⟩⟩

def cross (x y u v : Q) := dot x v + dot y u

-- Ten coefficients of four times the unnormalized overlap.
def form (x y : Frame) : List Int :=
  [dot x.a y.a, cross x.a x.b y.a y.b, cross x.a x.c y.a y.c,
   cross x.a x.d y.a y.d, dot x.b y.b, dot x.c y.c, dot x.d y.d,
   cross x.b x.c y.b y.c, cross x.b x.d y.b y.d, cross x.c x.d y.c y.d]

def walk (x : Frame) : List Nat → List (List Int)
  | [] => []
  | n::ns =>
    let y : Frame := ⟨step n x.a, step n x.b, step n x.c, step n x.d⟩
    if [x.a,x.b,x.c,x.d].all (exactStep n) then form x y :: walk y ns else []

def w0 := [2,8,2,8,9,1,1,45,1]
def w1 := [9,1,1,45,2,2,8,1,8]
def w2 := [45,2,9,8,1,1,8,2,1]

def plus : List Int := [4,0,0,0,0,0,0,4,-4,-4]
def minus : List Int := [4,0,0,0,0,0,0,-4,4,-4]

def outer (w : List Nat) := (walk start w).filter (fun f => f.head? == some 2)
def inner (w : List Nat) := (walk start w).filter (fun f => f.head? != some 2)
def total (w : List Nat) (i : Nat) := ((outer w).map (fun f => f[i]!)).sum

def summary (w : List Nat) :=
  ((outer w).length, inner w, total w 1, total w 2, total w 3)

set_option maxHeartbeats 2000000 in
theorem first_word : summary w0 = (7,[plus,minus],-28,4,-8) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem second_word : summary w1 = (7,[plus,minus],-12,-8,-4) := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem third_word : summary w2 = (7,[minus,plus],-4,8,12) := by decide +kernel

#print axioms first_word
#print axioms second_word
#print axioms third_word
end NativeWords
