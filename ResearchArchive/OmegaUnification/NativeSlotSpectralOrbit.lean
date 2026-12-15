import Mathlib.Data.Int.Basic
namespace NativeSlotSpectralOrbit
abbrev Pair := Int × Int

def add (a b : Pair) : Pair := (a.1+b.1,a.2+b.2)
def mul (a b : Pair) : Pair := (a.1*b.1+3*a.2*b.2,a.1*b.2+a.2*b.1)

def cos2 (n : Int) : Pair :=
  ([(2,0),(0,1),(1,0),(0,0),(-1,0),(0,-1),(-2,0),(0,-1),(-1,0),(0,0),(1,0),(0,1)] :
    List Pair)[(n%12).toNat]?.getD (0,0)

def mask (a b : Nat) (k : Int) :=
  List.replicate a (k+6) ++ List.replicate (5-a) k ++ [k+6*b]

def columns : List (List Int) :=
  [mask 2 1 0,mask 3 0 0,[3,3,3,8,8,2],[4,4,4,9,9,3]] ++
  ([(0,0),(1,0),(2,0),(0,1),(1,1)] : List (Nat × Nat)).flatMap fun ab =>
    (List.range 6).map fun k : Nat => mask ab.1 ab.2 (Int.ofNat k)

-- Coefficients of 30 times the transfer in the basis 1, sqrt(3).
def coeff : List Pair := [(30,0),(0,-30),(-4800,2880),(-4800,2880),
  (-8793,4229),(-10334,7106),(26706,-15486),(-43286,24462),(34074,-19232),(1810,-1184),
  (-19515,10525),(-27710,16310),(70500,-39000),(-110030,61300),(84780,-47680),(1990,-1470),
  (-11810,6890),(-18840,10060),(48660,-26400),(-73380,40820),(55220,-31460),(0,0),
  (-1961,159),(-1236,2292),(2994,-2550),(-1596,1182),(10442,-6078),(0,0),
  (-1275,-225),(1560,510),(600,-810),(0,0),(0,0),(0,0)]

def histories : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (histories n).flatMap fun d => [(-1)::d,0::d,1::d]

def orbit (p n : Nat) (z : Int) :=
  ((histories 5).filter fun d => d.count 1 == p && d.count (-1) == n).map fun d => d ++ [z]

def total (p n : Nat) (z : Int) : Pair :=
  ((columns.zip coeff).map fun kc =>
    mul kc.2 (((orbit p n z).map fun d => cos2 ((List.zipWith (· * ·) kc.1 d).sum)).foldl add (0,0))).foldl add (0,0)

set_option maxHeartbeats 8000000 in
theorem transfer : columns.length = 34 ∧ coeff.length = 34 ∧
    ∀ p ∈ List.range 6, ∀ n ∈ List.range (6-p), ∀ z ∈ ([-1,0,1] : List Int),
      total p n z = (0,0) := by decide +kernel

#print axioms transfer
end NativeSlotSpectralOrbit
