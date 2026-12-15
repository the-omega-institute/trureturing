import NativeSlotPairs
import Mathlib.Algebra.Quaternion
namespace NativeSlotSpectralGate
open NativeSlotPairs
noncomputable section

def gate (x y : ℝ) (a b : Bool) : Quaternion ℝ :=
  let i : Quaternion ℝ := ⟨0,1,0,0⟩
  let j : Quaternion ℝ := ⟨0,0,1,0⟩
  let q : Quaternion ℝ := ⟨x,y,0,0⟩
  let u := if a then j*q*(-j) else q
  if b then i*u else u

def dot (u v : Quaternion ℝ) :=
  u.re*v.re + u.imI*v.imI + u.imJ*v.imJ + u.imK*v.imK

def base (A B : History) (v : ℝ) (i j : Slot) :=
  if A j = B j then (if A i = B i then (1:ℝ) else v) else 0

set_option maxHeartbeats 1000000 in
theorem localPair (A B : History) (x y : ℝ) (h : x^2+y^2=1) (i j : Slot) :
    dot (gate x y (A i) (A j)) (gate x y (B i) (B j)) =
    base A B (x^2-y^2) i j + 2*x*y*(delta A B i)*(delta A B j) := by
  unfold base delta
  cases A i <;> cases B i <;> cases A j <;> cases B j <;>
    norm_num [gate,dot] <;> nlinarith

def outer (S : Finset Slot) (p : ℝ) :=
  ∑ N ∈ S.powerset, (-p)^N.card * (1-p)^(S.card-N.card)

theorem mean (S : Finset Slot) (p : ℝ) : outer S p = (1-2*p)^S.card := by
  unfold outer
  rw [show 1-2*p = -p+(1-p) by ring, ← Finset.prod_const,Finset.prod_add]
  simp
  apply Finset.sum_congr rfl
  intro N h
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp h)]

def rest (A B : History) (i j : Slot) := ((support A B).erase i).erase j

theorem mixed (A B : History) (i j : Slot) (lt : i < j) (p : ℝ) :
    outer (rest A B i j) p * (delta A B i : ℝ) * (delta A B j : ℝ) =
    (1-2*p)^((support A B).card-2) * (delta A B i : ℝ) * (delta A B j : ℝ) := by
  by_cases a : A i = B i
  · simp [delta,a]
  by_cases b : A j = B j
  · simp [delta,b]
  have u : i ∈ support A B := by simp [support,a]
  have v : j ∈ (support A B).erase i := by simp [support,b,lt.ne']
  rw [mean,rest,Finset.card_erase_of_mem v,Finset.card_erase_of_mem u,Nat.sub_sub]

def avg (f : Slot → Slot → ℝ) :=
  (∑ i, ∑ j, if i < j then f i j else 0)/15

def observed (A B : History) (x y p : ℝ) :=
  avg fun i j => outer (rest A B i j) p *
    dot (gate x y (A i) (A j)) (gate x y (B i) (B j))

def reference (A B : History) (p : ℝ) :=
  avg fun i j => outer (rest A B i j) p * base A B (1-2*p) i j

theorem derive (A B : History) (x y p : ℝ) (h : x^2+y^2=1) (hp : y^2 = p) :
    observed A B x y p = average A B (reference A B p) (-(x*y)) (1-2*p) := by
  unfold observed reference avg average cross
  have e : x^2-y^2 = 1-2*p := by linarith
  let c := 2*x*y*(1-2*p)^((support A B).card-2)
  have l (i j : Slot) : (if i < j then outer (rest A B i j) p *
      dot (gate x y (A i) (A j)) (gate x y (B i) (B j)) else 0) =
      (if i < j then outer (rest A B i j) p * base A B (1-2*p) i j else 0) +
      c * (if i < j then (delta A B i:ℝ)*delta A B j else 0) := by
    split
    next lt =>
      rw [localPair A B x y h,e]
      unfold c
      linear_combination 2*x*y * mixed A B i j lt p
    next => ring
  simp_rw [l, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold c
  ring

theorem restoreGate (A B : History) (x y p g z : ℝ) (h : x^2+y^2=1) (hp : y^2 = p)
    (hs : 0 < -(x*y)) (hz : 0 < z) (F : ℕ → ℝ) :
    let v := 1-2*p
    let m := 30*g*v^2/(-(x*y))
    let j := lag A B
    let d := (support A B).card
    NativeSlotQuadratic.adjusted z g F j/z*v^d - m*reference A B p +
      m*observed A B x y p - 2*g*d*v^d = F j/z*v^d := by
  rw [derive A B x y p h hp]
  exact restored A B (reference A B p) _ (1-2*p) g z hs hz F

#print axioms restoreGate
#print axioms derive
#print axioms mixed
#print axioms mean
#print axioms localPair
end
end NativeSlotSpectralGate
