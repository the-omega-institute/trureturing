/- GID: D5/S3/Geometry/AngularReadouts/AngularTileStar
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AngularTileStar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five readout tables meeting at one private angular address contract to the two local conservation equations. Normalized wire measures sum to one on each Boolean fiber. -/
import D5.S3.Geometry.AngularReadouts.ReadoutTable
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace D5.S3.Geometry.AngularReadouts.AngularTileStar
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.ReadoutTable
open Finset
set_option autoImplicit false
set_option maxRecDepth 65536

def bit (z : ℚ) : Bool := decide (z = r)

/-- Sum out a private endpoint of a fixed readout table to make a unary. -/
noncomputable def unary (m : ℚ → ℚ) (i : Address) : ℚ :=
  ∑ j : Address, ∏ a ∈ values, ∏ b ∈ values, rawCell a b (m a / 64) i j

theorem unary_eq (m : ℚ → ℚ) (i : Address) : unary m i = m (angle i) := by
  have replace (j : Address) :
      (∏ a ∈ values, ∏ b ∈ values, rawCell a b (m a / 64) i j) = m (angle i) / 64 :=
    rawTable_eq (fun a _ => m a / 64) i j
  simp only [unary,replace,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

def wireWeight (z : ℚ) : ℚ := if z = c then 1 else if z = r then 1/6 else 0

def wireMass (i : Address) : ℚ := wireWeight (angle i)

theorem wire_fiber (b : Bool) :
    (∑ i : Address, if bit (angle i) = b then wireMass i else 0) = 1 := by
  revert b
  decide +kernel

/-- Summing one independent native address per wire counts each logical
assignment once, also for interactions that depend on every wire at once. -/
theorem sum_wires {ι : Type*} [Fintype ι] [DecidableEq ι] (weight : (ι → Bool) → ℚ) :
    (∑ a : ι → Address, (∏ v, wireMass (a v)) * weight (fun v => bit (angle (a v)))) =
      ∑ b, weight b := by
  classical
  let split (b : ι → Bool) (v : ι) (i : Address) : ℚ :=
    if bit (angle i) = b v then wireMass i else 0
  have single (a : ι → Address) :
      (∑ b : ι → Bool, (∏ v, split b v (a v)) * weight b) =
        (∏ v, wireMass (a v)) * weight (fun v => bit (angle (a v))) := by
    simp only [split,Fintype.prod_ite_zero,← funext_iff,ite_mul,zero_mul]
    exact Fintype.sum_ite_eq (fun v => bit (angle (a v))) _
  simp_rw [← single]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul,← Fintype.prod_sum]
  simp [split,wire_fiber]

/-- Four equally sized pass-through classes and one singleton marked class. -/
private def state (z : ℚ) : Fin 5 :=
  if z = 10/17 then 0 else if z = 22/27 then 1 else if z = 14/11 then 2
  else if z = 33/17 then 3 else 4

private def tileWeight (z : ℚ) : ℚ :=
  if state z ≠ 4 then 1/3 else if z = 2 then 1 else 0

private def tileMass (i : Address) := tileWeight (angle i)

/-- Slots are left, top, right, bottom, mark, in that order. -/
private def signals : Fin 5 → Fin 5 → Bool :=
  ![![false,false,false,false,false], ![false,true,false,true,false],
    ![true,false,true,false,false], ![true,true,true,true,false], ![false,false,true,true,true]]

noncomputable def port (k : Fin 5) (tile wire : Address) : ℚ :=
  ∏ a ∈ values, ∏ b ∈ values,
    rawCell a b (if signals (state a) k = bit b then 1 else 0) tile wire

private theorem port_eq (k : Fin 5) (tile wire : Address) :
    port k tile wire = if signals (state (angle tile)) k = bit (angle wire) then 1 else 0 :=
  rawTable_eq _ _ _

noncomputable def star (w : Fin 5 → Address) : ℚ :=
  ∑ t : Address, unary tileWeight t * ∏ k, port k t (w k)

def Conserves (l t r b d : Bool) : Prop :=
  r.toNat = l.toNat + d.toNat ∧ b.toNat = t.toNat + d.toNat

instance (l t r b d : Bool) : Decidable (Conserves l t r b d) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem count_patterns (q : Fin 5 → Bool) :
    (∑ i : Address, if signals (state (angle i)) = q then tileMass i else 0) =
      if Conserves (q 0) (q 1) (q 2) (q 3) (q 4) then 1 else 0 := by
  have count (k : Fin 5) :
      (∑ i : Address, if state (angle i) = k then tileMass i else 0) = 1 := by
    revert k
    decide +kernel
  have select (i : Address) :
      (if signals (state (angle i)) = q then tileMass i else 0) =
        ∑ k : Fin 5, (if state (angle i) = k then tileMass i else 0) *
          (if signals k = q then 1 else 0) := by
    simp only [ite_mul,zero_mul,Fintype.sum_ite_eq]
    simp only [mul_ite,mul_one,mul_zero]
  simp_rw [select]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,count,one_mul]
  revert q
  decide +kernel

theorem star_eq (w : Fin 5 → Address) :
    star w = if Conserves (bit (angle (w 0))) (bit (angle (w 1))) (bit (angle (w 2)))
      (bit (angle (w 3))) (bit (angle (w 4))) then 1 else 0 := by
  unfold star
  simp only [unary_eq,port_eq,Fintype.prod_boole,← funext_iff,mul_ite,mul_one,mul_zero]
  exact count_patterns _

end D5.S3.Geometry.AngularReadouts.AngularTileStar
