/- GID: D5/S3/Geometry/AngularReadouts/ReadoutTable
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ReadoutTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single hidden native address and bilinear interpolation factors adjust one readout-class entry, with exact normalization for the six reference addresses. -/
import D5.S3.Geometry.AngularReadouts.RawBilinearPort
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Card

namespace D5.S3.Geometry.AngularReadouts.ReadoutTable
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open Finset
set_option autoImplicit false
set_option maxRecDepth 65536

def values : Finset ℚ := univ.image angle
def c := angle 63
def r := angle 1

theorem native_counts : c ≠ r ∧ values.card = 15 ∧
    (univ.filter (fun i : Address => angle i = c)).card = 1 ∧
    (univ.filter (fun i : Address => angle i = r)).card = 6 := by decide +kernel

private theorem mem_values (i : Address) : angle i ∈ values :=
  mem_image_of_mem _ (mem_univ _)

private def mix (z : ℚ) : ℚ := (z-c)/(r-c)
private theorem mix_c : mix c = 0 := by simp [mix]
private theorem mix_r : mix r = 1 := by simp [mix,sub_ne_zero.mpr (Ne.symm native_counts.1)]

/-- Each factor interpolates between a constant and a normalized linear form. -/
def gate (a x z : ℚ) : ℚ :=
  ∏ s ∈ values.erase a, ((1-mix z)+mix z*((x-s)/(a-s)))

private theorem gate_c (a x : ℚ) : gate a x c = 1 := by simp [gate,mix_c]
private theorem gate_r (a x : ℚ) (hx : x ∈ values) :
    gate a x r = if x = a then 1 else 0 := by
  simp only [gate,mix_r,sub_self,zero_add,one_mul]
  by_cases e : x = a
  · subst x
    simp only [ite_true]
    apply Finset.prod_eq_one
    intro s hs
    exact div_self (sub_ne_zero.mpr (Ne.symm (mem_erase.mp hs).1))
  · simp only [e,ite_false]
    exact Finset.prod_eq_zero (mem_erase.mpr ⟨e,hx⟩) (by simp)

private def others := (values.erase c).erase r
private def vanish (z : ℚ) : ℚ := ∏ s ∈ others, (z-s)
private theorem vanish_c : vanish c ≠ 0 := Finset.prod_ne_zero_iff.mpr
  (fun _ hs => sub_ne_zero.mpr (Ne.symm (mem_erase.mp (mem_erase.mp hs).2).1))
private theorem vanish_r : vanish r ≠ 0 := Finset.prod_ne_zero_iff.mpr
  (fun _ hs => sub_ne_zero.mpr (Ne.symm (mem_erase.mp hs).1))

/-- One polynomial split into linear factors and a final affine factor.
Its total mass on the center and reference classes is 1 and h-1. -/
def control (h z : ℚ) : ℚ := vanish z *
  ((1-mix z)/vanish c + mix z*((h-1)/(6*vanish r)))

private theorem control_values (h : ℚ) (i : Address) : control h (angle i) =
    if angle i = c then 1 else if angle i = r then (h-1)/6 else 0 := by
  by_cases hc : angle i = c
  · simp [hc,control,mix_c,vanish_c]
  · by_cases hr : angle i = r
    · simp only [hr,Ne.symm native_counts.1,ite_true,ite_false,control,mix_r,sub_self,zero_div,zero_add,one_mul]
      field_simp [vanish_r]
    · have hz : vanish (angle i) = 0 := Finset.prod_eq_zero
          (mem_erase.mpr ⟨hr,mem_erase.mpr ⟨hc,mem_values i⟩⟩) (by simp)
      simp [hc,hr,control,hz]

/-- Two visible addresses share one summed hidden address. -/
def cell (a b h : ℚ) (i j : Address) : ℚ :=
  ∑ u : Address, gate a (angle i) (angle u) * gate b (angle j) (angle u) * control h (angle u)

theorem cell_eq (a b h : ℚ) (i j : Address) :
    cell a b h i j = if angle i = a ∧ angle j = b then h else 1 := by
  let t := (if angle i = a then (1:ℚ) else 0)*(if angle j = b then (1:ℚ) else 0)*((h-1)/6)
  have oneTerm (u : Address) :
      gate a (angle i) (angle u) * gate b (angle j) (angle u) * control h (angle u) =
        (if angle u = c then 1 else 0) + (if angle u = r then t else 0) := by
    rw [control_values]
    by_cases hc : angle u = c
    · simp [hc,native_counts.1,gate_c]
    · by_cases hr : angle u = r
      · simp [hr,Ne.symm native_counts.1,gate_r,mem_values,t]
      · simp [hc,hr]
  simp only [cell,oneTerm,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,
    nsmul_eq_mul,native_counts.2.2.1,native_counts.2.2.2]
  by_cases hi : angle i = a
  · by_cases hj : angle j = b
    · simp [hi,hj,t]
      ring
    · simp [hi,hj,t]
  · simp [hi,t]

/-- All factors use one analytic form; only the selected pair has multiplier M a b. -/
theorem table_eq (M : ℚ → ℚ → ℚ) (i j : Address) :
    (∏ a ∈ values, ∏ b ∈ values, cell a b (M a b) i j) = M (angle i) (angle j) := by
  have row (a : ℚ) : (∏ b ∈ values, cell a b (M a b) i j) =
      if angle i = a then M a (angle j) else 1 := by
    by_cases e : angle i = a <;> simp [cell_eq,e,mem_values]
  simp [row,mem_values]

open D5.S3.Geometry.AngularReadouts.RawBilinearPort (line line_eq)
open D5.S3.Geometry.AngularReadouts

/-- The corner differences give coefficients in the basis (1,x) × (1,z). -/
private def coefficients (f : ℚ → ℚ → ℚ) : EvenAngularWords.Mat :=
  !![f 0 0, f 0 1 - f 0 0; f 1 0 - f 0 0, f 1 1 - f 1 0 - f 0 1 + f 0 0]

private def factor (a s x z : ℚ) := (1-mix z)+mix z*((x-s)/(a-s))

private noncomputable def rawGate (a : ℚ) (i u : Address) : ℚ :=
  ∏ s ∈ values.erase a, RawBilinearPort.port (coefficients (factor a s)) i u

private theorem rawGate_eq (a : ℚ) (i u : Address) : rawGate a i u = gate a (angle i) (angle u) := by
  unfold rawGate gate
  apply Finset.prod_congr rfl
  intro s _
  rw [RawBilinearPort.port_eq]
  simp [RawBilinearPort.value,coefficients,AffinePortGluing.form,factor,mix,div_eq_mul_inv]
  ring

private def affineControl (h z : ℚ) := (1-mix z)/vanish c + mix z*((h-1)/(6*vanish r))

private noncomputable def rawControl (h : ℚ) (i : Address) : ℚ :=
  (∏ s ∈ others, line (-s) 1 i) * line (affineControl h 0) (affineControl h 1-affineControl h 0) i

private theorem rawControl_eq (h : ℚ) (i : Address) : rawControl h i = control h (angle i) := by
  unfold rawControl control vanish
  simp only [line_eq,one_mul]
  congr 1
  · apply Finset.prod_congr rfl
    intro s _
    ring
  · simp [affineControl,mix,div_eq_mul_inv,vanish]
    ring

/-- Every factor in this conditional sum is a finite product and contraction
of original rational angular edges. Each occurrence uses fresh internal sites. -/
noncomputable def rawCell (a b h : ℚ) (i j : Address) : ℚ :=
  ∑ u : Address, rawGate a i u * rawGate b j u * rawControl h u

theorem rawCell_eq (a b h : ℚ) (i j : Address) : rawCell a b h i j = cell a b h i j := by
  simp only [rawCell,cell,rawGate_eq,rawControl_eq]

theorem rawTable_eq (M : ℚ → ℚ → ℚ) (i j : Address) :
    (∏ a ∈ values, ∏ b ∈ values, rawCell a b (M a b) i j) = M (angle i) (angle j) := by
  simp only [rawCell_eq,table_eq]

end D5.S3.Geometry.AngularReadouts.ReadoutTable
