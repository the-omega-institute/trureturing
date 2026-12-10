/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarSignedInterval
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarSignedInterval
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluate the order-one physical query on signed integer entries. Identify positive and negative answers at rational nodes and give an explicit indistinguishable pair when a reduced numerator and denominator fit the magnitude budget. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATNegativeDiagonalWitness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarSignedInterval
open Finset Polynomial
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open KleinOctantSATArrowBoardSum (weightedMatrix top)
open KleinOctantSATTwoClauseRookCurve (curve)
set_option autoImplicit false

def board (a : ℚ) : Matrix (Fin 1) (Fin 1) ℚ := Matrix.diagonal (fun _ => a)
noncomputable def answer (t a : ℚ) := fileValue (board a) t
@[simp] theorem permanent (a : ℚ) : (board a).permanent=a := by simp [board]

theorem query (t a : ℚ) : answer t a=1+t+(if a<0 then (-a)*t else a) := by
  have eq : board a=weightedMatrix (d:=0) (fun _ => a) (fun _ => 0) := by
    funext i j; fin_cases i; fin_cases j; simp [board,weightedMatrix]
  have calc' := KleinOctantSATWeightedArrowSamples.evaluate (d:=0) (fun _ => a) (fun _ => 0) rfl (fun _ => le_rfl) t
  change fileValue (board a) t=_
  simp only [fileValue,KleinOctantSATTwoClauseNonnegativeQueries.sample,Option.getD_some,eq]
  rw [calc']
  by_cases h : a<0 <;> simp [top,KleinOctantSATWeightedArrowSamples.omitted,SignedPermanentInterpolation.entry,h]

@[simp] theorem pos_query (t : ℚ) (i : ℕ) : answer t i=1+t+i := by simp [query]
@[simp] theorem neg_query (t : ℚ) (j : ℕ) : answer t (-(j:ℚ))=1+t+t*j := by
  cases j with
  | zero => simp [query]
  | succ j => have hn : -((j.succ:ℕ):ℚ)<0 := neg_lt_zero.mpr (by exact_mod_cast Nat.succ_pos j)
              rw [query,ite_eq_left hn,neg_neg,mul_comm]

def Reads (B : ℕ) (t : ℚ) (p q : ℚ[X]) :=
  ∀ z : ℤ,z.natAbs≤B → let y := answer t z
    q.eval y≠0 ∧ p.eval y/q.eval y=(z:ℚ)

def Separated (B : ℕ) (t : ℚ) : Prop := ∀ i j : Fin B,(i.val+1:ℚ)≠t*(j.val+1)

theorem fraction (B a d : ℕ) (ha : 0<a) (hd : 0<d) (cop : a.Coprime d) :
    Separated B ((a:ℚ)/d) ↔ B<a ∨ B<d := by
  have hd' : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
  constructor
  · intro sep
    by_contra! h
    let i : Fin B := ⟨a-1,by omega⟩
    let j : Fin B := ⟨d-1,by omega⟩
    apply sep i j
    have ea : i.val+1=a := by dsimp [i]; omega
    have ed : j.val+1=d := by dsimp [j]; omega
    rw [←Nat.cast_one (R:=ℚ),←Nat.cast_add,←Nat.cast_add,ea,ed,div_mul_cancel₀ _ hd']
  · intro big i j equal
    have cross : (i.val+1)*d=a*(j.val+1) := by
      have he : (i.val+1:ℚ)*d=a*(j.val+1) := by rw [equal]; field_simp
      exact_mod_cast he
    have ai : a ∣ i.val+1 := cop.dvd_of_dvd_mul_right (cross ▸ dvd_mul_right a (j.val+1))
    have dj : d ∣ j.val+1 := cop.symm.dvd_of_dvd_mul_left (cross ▸ dvd_mul_left d (i.val+1))
    have := Nat.le_of_dvd (Nat.succ_pos i.val) ai
    have := Nat.le_of_dvd (Nat.succ_pos j.val) dj
    omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarSignedInterval
