/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGridPrecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGridPrecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At known denominator D, error strictly below half a grid step in every coordinate uniquely identifies an array. Closed half-step balls overlap on two feasible blocks separated by the one-third reader threshold. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantGridReadback
import D5.S3.Geometry.AngularReadouts.KleinOctantMaskChain

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGridPrecision
set_option autoImplicit false

open KleinOctantGridReadback KleinOctantMaskReader KleinOctantMaskChain KleinOctantFoldedChain
open KleinOctantThirdsLink KleinOctantEndpointLifts KleinOctantSynchronousRows
variable {m D : ℕ}
theorem unique_below (hd : 0<D) (a b : Grids m D) (v : KleinOctantGridReadback.Array m)
    (ha : ∀ i j, |a.val i j-v i j|<1/(2*(D:ℚ)))
    (hb : ∀ i j, |b.val i j-v i j|<1/(2*(D:ℚ))) : a=b := by
  apply Subtype.ext
  funext i j
  obtain ⟨t,_,ht⟩ := integer_value a.property (physical i j)
  obtain ⟨u,_,hu⟩ := integer_value b.property (physical i j)
  change (t:ℚ)=D*a.val i j at ht
  change (u:ℚ)=D*b.val i j at hu
  have pos : (0:ℚ)<D := by exact_mod_cast hd
  have small := (abs_sub_le (a.val i j) (v i j) (b.val i j)).trans_lt (add_lt_add (ha i j)
    (by simpa [abs_sub_comm] using hb i j : |v i j-b.val i j|<1/(2*(D:ℚ))))
  have eq : (1:ℚ)/(2*D)+1/(2*D)=1/D := by field_simp; ring
  rw [eq,lt_div_iff₀ pos] at small
  have diff : |(t:ℚ)-u|<1 := by rw [ht,hu,←mul_sub,abs_mul,abs_of_pos pos,mul_comm]; exact small
  have int : |(t:ℤ)-u|<1 := by exact_mod_cast diff
  have same := sub_eq_zero.mp (Int.abs_lt_one_iff.mp int)
  have sameQ : (t:ℚ)=u := by exact_mod_cast same
  exact mul_left_cancel₀ pos.ne' (ht.symm.trans (sameQ.trans hu))

private def exampleBlock (p y : ℕ) : Chain 0 := fun _ => block p 5 y 0 0
private theorem feasible {p : ℕ} (hp : 20<p) {y : ℕ} (hy : y<5) :
    fits (exampleBlock p y) ∧ onGrid (3*p) (exampleBlock p y) := by
  have h := realize (m:=0) (p:=p) (w:=5) (fun _ => y) (fun _ => 0)
    (fun i => by fin_cases i; exact hp) (fun i => by fin_cases i; exact hy)
  unfold exampleBlock; simpa [offset,Fin.eq_zero,iter] using h

theorem ambiguous_half {p : ℕ} (hp : 20<p) :
    ∃ (a b : Grids 0 (3*p)) (v : KleinOctantGridReadback.Array 0),
      a.val 0 (coord 3 0)<1/3 ∧ b.val 0 (coord 3 0)=1/3 ∧
      (∀ i j, |a.val i j-v i j|≤1/(2*(3*(p:ℚ)))) ∧
      (∀ i j, |b.val i j-v i j|≤1/(2*(3*(p:ℚ)))) := by
  let g (y : ℕ) (hy : y<5) : Grids 0 (3*p) :=
    ⟨fun i j => (exampleBlock p y i j).1,exampleBlock p y,(feasible hp hy).1,(feasible hp hy).2,fun _ _ => rfl⟩
  let a := g 1 (by decide)
  let b := g 0 (by decide)
  let v (i : Fin 1) (j : Fin 107) := (a.val i j+b.val i j)/2
  have pos : (0:ℚ)<3*p := by
    have hp' : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    positivity
  have distance (i j) : |a.val i j-b.val i j|≤1/(3*(p:ℚ)) := by
    change |(data p 5 1 0 j:ℚ)/(3*p)-(data p 5 0 0 j:ℚ)/(3*p)|≤_
    rw [←sub_div,abs_div,abs_of_pos pos,div_le_div_iff_of_pos_right pos]
    exact_mod_cast unit_step (p:ℤ) 5 j
  have red (y : ℕ) (hy : y<5) : (g y hy).val 0 (coord 3 0)=((p:ℚ)-y)/(3*p) := by
    have e : data p 5 y 0 (coord 3 0)=(p:ℤ)+0-y := readout _ _ _ _ 3
    change ((data p 5 y 0 (coord 3 0):ℤ):ℚ)/_=_
    rw [e]; push_cast; ring
  refine ⟨a,b,v,?_,?_,?_,?_⟩
  · change (g 1 (by decide)).val 0 (coord 3 0)<_
    rw [red 1 (by decide),div_lt_iff₀ pos]; push_cast; linarith
  · change (g 0 (by decide)).val 0 (coord 3 0)=_
    rw [red 0 (by decide),div_eq_iff pos.ne']; push_cast; ring
  · intro i j
    have eq : a.val i j-v i j=(a.val i j-b.val i j)/2 := by unfold v; ring
    rw [eq,abs_div,abs_of_pos (by norm_num : (0:ℚ)<2)]
    calc _ ≤ (1/(3*(p:ℚ)))/2 := by gcongr; exact distance i j
         _ = _ := by ring
  · intro i j
    have eq : b.val i j-v i j= -((a.val i j-b.val i j)/2) := by unfold v; ring
    rw [eq,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℚ)<2)]
    calc _ ≤ (1/(3*(p:ℚ)))/2 := by gcongr; exact distance i j
         _ = _ := by ring


end D5.S3.Geometry.AngularReadouts.KleinOctantGridPrecision
