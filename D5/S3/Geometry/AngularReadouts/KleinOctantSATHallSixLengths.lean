/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallSixLengths
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallSixLengths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: If the Hall entries are polynomial readouts of the six lengths of one tetrahedron, polynomial entry degrees put the nonuniform rational family in VP. Its total degree and six-variable support give explicit bounds before restricting to realizable length tuples. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallThreshold
import D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricParameterVP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSixLengths
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles
open KleinOctantSATHallThreshold KleinOctantSATMetricParameterVP
variable {n : ℕ}

noncomputable def restricted (w : Cell n → P) : P := aeval w (polynomial (bank n n))

theorem degree (w : Cell n → P) (d : ℕ) (hd : ∀ c,(w c).totalDegree≤d) :
    (restricted w).totalDegree≤n*n*d := by
  simp only [restricted,polynomial,map_sub,map_one,map_sum,map_prod,aeval_X]
  apply (totalDegree_sub ..).trans
  apply max_le (by simp)
  apply (totalDegree_finsetSum ..).trans
  apply Finset.sup_le
  intro r _
  apply (totalDegree_finsetProd ..).trans
  have h (c : Cell n) : (1-w c).totalDegree≤d := (totalDegree_sub ..).trans (by simpa using hd c)
  have cap : (cells r).card≤n*n := by simpa [Cell] using (cells r).card_le_univ
  calc
    _ ≤ ∑ c ∈ cells r, d := sum_le_sum (fun c _ => h c)
    _ = _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right d cap

noncomputable def family (w : (n : ℕ) → Cell n → P) : Statement.Family ℚ where
  vars _ := Fin 6
  poly n := restricted (w n)

theorem member (w : (n : ℕ) → Cell n → P)
    (bounded : ∃ a : ℕ, ∀ n c, (w n c).totalDegree≤n^a+a) :
    family w ∈ Statement.VP ℚ := by
  obtain ⟨a,hd⟩ := bounded
  apply SharedSlotBoxVP.sparse_family
  · intro n
    exact (support_six _).trans (Nat.pow_le_pow_right (by omega) (by decide : 6≤36))
  · let b := a+1
    refine ⟨max (4*(b+5)) ((b+5)^4),fun n => ?_⟩
    let u := n^b+b+4
    have env := SharedSlotBoxVP.power_envelope 4 b n u le_rfl
    have le : n^a+a ≤ u := by
      by_cases z : n=0
      · subst n
        have h := Nat.pow_le_pow_left (by decide : 0≤1) a
        simp only [one_pow] at h
        dsimp only [u,b]; omega
      · have h := Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) (Nat.le_succ a)
        exact (Nat.add_le_add h (Nat.le_succ _)).trans (Nat.le_add_right ..)
    have base : n≤u := by
      by_cases z : n=0
      · omega
      · have h := Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) (show 1≤b by dsimp [b]; omega)
        rw [pow_one] at h
        exact h.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    have up := Nat.mul_le_mul (Nat.mul_le_mul base base) le
    have big : 5≤u := by dsimp [u,b]; omega
    have fit : 6+u*u*u≤u^4 := by obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le big; rw [hk]; ring_nf; omega
    change Fintype.card (Fin 6)+(restricted (w n)).totalDegree≤_
    rw [Fintype.card_fin]
    exact (Nat.add_le_add_left ((degree (w n) _ (hd n)).trans up) 6).trans (fit.trans env)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSixLengths
