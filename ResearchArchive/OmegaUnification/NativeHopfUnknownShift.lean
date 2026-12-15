import NativeHopfConfusion
namespace NativeHopfUnknownShift
open NativeHopfGapNoise NativeHopfLocalGap NativeHopfConfusion NativeHopfGapArc
open NativeHopfOrbit NativeWords
noncomputable section

def collision (m j : ℕ) (x ε : ℝ) :=
  ∃ e r u v s t : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ |s| ≤ ε ∧ |t| ≤ ε ∧
    noisy m j x e u v = noisy m j 0 r s t

theorem threshold (m j : ℕ) (hj : 0 < j) (x ε : ℝ) (hx : |j*x| ≤ 128) :
    collision m j x ε ↔ |j*x| ≤ 2*((2*m+j:ℝ)*ε) := by
  constructor
  · rintro ⟨e,r,u,v,s,t,hu,hv,hs,ht,h⟩
    have eq := congrArg (strip m j) h
    rw [NativeHopfGapNoise.pair,NativeHopfGapNoise.pair,mul_zero,zero_add] at eq
    have b (w : ℝ) : circular w ≤ |w| := by simpa using upper w 0
    have q := (meet (j*x) 0 ((2*m+j:ℝ)*ε)).mp (by
      refine ⟨j*x+err m j u v,?_,?_⟩
      · rw [add_sub_cancel_left]
        exact (b _).trans (bound m j u v ε hu hv)
      · rw [← distance,eq,distance,sub_zero]
        exact (b _).trans (bound m j s t ε hs ht))
    rwa [sub_zero,circular_small _ hx] at q
  · intro h
    let D := (2*m+j:ℝ)
    have p : 0 < D := by unfold D; positivity
    let a := j*x/(2*D)
    have ha : |a| ≤ ε := by
      unfold a
      rw [abs_div,abs_of_pos (by positivity : 0 < 2*D),div_le_iff₀ (by positivity)]
      change |(j:ℝ)*x| ≤ 2*(D*ε) at h
      linarith
    refine ⟨-2*x/D,0,-a,a,a,-a,by simpa using ha,ha,ha,by simpa using ha,?_⟩
    have q : x+m*(-2*x/D)+ -a = a := by
      unfold a
      field_simp
      unfold D
      ring
    have r : x+(m+j:ℝ)*(-2*x/D)+a = -a := by
      unfold a
      field_simp
      unfold D
      ring
    simp only [noisy,q,r,mul_zero,zero_add]

theorem exampleGap :
    (∃ z, attainable 1 1 1 1 1 0 0 (1/14) z ∧ attainable 1 1 1 1 0 0 0 (1/14) z) ∧
      ¬ (collision 1 1 1 (1/14) ∧ collision 1 2 1 (1/14)) := by
  constructor
  · rw [overlap _ _ _ _ _ _ _ _ _ _ _ (by norm_num),distance]
    norm_num [gain,circular_small 1 (by norm_num)]
  · rintro ⟨h,_⟩
    have b := (threshold 1 1 (by decide) 1 (1/14) (by norm_num)).mp h
    norm_num at b

#print axioms exampleGap
#print axioms threshold
end
end NativeHopfUnknownShift
