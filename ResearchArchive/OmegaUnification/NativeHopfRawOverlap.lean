import NativeHopfOverlapRH
namespace NativeHopfRawOverlap
open NativeHopfGapNoise NativeHopfOrbit NativeHopfOverlapRH NativeHopfConfusion NativeWords
noncomputable section

def possible (m l j k : ℕ) (x ε : ℝ) (w : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
  ∃ u v s t : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ |s| ≤ ε ∧ |t| ≤ ε ∧
    (noisy m j x 0 u v, noisy l (j+k) x 0 s t) = w

def shared (m l j k : ℕ) (x ε : ℝ) :=
  ∃ w, possible m l j k x ε w ∧ possible m l j k 0 ε w

theorem raw (m l j k : ℕ) (x ε : ℝ) (hx : |x| ≤ 128) :
    shared m l j k x ε ↔ |x| ≤ 2*ε := by
  constructor
  · rintro ⟨w,⟨u,v,s,t,hu,_,_,_,p⟩,⟨u',v',s',t',hu',_,_,_,q⟩⟩
    have h := congrArg (fun a => a.1.1) (p.trans q.symm)
    simp only [noisy,mul_zero,add_zero,zero_add] at h
    have e := (meet x 0 ε).mp (by
      refine ⟨x+u,?_,?_⟩
      · rw [add_sub_cancel_left]
        exact (NativeHopfConfusion.upper u 0).trans (by simpa using hu)
      · rw [← NativeHopfGapArc.distance,h,NativeHopfGapArc.distance,sub_zero]
        exact (NativeHopfConfusion.upper u' 0).trans (by simpa using hu'))
    rwa [sub_zero,circular_small _ hx] at e
  · intro h
    have b : |x/2| ≤ ε := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    have c : |-(x/2)| ≤ ε := by simpa using b
    refine ⟨((point (x/2),point (x/2)),(point (x/2),point (x/2))),
      ⟨-(x/2),-(x/2),-(x/2),-(x/2),c,c,c,c,?_⟩,
      ⟨x/2,x/2,x/2,x/2,b,b,b,b,?_⟩⟩
    · simp [noisy,show x + -(x/2) = x/2 by ring]
    · simp [noisy]

theorem separation (m l j k : ℕ) (hk : 0 < k) (hg : (k:ℝ) < gain m l j k)
    (x : ℝ) (hp : 0 < |x|) (hx : |k*x| ≤ 128) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ambiguous m l j k x ε ∧ ¬ shared m l j k x ε := by
  have p : (0:ℝ) < k := by positivity
  have g := p.trans hg
  have a : |x| ≤ 128 := by
    rw [abs_mul,abs_of_pos p] at hx
    have q : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  let ε := k*|x|/(2*gain m l j k)
  have he : 0 ≤ ε := by unfold ε; positivity
  refine ⟨ε,he,(threshold _ _ _ _ hk x ε hx he).mpr le_rfl,?_⟩
  rw [raw _ _ _ _ _ _ a,not_le]
  unfold ε
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hg hp]

#print axioms raw
#print axioms separation
end
end NativeHopfRawOverlap
