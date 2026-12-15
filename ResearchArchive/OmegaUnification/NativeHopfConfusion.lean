import NativeHopfGapArc
namespace NativeHopfConfusion
open NativeHopfGapNoise NativeHopfGapFusion NativeHopfOrbit NativeHopfArcMetric
open NativeWords NativeHopfNormal NativeHopfGapArc
noncomputable section

theorem upper (x : ℝ) (k : ℤ) : circular x ≤ |x-256*(k:ℝ)| := by
  have b : BddBelow (Set.range (fun i : ℤ => |x-256*(i:ℝ)|)) :=
    ⟨0,by rintro _ ⟨i,rfl⟩; exact abs_nonneg _⟩
  exact ciInf_le b k

theorem meet (x y R : ℝ) :
    (∃ z : ℝ, circular (z-x) ≤ R ∧ circular (z-y) ≤ R) ↔ circular (x-y) ≤ 2*R := by
  constructor
  · rintro ⟨z,h,t⟩
    rw [nearest] at h t
    apply (upper _ (branch (z-y)-branch (z-x))).trans
    rw [Int.cast_sub,show x-y-256*((branch (z-y):ℝ)-branch (z-x)) =
      reduceArc (z-y) - reduceArc (z-x) by unfold reduceArc; ring]
    exact (abs_sub _ _).trans (by linarith)
  · intro h
    rw [nearest] at h
    let d := reduceArc (x-y)
    have b : |d/2| ≤ R := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by change |d| ≤ 2*R at h; linarith)
    refine ⟨y+d/2,?_,?_⟩
    · apply (upper _ (-branch (x-y))).trans
      rw [Int.cast_neg,show y+d/2-x-256*(-(branch (x-y):ℝ)) = -(d/2) by
        unfold d reduceArc; ring,abs_neg]
      exact b
    · apply (upper _ 0).trans
      simpa using b

def attainable (m l j k : ℕ) (x e r ε z : ℝ) :=
  ∃ u v s t : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ |s| ≤ ε ∧ |t| ≤ ε ∧
    fuse m l j k (noisy m j x e u v) (noisy l (j+k) x r s t) = point z

theorem overlap (m l j k : ℕ) (x y e r p q ε : ℝ) (he : 0 ≤ ε) :
    (∃ z, attainable m l j k x e r ε z ∧ attainable m l j k y p q ε z) ↔
    arc (point (k*x)) (point (k*y)) ≤ 2*(gain m l j k*ε) := by
  unfold attainable
  simp only [reach _ _ _ _ _ _ _ _ ε he,distance]
  exact meet _ _ _

#print axioms overlap
#print axioms meet
end
end NativeHopfConfusion
