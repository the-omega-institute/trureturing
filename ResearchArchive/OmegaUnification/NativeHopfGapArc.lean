import NativeHopfGapNoise
namespace NativeHopfGapArc
open NativeHopfGapNoise NativeHopfGapFusion NativeHopfOrbit NativeHopfArcMetric
open NativeWords NativeHopfNormal
noncomputable section

theorem distance (x y : ℝ) : arc (point x) (point y) = circular (x-y) :=
  shortest _ _ _ _ (map_one _) (map_one _) x y

theorem reach (m l j k : ℕ) (x e r y ε : ℝ) (he : 0 ≤ ε) :
    (∃ u v s t : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ |s| ≤ ε ∧ |t| ≤ ε ∧
      fuse m l j k (noisy m j x e u v) (noisy l (j+k) x r s t) = point y) ↔
    arc (point y) (point (k*x)) ≤ gain m l j k*ε := by
  rw [distance]
  constructor
  · rintro ⟨u,v,s,t,hu,hv,hs,ht,h⟩
    rw [NativeHopfGapNoise.residual] at h
    rw [← distance,← h,distance,add_sub_cancel_left]
    have z := (sharp m l j k ε he).2
      (show |err l (j+k) s t - err m j u v| ∈ _ from ⟨u,v,s,t,hu,hv,hs,ht,rfl⟩)
    apply le_trans _ z
    unfold circular
    have b (w : ℝ) : BddBelow (Set.range (fun i : ℤ => |w-256*(i:ℝ)|)) :=
      ⟨0,by rintro _ ⟨i,rfl⟩; exact abs_nonneg _⟩
    simpa using ciInf_le (b (err l (j+k) s t - err m j u v)) (0:ℤ)
  · intro h
    rw [nearest] at h
    let G := gain m l j k
    let w := reduceArc (y-k*x)
    obtain ⟨a,ha,eq⟩ : ∃ a : ℝ, |a| ≤ ε ∧ G*a = w := by
      by_cases z : G = 0
      · change |w| ≤ G*ε at h
        rw [z,zero_mul,abs_nonpos_iff] at h
        exact ⟨0,by simpa using he,by rw [mul_zero,h]⟩
      have p : 0 < G := lt_of_le_of_ne (by unfold G gain; positivity) (Ne.symm z)
      refine ⟨w/G,?_,mul_div_cancel₀ _ z⟩
      rw [abs_div,abs_of_pos p,div_le_iff₀ p,mul_comm ε]
      exact h
    refine ⟨-a,a,a,-a,by simpa using ha,ha,ha,by simpa using ha,?_⟩
    have z : err l (j+k) a (-a) - err m j (-a) a = G*a := by
      unfold err G gain
      rw [Nat.cast_add]
      ring
    rw [NativeHopfGapNoise.residual,z,eq,same]
    refine ⟨-branch (y-k*x),?_⟩
    unfold w reduceArc
    rw [Int.cast_neg]
    ring

theorem saturation (m l j k : ℕ) (x e r ε : ℝ) (he : 0 ≤ ε) :
    (∀ y : ℝ, ∃ u v s t : ℝ, |u| ≤ ε ∧ |v| ≤ ε ∧ |s| ≤ ε ∧ |t| ≤ ε ∧
      fuse m l j k (noisy m j x e u v) (noisy l (j+k) x r s t) = point y) ↔
    128 ≤ gain m l j k*ε := by
  constructor
  · intro h
    have q := (reach m l j k x e r (128+k*x) ε he).mp (h _)
    rw [distance,add_sub_cancel_right,circular_small _ (by norm_num)] at q
    simpa using q
  · intro h y
    apply (reach m l j k x e r y ε he).mpr
    rw [distance,← NativeHopfArcMetric.inverse]
    apply le_trans _ h
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arcsin_le_pi_div_two |Real.sin (Real.pi*(y-k*x)/256)|]

#print axioms saturation
#print axioms reach
end
end NativeHopfGapArc
