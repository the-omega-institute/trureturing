import NativeZeroWindow
import D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction
import D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
import D5.S3.Weil.ZetaBridge.ClassicExplicitFormula

namespace NativeLiMass
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds
open D5.S3.Weil.ZetaBridge.ClassicExplicitFormula
open NativeZeroWindow Filter
open scoped Topology

noncomputable def w (n : ℕ) : ℝ :=
  (actualData.multiplicity n : ℝ) / (1/4+(actualData.zero n).im^2)

noncomputable def pos (n : ℕ) := if 0 < (actualData.zero n).im then w n else 0

theorem weight_eq (rh : RiemannHypothesis) (n : ℕ) :
    (actualData.multiplicity n : ℝ)*pairWeight (actualData.zero n) = w n := by
  have h : (actualData.zero n).re = 1/2 :=
    Zeta23.RH_implies_on_line rh (zeroEquiv actualData n).property
  have he : actualData.zero n * (1-actualData.zero n) =
      ((1/4+(actualData.zero n).im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,h] <;> ring
  unfold pairWeight w
  rw [he,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re]
  ring

theorem half_sum {M : ℝ} (hs : HasSum w M) : HasSum pos (M/2) := by
  have hp : Summable pos := hs.summable.of_nonneg_of_le
    (fun n => by unfold pos w; split <;> positivity)
    (fun n => by unfold pos w; split <;> first | exact le_rfl | positivity)
  have hc := actualData.conjugation.hasSum_iff.mpr hp.hasSum
  have he : (fun i => pos i + pos (actualData.conjugation i)) = w := by
    funext i
    have hn : (actualData.zero i).im ≠ 0 := by
      intro hz
      have h := actual_ordinate_sq_gt_one i
      rw [hz] at h
      norm_num at h
    unfold pos w
    rw [actualData.zero_conjugation,actualData.multiplicity_conjugation,Complex.conj_im,neg_sq]
    rcases hn.lt_or_gt with h|h
    · simp [h.not_gt,h]
    · simp [h,h.not_gt]
  have hh := hp.hasSum.add hc
  change HasSum (fun i => pos i + pos (actualData.conjugation i)) _ at hh
  rw [he] at hh
  convert hp.hasSum using 1
  linarith [hh.unique hs]

theorem positive_sum (rh : RiemannHypothesis) : HasSum pos (firstLiMass/2) := by
  have hs : HasSum w firstLiMass := actual_pairWeight_hasSum.congr_fun (fun n => (weight_eq rh n).symm)
  exact half_sum hs

#print axioms weight_eq
#print axioms positive_sum
noncomputable def indices (T : ℝ) :=
  (points 0 T).preimage actualData.zero actualData.zero_injective.injOn

theorem mem_indices (T : ℝ) (n : ℕ) :
    n ∈ indices T ↔ 0 < (actualData.zero n).im ∧ (actualData.zero n).im ≤ T := by
  rw [indices,Finset.mem_preimage,points,Set.Finite.mem_toFinset]
  exact and_iff_right (show actualData.zero n ∈ Zeta23.zetaZeroConfig.carrier from
    (zeroEquiv actualData n).property)

theorem index_mass (T : ℝ) : ∑ n ∈ indices T, pos n = mass 0 T := by
  unfold mass
  apply Finset.sum_bij (fun n _ => actualData.zero n)
  · intro n hn
    exact Finset.mem_preimage.mp hn
  · exact fun _ _ _ _ h => actualData.zero_injective h
  · intro z hz
    have hc := (Zeta23.zetaZeroConfig.finite_window 0 T).mem_toFinset.mp hz
    obtain ⟨n,hn⟩ := (zeroEquiv actualData).surjective ⟨z,hc.1⟩
    have he : actualData.zero n = z := congrArg Subtype.val hn
    exact ⟨n,Finset.mem_preimage.mpr (he.symm ▸ hz),he⟩
  · intro n hn
    rw [pos,ite_eq_left ((mem_indices T n).mp hn).1,w,multiplicity_eq_zeroMult]
    rfl

#print axioms index_mass
theorem window_sum {M : ℝ} (hs : HasSum pos M) : NativeZeroWindow.tail 0 = M := by
  have hp (n : ℕ) : 0 ≤ pos n := by unfold pos w; split <;> positivity
  have hb : ∀ t : ℝ, mass 0 t ≤ M := by
    intro t
    rw [← index_mass]
    exact sum_le_hasSum _ (fun n _ => hp n) hs
  let S := {x | ∃ t : ℝ, 0 ≤ t ∧ x = mass 0 t}
  have bd : BddAbove S := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,_,rfl⟩
    exact hb t
  refine le_antisymm (csSup_le (show S.Nonempty from ⟨_,0,le_rfl,rfl⟩) ?_) ?_
  · rintro _ ⟨t,_,rfl⟩
    exact hb t
  apply le_of_tendsto hs
  refine Eventually.of_forall fun s => ?_
  let T := ∑ n ∈ s, |(actualData.zero n).im|
  have ht : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hu : mass 0 T ≤ NativeZeroWindow.tail 0 := le_csSup bd ⟨T,ht,rfl⟩
  rw [← index_mass] at hu
  refine le_trans ?_ hu
  let p := fun n => 0 < (actualData.zero n).im
  have he : ∑ n ∈ s, pos n = ∑ n ∈ s.filter p, pos n := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : 0 < (actualData.zero n).im
    · simp [h]
    · simp [pos,h]
  rw [he]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hp n)
  intro n hn
  obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp hn
  exact (mem_indices T n).mpr ⟨hp',(le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |(actualData.zero k).im|) (fun _ _ => abs_nonneg _) hm)⟩

theorem li_normalization (rh : RiemannHypothesis) :
    NativeZeroWindow.tail 0 = firstLiMass/2 := by
  exact window_sum (positive_sum rh)

#print axioms li_normalization
theorem w_sum : Summable w := by
  apply actual_weighted_inverse_square_summable.of_nonneg_of_le (fun n => by unfold w; positivity)
  intro n
  have h := actual_ordinate_sq_gt_one n
  unfold w
  rw [inv_pow,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem strict_weight (z : ℂ) (ht : 1 < z.im^2) (hx : z.re ≠ 1/2) :
    pairWeight z < 1/(1/4+z.im^2) := by
  let x := z.re-1/2
  let y := z.im^2
  have hy : 1 < y := ht
  have h₁ : (z*(1-z)).re = y+1/4-x^2 := by
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,x,y]
    ring
  have h₂ : (z*(1-z)).im = -2*z.im*x := by
    simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,x]
    ring
  have hx' : 0 < x^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
  have hd : 0 < (y+1/4-x^2)^2+4*y*x^2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by linarith) hx')
  rw [pairWeight,one_div,Complex.inv_re,Complex.normSq_apply,h₁,h₂]
  rw [show (-2*z.im*x)*(-2*z.im*x) = 4*y*x^2 by unfold y; ring,← sq]
  change _ < 1/(1/4+y)
  apply (div_lt_div_iff₀ hd (by linarith : 0 < 1/4+y)).mpr
  linarith only [mul_pos hx' (show 0 < 3*y-1/4+x^2 by linarith)]

#print axioms strict_weight
#print axioms w_sum
theorem li_normalization_iff :
    NativeZeroWindow.tail 0 = firstLiMass/2 ↔ RiemannHypothesis := by
  refine ⟨fun h => ?_,li_normalization⟩
  apply D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction.golden_right_half_strip_implies_rh
  intro z hz hl hu
  obtain ⟨n,hn⟩ := (zeroEquiv actualData).surjective ⟨z,hz,by linarith,hu⟩
  have hen : actualData.zero n = z := congrArg Subtype.val hn
  let f := fun i => (actualData.multiplicity i : ℝ)*pairWeight (actualData.zero i)
  have hlt (i : ℕ) (hi : (actualData.zero i).re ≠ 1/2) : f i < w i := by
    have hp : 0 < (actualData.multiplicity i : ℝ) := by
      exact_mod_cast actualData.multiplicity_pos i
    unfold f w
    simpa only [mul_one_div] using mul_lt_mul_of_pos_left
      (strict_weight _ (actual_ordinate_sq_gt_one i) hi) hp
  have hle (i : ℕ) : f i ≤ w i := by
    by_cases hi : (actualData.zero i).re = 1/2
    · have he : actualData.zero i * (1-actualData.zero i) =
          ((1/4+(actualData.zero i).im^2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,
          Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,hi] <;> ring
      unfold f pairWeight w
      rw [he,← Complex.ofReal_one,← Complex.ofReal_div,Complex.ofReal_re,mul_one_div]
    · exact (hlt i hi).le
  have hh := actual_pairWeight_hasSum.summable.tsum_lt_tsum hle
    (hlt n (by rw [hen]; exact ne_of_gt hl)) w_sum
  rw [actual_pairWeight_hasSum.tsum_eq] at hh
  have he := window_sum (half_sum w_sum.hasSum)
  linarith

#print axioms li_normalization_iff
theorem quadratic_gap (z : ℂ) (ht : 1 < z.im^2) (hl : 0 < z.re) (hu : z.re < 1) :
    (z.re-1/2)^2/(1/4+z.im^2)^2 ≤ 1/(1/4+z.im^2)-pairWeight z := by
  let x := z.re-1/2
  let p := 1/4+z.im^2
  have hp : 0 < p := by unfold p; positivity
  have hr : (z*(1-z)).re = p-x^2 := by
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,p,x]
    ring
  have hi : (z*(1-z)).im = -2*z.im*x := by
    simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,x]
    ring
  have hn : 0 ≤ p-x^2 := by
    unfold p x
    nlinarith [mul_pos hl (sub_pos.mpr hu)]
  have hd : p^2 ≤ Complex.normSq (z*(1-z)) := by
    rw [Complex.normSq_apply,hr,hi]
    unfold p
    linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 2*z.im^2-1/2+x^2 by nlinarith)]
  rw [le_sub_comm,pairWeight,one_div,Complex.inv_re,hr]
  change (p-x^2)/_ ≤ 1/p-x^2/p^2
  rw [show 1/p-x^2/p^2 = (p-x^2)/p^2 by field_simp]
  exact div_le_div_of_nonneg_left hn (by positivity) hd

#print axioms quadratic_gap
noncomputable def displacement (n : ℕ) : ℝ :=
  (actualData.multiplicity n : ℝ) *
    (((actualData.zero n).re-1/2)^2/(1/4+(actualData.zero n).im^2)^2)

theorem finite_displacement (S : Finset ℕ) :
    ∑ n ∈ S, displacement n ≤ 2*NativeZeroWindow.tail 0-firstLiMass := by
  let f := fun i => (actualData.multiplicity i : ℝ)*pairWeight (actualData.zero i)
  have hb (i : ℕ) : displacement i ≤ w i - f i := by
    have h := (actualData.zero_isNontrivial i).2
    have hq := quadratic_gap _ (actual_ordinate_sq_gt_one i) h.1 h.2
    simpa only [displacement,w,f,mul_sub,mul_one_div] using
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (actualData.multiplicity i) : (0:ℝ) ≤ _)
  have hn (i : ℕ) : 0 ≤ w i - f i :=
    le_trans (show 0 ≤ displacement i by unfold displacement; positivity) (hb i)
  have ht := window_sum (half_sum w_sum.hasSum)
  have hs : HasSum (fun i => w i - f i) (2*NativeZeroWindow.tail 0-firstLiMass) := by
    rw [ht,show 2*((∑' i, w i)/2) = ∑' i, w i by ring]
    exact w_sum.hasSum.sub actual_pairWeight_hasSum
  exact (Finset.sum_le_sum (fun i _ => hb i)).trans (sum_le_hasSum _ (fun i _ => hn i) hs)

#print axioms finite_displacement
theorem single_displacement (n : ℕ) :
    displacement n ≤ NativeZeroWindow.tail 0-firstLiMass/2 := by
  have hn := heightRefinement_actual_conjugation_ne n
  have he : displacement (actualData.conjugation n) = displacement n := by
    unfold displacement
    rw [actualData.zero_conjugation,actualData.multiplicity_conjugation,
      Complex.conj_re,Complex.conj_im,neg_sq]
  have h := finite_displacement {actualData.conjugation n,n}
  rw [Finset.sum_pair hn,he] at h
  linarith

theorem height_stability (n : ℕ) (ε : ℝ)
    (h : NativeZeroWindow.tail 0-firstLiMass/2 ≤ ε) :
    (actualData.multiplicity n : ℝ)*((actualData.zero n).re-1/2)^2 ≤
      ε*(1/4+(actualData.zero n).im^2)^2 := by
  have hb := (single_displacement n).trans h
  unfold displacement at hb
  rw [← mul_div_assoc] at hb
  exact (div_le_iff₀ (by positivity)).mp hb

#print axioms single_displacement
#print axioms height_stability
theorem quadratic_upper (z : ℂ) (ht : 1 < z.im^2) (hl : 0 < z.re) (hu : z.re < 1) :
    1/(1/4+z.im^2)-pairWeight z ≤ 3*((z.re-1/2)^2/(1/4+z.im^2)^2) := by
  let x := z.re-1/2
  let p := 1/4+z.im^2
  have hp : 0 < p := by unfold p; positivity
  have hr : (z*(1-z)).re = p-x^2 := by
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,p,x]
    ring
  have hi : (z*(1-z)).im = -2*z.im*x := by
    simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,x]
    ring
  have hd : p^2 ≤ Complex.normSq (z*(1-z)) := by
    rw [Complex.normSq_apply,hr,hi]
    unfold p
    linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 2*z.im^2-1/2+x^2 by nlinarith)]
  let D := Complex.normSq (z*(1-z))
  have hD : 0 < D := lt_of_lt_of_le (by positivity : 0 < p^2) hd
  have hd' : D ≤ p^2+2*p*x^2 := by
    unfold D
    rw [Complex.normSq_apply,hr,hi]
    have hx : 0 ≤ 1-x^2 := by unfold x; nlinarith [mul_pos hl (sub_pos.mpr hu)]
    unfold p
    linarith only [mul_nonneg (sq_nonneg x) hx]
  rw [pairWeight,one_div (z*(1-z)),Complex.inv_re,hr]
  change 1/p-(p-x^2)/D ≤ 3*(x^2/p^2)
  have haux := mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*x^2 by positivity)
  change 3*x^2*p^2 ≤ 3*x^2*D at haux
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd' hp.le,haux]

#print axioms quadratic_upper
theorem total_displacement :
    Summable displacement ∧
    (∑' i, displacement i) ≤ 2*NativeZeroWindow.tail 0-firstLiMass ∧
    2*NativeZeroWindow.tail 0-firstLiMass ≤ 3*(∑' i, displacement i) := by
  let gap := fun i => w i - (actualData.multiplicity i : ℝ)*pairWeight (actualData.zero i)
  have ht := window_sum (half_sum w_sum.hasSum)
  have hs : HasSum gap (2*NativeZeroWindow.tail 0-firstLiMass) := by
    rw [ht,show 2*((∑' i, w i)/2) = ∑' i, w i by ring]
    exact w_sum.hasSum.sub actual_pairWeight_hasSum
  have hl (i : ℕ) : displacement i ≤ gap i := by
    have h := (actualData.zero_isNontrivial i).2
    have hq := quadratic_gap _ (actual_ordinate_sq_gt_one i) h.1 h.2
    simpa only [displacement,w,gap,mul_sub,mul_one_div] using
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (actualData.multiplicity i) : (0:ℝ) ≤ _)
  have hu (i : ℕ) : gap i ≤ 3*displacement i := by
    have h := (actualData.zero_isNontrivial i).2
    have hq := quadratic_upper _ (actual_ordinate_sq_gt_one i) h.1 h.2
    unfold gap w displacement
    rw [mul_left_comm (3:ℝ)]
    simpa only [mul_sub,mul_one_div] using
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (actualData.multiplicity i) : (0:ℝ) ≤ _)
  have hd := hs.summable.of_nonneg_of_le
    (fun i => show 0 ≤ displacement i by unfold displacement; positivity) hl
  exact ⟨hd,hasSum_le hl hd.hasSum hs,hasSum_le hu hs (hd.hasSum.mul_left 3)⟩

#print axioms total_displacement
end NativeLiMass
