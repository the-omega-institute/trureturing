import NativeSlotIsolatedHit
namespace NativeSlotDirectional
open Real Filter Set NativeSlotProjectedCorner NativeSlotCycle NativeSlotHeightLaw
open NativeSlotFinitePrime NativeSlotIsolatedHit
open scoped Topology
noncomputable section

theorem line (s v : ℝ) (p : 0 < s) :
    Jump (fun t => value (s+v*t)) 0 (atom s * |v|) := by
  obtain ⟨l,a,b⟩ := normalized s p
  have d := ((hasDerivAt_id' (0:ℝ)).const_mul v).const_add s
  have e : s+v*0 = s := by ring
  rw [← e] at a b
  rcases le_total 0 v with h|h
  · have L := a.comp 0 d.hasDerivWithinAt
      (show MapsTo (fun t => s+v*t) (Iic 0) (Iic (s+v*0)) from
        fun t ht => by simp only [mem_Iic] at *; gcongr)
    have R := b.comp 0 d.hasDerivWithinAt
      (show MapsTo (fun t => s+v*t) (Ici 0) (Ici (s+v*0)) from
        fun t ht => by simp only [mem_Ici] at *; gcongr)
    refine ⟨l*v,?_,?_⟩
    · simpa only [Function.comp_def,mul_one] using L
    · simpa only [Function.comp_def,mul_one,add_mul,e,abs_of_nonneg h] using R
  have L := b.comp 0 d.hasDerivWithinAt
    (show MapsTo (fun t => s+v*t) (Iic 0) (Ici (s+v*0)) from fun t ht => by
      simp only [mem_Iic,mem_Ici,mul_zero,add_zero,le_add_iff_nonneg_right] at *
      exact mul_nonneg_of_nonpos_of_nonpos h ht)
  have R := a.comp 0 d.hasDerivWithinAt
    (show MapsTo (fun t => s+v*t) (Ici 0) (Iic (s+v*0)) from fun t ht => by
      simp only [mem_Iic,mem_Ici,mul_zero,add_zero,add_le_iff_nonpos_right] at *
      exact mul_nonpos_of_nonpos_of_nonneg h ht)
  refine ⟨(l+atom s)*v,?_,?_⟩
  · simpa only [Function.comp_def,mul_one,e] using L
  rw [abs_of_nonpos h,show (l+atom s)*v + atom s*(-v) = l*v by ring]
  simpa only [Function.comp_def,mul_one] using R

def scan (y h c : ℝ) :=
  (∑ i : Fin 18, atom (y+i.val*h)*|(i.val:ℝ)-c| *alt i)/18

theorem measure (rh : RiemannHypothesis) (y h c : ℝ) (p : 0 < y) (q : 0 < h) :
    Jump (fun t => full (y-c*t) (h+t)) 0 (scan y h c) := by
  let f (i : Fin 18) (t : ℝ) := value (y+i.val*h+(i.val-c)*t)*alt i
  have each (i : Fin 18) : Jump (f i) 0 (atom (y+i.val*h)*|(i.val:ℝ)-c| *alt i) := by
    obtain ⟨l,a,b⟩ := line (y+i.val*h) (i.val-c) (by positivity)
    refine ⟨l*alt i,a.mul_const _,?_⟩
    simpa only [f,add_mul] using b.mul_const (alt i)
  unfold Jump at each
  choose l hl hr using each
  have L := (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hl i)).div_const 18
  have R := (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hr i)).div_const 18
  rw [Finset.sum_add_distrib,add_div] at R
  have e : (fun t => full (y-c*t) (h+t)) =ᶠ[𝓝 0] (fun t => (∑ i, f i t)/18) := by
    have u : Tendsto (fun t : ℝ => y-c*t) (𝓝 0) (𝓝 y) := by
      simpa using (tendsto_const_nhds (x := y)).sub ((tendsto_id (x := 𝓝 (0:ℝ))).const_mul c)
    filter_upwards [u.eventually (lt_mem_nhds p),lt_mem_nhds (neg_neg_of_pos q)] with t a b
    rw [full_eq rh _ _ a (by linarith)]
    unfold slots f
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show y-c*t+i.val*(h+t) = y+i.val*h+(i.val-c)*t by ring]
  exact ⟨_,L.congr_of_eventuallyEq (e.filter_mono nhdsWithin_le_nhds) e.eq_of_nhds,
    R.congr_of_eventuallyEq (e.filter_mono nhdsWithin_le_nhds) e.eq_of_nhds⟩

theorem isolate (y h : ℝ) (k : Fin 18) :
    scan y h (k.val-1 : ℝ) - 2*scan y h k.val + scan y h (k.val+1 : ℝ) =
      atom (y+k.val*h)*alt k / 9 := by
  unfold scan
  rw [← mul_div_assoc,← sub_div,← add_div,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp
    ring
  intro i _ ne
  have d : i.val ≠ k.val := fun e => ne (Fin.ext e)
  rcases d.lt_or_gt with a|a
  · have b : (i.val:ℝ)+1 ≤ k.val := by exact_mod_cast a
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  have b : (k.val:ℝ)+1 ≤ i.val := by exact_mod_cast a
  rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
  ring

theorem detect (y h : ℝ) (k : Fin 18) :
    scan y h (k.val-1 : ℝ) - 2*scan y h k.val + scan y h (k.val+1 : ℝ) ≠ 0 ↔ Hit y h k := by
  rw [isolate,div_ne_zero_iff,mul_ne_zero_iff,support]
  simp [alt]

#print axioms measure
#print axioms isolate
#print axioms detect
end
end NativeSlotDirectional
