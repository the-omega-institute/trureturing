import NativeSlotHolonomy
import NativeSlotArcTransport
namespace NativeSlotHopfLoop
open NativeSlotLocalGap NativeSlotPath NativeSlotHolonomy NativeSlotArcTransport Real Filter
open scoped Topology
noncomputable section

def hopf (x : H) : ℝ × ℝ × ℝ :=
  (x.a^2+x.b^2-x.c^2-x.d^2,2*(x.b*x.c+x.a*x.d),2*(x.b*x.d-x.a*x.c))

def liftArc (t : ℝ) (n k : ℕ) := arc (k*(t/n))

theorem invisible (t : ℝ) (n k : ℕ) : hopf (liftArc t n k) = (1,0,0) := by
  simp [hopf,liftArc,arc,cos_sq_add_sin_sq]

theorem multiplier (t : ℝ) (n : ℕ) (p : 0 < n) :
    loopGain (liftArc t n) n = cos (t/n)^n * cos t := by
  have e (k : ℕ) : dot (liftArc t n (k+1)) (liftArc t n k) = cos (t/n) := by
    simp only [liftArc,arc,dot,mul_zero,add_zero,← cos_sub]
    congr 1
    push_cast
    ring
  have f : dot (liftArc t n 0) (liftArc t n n) = cos t := by
    simp [liftArc,arc,dot,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  simp only [loopGain,gain,f,e,Finset.prod_const,Finset.card_range]

theorem gainLimit (t : ℝ) :
    Tendsto (fun n : ℕ => loopGain (liftArc t n) n) atTop (𝓝 (cos t)) := by
  have a : Tendsto (fun n : ℕ => cos (t/n)^n - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := t^2/2)).div_atTop
      tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact NativeSlotArcTransport.error t n hn
  have v := (a.add_const 1).mul_const (cos t)
  rw [zero_add,one_mul] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [multiplier t n hn,sub_add_cancel]

theorem noDecoder :
    ¬ ∃ D : ℕ → (ℕ → ℝ × ℝ × ℝ) → ℝ, ∀ t ∈ ({0,π} : Set ℝ),
      Tendsto (fun n => D n (fun k => hopf (liftArc t n k)) - loopGain (liftArc t n) n)
        atTop (𝓝 0) := by
  rintro ⟨D,h⟩
  have w (t : ℝ) (p : t ∈ ({0,π} : Set ℝ)) :
      Tendsto (fun n => D n (fun _ => (1,0,0))) atTop (𝓝 (cos t)) := by
    simpa only [invisible,sub_add_cancel,zero_add] using (h t p).add (gainLimit t)
  have e := tendsto_nhds_unique (w 0 (by simp)) (w π (by simp))
  norm_num at e

#print axioms gainLimit
#print axioms noDecoder
end
end NativeSlotHopfLoop
