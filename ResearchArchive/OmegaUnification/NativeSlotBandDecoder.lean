import NativeSlotFrequency
import NativeSlotReturn
namespace NativeSlotBandDecoder
open Real Filter NativeSlotFirst NativeSlotOffset NativeSlotWindow NativeSlotObserved
open NativeSlotSign NativeSlotRaw NativeSlotSharpRaw NativeSlotReturn
open scoped Topology
noncomputable section

def slots (T D : ℕ → ℝ) (n : ℕ) : V := fun i =>
  NativeSlotFrequency.synth T D (θ i.val) n

def Rejects (g : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → V) (f : V → ℂ) :=
  ∀ T D : ℕ → ℝ, (∀ᶠ n in atTop, 0 < D n) →
  Tendsto D atTop (𝓝 0) → Tendsto T atTop atTop →
  Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary) →
  ∀ c : ℕ → ℝ, Tendsto (fun n =>
    loss (f (fun i => g T D n i + c n)) (D n*T n)) atTop (𝓝 0)

theorem perturb (f : V → ℂ) (K : ℝ) (h : Stable f K)
    (u v : ℕ → V) (s : ℕ → ℝ)
    (e : Tendsto (fun n => ∑ i, (u n i-v n i)^2) atTop (𝓝 0))
    (a : Tendsto (fun n => loss (f (v n)) (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => loss (f (u n)) (s n)) atTop (𝓝 0) := by
  apply (equivalent (fun n => f (u n)) s).mpr
  have j := (equivalent (fun n => f (v n)) s).mp a
  have b := ((e.const_mul K).add j).const_mul 2
  simp only [mul_zero,zero_add] at b
  refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) b
  have r := dist_triangle (f (u n)) (f (v n)) (target (s n))
  simp only [dist_eq_norm] at r
  have t := pow_le_pow_left₀ (norm_nonneg _) r 2
  nlinarith [h (u n) (v n),sq_nonneg (‖f (u n)-f (v n)‖ - ‖f (v n)-target (s n)‖)]

theorem swap (f : V → ℂ) (K : ℝ) (h : Stable f K) :
    Rejects slots f ↔ Rejects ref f := by
  constructor <;> intro a T D hd hD hT r c
  · apply perturb f K h _ _ _ _ (a T D hd hD hT r c)
    simpa only [ref,slots,add_sub_add_right_eq_sub,← neg_sub (NativeSlotFrequency.synth _ _ _ _) _,neg_sq]
      using NativeSlotFrequency.simultaneous T D hd hD hT r (fun i => θ i.val)
        (fun i => by unfold θ; positivity)
  · apply perturb f K h _ _ _ _ (a T D hd hD hT r c)
    simpa only [ref,slots,add_sub_add_right_eq_sub]
      using NativeSlotFrequency.simultaneous T D hd hD hT r (fun i => θ i.val)
        (fun i => by unfold θ; positivity)

theorem sharp : IsLeast {K : ℝ | ∃ f, Stable f K ∧ Rejects slots f} (4/21) := by
  constructor
  · obtain ⟨f,k,a⟩ := NativeSlotRaw.actual
    have l : Stable f (4/21) := fun u v =>
      (k u v).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num))
    refine ⟨f,l,(swap f _ l).mpr ?_⟩
    intro T D hd hD hT r c
    let z := fun n => obs T D n 0 - ref T D n 0
    have j := a T D hd hD hT r (fun n => c n-z n)
    apply (equivalent _ _).mpr
    apply j.congr'
    filter_upwards [hd] with n d
    obtain ⟨w,e⟩ := offset T D n d
    have q : z n = w := by simp [z,e]
    simp only [q,e]
    have t : (fun i => ref T D n i + w + (c n-w)) = (fun i => ref T D n i+c n) := by
      funext i
      ring
    rw [t]
  · rintro K ⟨f,h,a⟩
    refine NativeSlotReturn.sharp.2 ⟨f,h,?_⟩
    intro T D hd hD hT r
    let z := fun n => obs T D n 0 - ref T D n 0
    apply ((swap f K h).mp a T D hd hD hT r z).congr'
    filter_upwards [hd] with n d
    obtain ⟨w,e⟩ := offset T D n d
    have q : z n = w := by simp [z,e]
    rw [q,e]

#print axioms perturb
#print axioms swap
#print axioms sharp
end
end NativeSlotBandDecoder
