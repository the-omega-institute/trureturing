import NativeSlotOffset
import NativeSlotContrast
namespace NativeSlotRaw
open Real Filter NativeSlotFirst NativeSlotOffset NativeSlotWindow NativeSlotObserved
open NativeSlotSign NativeSlotContrast
open scoped Topology
noncomputable section

def obs (T D : ℕ → ℝ) (n : ℕ) : V := fun i => raw T D (θ i.val) n
def ref (T D : ℕ → ℝ) (n : ℕ) : V := fun i => reading T D (θ i.val) n
def target (x : ℝ) : ℂ := ⟨cos (6*x),sin (6*x)⟩

theorem offset (T D : ℕ → ℝ) (n : ℕ) (d : 0 < D n) :
    ∃ z : ℝ, obs T D n = fun i => ref T D n i + z := by
  refine ⟨boundary*(xi (T n) (D n)-log boundary-1+log (2*π)),?_⟩
  funext i
  have q := NativeSlotWindow.pos
  have t (x : ℝ) : xi (shifted T D x n) (D n) = xi (T n) (D n) + x/boundary := by
    unfold xi shifted
    rw [add_mul,div_mul_cancel₀ _ d.ne']
    ring
  simp only [obs,ref,raw,reading,t]
  field_simp
  ring

def err (T D : ℕ → ℝ) (n : ℕ) : V :=
  fun i => ref T D n i - data (D n*T n) i

theorem residual (T D : ℕ → ℝ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (r : Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary)) :
    Tendsto (fun n => ∑ i, (err T D n i)^2) atTop (𝓝 0) := by
  have h (i : Fin 18) : Tendsto (fun n => err T D n i) atTop (𝓝 0) :=
    NativeSlotObserved.single T D hd hD hT r (θ i.val) (by unfold θ; positivity)
  simpa using tendsto_finsetSum Finset.univ (fun i _ => (h i).pow 2)

theorem actual :
    ∃ f : V → ℂ, (∀ u v, ‖f u-f v‖^2 ≤ 4/21*((∑ i, (u i-v i)^2)-18*(avg u-avg v)^2)) ∧
    ∀ T D : ℕ → ℝ, (∀ᶠ n in atTop, 0 < D n) → Tendsto D atTop (𝓝 0) →
      Tendsto T atTop atTop → Tendsto (fun n => T n*D n/L (D n)) atTop (𝓝 boundary) →
      ∀ c : ℕ → ℝ, Tendsto (fun n =>
        ‖f (fun i => obs T D n i + c n) - target (D n*T n)‖^2) atTop (𝓝 0) := by
  obtain ⟨f,h,a,k⟩ := NativeSlotOffset.decoder
  refine ⟨f,k,?_⟩
  intro T D hd hD hT r c
  have w := (residual T D hd hD hT r).const_mul (4/21)
  rw [mul_zero] at w
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
  · exact Eventually.of_forall fun _ => sq_nonneg _
  filter_upwards [hd] with n d
  obtain ⟨z,e⟩ := offset T D n d
  rw [a,e,a,target,← h]
  exact (k _ _).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num))

#print axioms actual
#print axioms residual
#print axioms offset
end
end NativeSlotRaw
