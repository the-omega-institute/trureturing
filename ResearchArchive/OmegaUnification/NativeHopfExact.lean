import NativeHopfObservation
import NativeHopfTotal
namespace NativeHopfExact
open NativeWords NativeHopfNormal NativeHopfCanonical NativeHopfNoiseGain NativeHopfOriented
open NativeHopfObservation NativeHopfTruncate NativeHopfWrapped NativeHopfTotal
open Quaternion Real
noncomputable section

def radius (ε : ℝ) := 256 * arcsin (min 1 ε) / π

theorem phase (x : ℝ) : |sin (π*x/256)| = sin (π*circular x/256) := by
  have h := (cap x).trans (min_le_left _ _)
  rw [nearest] at h ⊢
  have e : |sin (π*reduceArc x/256)| = |sin (π*x/256)| := by
    rw [show π*reduceArc x/256 = π*x/256 + ((-branch x : ℤ):ℝ)*π by
      unfold reduceArc; push_cast; ring, sin_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,
      abs_one,one_zpow,one_mul]
  rw [← e]
  have hn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π*|reduceArc x|/256 by positivity)
    (by nlinarith [pi_pos])
  rcases le_total 0 (reduceArc x) with a|a
  · rw [abs_of_nonneg a] at hn ⊢
    exact abs_of_nonneg hn
  · rw [abs_of_nonpos a,mul_neg,neg_div,sin_neg] at hn ⊢
    exact abs_of_nonpos (by linarith)

def compatible (g : Fin 64) (x y ε : ℝ) :=
  ∃ z : Quaternion ℝ, normSq (output g x-z) ≤ ε^2 ∧ normSq (output g y-z) ≤ ε^2

theorem single (g : Fin 64) (x y ε : ℝ) (he : 0 ≤ ε) :
    compatible g x y ε ↔ circular (x-y) ≤ radius ε := by
  let a := output g x
  let b := output g y
  have ball : compatible g x y ε ↔ normSq (a-b) ≤ 4*ε^2 := by
    constructor
    · rintro ⟨z,hx,hy⟩
      have p : normSq (a-b) + normSq (a-z+(b-z)) =
          2*normSq (a-z) + 2*normSq (b-z) := by simp [normSq_def']; ring
      have hn : 0 ≤ normSq (a-z+(b-z)) := by rw [normSq_def']; positivity
      change normSq (a-z) ≤ _ at hx
      change normSq (b-z) ≤ _ at hy
      linarith
    · intro h
      refine ⟨(1/2:ℝ) • (a+b), ?_, ?_⟩
      all_goals
        unfold a b at *
        simp [normSq_def'] at h ⊢
        linarith
  unfold a b at ball
  rw [ball,NativeHopfChord.squared,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<4),
    sq_le_sq,abs_of_nonneg he,phase]
  let t := π*circular (x-y)/256
  have lo : -(π/2) ≤ t := by
    have ht : 0 ≤ t := by unfold t; rw [nearest]; positivity
    linarith [pi_pos]
  have hi : t ≤ π/2 := by
    unfold t
    nlinarith [(cap (x-y)).trans (min_le_left _ _),pi_pos]
  have eq : circular (x-y) ≤ radius ε ↔ t ≤ arcsin (min 1 ε) := by
    unfold radius t
    rw [le_div_iff₀ pi_pos,div_le_iff₀ (by norm_num : (0:ℝ)<256)]
    constructor <;> intro h <;> linarith
  rw [eq]
  constructor
  · intro h
    simpa only [arcsin_sin lo hi] using arcsin_le_arcsin (le_min (sin_le_one t) h)
  · intro h
    have u := sin_le_sin_of_le_of_le_pi_div_two lo (arcsin_le_pi_div_two _) h
    rw [sin_arcsin (by exact le_min (by norm_num) (by linarith)) (min_le_left _ _)] at u
    exact u.trans (min_le_right _ _)

theorem exact_max (S : Finset ℕ) (n J : ℕ) (hj : 0 < J) (g : ℕ → Fin 64)
    (x ε : ℝ) (he : 0 ≤ ε) :
    IsGreatest {d : ℝ | ∃ y : ℕ → ℝ,
      (∀ j < J, compatible (g j) (y j) (signedArc S (2^j*n)) ε) ∧
      d = circular (estimate y J - x)}
      (min 128 (circular (approx S n J-x) + gain J*radius ε)) := by
  have hg : 0 < gain J := by unfold gain; positivity
  have hr : 0 ≤ radius ε := by
    have h := arcsin_nonneg.mpr (le_min (by norm_num : (0:ℝ) ≤ 1) he)
    unfold radius
    positivity
  constructor
  · obtain ⟨u,hu,eq⟩ := attain (approx S n J-x) (gain J*radius ε) (mul_nonneg hg.le hr)
    let t := u/gain J
    have ht : |t| ≤ radius ε := by
      unfold t
      rw [abs_div,abs_of_pos hg,div_le_iff₀ hg,mul_comm]
      exact hu
    refine ⟨fun j => signedArc S (2^j*n)+t, ?_, ?_⟩
    · intro j _
      rw [single _ _ _ _ he,add_sub_cancel_left]
      exact (cap _).trans ((min_le_right _ _).trans ht)
    · change _ = circular (measured S n J (fun _ => t) - x)
      rw [NativeHopfNoiseGain.constant,show gain J*t = u by exact mul_div_cancel₀ _ hg.ne',
        add_sub_right_comm,eq]
  · rintro d ⟨y,hy,rfl⟩
    let e := fun j => reduceArc (y j - signedArc S (2^j*n))
    have h (j : ℕ) (h' : j < J) : |e j| ≤ radius ε := by
      unfold e
      rw [← nearest]
      exact (single _ _ _ _ he).mp (hy j h')
    rw [lift_error S n]
    change circular (measured S n J e - x) ≤ _
    rw [show measured S n J e - x = (approx S n J-x)+(measured S n J e-approx S n J)
      by ring,reduce]
    apply (cap _).trans
    apply min_le_min le_rfl
    rw [nearest]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (perturb S n J _ e h))

#print axioms single
#print axioms exact_max
end
end NativeHopfExact
