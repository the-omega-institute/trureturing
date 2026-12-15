import NativeHopfMany
namespace NativeHopfSup
open NativeHopfMany NativeHopfSkewRate NativeWords Real Filter
noncomputable section
variable {ι : Type} [Nonempty ι]

def aperture (θ : ι → ℝ) := ⨆ i, |sin (θ i)|

omit [Nonempty ι] in
theorem ceiling (θ : ι → ℝ) (i : ι) : |sin (θ i)| ≤ aperture θ :=
  le_ciSup (show BddAbove (Set.range (fun j => |sin (θ j)|)) from
    ⟨1,by rintro _ ⟨j,rfl⟩; exact abs_sin_le_one _⟩) i

theorem select (θ : ι → ℝ) : ∃ i, aperture θ ≤ 2 * |sin (θ i)| := by
  by_contra! h
  have b : aperture θ ≤ aperture θ / 2 := by
    apply ciSup_le
    intro i
    linarith [h i]
  obtain ⟨i⟩ := ‹Nonempty ι›
  linarith [h i,abs_nonneg (sin (θ i))]

theorem unlimited (θ : ℕ → ι → ℝ) (ε : ℕ → ℝ) (he : ∀ᶠ n in atTop, 0 ≤ ε n) :
    (∃ D, many D θ ε) ↔ (∀ᶠ n in atTop, 0 < aperture (θ n)) ∧
      controlled (fun n => ε n / aperture (θ n)) := by
  constructor
  · rintro ⟨D,C,hC,b⟩
    let φ : ℕ → Option ι → ℝ := fun n j =>
      j.elim (arcsin (aperture (θ n))) (θ n)
    have eq (n : ℕ) : |sin (φ n none)| = aperture (θ n) := by
      obtain ⟨i⟩ := ‹Nonempty ι›
      have p := (abs_nonneg _).trans (ceiling (θ n) i)
      have q : aperture (θ n) ≤ 1 := ciSup_le (fun _ => abs_sin_le_one _)
      change |sin (arcsin (aperture (θ n)))| = _
      rw [sin_arcsin (by linarith) q,abs_of_nonneg p]
    have g (n : ℕ) (i : Option ι) : |sin (φ n i)| ≤ |sin (φ n none)| := by
      cases i with
      | none => exact le_rfl
      | some j => rw [eq]; exact ceiling (θ n) j
    let drop : Data (Option ι) → Data ι := fun a => (a.1,fun i => a.2 (some i))
    have t : many (fun n a d => D n (drop a) (drop d)) φ ε := by
      refine ⟨C,hC,?_⟩
      filter_upwards [b] with n f
      intro x e a d u v
      exact f x e _ _ ⟨u.1,fun i => u.2 (some i)⟩ ⟨v.1,fun i => v.2 (some i)⟩
    simpa only [eq] using (criterionMany φ (fun _ => none) g ε he).mp ⟨_,t⟩
  · rintro ⟨pos,C,hC,c⟩
    choose k hk using fun n => select (θ n)
    have p : ∀ᶠ n in atTop, 0 < |sin (θ n (k n))| := by
      filter_upwards [pos] with n u
      linarith [hk n]
    have r : controlled (fun n => ε n / |sin (θ n (k n))|) := by
      refine ⟨2*C,by positivity,?_⟩
      filter_upwards [he,pos,p,c] with n e a d w
      rw [abs_of_nonneg (div_nonneg e d.le),mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans w)
        (by norm_num : (0:ℝ) ≤ 2))
      rw [← mul_div_assoc,div_le_div_iff₀ d a]
      nlinarith [mul_le_mul_of_nonneg_left (hk n) e]
    obtain ⟨D,A,hA,b⟩ := (criterion (fun n => θ n (k n)) ε he).mpr ⟨p,r⟩
    refine ⟨fun n a d => D n ⟨a.1,a.2 (k n)⟩ ⟨d.1,d.2 (k n)⟩,A,hA,?_⟩
    filter_upwards [b] with n t
    intro x e a d u v
    exact t x e _ _ ⟨u.1,u.2 _⟩ ⟨v.1,v.2 _⟩

#print axioms unlimited
end
end NativeHopfSup
