import NativeHopfSkewRate
namespace NativeHopfMany
open NativeHopfSkew NativeHopfSkewRate NativeWords Real Filter
open NativeHopfDirected (phase)
open NativeHopfEchoMinimax (chord)
noncomputable section
variable {ι : Type}

abbrev Data (ι : Type) := ℝ × (ι → ℝ)
def valid (θ : ι → ℝ) (ε x : ℝ) (a : Data ι) :=
  |a.1-(phase x).re| ≤ ε ∧ ∀ i, |a.2 i-proj (θ i) (phase x)| ≤ ε

def extend (θ : ι → ℝ) (k : ι) (a : ℂ) : Data ι :=
  (a.re,fun i => cos (θ i)*a.re + sin (θ i)/sin (θ k)*(a.im-cos (θ k)*a.re))

theorem simulate (θ : ι → ℝ) (k : ι) (h : ∀ i, |sin (θ i)| ≤ |sin (θ k)|)
    (ε x : ℝ) (a : ℂ) (ha : fits (θ k) ε x a) :
    valid θ (3*ε) x (extend θ k a) := by
  obtain ⟨u,v⟩ := ha
  have p := (abs_nonneg _).trans u
  refine ⟨by change |a.re-(phase x).re| ≤ _; linarith,?_⟩
  intro i
  let t := sin (θ i)/sin (θ k)
  have b : |t| ≤ 1 ∧ t*sin (θ k) = sin (θ i) := by
    by_cases z : sin (θ k) = 0
    · have j : sin (θ i) = 0 := by simpa [z] using h i
      simp [t,z,j]
    · unfold t
      rw [abs_div,div_mul_cancel₀ _ z]
      exact ⟨(div_le_one (abs_pos.mpr z)).mpr (h i),rfl⟩
  let r := a.re-(phase x).re
  let s := a.im-proj (θ k) (phase x)
  have eq : (extend θ k a).2 i - proj (θ i) (phase x) =
      cos (θ i)*r + t*(s-cos (θ k)*r) := by
    change cos (θ i)*a.re + t*(a.im-cos (θ k)*a.re) - _ = _
    unfold r s proj
    rw [← b.2]
    ring
  have bound (y : ℝ) : |cos y*r| ≤ ε := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_cos_le_one y) u (abs_nonneg _) zero_le_one
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul t]
  have f := (abs_sub s (cos (θ k)*r)).trans (add_le_add v (bound _))
  linarith [bound (θ i),mul_le_mul b.1 f (abs_nonneg _) zero_le_one]

def many (D : ℕ → Data ι → Data ι → ℝ) (θ : ℕ → ι → ℝ) (ε : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x e : ℝ, ∀ a b : Data ι,
    valid (θ n) (ε n) (x+e) a → valid (θ n) (ε n) (x+2*e) b →
      |D n a b - chord x| ≤ C*windowRate n

theorem criterionMany (θ : ℕ → ι → ℝ) (k : ℕ → ι)
    (h : ∀ n i, |sin (θ n i)| ≤ |sin (θ n (k n))|)
    (ε : ℕ → ℝ) (he : ∀ᶠ n in atTop, 0 ≤ ε n) :
    (∃ D, many D θ ε) ↔ (∀ᶠ n in atTop, 0 < |sin (θ n (k n))|) ∧
      controlled (fun n => ε n / |sin (θ n (k n))|) := by
  constructor
  · rintro ⟨D,C,hC,b⟩
    have r : reliable (fun n a d => D n (extend (θ n) (k n) a) (extend (θ n) (k n) d))
        (fun n => θ n (k n)) (fun n => ε n/3) := by
      refine ⟨C,hC,?_⟩
      filter_upwards [b] with n t
      intro x e a d u v
      have j := simulate _ _ (h n) _ _ _ u
      have l := simulate _ _ (h n) _ _ _ v
      rw [show 3*(ε n/3) = ε n by ring] at j l
      exact t _ _ _ _ j l
    have p : ∀ᶠ n in atTop, 0 ≤ ε n/3 := by
      filter_upwards [he] with n u
      positivity
    obtain ⟨g,A,hA,a⟩ := (criterion _ _ p).mp ⟨_,r⟩
    refine ⟨g,3*A,by positivity,?_⟩
    filter_upwards [a] with n u
    rw [show ε n / |sin (θ n (k n))| = 3*(ε n/3/|sin (θ n (k n))|) by ring,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),mul_assoc]
    exact mul_le_mul_of_nonneg_left u (by norm_num)
  · intro u
    obtain ⟨D,C,hC,b⟩ := (criterion (fun n => θ n (k n)) ε he).mpr u
    refine ⟨fun n a d => D n ⟨a.1,a.2 (k n)⟩ ⟨d.1,d.2 (k n)⟩,C,hC,?_⟩
    filter_upwards [b] with n t
    intro x e a d p q
    exact t x e _ _ ⟨p.1,p.2 _⟩ ⟨q.1,q.2 _⟩

#print axioms simulate
#print axioms criterionMany
end
end NativeHopfMany
