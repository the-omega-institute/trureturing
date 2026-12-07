/- GID: D5/S3/Observer/Conditioning/PathMatchingClockEnvelope
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/PathMatchingClockEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The support of fractional path matchings is affine in the first vertex capacity and attained by endpoint exchanges. -/
import Mathlib.Tactic

noncomputable section

namespace D5.S3.Observer.Conditioning.PathMatchingClockEnvelope

/-- Attainable weighted scores. The current edge receives x from the remaining
capacity b. Its other endpoint has capacity 1−x available for the next edge. -/
def Score (allowed : ℝ → ℝ → Prop) : List ℝ → ℝ → ℝ → Prop
  | [], _, s => s = 0
  | w :: ws, b, s => ∃ x t, 0 ≤ x ∧ x ≤ b ∧ allowed b x ∧
      Score allowed ws (1-x) t ∧ s = w*x + t

/-- The intercept and marginal value of first-vertex capacity. -/
def coefficients : List ℝ → ℝ × ℝ
  | [] => (0, 0)
  | w :: ws =>
    let (base, gain) := coefficients ws
    (base+gain, max 0 (w-gain))

/-- The proposed support at a path and its remaining first capacity. -/
def value (point : List ℝ × ℝ) : ℝ :=
  (coefficients point.1).1 + point.2 * (coefficients point.1).2

/-- All fractional scores obey the bound. Endpoint choices attain it, and
a binary assignment attains the bound exactly at the stated endpoints or zero marginal value. -/
def Optimal (weights : List ℝ) (capacity best : ℝ) : Prop :=
  (∀ s, Score (fun _ _ => True) weights capacity s → s ≤ best) ∧
  Score (fun b x => x=0 ∨ x=b) weights capacity best ∧
  (Score (fun _ x => x=0 ∨ x=1) weights capacity best ↔
    capacity=0 ∨ capacity=1 ∨ (coefficients weights).2=0)

private theorem endpoint_binary (ws : List ℝ) (b s : ℝ) (hb : b=0 ∨ b=1)
    (hs : Score (fun c x => x=0 ∨ x=c) ws b s) :
    Score (fun _ x => x=0 ∨ x=1) ws b s := by
  induction ws generalizing b s with
  | nil => exact hs
  | cons w ws ih =>
    obtain ⟨x,t,hx,hxb,hend,ht,heq⟩ := hs
    have hbit : x=0 ∨ x=1 := hend.elim Or.inl (fun h => h ▸ hb)
    refine ⟨x,t,hx,hxb,hbit,ih (1-x) t ?_ ht,heq⟩
    rcases hbit with h | h <;> simp [h]

private theorem support (ws : List ℝ) (b : ℝ) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1) :
    (∀ s, Score (fun _ _ => True) ws b s → s ≤ (coefficients ws).1 + b*(coefficients ws).2) ∧
    Score (fun c x => x=0 ∨ x=c) ws b ((coefficients ws).1 + b*(coefficients ws).2) := by
  induction ws generalizing b with
  | nil => simp [Score, coefficients]
  | cons w ws ih =>
    obtain ⟨B,G,he⟩ : ∃ B G, coefficients ws = (B,G) := ⟨_,_,rfl⟩
    simp only [coefficients, he]
    constructor
    · intro s h
      obtain ⟨x,t,hx,hxb,_,ht,rfl⟩ := h
      have hrest := (ih (1-x) (by linarith) (by linarith)).1 t ht
      rw [he] at hrest
      dsimp only at hrest
      by_cases hw : w ≤ G
      · rw [max_eq_left (sub_nonpos.mpr hw)]
        nlinarith only [hrest, mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr hw)]
      · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hw))]
        nlinarith only [hrest, mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr (le_of_not_ge hw))]
    · by_cases hw : w ≤ G
      · rw [max_eq_left (sub_nonpos.mpr hw)]
        have hrest := (ih 1 (by norm_num) (by norm_num)).2
        rw [he] at hrest
        refine ⟨0,B+G,le_rfl,hb₀,Or.inl rfl,?_,by ring⟩
        simpa using hrest
      · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hw))]
        have hrest := (ih (1-b) (by linarith) (by linarith)).2
        rw [he] at hrest
        exact ⟨b,B+(1-b)*G,hb₀,le_rfl,Or.inr rfl,hrest,by ring⟩

private theorem binary_capacity (ws : List ℝ) (b s : ℝ) (hb : 0≤b) (ht : b<1) :
    Score (fun _ x => x=0 ∨ x=1) ws b s ↔ Score (fun _ x => x=0 ∨ x=1) ws 0 s := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    constructor
    · rintro ⟨x,t,hx,hxb,hbit,rest,eq⟩
      have x₀ : x=0 := hbit.resolve_right (by intro e; linarith)
      exact ⟨x,t,hx,by linarith,hbit,rest,eq⟩
    · rintro ⟨x,t,hx,hx₀,hbit,rest,eq⟩
      exact ⟨x,t,hx,hx₀.trans hb,hbit,rest,eq⟩

private theorem unrestricted (ws : List ℝ) (b s : ℝ)
    (h : Score (fun _ x => x=0 ∨ x=1) ws b s) : Score (fun _ _ => True) ws b s := by
  induction ws generalizing b s with
  | nil => exact h
  | cons w ws ih =>
    obtain ⟨x,t,hx,hxb,_,rest,eq⟩ := h
    exact ⟨x,t,hx,hxb,trivial,ih (1-x) t rest,eq⟩

private theorem gain_nonneg (ws : List ℝ) : 0≤(coefficients ws).2 := by
  cases ws with
  | nil => exact le_rfl
  | cons w ws => exact le_max_left _ _

/-- The exact support for arbitrary signed edge weights and any initial capacity
in the unit interval, with an exact criterion for a binary optimizer. -/
theorem sharp_path_envelope (point : List ℝ × ℝ)
    (h₀ : 0 ≤ point.2) (h₁ : point.2 ≤ 1) :
    Optimal point.1 point.2 (value point) := by
  obtain ⟨upper,attains⟩ := support point.1 point.2 h₀ h₁
  refine ⟨upper,attains,?_⟩
  constructor
  · intro binary
    by_cases z : point.2=0
    · exact Or.inl z
    by_cases one : point.2=1
    · exact Or.inr (Or.inl one)
    right; right
    have atZero := (binary_capacity _ _ _ h₀ (lt_of_le_of_ne h₁ one)).mp binary
    have bound := (support point.1 0 le_rfl (by norm_num)).1 _ (unrestricted _ _ _ atZero)
    change (coefficients point.1).1+point.2*(coefficients point.1).2 ≤ _ at bound
    have vanish : point.2*(coefficients point.1).2=0 := by
      nlinarith only [bound,mul_nonneg h₀ (gain_nonneg point.1)]
    exact (mul_eq_zero.mp vanish).resolve_left z
  · rintro (z|one|zeroGain)
    · exact endpoint_binary _ _ _ (Or.inl z) attains
    · exact endpoint_binary _ _ _ (Or.inr one) attains
    · by_cases one : point.2=1
      · exact endpoint_binary _ _ _ (Or.inr one) attains
      apply (binary_capacity _ _ _ h₀ (lt_of_le_of_ne h₁ one)).mpr
      have atZero := endpoint_binary _ _ _ (Or.inl rfl) (support point.1 0 le_rfl (by norm_num)).2
      simpa [value,zeroGain] using atZero

end D5.S3.Observer.Conditioning.PathMatchingClockEnvelope
