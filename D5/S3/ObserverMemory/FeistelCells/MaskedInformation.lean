/- GID: D5/S3/ObserverMemory/FeistelCells/MaskedInformation
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/MaskedInformation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Under uniform masks a record step reveals d - b(n_t)(1 - H(1/4)) bits. -/

import D5.S3.Entropy.ConditionalEntropy
import D5.S3.Entropy.Forgetting.CapacityMonotone
import D5.S3.Entropy.MutualInformation
import D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum
import D5.S3.ObserverMemory.FeistelCells.ReadingTime

/-!
# What the public record tells about the masked private words

The initial state and the auxiliary randomness `a` of the flux have an arbitrary joint weight `μ`.
The `T` masks are independent of them, independent of each other and uniform. The flux at time `t`
is `σ a h`, where `h` is the list of all public words up to time `t`. For a finite horizon this is
the most general flux rule that depends on the public past and on auxiliary randomness. The
observer sees all public words and all fluxes, and in addition any function `g a` of the auxiliary
randomness: `g` constant means that it stays hidden, `g = id` that it is known. The horizon `T` is
arbitrary, and the record runs up to time `T + 1`, the last tick that the masks determine. Laws of
random variables are `pushforward` laws of the sample weight.

* `pushforward_mul_sum`: the mean of a function of a random variable.
* `masked_process`: with zero masks the masked run is the run of the ring cell, and the public words
  follow the recursion `n_(t+2) = n_t + F (n_(t+1), u_(t+1)) + E_(t+1)`.
* `public_step_law`: the sample weight has total mass `∑ μ`; for `1 ≤ t ≤ T` the private word `u_t`
  is uniform and independent of the public past, the next public word has the conditional law of the
  reading, and it has `stepBits n_t = d - b(n_t) (1 - H(1/4))` bits of conditional entropy.
* `posterior_privateWords`: given any longer record the private word `u_t` is uniform on the words
  with the observed reading; given the record up to `T + 1` the private words `u_1, …, u_T` are
  independent.
* `information_privateWords`: the mean conditional entropy of a public step is the mean of
  `stepBits n_t`; every later record carries this information about `u_t`; the information about
  `u_1, …, u_T` adds up.
-/

set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.MaskedInformation

open D5.S3.Entropy.MaxEntropy D5.S3.Entropy.ConditionalEntropy D5.S3.Divergence.ChainRule
open D5.S3.Divergence.ClassicalDPI D5.S3.Entropy.MutualInformation
open D5.S3.Entropy.Forgetting.CapacityMonotone
open D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open D5.S3.ObserverMemory.FeistelCells.ReadingTime
open D5.S3.ObserverMemory.FeistelCells.ReadingSpectrum

-- Laws of random variables with values in arbitrary types decide equality classically; the
-- statements below involve no other decidability instance.
set_option linter.style.openClassical false
open scoped Classical

section Law

variable {Ω β γ : Type*} [Fintype Ω]

/-- The law of `X` under the weight `P`. -/
private noncomputable def law (P : Ω → ℝ) (X : Ω → β) (b : β) : ℝ := ∑ ω with X ω = b, P ω

omit [Fintype Ω] in
/-- `Finset.mem_filter` for whichever decision procedure occurs in the goal. -/
private lemma mem_filter' {p : Ω → Prop} {h : DecidablePred p} {s : Finset Ω} {ω : Ω} :
    ω ∈ @Finset.filter Ω p h s ↔ ω ∈ s ∧ p ω := Finset.mem_filter

private lemma sum_law_pair (P : Ω → ℝ) (X : Ω → β) (Y : Ω → γ) (b : β) (S : Finset γ) :
    ∑ c ∈ S, law P (fun ω => (X ω, Y ω)) (b, c) = ∑ ω with X ω = b ∧ Y ω ∈ S, P ω := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun ω => X ω = b ∧ Y ω ∈ S)
    (t := S) (g := Y) (fun ω hω => (mem_filter'.1 hω).2.2) P]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr (Finset.ext fun ω => ?_) fun _ _ => rfl
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (mem_filter'.1 h).2
    exact mem_filter'.2
      ⟨mem_filter'.2 ⟨Finset.mem_univ _, h1, by rw [h2]; exact hc⟩, h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := mem_filter'.1 h
    exact mem_filter'.2 ⟨Finset.mem_univ _, Prod.ext (mem_filter'.1 h1).2.1 h2⟩

private lemma marginal_law [Fintype γ] (P : Ω → ℝ) (X : Ω → β) (Y : Ω → γ) (b : β) :
    marginal (law P fun ω => (X ω, Y ω)) b = law P X b := by
  rw [marginal, sum_law_pair]
  simp [law]

private lemma sum_law_mul [Fintype β] (P : Ω → ℝ) (X : Ω → β) (φ : β → ℝ) :
    ∑ b, law P X b * φ b = ∑ ω, P ω * φ (X ω) := by
  rw [← Finset.sum_fiberwise Finset.univ X fun ω => P ω * φ (X ω)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [law, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [(Finset.mem_filter.1 hω).2]

private lemma exists_of_law_ne_zero {P : Ω → ℝ} {X : Ω → β} {b : β} (h : law P X b ≠ 0) :
    ∃ ω, X ω = b := by
  obtain ⟨ω, hω, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨ω, (Finset.mem_filter.1 hω).2⟩

private lemma law_unit (P : Ω → ℝ) (Y : Ω → γ) (c : γ) :
    law P (fun ω => ((), Y ω)) ((), c) = law P Y c := by
  refine Finset.sum_congr (Finset.ext fun ω => ?_) fun _ _ => rfl
  refine mem_filter'.trans (Iff.trans ?_ mem_filter'.symm)
  exact and_congr_right fun _ => ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext rfl h⟩

private lemma law_swap (P : Ω → ℝ) (X : Ω → β) (Y : Ω → γ) (b : β) (c : γ) :
    law P (fun ω => (X ω, Y ω)) (b, c) = law P (fun ω => (Y ω, X ω)) (c, b) :=
  Finset.sum_congr (Finset.ext fun _ => mem_filter'.trans (Iff.trans
    (and_congr_right fun _ => by simp only [Prod.mk.injEq, and_comm]) mem_filter'.symm))
    fun _ _ => rfl

private lemma law_ne_zero {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (X : Ω → β) {ω : Ω} (hω : P ω ≠ 0) :
    law P X (X ω) ≠ 0 := by
  have h1 : P ω ≤ law P X (X ω) :=
    Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)
  have h2 : 0 < P ω := lt_of_le_of_ne (hP ω) (Ne.symm hω)
  exact (h2.trans_le h1).ne'

/-- The mutual information of two functions of the sample, as a mean over samples. -/
private lemma mutualInformation_law [Fintype β] [Fintype γ] (P : Ω → ℝ) (X : Ω → β) (Y : Ω → γ) :
    mutualInformation (law P fun ω => (X ω, Y ω)) = ∑ ω, P ω *
      Real.log (law P (fun ω => (X ω, Y ω)) (X ω, Y ω) / (law P X (X ω) * law P Y (Y ω))) := by
  have h1 : ∀ c, marginal (fun r : γ × β => law P (fun ω => (X ω, Y ω)) (r.2, r.1)) c =
      law P Y c := by
    intro c
    rw [← marginal_law P Y X, marginal, marginal]
    exact Finset.sum_congr rfl fun b _ => law_swap P X Y b c
  rw [mutualInformation, klDivergence, ← sum_law_mul P (fun ω => (X ω, Y ω)) fun q =>
    Real.log (law P (fun ω => (X ω, Y ω)) q / (law P X q.1 * law P Y q.2))]
  exact Finset.sum_congr rfl fun q _ => by rw [marginal_law, h1]

private lemma conditionalEntropy_eq_sum [Fintype β] [Fintype γ] (P : Ω → ℝ) (X : Ω → β) (Y : Ω → γ)
    (φ : β → ℝ) (h : ∀ ω, law P X (X ω) ≠ 0 →
      shannonEntropy (conditional (law P fun ω => (X ω, Y ω)) (X ω)) = φ (X ω)) :
    conditionalEntropy (law P fun ω => (X ω, Y ω)) = ∑ ω, P ω * φ (X ω) := by
  rw [← sum_law_mul, conditionalEntropy]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [marginal_law]
  by_cases hb : law P X b = 0
  · rw [hb, zero_mul, zero_mul]
  · obtain ⟨ω, rfl⟩ := exists_of_law_ne_zero hb
    rw [h ω hb]

private lemma law_eq_pushforward (P : Ω → ℝ) (X : Ω → β) : law P X = pushforward X P := by
  funext b
  rw [law, pushforward, Finset.sum_filter]

/-- **The mean of a function of a random variable.** For a weight `P` on a finite sample space and
`X` with finitely many values, summing `φ` against the pushforward law of `X` gives the
`P`-weighted sum of `φ ∘ X`. -/
theorem pushforward_mul_sum [Fintype β] (P : Ω → ℝ) (X : Ω → β) (φ : β → ℝ) :
    ∑ b, pushforward X P b * φ b = ∑ ω, P ω * φ (X ω) := by
  rw [← law_eq_pushforward]
  exact sum_law_mul P X φ

end Law

section Process

variable {d : ℕ}

/-- The run with the masks `Δ 0, Δ 1, …` and a flux chosen from the public past. The first component
is the public record, most recent entry first; it starts with `[n, p]`. -/
def maskedPlay (σ : List (Bits d) → Bits d) (Δ : ℕ → Word d) (s : State d) :
    ℕ → List (Bits d) × State d
  | 0 => ([s.2.1, s.1], s)
  | t + 1 =>
    let q := maskedPlay σ Δ s t
    let s' := maskedTick (Δ t) (σ q.1) q.2
    (s'.2.1 :: q.1, s')

/-- With zero masks this is the run of the unmasked cell. -/
private theorem maskedPlay_zero (σ : List (Bits d) → Bits d) (s : State d) (t : ℕ) :
    maskedPlay σ (fun _ _ => 0) s t = play gates turn σ s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : ∀ E s, maskedTick (fun _ => 0) E s = tick (gates (d := d)) turn E s := by
      intro E s
      have h1 : ∀ m : Fin 4, m ^^^ 0 = m := by decide
      simp only [maskedTick, tick, h1]
    simp only [maskedPlay, play, ih, h]

/-- The private words `u`, `R (u + Δ 0)`, … produced by the masks. -/
def words (u : Word d) (Δ : ℕ → Word d) : ℕ → Word d
  | 0 => u
  | t + 1 => turn fun k => words u Δ t k ^^^ Δ t k

private lemma maskedPlay_private (σ : List (Bits d) → Bits d) (Δ : ℕ → Word d) (s : State d)
    (t : ℕ) : (maskedPlay σ Δ s t).2.2.2 = words s.2.2 Δ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [words, ← ih]; rfl

private lemma maskedPlay_position (σ : List (Bits d) → Bits d) (Δ : ℕ → Word d) (s : State d)
    (t : ℕ) : (maskedPlay σ Δ s (t + 1)).2.2.1 = (maskedPlay σ Δ s t).2.1 +
      gates (words s.2.2 Δ t) (maskedPlay σ Δ s t).2.2.1 + σ (maskedPlay σ Δ s t).1 := by
  rw [← maskedPlay_private σ]; rfl

private lemma maskedPlay_congr {σ : List (Bits d) → Bits d} {Δ Δ' : ℕ → Word d} {s : State d}
    {t : ℕ} (h : ∀ i < t, gates (words s.2.2 Δ' i) (maskedPlay σ Δ s i).2.2.1 =
      gates (words s.2.2 Δ i) (maskedPlay σ Δ s i).2.2.1) :
    (maskedPlay σ Δ' s t).1 = (maskedPlay σ Δ s t).1 ∧
      (maskedPlay σ Δ' s t).2.1 = (maskedPlay σ Δ s t).2.1 ∧
      (maskedPlay σ Δ' s t).2.2.1 = (maskedPlay σ Δ s t).2.2.1 := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun i hi => h i (by omega)
    have h4 : (maskedPlay σ Δ' s (t + 1)).2.2.1 = (maskedPlay σ Δ s (t + 1)).2.2.1 := by
      rw [maskedPlay_position, maskedPlay_position, h1, h2, h3, h t (by omega)]
    refine ⟨?_, h3, h4⟩
    change (maskedPlay σ Δ' s (t + 1)).2.2.1 :: (maskedPlay σ Δ' s t).1 =
      (maskedPlay σ Δ s (t + 1)).2.2.1 :: (maskedPlay σ Δ s t).1
    rw [h4, h1]

/-- Samples: auxiliary randomness, initial state, and the masks of the first `T` ticks. -/
abbrev Sample (𝒜 : Type*) (d T : ℕ) := (𝒜 × State d) × (Fin T → Word d)

variable {𝒜 𝒢 : Type*} {T : ℕ}

/-- The masks of a sample, continued by zero after the horizon. -/
def masks (w : Fin T → Word d) : ℕ → Word d := fun t => if h : t < T then w ⟨t, h⟩ else fun _ => 0

/-- The private word `u_t`. -/
def privateWord (t : ℕ) (ω : Sample 𝒜 d T) : Word d := words ω.1.2.2.2 (masks ω.2) t

/-- The public word `n_t`. -/
def position (σ : 𝒜 → List (Bits d) → Bits d) (t : ℕ) (ω : Sample 𝒜 d T) : Bits d :=
  (maskedPlay (σ ω.1.1) (masks ω.2) ω.1.2 t).2.2.1

/-- The flux `E_t`, chosen from the auxiliary randomness and the public past. -/
def flux (σ : 𝒜 → List (Bits d) → Bits d) (t : ℕ) (ω : Sample 𝒜 d T) : Bits d :=
  σ ω.1.1 (maskedPlay (σ ω.1.1) (masks ω.2) ω.1.2 t).1

/-- What the observer knows just before the tick `t`: a function `g` of the auxiliary randomness,
the word `p`, the public words `n_0, …, n_t` and the fluxes `E_0, …, E_t`. -/
def publicPast (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d) (t : ℕ) (ω : Sample 𝒜 d T) :
    (𝒢 × Bits d) × (Fin (t + 1) → Bits d) × (Fin (t + 1) → Bits d) :=
  ((g ω.1.1, ω.1.2.1), (fun i => position σ i ω), fun i => flux σ i ω)

/-- The weight of a sample: the initial state and the auxiliary randomness have the joint weight
`μ`, and the masks are independent of them, independent of each other and uniform on `4 ^ d`
words. -/
noncomputable def mass (μ : 𝒜 × State d → ℝ) (T : ℕ) (ω : Sample 𝒜 d T) : ℝ :=
  μ ω.1 / ((4 : ℝ) ^ d) ^ T

private lemma position_succ_succ (σ : 𝒜 → List (Bits d) → Bits d) (t : ℕ) (ω : Sample 𝒜 d T) :
    position σ (t + 2) ω = position σ t ω + gates (privateWord (t + 1) ω) (position σ (t + 1) ω) +
      flux σ (t + 1) ω :=
  maskedPlay_position (σ ω.1.1) (masks ω.2) ω.1.2 (t + 1)

private lemma publicPast_position {g : 𝒜 → 𝒢} {σ : 𝒜 → List (Bits d) → Bits d} {t i : ℕ}
    {ω ω' : Sample 𝒜 d T} (h : publicPast g σ t ω = publicPast g σ t ω') (hi : i ≤ t) :
    position σ i ω = position σ i ω' :=
  congrFun (congrArg (fun x => x.2.1) h) ⟨i, Nat.lt_succ_of_le hi⟩

private lemma publicPast_flux {g : 𝒜 → 𝒢} {σ : 𝒜 → List (Bits d) → Bits d} {t i : ℕ}
    {ω ω' : Sample 𝒜 d T} (h : publicPast g σ t ω = publicPast g σ t ω') (hi : i ≤ t) :
    flux σ i ω = flux σ i ω' :=
  congrFun (congrArg (fun x => x.2.2) h) ⟨i, Nat.lt_succ_of_le hi⟩

private lemma publicPast_congr (g : 𝒜 → 𝒢) {σ : 𝒜 → List (Bits d) → Bits d} {t : ℕ}
    {ω ω' : Sample 𝒜 d T} (h1 : ω'.1 = ω.1)
    (h : ∀ i < t, gates (privateWord i ω') (position σ i ω) =
      gates (privateWord i ω) (position σ i ω)) :
    publicPast g σ t ω' = publicPast g σ t ω := by
  obtain ⟨x, w⟩ := ω
  obtain ⟨x', w'⟩ := ω'
  subst h1
  have key : ∀ i ≤ t, _ := fun i hi => maskedPlay_congr (σ := σ x'.1) (Δ := masks w)
    (Δ' := masks w') (s := x'.2) (t := i) fun j hj => h j (by omega)
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact (key i (Nat.le_of_lt_succ i.isLt)).2.2
  · exact congrArg (σ x'.1) (key i (Nat.le_of_lt_succ i.isLt)).1

private lemma privateWord_zero {ω ω' : Sample 𝒜 d T} (h : ω'.1 = ω.1) :
    privateWord 0 ω' = privateWord 0 ω := by
  simp only [privateWord, words, h]

private lemma publicPast_reading {g : 𝒜 → 𝒢} {σ : 𝒜 → List (Bits d) → Bits d} {t t' : ℕ}
    {ω ω' : Sample 𝒜 d T} (h : publicPast g σ t' ω = publicPast g σ t' ω') (ht : 1 ≤ t)
    (htt : t < t') : gates (privateWord t ω) (position σ t ω) =
      gates (privateWord t ω') (position σ t ω) := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  have h1 := publicPast_position h (i := j + 2) (by omega)
  rw [position_succ_succ, position_succ_succ, ← publicPast_position h (i := j) (by omega),
    ← publicPast_position h (i := j + 1) (by omega), ← publicPast_flux h (i := j + 1) (by omega)]
    at h1
  exact add_left_cancel (add_right_cancel h1)

private lemma mass_nonneg {μ : 𝒜 × State d → ℝ} (hμ : ∀ x, 0 ≤ μ x) (ω : Sample 𝒜 d T) :
    0 ≤ mass μ T ω := div_nonneg (hμ _) (by positivity)

/-- **The masked run.** With zero masks the masked run is the run of the ring cell for every flux
strategy, and the public words of a sample follow the recursion
`n_(t+2) = n_t + F (n_(t+1), u_(t+1)) + E_(t+1)` with the masked private words. -/
theorem masked_process :
    (∀ (σ : List (Bits d) → Bits d) (s : State d) (t : ℕ),
      maskedPlay σ (fun _ _ => 0) s t = play gates turn σ s t) ∧
    ∀ (σ : 𝒜 → List (Bits d) → Bits d) (t : ℕ) (ω : Sample 𝒜 d T),
      position σ (t + 2) ω = position σ t ω + gates (privateWord (t + 1) ω) (position σ (t + 1) ω) +
        flux σ (t + 1) ω :=
  ⟨maskedPlay_zero, position_succ_succ⟩

variable [NeZero d]

private lemma readingCount_eq_card (n v : Bits d) :
    readingCount n v = (Finset.univ.filter fun u : Word d => gates u n = v).card := by
  rw [readingCount, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

private lemma readingCount_pos (n v : Bits d) : 0 < readingCount n v := by
  rw [(reading_spectrum n).1 v]
  positivity

private lemma words_bijective (u : Word d) :
    Function.Bijective fun (w : Fin T → Word d) (i : Fin T) => words u (masks w) (i + 1) := by
  refine Finite.injective_iff_bijective.1 fun w w' h => ?_
  have h1 : ∀ t ≤ T, words u (masks w) t = words u (masks w') t := by
    intro t ht
    rcases t with _ | t
    · rfl
    · exact congrFun h ⟨t, ht⟩
  funext i
  have h2 := h1 (i + 1) i.isLt
  rw [words, words, h1 i i.isLt.le] at h2
  have h3 := (masked_reading_spectrum.1 (words u (masks w') i)).injective h2
  simpa [masks] using h3

/-- The private words `u_1, …, u_T`. -/
def privateHistory (ω : Sample 𝒜 d T) : Fin T → Word d := fun i => privateWord (i + 1) ω

/-- Every permutation of the values of `u_1, …, u_T` is a symmetry of the masks. -/
private lemma exists_resample (π : Equiv.Perm (Fin T → Word d)) :
    ∃ Θ : Equiv.Perm (Sample 𝒜 d T), (∀ ω, (Θ ω).1 = ω.1) ∧
      ∀ ω, privateHistory (Θ ω) = π (privateHistory ω) := by
  let e : Word d → (Fin T → Word d) ≃ (Fin T → Word d) :=
    fun u => Equiv.ofBijective _ (words_bijective u)
  refine ⟨Equiv.prodShear (Equiv.refl _) fun x => (e x.2.2.2).trans (π.trans (e x.2.2.2).symm),
    fun ω => rfl, fun ω => ?_⟩
  exact Equiv.apply_symm_apply (e ω.1.2.2.2) (π (e ω.1.2.2.2 ω.2))

variable [Fintype 𝒜]

private lemma law_history_congr (μ : 𝒜 × State d → ℝ) {β : Type*} (X : Sample 𝒜 d T → β) (x : β)
    (w w' : Fin T → Word d)
    (hX : ∀ ω ω' : Sample 𝒜 d T, ω'.1 = ω.1 → privateHistory ω = w → privateHistory ω' = w' →
      (X ω = x ↔ X ω' = x)) :
    law (mass μ T) (fun ω => (X ω, privateHistory ω)) (x, w) =
      law (mass μ T) (fun ω => (X ω, privateHistory ω)) (x, w') := by
  obtain ⟨Θ, h1, h2⟩ := exists_resample (𝒜 := 𝒜) (Equiv.swap w w')
  refine Finset.sum_equiv Θ (fun ω => ?_) fun ω _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    have h4 : privateHistory (Θ ω) = w' ↔ privateHistory ω = w := by
      rw [h2, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    rw [h4]
    exact and_congr_left fun h => hX ω (Θ ω) (h1 ω) h (h4.2 h)
  · rw [mass, mass, h1]

private lemma law_word_congr (μ : 𝒜 × State d → ℝ) {β : Type*} (X : Sample 𝒜 d T → β) (x : β)
    {t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (u u' : Word d)
    (hX : ∀ ω ω' : Sample 𝒜 d T, ω'.1 = ω.1 →
      (∀ i, i ≤ T → i ≠ t → privateWord i ω' = privateWord i ω) →
      privateWord t ω = u → privateWord t ω' = u' → (X ω = x ↔ X ω' = x)) :
    law (mass μ T) (fun ω => (X ω, privateWord t ω)) (x, u) =
      law (mass μ T) (fun ω => (X ω, privateWord t ω)) (x, u') := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  let F : Fin T → Equiv.Perm (Word d) := fun i =>
    if i = ⟨j, htT⟩ then Equiv.swap u u' else Equiv.refl _
  obtain ⟨Θ, h1, h2⟩ := exists_resample (𝒜 := 𝒜) (Equiv.piCongrRight F)
  have key : ∀ ω (i : Fin T), privateWord (i + 1) (Θ ω) = F i (privateWord (i + 1) ω) :=
    fun ω i => congrFun (h2 ω) i
  have h3 : ∀ ω, privateWord (j + 1) (Θ ω) = Equiv.swap u u' (privateWord (j + 1) ω) := by
    intro ω
    have h := key ω ⟨j, htT⟩
    rwa [show F ⟨j, htT⟩ = Equiv.swap u u' from ite_eq_left rfl] at h
  have h4 : ∀ ω i, i ≤ T → i ≠ j + 1 → privateWord i (Θ ω) = privateWord i ω := by
    intro ω i hi hij
    rcases i with _ | i
    · exact privateWord_zero (h1 ω)
    · have h := key ω ⟨i, hi⟩
      rwa [show F ⟨i, hi⟩ = Equiv.refl _ from
        ite_eq_right fun h => hij (by rw [Fin.mk.injEq] at h; rw [h])] at h
  refine Finset.sum_equiv Θ (fun ω => ?_) fun ω _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    have h5 : privateWord (j + 1) (Θ ω) = u' ↔ privateWord (j + 1) ω = u := by
      rw [h3, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    rw [h5]
    exact and_congr_left fun h => hX ω (Θ ω) (h1 ω) (h4 ω) h (h5.2 h)
  · rw [mass, mass, h1]

private lemma card_word : (Finset.univ : Finset (Word d)).card = 4 ^ d := by
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- For `t ≥ 1` the private word is uniform and independent of the public past. -/
private lemma law_past_word (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d)
    {t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (x) (u : Word d) :
    law (mass μ T) (fun ω => (publicPast g σ t ω, privateWord t ω)) (x, u) =
      law (mass μ T) (publicPast g σ t) x / 4 ^ d := by
  have h1 : ∀ u', law (mass μ T) (fun ω => (publicPast g σ t ω, privateWord t ω)) (x, u') =
      law (mass μ T) (fun ω => (publicPast g σ t ω, privateWord t ω)) (x, u) := by
    intro u'
    refine law_word_congr μ _ x ht htT u' u fun ω ω' h1 h2 _ _ => ?_
    rw [publicPast_congr g h1 fun i hi => by rw [h2 i (by omega) (by omega)]]
  have h2 := marginal_law (mass μ T) (publicPast g σ t) (privateWord t) x
  rw [marginal, Finset.sum_congr rfl fun u' _ => h1 u', Finset.sum_const, card_word,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
  rw [← h2]
  field_simp

/-- The law of a public step given the public past. For `1 ≤ t ≤ T` the next public word equals
`v` with conditional probability `readingCount n_t (v - (n_(t-1) + E_t)) / 4 ^ d`. -/
private theorem conditional_position (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) {t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (ω : Sample 𝒜 d T)
    (hω : law (mass μ T) (publicPast g σ t) (publicPast g σ t ω) ≠ 0) :
    conditional (law (mass μ T) fun ω => (publicPast g σ t ω, position σ (t + 1) ω))
        (publicPast g σ t ω) =
      fun v => (readingCount (position σ t ω)
        (v - (position σ (t - 1) ω + flux σ t ω)) : ℝ) / 4 ^ d := by
  obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
  funext v
  rw [conditional, marginal_law, Nat.add_sub_cancel]
  have h1 : law (mass μ T) (fun ω => (publicPast g σ (j + 1) ω, position σ (j + 1 + 1) ω))
      (publicPast g σ (j + 1) ω, v) =
      ∑ u ∈ Finset.univ.filter fun u : Word d => gates u (position σ (j + 1) ω) =
          v - (position σ j ω + flux σ (j + 1) ω),
        law (mass μ T) (fun ω => (publicPast g σ (j + 1) ω, privateWord (j + 1) ω))
          (publicPast g σ (j + 1) ω, u) := by
    rw [sum_law_pair]
    refine Finset.sum_congr (Finset.ext fun ω' => ?_) fun _ _ => rfl
    refine mem_filter'.trans (Iff.trans ?_ mem_filter'.symm)
    refine and_congr_right fun _ => ?_
    rw [Prod.mk.injEq]
    refine and_congr_right fun h => ?_
    rw [position_succ_succ, publicPast_position h (Nat.le_succ j), publicPast_position h le_rfl,
      publicPast_flux h le_rfl, Finset.mem_filter, eq_sub_iff_add_eq]
    simp only [Finset.mem_univ, true_and]
    constructor <;> rintro rfl <;> abel
  rw [h1, Finset.sum_congr rfl fun u _ => law_past_word μ g σ ht htT _ u, Finset.sum_const,
    nsmul_eq_mul, readingCount_eq_card]
  field_simp

/-- The entropy of a public step given the public past. For `1 ≤ t ≤ T` and every value of the
public past of nonzero weight, the next public word has exactly
`stepBits n_t = d - b(n_t) (1 - H(1/4))` bits of conditional entropy. -/
private theorem entropy_conditional_position (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) {t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) (ω : Sample 𝒜 d T)
    (hω : law (mass μ T) (publicPast g σ t) (publicPast g σ t ω) ≠ 0) :
    shannonEntropy (conditional
        (law (mass μ T) fun ω => (publicPast g σ t ω, position σ (t + 1) ω))
        (publicPast g σ t ω)) = stepBits (position σ t ω) * Real.log 2 := by
  rw [conditional_position μ g σ ht htT ω hω, (entropy_reading.2 _).1]

/-- The last public word of a public past. -/
private def lastWord {t : ℕ}
    (x : (𝒢 × Bits d) × (Fin (t + 1) → Bits d) × (Fin (t + 1) → Bits d)) : Bits d :=
  x.2.1 (Fin.last t)

/-- The mean conditional entropy of a public step made at time `t ≥ 1` is the mean of
`stepBits n_t`. -/
private theorem conditionalEntropy_position [Fintype 𝒢] (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) {t : ℕ} (ht : 1 ≤ t) (htT : t ≤ T) :
    conditionalEntropy (law (mass μ T) fun ω => (publicPast g σ t ω, position σ (t + 1) ω)) =
      (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2 := by
  rw [conditionalEntropy_eq_sum (mass μ T) (publicPast g σ t) (position σ (t + 1))
    (fun x => stepBits (lastWord x) * Real.log 2)
    fun ω hω => entropy_conditional_position μ g σ ht htT ω hω, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => (mul_assoc _ _ _).symm

/-- The joint law of a longer record and one private word. -/
private lemma law_record_word (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) {t t' : ℕ} (ht : 1 ≤ t) (htt : t < t') (htT : t' ≤ T + 1)
    (ω : Sample 𝒜 d T) (u : Word d) :
    law (mass μ T) (fun ω => (publicPast g σ t' ω, privateWord t ω)) (publicPast g σ t' ω, u) =
      if gates u (position σ t ω) = gates (privateWord t ω) (position σ t ω) then
        law (mass μ T) (publicPast g σ t') (publicPast g σ t' ω) *
          (readingCount (position σ t ω) (gates (privateWord t ω) (position σ t ω)) : ℝ)⁻¹
      else 0 := by
  set L := law (mass μ T) (fun ω => (publicPast g σ t' ω, privateWord t ω)) with hL
  have h1 : ∀ u, gates u (position σ t ω) ≠ gates (privateWord t ω) (position σ t ω) →
      L (publicPast g σ t' ω, u) = 0 := by
    intro u hu
    refine Finset.sum_eq_zero fun ω' hω' => ?_
    obtain ⟨h2, h3⟩ := Prod.mk.inj (Finset.mem_filter.1 hω').2
    exact absurd (by rw [publicPast_reading h2.symm ht htt, h3]) hu
  have h2 : ∀ u, gates u (position σ t ω) = gates (privateWord t ω) (position σ t ω) →
      L (publicPast g σ t' ω, u) = L (publicPast g σ t' ω, privateWord t ω) := by
    intro u hu
    refine law_word_congr μ _ _ ht (by omega) _ _ fun ω₁ ω₂ h3 h4 h5 h6 => ?_
    constructor
    · intro h7
      rw [← h7]
      refine publicPast_congr g h3 fun i hi => ?_
      by_cases hit : i = t
      · subst hit
        rw [h5, h6, publicPast_position h7 (by omega), hu]
      · rw [h4 i (by omega) hit]
    · intro h7
      rw [← h7]
      refine publicPast_congr g h3.symm fun i hi => ?_
      by_cases hit : i = t
      · subst hit
        rw [h5, h6, publicPast_position h7 (by omega), hu]
      · rw [h4 i (by omega) hit]
  have h3 : law (mass μ T) (publicPast g σ t') (publicPast g σ t' ω) =
      readingCount (position σ t ω) (gates (privateWord t ω) (position σ t ω)) *
        L (publicPast g σ t' ω, privateWord t ω) := by
    rw [← marginal_law (mass μ T) (publicPast g σ t') (privateWord t), marginal, ← hL,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ fun u : Word d =>
        gates u (position σ t ω) = gates (privateWord t ω) (position σ t ω),
      Finset.sum_congr rfl fun u hu => h2 u (Finset.mem_filter.1 hu).2,
      Finset.sum_eq_zero fun u hu => h1 u (Finset.mem_filter.1 hu).2, add_zero, Finset.sum_const,
      nsmul_eq_mul, readingCount_eq_card]
  split_ifs with hu
  · have h4 : (readingCount (position σ t ω) (gates (privateWord t ω) (position σ t ω)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (readingCount_pos _ _).ne'
    rw [h2 u hu, h3]
    field_simp
  · exact h1 u hu

/-- The posterior of a private word. Let `1 ≤ t < t' ≤ T + 1`. Given the whole public record up
to time `t'`, the private word `u_t` is uniform on the words with the observed reading at `n_t`. -/
private theorem conditional_privateWord (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) {t t' : ℕ} (ht : 1 ≤ t) (htt : t < t') (htT : t' ≤ T + 1)
    (ω : Sample 𝒜 d T)
    (hω : law (mass μ T) (publicPast g σ t') (publicPast g σ t' ω) ≠ 0) :
    conditional (law (mass μ T) fun ω => (publicPast g σ t' ω, privateWord t ω))
        (publicPast g σ t' ω) =
      fun u => if gates u (position σ t ω) = gates (privateWord t ω) (position σ t ω) then
        (readingCount (position σ t ω) (gates (privateWord t ω) (position σ t ω)) : ℝ)⁻¹
      else 0 := by
  funext u
  rw [conditional, marginal_law, law_record_word μ g σ ht htt htT]
  split_ifs
  · field_simp
  · exact zero_div _

/-- The joint law of the record up to time `T + 1` and all private words `u_1, …, u_T`. -/
private lemma law_record_history (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) (ω : Sample 𝒜 d T) (w : Fin T → Word d) :
    law (mass μ T) (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω))
        (publicPast g σ (T + 1) ω, w) =
      if ∀ i : Fin T, gates (w i) (position σ (i + 1) ω) =
          gates (privateWord (i + 1) ω) (position σ (i + 1) ω) then
        law (mass μ T) (publicPast g σ (T + 1)) (publicPast g σ (T + 1) ω) *
          ∏ i : Fin T, (readingCount (position σ (i + 1) ω)
            (gates (privateWord (i + 1) ω) (position σ (i + 1) ω)) : ℝ)⁻¹
      else 0 := by
  set L := law (mass μ T) (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) with hL
  let good : (Fin T → Word d) → Prop := fun w => ∀ i : Fin T,
    gates (w i) (position σ (i + 1) ω) = gates (privateWord (i + 1) ω) (position σ (i + 1) ω)
  have h1 : ∀ w, ¬ good w → L (publicPast g σ (T + 1) ω, w) = 0 := by
    intro w hw
    refine Finset.sum_eq_zero fun ω' hω' => ?_
    obtain ⟨h2, h3⟩ := Prod.mk.inj (Finset.mem_filter.1 hω').2
    refine absurd (fun i => ?_) hw
    rw [publicPast_reading h2.symm (Nat.le_add_left 1 i) (by omega), ← h3]
    rfl
  have h2 : ∀ w, good w →
      L (publicPast g σ (T + 1) ω, w) = L (publicPast g σ (T + 1) ω, privateHistory ω) := by
    intro w hw
    refine law_history_congr μ _ _ _ _ fun ω₁ ω₂ h3 h5 h6 => ?_
    have h7 : ∀ i, 1 ≤ i → i < T + 1 → gates (privateWord i ω₁) (position σ i ω) =
        gates (privateWord i ω₂) (position σ i ω) := by
      intro i hi1 hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h8 : privateWord (j + 1) ω₁ = w ⟨j, by omega⟩ := congrFun h5 ⟨j, by omega⟩
      have h9 : privateWord (j + 1) ω₂ = privateWord (j + 1) ω := congrFun h6 ⟨j, by omega⟩
      rw [h8, h9]
      exact hw ⟨j, by omega⟩
    constructor
    · intro h8
      rw [← h8]
      refine publicPast_congr g h3 fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [privateWord_zero h3]
      · rw [publicPast_position h8 (by omega), h7 i hi0 hi]
    · intro h8
      rw [← h8]
      refine publicPast_congr g h3.symm fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [privateWord_zero h3]
      · rw [publicPast_position h8 (by omega), h7 i hi0 hi]
  have hcard : (Finset.univ.filter good).card = ∏ i : Fin T, readingCount (position σ (i + 1) ω)
      (gates (privateWord (i + 1) ω) (position σ (i + 1) ω)) := by
    have h : Finset.univ.filter good = Fintype.piFinset fun i : Fin T =>
        Finset.univ.filter fun u : Word d => gates u (position σ (i + 1) ω) =
          gates (privateWord (i + 1) ω) (position σ (i + 1) ω) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, good]
    rw [h, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ => by rw [readingCount_eq_card]
  have h3 : law (mass μ T) (publicPast g σ (T + 1)) (publicPast g σ (T + 1) ω) =
      (∏ i : Fin T, (readingCount (position σ (i + 1) ω)
        (gates (privateWord (i + 1) ω) (position σ (i + 1) ω)) : ℝ)) *
        L (publicPast g σ (T + 1) ω, privateHistory ω) := by
    rw [← marginal_law (mass μ T) (publicPast g σ (T + 1)) privateHistory, marginal, ← hL,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ good,
      Finset.sum_congr rfl fun u hu => h2 u (Finset.mem_filter.1 hu).2,
      Finset.sum_eq_zero fun u hu => h1 u (Finset.mem_filter.1 hu).2, add_zero, Finset.sum_const,
      nsmul_eq_mul, hcard, Nat.cast_prod]
  split_ifs with hu
  · have h4 : (∏ i : Fin T, (readingCount (position σ (i + 1) ω)
        (gates (privateWord (i + 1) ω) (position σ (i + 1) ω)) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (readingCount_pos _ _).ne'
    rw [h2 w hu, h3, Finset.prod_inv_distrib]
    field_simp
  · exact h1 w hu

/-- The posterior of the private history. Given the public record up to time `T + 1`, the
private words `u_1, …, u_T` are independent, and each `u_t` is uniform on the words with the
observed reading at `n_t`. -/
private theorem conditional_privateHistory (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) (ω : Sample 𝒜 d T)
    (hω : law (mass μ T) (publicPast g σ (T + 1)) (publicPast g σ (T + 1) ω) ≠ 0) :
    conditional (law (mass μ T) fun ω => (publicPast g σ (T + 1) ω, privateHistory ω))
        (publicPast g σ (T + 1) ω) =
      fun w => ∏ i : Fin T, if gates (w i) (position σ (i + 1) ω) =
          gates (privateWord (i + 1) ω) (position σ (i + 1) ω) then
        (readingCount (position σ (i + 1) ω)
          (gates (privateWord (i + 1) ω) (position σ (i + 1) ω)) : ℝ)⁻¹
      else 0 := by
  funext w
  rw [conditional, marginal_law, law_record_history μ g σ]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => ite_eq_left (h i)]
    field_simp
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [zero_div, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]

private lemma sum_mass (μ : 𝒜 × State d → ℝ) : ∑ ω, mass μ T ω = ∑ x, μ x := by
  have h : (Fintype.card (Fin T → Word d) : ℝ) = ((4 : ℝ) ^ d) ^ T := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mass]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h]
  field_simp

private lemma law_const (μ : 𝒜 × State d → ℝ) (hμ : ∑ x, μ x = 1) :
    law (mass μ T) (fun _ => ()) () = 1 := by
  simp only [law, Finset.filter_true]
  rw [sum_mass, hμ]

private lemma law_history (μ : 𝒜 × State d → ℝ) (hμ : ∑ x, μ x = 1) (w : Fin T → Word d) :
    law (mass μ T) privateHistory w = ∏ _i : Fin T, ((4 : ℝ) ^ d)⁻¹ := by
  have h1 : ∀ w', law (mass μ T) (fun ω => ((), privateHistory ω)) ((), w') =
      law (mass μ T) (fun ω => ((), privateHistory ω)) ((), w) := fun w' =>
    law_history_congr μ (fun _ => ()) () w' w fun _ _ _ _ _ => Iff.rfl
  have h2 := marginal_law (mass μ T) (fun _ => ()) privateHistory ()
  rw [marginal, Finset.sum_congr rfl fun u' _ => h1 u', Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ← Finset.card_univ, card_word, nsmul_eq_mul,
    law_const μ hμ, law_unit] at h2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  push_cast at h2
  exact eq_inv_of_mul_eq_one_right h2

private lemma law_word (μ : 𝒜 × State d → ℝ) (hμ : ∑ x, μ x = 1) {t : ℕ} (ht : 1 ≤ t)
    (htT : t ≤ T) (u : Word d) : law (mass μ T) (privateWord t) u = ((4 : ℝ) ^ d)⁻¹ := by
  have h1 : ∀ u', law (mass μ T) (fun ω => ((), privateWord t ω)) ((), u') =
      law (mass μ T) (fun ω => ((), privateWord t ω)) ((), u) := fun u' =>
    law_word_congr μ (fun _ => ()) () ht htT u' u fun _ _ _ _ _ _ => Iff.rfl
  have h2 := marginal_law (mass μ T) (fun _ => ()) (privateWord t) ()
  rw [marginal, Finset.sum_congr rfl fun u' _ => h1 u', Finset.sum_const, card_word, nsmul_eq_mul,
    law_const μ hμ, law_unit] at h2
  push_cast at h2
  exact eq_inv_of_mul_eq_one_right h2

/-- The mean of `log (4 ^ d / count)` over a uniform private word. -/
private lemma sum_mass_log (μ : 𝒜 × State d → ℝ) (σ : 𝒜 → List (Bits d) → Bits d) {t : ℕ}
    (ht : 1 ≤ t) (htT : t ≤ T) :
    ∑ ω, mass μ T ω * Real.log (4 ^ d * (readingCount (position σ t ω)
        (gates (privateWord t ω) (position σ t ω)) : ℝ)⁻¹) =
      (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2 := by
  let g : 𝒜 → Unit := fun _ => ()
  have h1 : ∀ n : Bits d, ∑ u : Word d, Real.log (4 ^ d * (readingCount n (gates u n) : ℝ)⁻¹) =
      4 ^ d * (stepBits n * Real.log 2) := by
    intro n
    have h2 : ∀ u : Word d, Real.log (4 ^ d * (readingCount n (gates u n) : ℝ)⁻¹) =
        2 * d * Real.log 2 - Real.log (readingCount n (gates u n)) := by
      intro u
      have h3 : (readingCount n (gates u n) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (readingCount_pos _ _).ne'
      have h5 : Real.log ((4 : ℝ) ^ d) = 2 * d * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.log_pow]
        push_cast
        ring
      rw [Real.log_mul (by positivity) (inv_ne_zero h3), Real.log_inv, h5]
      ring
    rw [Finset.sum_congr rfl fun u _ => h2 u, Finset.sum_sub_distrib, (entropy_reading.2 _).2,
      Finset.sum_const, card_word, nsmul_eq_mul]
    push_cast
    ring
  have h2 := sum_law_mul (mass μ T) (fun ω => (publicPast g σ t ω, privateWord t ω)) fun q =>
    Real.log (4 ^ d * (readingCount (lastWord q.1) (gates q.2 (lastWord q.1)) : ℝ)⁻¹)
  have h3 := sum_law_mul (mass μ T) (publicPast g σ t) fun x => stepBits (lastWord x) * Real.log 2
  refine h2.symm.trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Eq.trans ?_ (h3.trans (Finset.sum_congr rfl fun ω _ => (mul_assoc _ _ _).symm))
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun u _ => by rw [law_past_word μ g σ ht htT x u], ← Finset.mul_sum]
  have h4 : law (mass μ T) (publicPast g σ t) x / 4 ^ d * ∑ u : Word d,
      Real.log (4 ^ d * (readingCount (lastWord x) (gates u (lastWord x)) : ℝ)⁻¹) =
      law (mass μ T) (publicPast g σ t) x * (stepBits (lastWord x) * Real.log 2) := by
    rw [h1]
    field_simp
  exact h4

/-- All that the record ever tells about one private word. For `1 ≤ t < t' ≤ T + 1` the public
record up to time `t'` has mutual information `E[d - b(n_t) (1 - H(1/4))]` bits with `u_t`. The
value does not depend on `t'`: later ticks add nothing. -/
private theorem mutualInformation_privateWord [Fintype 𝒢] (μ : 𝒜 × State d → ℝ)
    (hμ : (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1) (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d)
    {t t' : ℕ} (ht : 1 ≤ t) (htt : t < t') (htT : t' ≤ T + 1) :
    mutualInformation (law (mass μ T) fun ω => (publicPast g σ t' ω, privateWord t ω)) =
      (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2 := by
  rw [mutualInformation_law, ← sum_mass_log μ σ ht (by omega)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h0 : mass μ T ω = 0
  · rw [h0, zero_mul, zero_mul]
  have h1 := law_ne_zero (mass_nonneg hμ.1) (publicPast g σ t') h0
  rw [law_record_word μ g σ ht htt htT, ite_eq_left rfl, law_word μ hμ.2 ht (by omega)]
  congr 2
  field_simp

/-- The information adds up along the private history. The public record up to time `T + 1` has
`∑_(t=1)^T E[d - b(n_t) (1 - H(1/4))]` bits of mutual information with `(u_1, …, u_T)`. -/
private theorem mutualInformation_privateHistory [Fintype 𝒢] (μ : 𝒜 × State d → ℝ)
    (hμ : (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1) (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d) :
    mutualInformation (law (mass μ T) fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) =
      ∑ t ∈ Finset.Icc 1 T, (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2 := by
  have h2 : ∑ t ∈ Finset.Icc 1 T, (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2 =
      ∑ i : Fin T, (∑ ω, mass μ T ω * stepBits (position σ (i + 1) ω)) * Real.log 2 := by
    rw [Fin.sum_univ_eq_sum_range fun i =>
      (∑ ω, mass μ T ω * stepBits (position σ (i + 1) ω)) * Real.log 2,
      Finset.range_eq_Ico, Finset.sum_Ico_add' fun i =>
      (∑ ω, mass μ T ω * stepBits (position σ i ω)) * Real.log 2]
    rfl
  rw [h2, mutualInformation_law,
    Finset.sum_congr rfl fun (i : Fin T) _ =>
      (sum_mass_log μ σ (Nat.le_add_left 1 i) i.isLt).symm,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum]
  by_cases h0 : mass μ T ω = 0
  · rw [h0, zero_mul, zero_mul]
  have h1 := law_ne_zero (mass_nonneg hμ.1) (publicPast g σ (T + 1)) h0
  have h3 : ∀ i : Fin T, (4 : ℝ) ^ d * (readingCount (position σ (i + 1) ω)
      (gates (privateWord (i + 1) ω) (position σ (i + 1) ω)) : ℝ)⁻¹ ≠ 0 := fun i =>
    mul_ne_zero (by positivity) (inv_ne_zero (Nat.cast_ne_zero.2 (readingCount_pos _ _).ne'))
  have h4 : ∀ i : Fin T, gates (privateHistory ω i) (position σ (i + 1) ω) =
      gates (privateWord (i + 1) ω) (position σ (i + 1) ω) := fun i => rfl
  rw [law_record_history μ g σ, ite_eq_left h4, law_history μ hμ.2,
    ← Real.log_prod fun i _ => h3 i, Finset.prod_mul_distrib]
  congr 2
  rw [mul_div_mul_left _ _ h1, div_eq_mul_inv, ← Finset.prod_inv_distrib, mul_comm]
  simp only [inv_inv]

/-- **The law of a public step.** The sample weight has total mass `∑ μ`. For `1 ≤ t ≤ T` the
private word `u_t` is uniform on the `4 ^ d` words and independent of the public past; and for every
value of the public past of nonzero weight the next public word equals `v` with conditional
probability `readingCount n_t (v - (n_(t-1) + E_t)) / 4 ^ d`, so that it has exactly
`stepBits n_t = d - b(n_t) (1 - H(1/4))` bits of conditional entropy. -/
theorem public_step_law (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢) (σ : 𝒜 → List (Bits d) → Bits d) :
    ∑ ω : Sample 𝒜 d T, mass μ T ω = ∑ x, μ x ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ T →
      (∀ x (u : Word d), pushforward (fun ω => (publicPast g σ t ω, privateWord t ω)) (mass μ T)
        (x, u) = pushforward (publicPast g σ t) (mass μ T) x / 4 ^ d) ∧
      ∀ ω : Sample 𝒜 d T, pushforward (publicPast g σ t) (mass μ T) (publicPast g σ t ω) ≠ 0 →
        conditional (pushforward (fun ω => (publicPast g σ t ω, position σ (t + 1) ω)) (mass μ T))
            (publicPast g σ t ω) =
          (fun v => (readingCount (position σ t ω)
            (v - (position σ (t - 1) ω + flux σ t ω)) : ℝ) / 4 ^ d) ∧
        shannonEntropy (conditional
            (pushforward (fun ω => (publicPast g σ t ω, position σ (t + 1) ω)) (mass μ T))
            (publicPast g σ t ω)) = stepBits (position σ t ω) * Real.log 2 := by
  refine ⟨sum_mass μ, fun t ht htT => ⟨fun x u => ?_, fun ω hω => ?_⟩⟩
  · simp only [← law_eq_pushforward]
    exact law_past_word μ g σ ht htT x u
  · simp only [← law_eq_pushforward] at hω ⊢
    exact ⟨conditional_position μ g σ ht htT ω hω, entropy_conditional_position μ g σ ht htT ω hω⟩

/-- **The posterior of the private words.** Let `1 ≤ t < t' ≤ T + 1`. Given the whole public record
up to time `t'`, the private word `u_t` is uniform on the words with the observed reading at `n_t`.
Given the public record up to time `T + 1`, the private words `u_1, …, u_T` are independent, each
uniform on the words with its observed reading. -/
theorem posterior_privateWords (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) :
    (∀ t t' : ℕ, 1 ≤ t → t < t' → t' ≤ T + 1 → ∀ ω : Sample 𝒜 d T,
      pushforward (publicPast g σ t') (mass μ T) (publicPast g σ t' ω) ≠ 0 →
      conditional (pushforward (fun ω => (publicPast g σ t' ω, privateWord t ω)) (mass μ T))
          (publicPast g σ t' ω) =
        fun u => if gates u (position σ t ω) = gates (privateWord t ω) (position σ t ω) then
          (readingCount (position σ t ω) (gates (privateWord t ω) (position σ t ω)) : ℝ)⁻¹
        else 0) ∧
    ∀ ω : Sample 𝒜 d T,
      pushforward (publicPast g σ (T + 1)) (mass μ T) (publicPast g σ (T + 1) ω) ≠ 0 →
      conditional (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T))
          (publicPast g σ (T + 1) ω) =
        fun w => ∏ i : Fin T, if gates (w i) (position σ (i + 1) ω) =
            gates (privateWord (i + 1) ω) (position σ (i + 1) ω) then
          (readingCount (position σ (i + 1) ω)
            (gates (privateWord (i + 1) ω) (position σ (i + 1) ω)) : ℝ)⁻¹
        else 0 := by
  refine ⟨fun t t' ht htt htT ω hω => ?_, fun ω hω => ?_⟩
  · simp only [← law_eq_pushforward] at hω ⊢
    exact conditional_privateWord μ g σ ht htt htT ω hω
  · simp only [← law_eq_pushforward] at hω ⊢
    exact conditional_privateHistory μ g σ ω hω

/-- **The information about the private words.** For `1 ≤ t ≤ T` the mean conditional entropy of the
public step made at time `t` is the mean of `stepBits n_t`. For a probability weight `μ` and
`1 ≤ t < t' ≤ T + 1` the public record up to time `t'` has mutual information
`E[d - b(n_t) (1 - H(1/4))]` bits with `u_t`, whatever `t'`, and the record up to time `T + 1` has
`∑_(t=1)^T E[d - b(n_t) (1 - H(1/4))]` bits of mutual information with `(u_1, …, u_T)`. -/
theorem information_privateWords [Fintype 𝒢] (μ : 𝒜 × State d → ℝ) (g : 𝒜 → 𝒢)
    (σ : 𝒜 → List (Bits d) → Bits d) :
    (∀ t : ℕ, 1 ≤ t → t ≤ T →
      conditionalEntropy
          (pushforward (fun ω => (publicPast g σ t ω, position σ (t + 1) ω)) (mass μ T)) =
        (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2) ∧
    ((∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 →
      (∀ t t' : ℕ, 1 ≤ t → t < t' → t' ≤ T + 1 →
        mutualInformation
            (pushforward (fun ω => (publicPast g σ t' ω, privateWord t ω)) (mass μ T)) =
          (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2) ∧
      mutualInformation
          (pushforward (fun ω => (publicPast g σ (T + 1) ω, privateHistory ω)) (mass μ T)) =
        ∑ t ∈ Finset.Icc 1 T, (∑ ω, mass μ T ω * stepBits (position σ t ω)) * Real.log 2) := by
  simp only [← law_eq_pushforward]
  exact ⟨fun t ht htT => conditionalEntropy_position μ g σ ht htT, fun hμ =>
    ⟨fun t t' ht htt htT => mutualInformation_privateWord μ hμ g σ ht htt htT,
      mutualInformation_privateHistory μ hμ g σ⟩⟩

end Process

end D5.S3.ObserverMemory.FeistelCells.MaskedInformation
