/- GID: D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues
   generality: I
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/OrthantLocalityValues
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact orthant locality radii in dimensions two to nine and twelve, and when pairs suffice. -/

/-
admission_basis: escape-witness.
escape_witness: le_delta_of_pow, three_le_delta and four_le_delta (private): robust sign codes
  transfer from every odd integer vector to every width; delta_two_eight_le (private): the
  punctured-cover refutation bounds the width-two game at d = 8. All are on the live paths of
  the public theorems below.
delta_bounds: proof_shape: content (the robust codes and the sphere-covering count in every
  dimension); consumer: delta_values.
delta_values: proof_shape: content; consumer: localityRadius_even_values.
localityRadius_even_values: proof_shape: content; consumer: the preregistered radius question
  (issue 46681, item 6).
localityRadius_eq_pairBound_iff: proof_shape: content; consumer: the preregistered question.
localityRadius_sub_pairBound: proof_shape: content; consumer: the preregistered question.
Every private helper lies on the live path of one of these theorems.
Direct dependencies: OrthantLocalityBounds of this delivery, EightWordPuncturedCover.result of
  this delivery, and pinned Mathlib.
-/

module

public import D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
public import Mathlib.Data.Nat.Choose.Basic
import D5.S3.Combinatorics.Hamming.EightWordPuncturedCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Robust codes bound the sign game `δ_n(d)` from below, and the sphere-covering count bounds
`δ_2(d)` from above. A sign matrix with `d` rows whose rows force `max_i (A s)_i ≥ k` for every
odd vector `s` gives `δ_n(d) ≥ k` for every `n ≥ 2`. The `2^j` sign vectors of length `j`
give `δ_n(d) ≥ j` whenever `2^j ≤ d` and `j ≡ d (mod 2)`, and the covering codes of lengths `5`
and `6` give `δ_n(d) ≥ 3` for odd `d ≥ 7` and `δ_n(d) ≥ 4` for even `d ≥ 12`. If
`d V(d,ρ) < 2^d` then `δ_2(d) ≤ d - 2ρ - 2`. The case `d = 8` instead uses that eight
radius-two Hamming balls never cover `F_2^8` minus a point (`EightWordPuncturedCover.result`).
That kernel-checked enumeration is needed only for the clauses `d = 8` of `delta_values` and
`localityRadius_even_values`; the proofs of `delta_bounds`, `localityRadius_eq_pairBound_iff` and
`localityRadius_sub_pairBound` do not use it.

`delta_bounds` states these bounds for every dimension. `delta_values` gives `δ_n(d)` for
`d = 2, …, 9, 12` and every `n ≥ 2`, and `localityRadius_even_values` gives the radius for every
even `n`. `localityRadius_eq_pairBound_iff` says the pair bound is exact if and only if `n` is odd
or `d ∈ {2, 3, 5}`, and `localityRadius_sub_pairBound` shows that the excess over the pair bound
is unbounded in `d`. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues

open Finset
open D5.S3.ConceptDynamics.Sufficiency.OrthantLocality (localityRadius)
open D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds

variable {n d : ℕ}

/-- Odd integer vectors with `|s_k| ≤ n - 1`. -/
private abbrev Box (n d : ℕ) (s : Fin d → ℤ) : Prop := ∀ k, Odd (s k) ∧ |s k| ≤ (n : ℤ) - 1

/-- Sign vectors in `{±1}^d`. -/
private abbrev Signs (d : ℕ) (s : Fin d → ℤ) : Prop := ∀ k, s k = 1 ∨ s k = -1

private theorem box_two_of_signs {s : Fin d → ℤ} (hs : Signs d s) : Box 2 d s := fun k => by
  rcases hs k with h | h <;> rw [h] <;> exact ⟨by decide, by norm_num⟩

private theorem le_delta_iff (hn : 2 ≤ n) (hd : 0 < d) (k : ℤ) :
    k ≤ delta n d ↔ ∃ A : Fin d → Fin d → ℤˣ, ∀ s, Box n d s → ∃ i, k ≤ ∑ j, (A i j : ℤ) * s j := by
  have h := delta_isGreatest hn hd
  refine ⟨fun hk => ?_, fun hk => h.2 hk⟩
  obtain ⟨A, hA⟩ := h.1
  exact ⟨A, fun s hs => (hA s hs).imp fun i hi => hk.trans hi⟩

private theorem delta_le_iff (hn : 2 ≤ n) (hd : 0 < d) (k : ℤ) :
    delta n d ≤ k ↔ ∀ A : Fin d → Fin d → ℤˣ, ∃ s, Box n d s ∧ ∀ i, ∑ j, (A i j : ℤ) * s j ≤ k := by
  have h := delta_isGreatest hn hd
  constructor
  · intro hk A
    by_contra hc
    push Not at hc
    have : k + 1 ≤ delta n d := h.2 ⟨A, fun s hs => (hc s hs).imp fun i hi => by omega⟩
    omega
  · intro hk
    by_contra hc
    push Not at hc
    obtain ⟨A, hA⟩ := h.1
    obtain ⟨s, hs, hsA⟩ := hk A
    obtain ⟨i, hi⟩ := hA s hs
    have := hsA i
    omega

private theorem le_eps_iff (hd : 0 < d) (k : ℤ) :
    k ≤ eps d ↔ ∃ (A : Fin d → Fin d → ℤˣ) (σ : Fin d → ℤˣ), ∀ s, Signs d s →
      (∃ i, k ≤ ∑ j, (A i j : ℤ) * s j) ∨ k ≤ ∑ j, (σ j : ℤ) * s j - 4 := by
  have h := eps_isGreatest hd
  refine ⟨fun hk => ?_, fun hk => h.2 hk⟩
  obtain ⟨A, σ, hA⟩ := h.1
  exact ⟨A, σ, fun s hs => (hA s hs).imp (fun ⟨i, hi⟩ => ⟨i, hk.trans hi⟩) hk.trans⟩

private theorem eps_le_iff (hd : 0 < d) (k : ℤ) :
    eps d ≤ k ↔ ∀ (A : Fin d → Fin d → ℤˣ) (σ : Fin d → ℤˣ), ∃ s, Signs d s ∧
      (∀ i, ∑ j, (A i j : ℤ) * s j ≤ k) ∧ ∑ j, (σ j : ℤ) * s j - 4 ≤ k := by
  have h := eps_isGreatest hd
  constructor
  · intro hk A σ
    by_contra hc
    push Not at hc
    have : k + 1 ≤ eps d := h.2 ⟨A, σ, fun s hs => by
      by_cases hall : ∀ i, ∑ j, (A i j : ℤ) * s j ≤ k
      · exact Or.inr (by have := hc s hs hall; omega)
      · push Not at hall
        exact Or.inl (hall.imp fun i hi => by omega)⟩
    omega
  · intro hk
    by_contra hc
    push Not at hc
    obtain ⟨A, σ, hA⟩ := h.1
    obtain ⟨s, hs, hsA, hsσ⟩ := hk A σ
    rcases hA s hs with ⟨i, hi⟩ | hi
    · have := hsA i; omega
    · omega

private theorem no_punctured_cover (C : Fin 8 → Fin 8 → Bool) (σ : Fin 8 → Bool) :
    ∃ x : Fin 8 → Bool, x ≠ σ ∧ ∀ i, 2 < hammingDist x (C i) := by
  by_contra h
  push Not at h
  exact D5.S3.Combinatorics.Hamming.EightWordPuncturedCover.result ⟨C, σ, h⟩

private theorem sum_odd_card {ι : Type*} (s : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ s, Odd (f i)) :
    ∃ m, ∑ i ∈ s, f i = 2 * m + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨m, hm⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    obtain ⟨t, ht⟩ := hf a (Finset.mem_insert_self a s)
    refine ⟨m + t, ?_⟩
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hm, ht]
    push_cast; ring

/-- Merging columns into odd groups and repeating rows keeps a robust code robust. -/
private theorem robust_transfer {ι κ : Type*} [Fintype κ] [DecidableEq κ] (C : ι → κ → ℤˣ) (k : ℤ)
    (hC : ∀ x : κ → ℤ, (∀ j, Odd (x j)) → ∃ i, k ≤ ∑ j, (C i j : ℤ) * x j)
    (f : Fin d → ι) (hf : Function.Surjective f) (g : Fin d → κ)
    (hg : ∀ j, Odd (univ.filter fun c => g c = j).card) :
    ∀ s : Fin d → ℤ, (∀ c, Odd (s c)) → ∃ i, k ≤ ∑ c, (C (f i) (g c) : ℤ) * s c := by
  intro s hs
  let x : κ → ℤ := fun j => ∑ c ∈ univ.filter (fun c => g c = j), s c
  have hx : ∀ j, Odd (x j) := fun j => by
    obtain ⟨m, hm⟩ := sum_odd_card (univ.filter fun c => g c = j) s (fun c _ => hs c)
    obtain ⟨t, ht⟩ := hg j
    exact ⟨m + t, by simp only [x]; rw [hm, ht]; push_cast; ring⟩
  obtain ⟨i', hi'⟩ := hC x hx
  obtain ⟨i, rfl⟩ := hf i'
  refine ⟨i, hi'.trans_eq ?_⟩
  simp only [x, Finset.mul_sum]
  rw [← Finset.sum_fiberwise univ g (fun c => (C (f i) (g c) : ℤ) * s c)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.mp hc).2]

private theorem exists_surj {ι : Type*} [Fintype ι] [Nonempty ι] (h : Fintype.card ι ≤ d) :
    ∃ f : Fin d → ι, Function.Surjective f := by
  classical
  let e := Fintype.equivFin ι
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  refine ⟨fun c => e.symm ⟨c.val % Fintype.card ι, Nat.mod_lt _ hpos⟩, fun i =>
    ⟨⟨(e i).val, by have := (e i).isLt; omega⟩, ?_⟩⟩
  simp [Nat.mod_eq_of_lt (e i).isLt]

/-- **Robust codes.** A code `C` whose rows force `max_i (C x)_i ≥ k` on every odd
`x`, with at most `d` rows, spreads over `d` columns grouped into odd-sized groups by `g`, and then
`δ_n(d) ≥ k` for every `n ≥ 2`. -/
private theorem le_delta_of_code {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    (hn : 2 ≤ n) (C : ι → κ → ℤˣ) (k : ℤ)
    (hC : ∀ x : κ → ℤ, (∀ j, Odd (x j)) → ∃ i, k ≤ ∑ j, (C i j : ℤ) * x j)
    (hι : Fintype.card ι ≤ d) (g : Fin d → κ)
    (hg : ∀ j, Odd (univ.filter fun c => g c = j).card) : k ≤ delta n d := by
  have hd : 0 < d := lt_of_lt_of_le Fintype.card_pos hι
  obtain ⟨f, hf⟩ := exists_surj hι
  rw [le_delta_iff hn hd]
  refine ⟨fun i c => C (f i) (g c), fun s hs => ?_⟩
  exact robust_transfer C k hC f hf g hg s fun c => (hs c).1

/-- Group the columns as `{0}, {1}, …, {j-2}, {j-1, …, d-1}`. -/
private def minGroup (j : ℕ) (hj : 0 < j) : Fin d → Fin j := fun c => ⟨min c.val (j - 1), by omega⟩

private theorem minGroup_odd (j : ℕ) (hj : 0 < j) (hjd : j ≤ d) (hpar : Even (d - j)) (m : Fin j) :
    Odd (univ.filter fun c : Fin d => minGroup j hj c = m).card := by
  by_cases hm : m.val = j - 1
  · have : univ.filter (fun c : Fin d => minGroup j hj c = m) = Finset.Ici ⟨j - 1, by omega⟩ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici, minGroup,
        Fin.ext_iff, Fin.le_iff_val_le_val, hm]
      constructor <;> intro h <;> omega
    rw [this, Fin.card_Ici]
    obtain ⟨t, ht⟩ := hpar
    exact ⟨t, by show d - (j - 1) = 2 * t + 1; omega⟩
  · have : univ.filter (fun c : Fin d => minGroup j hj c = m) = {⟨m.val, by omega⟩} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, minGroup,
        Fin.ext_iff]
      have := m.isLt
      constructor <;> intro h <;> omega
    rw [this, Finset.card_singleton]
    exact odd_one

private theorem product_robust (j : ℕ) :
    ∀ x : Fin j → ℤ, (∀ m, Odd (x m)) → ∃ ε : Fin j → ℤˣ, (j : ℤ) ≤ ∑ m, (ε m : ℤ) * x m := by
  intro x hx
  refine ⟨fun m => if 0 ≤ x m then 1 else -1, ?_⟩
  calc (j : ℤ) = ∑ _m : Fin j, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun m _ => by
        obtain ⟨t, ht⟩ := hx m
        by_cases h : 0 ≤ x m <;> simp [h] <;> omega

/-- The rows `±1` give `δ_n(d) ≥ 0` for `d ≥ 2`. -/
private theorem delta_nonneg (hn : 2 ≤ n) (hd : 2 ≤ d) : 0 ≤ delta n d := by
  rw [le_delta_iff hn (by omega)]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  refine ⟨fun i _ => if i = i0 then 1 else -1, fun s _ => ?_⟩
  by_cases h : 0 ≤ ∑ j, s j
  · exact ⟨i0, by simpa using h⟩
  · refine ⟨i1, ?_⟩
    have h01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
    simp only [h01, ↓reduceIte, Units.val_neg, Units.val_one, neg_mul, one_mul,
      Finset.sum_neg_distrib]
    linarith

/-- **All sign vectors.** If `2^j ≤ d` and `j ≡ d (mod 2)` then `δ_n(d) ≥ j` for every
`n ≥ 2`. -/
private theorem le_delta_of_pow (hn : 2 ≤ n) (j : ℕ) (hj : 2 ^ j ≤ d) (hpar : j % 2 = d % 2) :
    (j : ℤ) ≤ delta n d := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have : 2 ≤ d := by omega
    simpa using delta_nonneg hn this
  · have hjd : j < d := lt_of_lt_of_le (Nat.lt_two_pow_self) hj
    refine le_delta_of_code hn (fun (ε : Fin j → ℤˣ) (m : Fin j) => ε m) (j : ℤ)
      (product_robust j) ?_ (minGroup j hj0) (minGroup_odd j hj0 hjd.le ?_)
    · simpa [Fintype.card_fun, Fintype.card_units_int] using hj
    · rw [Nat.even_iff]; omega

/-! ## The codes `K(5,1)` and `K(6,1)` -/

/-- A radius-one covering code of length five with seven words. -/
private def codeFive : Fin 7 → Fin 5 → ℤˣ :=
  ![![1, 1, 1, 1, 1], ![-1, 1, 1, 1, 1], ![1, -1, 1, 1, 1], ![-1, -1, -1, -1, 1],
    ![-1, -1, -1, 1, -1], ![-1, -1, 1, -1, -1], ![1, 1, -1, -1, -1]]

/-- A radius-one covering code of length six with twelve words. -/
private def codeSix : Fin 12 → Fin 6 → ℤˣ :=
  ![![1, 1, 1, 1, 1, 1], ![-1, 1, 1, 1, 1, 1], ![1, 1, -1, 1, 1, 1], ![-1, -1, -1, -1, 1, 1],
    ![1, -1, 1, -1, -1, 1], ![-1, 1, -1, -1, -1, 1], ![1, -1, 1, -1, 1, -1],
    ![-1, 1, -1, -1, 1, -1], ![-1, -1, 1, 1, -1, -1], ![1, -1, -1, 1, -1, -1],
    ![-1, -1, -1, 1, -1, -1], ![1, 1, 1, -1, -1, -1]]

private theorem codeFive_robust :
    ∀ x : Fin 5 → ℤ, (∀ j, Odd (x j)) → ∃ i, (3 : ℤ) ≤ ∑ j, (codeFive i j : ℤ) * x j := by
  intro x hx
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6
  simp [Fin.sum_univ_five, codeFive] at h0 h1 h2 h3 h4 h5 h6
  obtain ⟨a0, e0⟩ := hx 0; obtain ⟨a1, e1⟩ := hx 1; obtain ⟨a2, e2⟩ := hx 2
  obtain ⟨a3, e3⟩ := hx 3; obtain ⟨a4, e4⟩ := hx 4
  -- the values are odd, so all are `≤ 1`, and that polytope lies in the box `|x_k| < 3`
  have b0 : x 0 = 1 ∨ x 0 = -1 := by omega
  have b1 : x 1 = 1 ∨ x 1 = -1 := by omega
  have b2 : x 2 = 1 ∨ x 2 = -1 := by omega
  have b3 : x 3 = 1 ∨ x 3 = -1 := by omega
  have b4 : x 4 = 1 ∨ x 4 = -1 := by omega
  -- the code covers `{±1}^5` with radius one
  rcases b0 with b0 | b0 <;> rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;>
    rcases b3 with b3 | b3 <;> rcases b4 with b4 | b4 <;> omega

private theorem codeSix_robust :
    ∀ x : Fin 6 → ℤ, (∀ j, Odd (x j)) → ∃ i, (4 : ℤ) ≤ ∑ j, (codeSix i j : ℤ) * x j := by
  intro x hx
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  have h5 := h 5; have h6 := h 6; have h7 := h 7; have h8 := h 8; have h9 := h 9
  have h10 := h 10; have h11 := h 11
  simp [Fin.sum_univ_six, codeSix] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨a0, e0⟩ := hx 0; obtain ⟨a1, e1⟩ := hx 1; obtain ⟨a2, e2⟩ := hx 2
  obtain ⟨a3, e3⟩ := hx 3; obtain ⟨a4, e4⟩ := hx 4; obtain ⟨a5, e5⟩ := hx 5
  -- the values are even, so all are `≤ 2`, and that polytope lies in the box `|x_k| < 3`
  have b0 : x 0 = 1 ∨ x 0 = -1 := by omega
  have b1 : x 1 = 1 ∨ x 1 = -1 := by omega
  have b2 : x 2 = 1 ∨ x 2 = -1 := by omega
  have b3 : x 3 = 1 ∨ x 3 = -1 := by omega
  have b4 : x 4 = 1 ∨ x 4 = -1 := by omega
  have b5 : x 5 = 1 ∨ x 5 = -1 := by omega
  -- the code covers `{±1}^6` with radius one
  rcases b0 with b0 | b0 <;> rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;>
    rcases b3 with b3 | b3 <;> rcases b4 with b4 | b4 <;> rcases b5 with b5 | b5 <;> omega

/-- The length-five code gives `δ_n(d) ≥ 3` for every odd `d ≥ 7` and `n ≥ 2`. -/
private theorem three_le_delta (hn : 2 ≤ n) (hd : 7 ≤ d) (hodd : Odd d) : 3 ≤ delta n d :=
  le_delta_of_code hn codeFive 3 codeFive_robust (by simpa using hd) (minGroup 5 (by norm_num))
    (minGroup_odd 5 (by norm_num) (by omega) (by obtain ⟨t, ht⟩ := hodd; exact ⟨t - 2, by omega⟩))

/-- The length-six code gives `δ_n(d) ≥ 4` for every even `d ≥ 12` and `n ≥ 2`. -/
private theorem four_le_delta (hn : 2 ≤ n) (hd : 12 ≤ d) (heven : Even d) : 4 ≤ delta n d :=
  le_delta_of_code hn codeSix 4 codeSix_robust (by simpa using hd) (minGroup 6 (by norm_num))
    (minGroup_odd 6 (by norm_num) (by omega) (by obtain ⟨t, ht⟩ := heven; exact ⟨t - 3, by omega⟩))

/-! ## Upper bounds -/

/-- `Ω_2 ⊆ Ω_n` gives `δ_n(d) ≤ δ_2(d)`. -/
private theorem delta_le_delta_two (hn : 2 ≤ n) (hd : 0 < d) : delta n d ≤ delta 2 d := by
  rw [delta_le_iff hn hd]
  intro A
  obtain ⟨s, hs, hsA⟩ := (delta_le_iff le_rfl hd (delta 2 d)).mp le_rfl A
  refine ⟨s, fun k => ?_, hsA⟩
  obtain ⟨h1, h2⟩ := hs k
  refine ⟨h1, h2.trans ?_⟩
  have : (2 : ℤ) ≤ n := by exact_mod_cast hn
  push_cast; linarith

/-- The Hamming ball volume `V(d, ρ) = ∑_{j ≤ ρ} C(d, j)`. -/
private def ballVol (d ρ : ℕ) : ℕ := ∑ j ∈ Finset.range (ρ + 1), d.choose j

private theorem card_disagree_le (a : Fin d → ℤˣ) (ρ : ℕ) :
    (univ.filter fun t : Fin d → ℤˣ => (univ.filter fun k => t k ≠ a k).card ≤ ρ).card ≤
      ballVol d ρ := by
  classical
  let D : (Fin d → ℤˣ) → Finset (Fin d) := fun t => univ.filter fun k => t k ≠ a k
  have hrec : ∀ t : Fin d → ℤˣ, t = fun k => if k ∈ D t then -a k else a k := fun t => by
    funext k
    by_cases hk : t k = a k
    · simp [D, hk]
    · have hmem : k ∈ D t := by simp [D, hk]
      simp only [hmem, ↓reduceIte]
      exact Int.units_ne_iff_eq_neg.mp hk
  calc _ ≤ ((range (ρ + 1)).biUnion fun j => powersetCard j (univ : Finset (Fin d))).card := by
        apply Finset.card_le_card_of_injOn D
        · intro t ht
          rw [Finset.mem_coe, Finset.mem_filter] at ht
          rw [Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨(D t).card, Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2),
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
        · intro t _ t' _ h
          rw [hrec t, hrec t', h]
    _ ≤ ∑ j ∈ range (ρ + 1), (powersetCard j (univ : Finset (Fin d))).card :=
        Finset.card_biUnion_le
    _ = ballVol d ρ := by simp [ballVol, Finset.card_powersetCard]

private theorem inner_eq (a t : Fin d → ℤˣ) :
    ∑ k, (a k : ℤ) * (t k : ℤ) = d - 2 * (univ.filter fun k => t k ≠ a k).card := by
  have : ∀ k, (a k : ℤ) * (t k : ℤ) = 1 - 2 * (if t k ≠ a k then 1 else 0) := fun k => by
    rcases Int.units_eq_one_or (a k) with h1 | h1 <;>
      rcases Int.units_eq_one_or (t k) with h2 | h2 <;>
        simp [h1, h2, show (1 : ℤˣ) ≠ -1 by decide]
  rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

/-- **Sphere covering.** If the balls of radii `ρ i` around the rows `a i` have total volume
below `2^d`, some sign vector is farther than `ρ i` from every row `a i`. -/
private theorem sphere {ι : Type*} [Fintype ι] (a : ι → Fin d → ℤˣ) (ρ : ι → ℕ)
    (h : ∑ i, ballVol d (ρ i) < 2 ^ d) :
    ∃ t : Fin d → ℤˣ, ∀ i, ∑ k, (a i k : ℤ) * t k ≤ (d : ℤ) - 2 * ρ i - 2 := by
  classical
  let B : ι → Finset (Fin d → ℤˣ) := fun i =>
    univ.filter fun t => (univ.filter fun k => t k ≠ a i k).card ≤ ρ i
  have hcard : (univ.biUnion B).card < (univ : Finset (Fin d → ℤˣ)).card := by
    calc _ ≤ ∑ i, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ i, ballVol d (ρ i) := Finset.sum_le_sum fun i _ => card_disagree_le (a i) (ρ i)
      _ < 2 ^ d := h
      _ = _ := by simp [Finset.card_univ, Fintype.card_units_int]
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨t, fun i => ?_⟩
  have hfar : ¬ (univ.filter fun k => t k ≠ a i k).card ≤ ρ i := fun hle =>
    ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [B, hle]⟩)
  rw [inner_eq (a i) t]
  omega

private theorem units_signs (t : Fin d → ℤˣ) : Signs d fun k => (t k : ℤ) := fun k => by
  rcases Int.units_eq_one_or (t k) with h | h <;> simp [h]

/-- **Sphere bound.** If `d · V(d, ρ) < 2^d` then `δ_2(d) ≤ d - 2ρ - 2`. -/
private theorem delta_two_le_of_sphere (hd : 0 < d) (ρ : ℕ) (h : d * ballVol d ρ < 2 ^ d) :
    delta 2 d ≤ (d : ℤ) - 2 * ρ - 2 := by
  rw [delta_le_iff le_rfl hd]
  intro A
  obtain ⟨t, ht⟩ := sphere A (fun _ => ρ) (by simpa using h)
  exact ⟨fun k => t k, box_two_of_signs (units_signs t), ht⟩

/-- The sphere-covering bound for `ε(d)`: rows at radius `ρ`, the vector `σ` at radius `ρ'`. -/
private theorem eps_le_of_sphere (hd : 0 < d) (ρ ρ' : ℕ) (k : ℤ)
    (h : d * ballVol d ρ + ballVol d ρ' < 2 ^ d) (hk : (d : ℤ) - 2 * ρ - 2 ≤ k)
    (hk' : (d : ℤ) - 2 * ρ' - 6 ≤ k) : eps d ≤ k := by
  rw [eps_le_iff hd]
  intro A σ
  obtain ⟨t, ht⟩ := sphere (fun o : Option (Fin d) => o.elim σ A)
    (fun o => o.elim ρ' fun _ => ρ) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega)
  refine ⟨fun k => t k, units_signs t, fun i => (ht (some i)).trans hk, ?_⟩
  have := ht none
  change ∑ k, (σ k : ℤ) * t k ≤ (d : ℤ) - 2 * ρ' - 2 at this
  show ∑ j, (σ j : ℤ) * (t j : ℤ) - 4 ≤ k
  linarith

/-- `δ_2(d) ≤ ε(d)`. -/
private theorem delta_two_le_eps (hd : 0 < d) : delta 2 d ≤ eps d := by
  obtain ⟨A, hA⟩ := (le_delta_iff le_rfl hd (delta 2 d)).mp le_rfl
  exact (le_eps_iff hd _).mpr ⟨A, fun _ => 1, fun s hs => Or.inl (hA s (box_two_of_signs hs))⟩

/-! ## The case `d = 8` -/

private def toSign (x : Fin d → Bool) : Fin d → ℤˣ := fun k => if x k then 1 else -1

private theorem disagree_eq_hamming (x : Fin d → Bool) (a : Fin d → ℤˣ) :
    (univ.filter fun k => toSign x k ≠ a k).card = hammingDist x (fun k => decide (a k = 1)) := by
  unfold hammingDist
  refine congrArg Finset.card (Finset.filter_congr fun k _ => ?_)
  simp only [toSign]
  rcases Int.units_eq_one_or (a k) with h | h <;> cases x k <;>
    simp [h, show (1 : ℤˣ) ≠ -1 by decide]

private theorem inner_toSign_le (a : Fin d → ℤˣ) (x : Fin d → Bool) (ρ : ℕ)
    (h : ρ < hammingDist x (fun k => decide (a k = 1))) :
    ∑ j, (a j : ℤ) * (toSign x j : ℤ) ≤ (d : ℤ) - 2 * ρ - 2 := by
  have h1 := inner_eq a (toSign x)
  rw [disagree_eq_hamming] at h1
  rw [h1]
  omega

/-- `δ_2(8) ≤ 2`: by `K(8,2) > 8`, every eight rows leave a sign vector at distance at least
three from all of them. -/
private theorem delta_two_eight_le : delta 2 8 ≤ 2 := by
  rw [delta_le_iff le_rfl (by norm_num)]
  intro A
  obtain ⟨x, -, hx⟩ := no_punctured_cover (fun i k => decide (A i k = 1)) fun _ => false
  refine ⟨fun k => toSign x k, box_two_of_signs (units_signs _), fun i => ?_⟩
  show ∑ j, (A i j : ℤ) * (toSign x j : ℤ) ≤ 2
  have := inner_toSign_le (A i) x 2 (hx i)
  push_cast at this
  linarith

/-! ## Theorem C -/

/-- **Bounds in every dimension.** For `n ≥ 2` and `d ≥ 1`: `δ_n(d) ≥ j` whenever `2^j ≤ d` and
`j ≡ d (mod 2)`; `δ_n(d) ≥ 3` for odd `d ≥ 7`; `δ_n(d) ≥ 4` for even `d ≥ 12`; and
`δ_n(d) ≤ δ_2(d)`, with `δ_n(d) ≤ d - 2ρ - 2` for every radius `ρ` such that `d` Hamming balls of
radius `ρ` have total volume `d ∑_{j ≤ ρ} C(d,j)` below `2^d`. -/
theorem delta_bounds (hn : 2 ≤ n) (hd : 0 < d) :
    (∀ j : ℕ, 2 ^ j ≤ d → j % 2 = d % 2 → (j : ℤ) ≤ delta n d) ∧
      (Odd d → 7 ≤ d → 3 ≤ delta n d) ∧ (Even d → 12 ≤ d → 4 ≤ delta n d) ∧
      delta n d ≤ delta 2 d ∧
      ∀ ρ : ℕ, d * ∑ j ∈ range (ρ + 1), d.choose j < 2 ^ d →
        delta n d ≤ (d : ℤ) - 2 * ρ - 2 :=
  ⟨le_delta_of_pow hn, fun ho h => three_le_delta hn h ho, fun he h => four_le_delta hn h he,
    delta_le_delta_two hn hd,
    fun ρ h => (delta_le_delta_two hn hd).trans (delta_two_le_of_sphere hd ρ h)⟩

private theorem delta_eq (hn : 2 ≤ n) (hd : 0 < d) (δ : ℤ) (ρ : ℕ) (hρ : (d : ℤ) - 2 * ρ - 2 = δ)
    (h : d * ballVol d ρ < 2 ^ d) (hl : δ ≤ delta n d) : delta n d = δ :=
  le_antisymm (hρ ▸ (delta_bounds hn hd).2.2.2.2 ρ h) hl

/-- **Sign-game values.** For every `n ≥ 2`,
`δ_n(d) = δ_2(d) = 0, 1, 2, 1, 2, 3, 2, 3, 4` for `d = 2, 3, 4, 5, 6, 7, 8, 9, 12`. -/
theorem delta_values (hn : 2 ≤ n) :
    delta n 2 = 0 ∧ delta n 3 = 1 ∧ delta n 4 = 2 ∧ delta n 5 = 1 ∧ delta n 6 = 2 ∧
      delta n 7 = 3 ∧ delta n 8 = 2 ∧ delta n 9 = 3 ∧ delta n 12 = 4 := by
  refine ⟨delta_eq hn (by norm_num) 0 0 (by norm_num) (by decide) (delta_nonneg hn le_rfl),
    delta_eq hn (by norm_num) 1 0 (by norm_num) (by decide)
      (by exact_mod_cast le_delta_of_pow (d := 3) hn 1 (by norm_num) (by norm_num)),
    delta_eq hn (by norm_num) 2 0 (by norm_num) (by decide)
      (by exact_mod_cast le_delta_of_pow (d := 4) hn 2 (by norm_num) (by norm_num)),
    delta_eq hn (by norm_num) 1 1 (by norm_num) (by decide)
      (by exact_mod_cast le_delta_of_pow (d := 5) hn 1 (by norm_num) (by norm_num)),
    delta_eq hn (by norm_num) 2 1 (by norm_num) (by decide)
      (by exact_mod_cast le_delta_of_pow (d := 6) hn 2 (by norm_num) (by norm_num)),
    delta_eq hn (by norm_num) 3 1 (by norm_num) (by decide)
      (three_le_delta hn le_rfl (by decide)),
    le_antisymm ((delta_le_delta_two hn (by norm_num)).trans delta_two_eight_le)
      (by exact_mod_cast le_delta_of_pow (d := 8) hn 2 (by norm_num) (by norm_num)),
    delta_eq hn (by norm_num) 3 2 (by norm_num) (by decide)
      (three_le_delta hn (by norm_num) (by decide)),
    delta_eq hn (by norm_num) 4 3 (by norm_num) (by decide)
      (four_le_delta hn le_rfl (by decide))⟩

/-- `ε(8) ≤ 2`: eight radius-two balls never cover `F_2^8` minus one point. -/
private theorem eps_eight_le : eps 8 ≤ 2 := by
  rw [eps_le_iff (by norm_num)]
  intro A σ
  obtain ⟨x, hxσ, hx⟩ :=
    no_punctured_cover (fun i k => decide (A i k = 1)) (fun k => decide (σ k = 1))
  refine ⟨fun k => toSign x k, units_signs _, fun i => ?_, ?_⟩
  · show ∑ j, (A i j : ℤ) * (toSign x j : ℤ) ≤ 2
    have := inner_toSign_le (A i) x 2 (hx i)
    push_cast at this
    linarith
  · show ∑ j, (σ j : ℤ) * (toSign x j : ℤ) - 4 ≤ 2
    have := inner_toSign_le σ x 0 (hammingDist_pos.mpr hxσ)
    push_cast at this
    linarith

/-- `ε(8) = 2`, `ε(9) = 3` and `ε(12) = 4`. -/
private theorem eps_values : eps 8 = 2 ∧ eps 9 = 3 ∧ eps 12 = 4 := by
  refine ⟨le_antisymm eps_eight_le (le_trans ?_ (delta_two_le_eps (by norm_num))), ?_, ?_⟩
  · exact_mod_cast le_delta_of_pow (n := 2) (d := 8) le_rfl 2 (by norm_num) (by norm_num)
  · exact le_antisymm (eps_le_of_sphere (by norm_num) 2 0 3 (by decide) (by norm_num) (by norm_num))
      ((three_le_delta le_rfl (by norm_num) (by decide)).trans (delta_two_le_eps (by norm_num)))
  · exact le_antisymm (eps_le_of_sphere (by norm_num) 3 1 4 (by decide) (by norm_num) (by norm_num))
      ((four_le_delta le_rfl le_rfl (by decide)).trans (delta_two_le_eps (by norm_num)))

private theorem radius_of_delta (hn : Even n) (hn0 : 0 < n) (hd : 0 < d) (δ : ℤ)
    (hδ : delta n d = δ) (hδ2 : delta 2 d = δ) (hdn : (d : ℤ) - 2 * n ≤ δ) :
    2 * (localityRadius n d : ℤ) = ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + δ := by
  obtain ⟨h1, h2, -⟩ := localityRadius_even_bounds hn hn0 hd
  rw [hδ] at h1
  rw [hδ2, max_eq_left hdn] at h2
  linarith

private theorem even_two_le (hn : Even n) (hn0 : 0 < n) : 2 ≤ n := by
  obtain ⟨m, rfl⟩ := hn; omega

private theorem radius_two (hd : 0 < d) (e : ℤ) (he : eps d = e) :
    2 * (localityRadius 2 d : ℤ) = d + 4 + e := by
  rw [localityRadius_two hd, he]

/-- **Exact radii.** For every even `n ≥ 2`, including `n = 2`:
`r(n,2) = 2n-1`, `2 r(n,3) = 5n-2`, `r(n,4) = 3n-1`, `2 r(n,5) = 7n-4`, `r(n,6) = 4n-2`,
`2 r(n,7) = 9n-4`, `r(n,8) = 5n-3`, `2 r(n,9) = 11n-6` and `r(n,12) = 7n-4`. -/
theorem localityRadius_even_values (hn : Even n) (hn0 : 0 < n) :
    localityRadius n 2 = 2 * n - 1 ∧ 2 * localityRadius n 3 = 5 * n - 2 ∧
      localityRadius n 4 = 3 * n - 1 ∧ 2 * localityRadius n 5 = 7 * n - 4 ∧
      localityRadius n 6 = 4 * n - 2 ∧ 2 * localityRadius n 7 = 9 * n - 4 ∧
      localityRadius n 8 = 5 * n - 3 ∧ 2 * localityRadius n 9 = 11 * n - 6 ∧
      localityRadius n 12 = 7 * n - 4 := by
  have hn2 := even_two_le hn hn0
  obtain ⟨d2, d3, d4, d5, d6, d7, d8, d9, d12⟩ := delta_values hn2
  obtain ⟨e2, e3, e4, e5, e6, e7, e8, e9, e12⟩ := delta_values (le_refl 2)
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn2
  have r2 := radius_of_delta hn hn0 (by norm_num) 0 d2 e2 (by push_cast; linarith)
  have r3 := radius_of_delta hn hn0 (by norm_num) 1 d3 e3 (by push_cast; linarith)
  have r4 := radius_of_delta hn hn0 (by norm_num) 2 d4 e4 (by push_cast; linarith)
  have r5 := radius_of_delta hn hn0 (by norm_num) 1 d5 e5 (by push_cast; linarith)
  have r6 := radius_of_delta hn hn0 (by norm_num) 2 d6 e6 (by push_cast; linarith)
  have r7 := radius_of_delta hn hn0 (by norm_num) 3 d7 e7 (by push_cast; linarith)
  have h24 : n = 2 ∨ 4 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  have r8 : 2 * (localityRadius n 8 : ℤ) = 10 * n - 6 := by
    rcases h24 with rfl | h4
    · rw [radius_two (by norm_num) 2 eps_values.1]; norm_num
    · have h4' : (4 : ℤ) ≤ n := by exact_mod_cast h4
      rw [radius_of_delta hn hn0 (by norm_num) 2 d8 e8 (by push_cast; linarith)]; push_cast; ring
  have r9 : 2 * (localityRadius n 9 : ℤ) = 11 * n - 6 := by
    rcases h24 with rfl | h4
    · rw [radius_two (by norm_num) 3 eps_values.2.1]; norm_num
    · have h4' : (4 : ℤ) ≤ n := by exact_mod_cast h4
      rw [radius_of_delta hn hn0 (by norm_num) 3 d9 e9 (by push_cast; linarith)]; push_cast; ring
  have r12 : 2 * (localityRadius n 12 : ℤ) = 14 * n - 8 := by
    rcases h24 with rfl | h4
    · rw [radius_two (by norm_num) 4 eps_values.2.2]; norm_num
    · have h4' : (4 : ℤ) ≤ n := by exact_mod_cast h4
      rw [radius_of_delta hn hn0 (by norm_num) 4 d12 e12 (by push_cast; linarith)]; push_cast; ring
  push_cast at r2 r3 r4 r5 r6 r7
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- At width two the radii in dimensions `8`, `9` and `12` are `7`, `8` and `10`. -/
example : localityRadius 2 8 = 7 ∧ localityRadius 2 9 = 8 ∧ localityRadius 2 12 = 10 := by
  obtain ⟨-, -, -, -, -, -, h8, h9, h12⟩ := localityRadius_even_values even_two two_pos
  omega

private theorem two_pairBound (hn : Even n) (hn0 : 0 < n) :
    2 * (pairBound n d : ℤ) = ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + ((d % 2 : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := hn
  have hm : 1 ≤ m + m := by omega
  have hX : (d + 2) * (m + m - 1) + (d + 2) = 2 * ((d + 2) * m) := by
    have : m + m - 1 + 1 = m + m := by omega
    calc (d + 2) * (m + m - 1) + (d + 2) = (d + 2) * (m + m - 1 + 1) := by ring
      _ = 2 * ((d + 2) * m) := by rw [this]; ring
  have hA : (((d + 2) * (m + m - 1) : ℕ) : ℤ) = ((d : ℤ) + 2) * (((m + m : ℕ) : ℤ) - 1) := by
    push_cast [Nat.cast_sub hm]; ring
  unfold pairBound
  generalize (d + 2) * (m + m - 1) = A at hX hA ⊢
  generalize ((d : ℤ) + 2) * (((m + m : ℕ) : ℤ) - 1) = Z at hA ⊢
  generalize (d + 2) * m = B at hX
  omega

private theorem le_pairBound_of (hn : Even n) (hn0 : 0 < n) (hd : 0 < d) (δ : ℤ)
    (hδ : delta 2 d = δ) (hpar : ((d % 2 : ℕ) : ℤ) = δ) (hdn : (d : ℤ) - 2 * n ≤ δ) :
    localityRadius n d ≤ pairBound n d := by
  have hu := (localityRadius_even_bounds hn hn0 hd).2.1
  rw [hδ, max_eq_left hdn] at hu
  have hP := two_pairBound (d := d) hn hn0
  have : (localityRadius n d : ℤ) ≤ pairBound n d := by linarith
  exact_mod_cast this

/-- **When pairs suffice.** For `n ≥ 1` and `d ≥ 2`, the pair bound is exact,
`r(n,d) = ⌈(d+2)(n-1)/2⌉ + 1`, if and only if `n` is odd or `d ∈ {2, 3, 5}`. -/
theorem localityRadius_eq_pairBound_iff (hn : 0 < n) (hd : 2 ≤ d) :
    localityRadius n d = pairBound n d ↔ Odd n ∨ d = 2 ∨ d = 3 ∨ d = 5 := by
  rcases Nat.even_or_odd n with he | ho
  · have hn2 := even_two_le he hn
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn2
    have hnodd : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    have hlow := (pairBound_le_localityRadius hn hd).1
    have e2 : delta 2 2 = 0 := delta_eq le_rfl (by norm_num) 0 0 (by norm_num) (by decide)
      (delta_nonneg le_rfl le_rfl)
    have e3 : delta 2 3 = 1 := delta_eq le_rfl (by norm_num) 1 0 (by norm_num) (by decide)
      (by exact_mod_cast le_delta_of_pow (d := 3) le_rfl 1 (by norm_num) (by norm_num))
    have e5 : delta 2 5 = 1 := delta_eq le_rfl (by norm_num) 1 1 (by norm_num) (by decide)
      (by exact_mod_cast le_delta_of_pow (d := 5) le_rfl 1 (by norm_num) (by norm_num))
    constructor
    · intro h
      by_contra hc
      simp only [hnodd, false_or, not_or] at hc
      obtain ⟨h2, h3, h5⟩ := hc
      have hP := two_pairBound (d := d) he hn
      have hlb := (localityRadius_even_bounds (d := d) he hn (by omega)).1
      rw [h] at hlb
      rcases Nat.even_or_odd d with hde | hdo
      · have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
        have hδ := le_delta_of_pow (d := d) hn2 2 (by obtain ⟨t, ht⟩ := hde; omega)
          (by obtain ⟨t, ht⟩ := hde; omega)
        have : d % 2 = 0 := Nat.even_iff.mp hde
        rw [this] at hP
        push_cast at hP hδ
        linarith
      · have hδ := three_le_delta hn2 (by obtain ⟨t, ht⟩ := hdo; omega) hdo
        have : d % 2 = 1 := Nat.odd_iff.mp hdo
        rw [this] at hP
        push_cast at hP
        linarith
    · rintro (h | rfl | rfl | rfl)
      · exact absurd h hnodd
      · exact le_antisymm (le_pairBound_of he hn (by norm_num) 0 e2 (by norm_num)
          (by push_cast; linarith)) hlow
      · exact le_antisymm (le_pairBound_of he hn (by norm_num) 1 e3 (by norm_num)
          (by push_cast; linarith)) hlow
      · exact le_antisymm (le_pairBound_of he hn (by norm_num) 1 e5 (by norm_num)
          (by push_cast; linarith)) hlow
  · exact ⟨fun _ => Or.inl ho, fun _ => (pairBound_le_localityRadius hn hd).2 ho⟩

/-- For even `n`, `r - P ≥ (j - [d odd]) / 2` for every `j` with `2^j ≤ d` and
`j ≡ d (mod 2)`, in particular for the largest such `j`. -/
private theorem excess_ge (hn : Even n) (hn0 : 0 < n) (j : ℕ) (hj : 2 ^ j ≤ d)
    (hpar : j % 2 = d % 2) :
    (j : ℤ) - ((d % 2 : ℕ) : ℤ) ≤ 2 * ((localityRadius n d : ℤ) - pairBound n d) := by
  have hn2 := even_two_le hn hn0
  have hpos : 0 < 2 ^ j := by positivity
  have h1 := (localityRadius_even_bounds (d := d) hn hn0 (by omega)).1
  have h2 := le_delta_of_pow hn2 j hj hpar
  have h3 := two_pairBound (d := d) hn hn0
  linarith

/-- For even `n`, `r(n,d) ≥ P(n,d) + B` as soon as `d ≥ 2 · 4^B`. -/
private theorem pairBound_add_le_localityRadius (hn : Even n) (hn0 : 0 < n) (B : ℕ)
    (hd : 2 * 4 ^ B ≤ d) :
    pairBound n d + B ≤ localityRadius n d := by
  have h2 : 2 ^ (2 * B) = 4 ^ B := by rw [pow_mul]; norm_num
  have h3 : 2 ^ (2 * B + 1) = 2 * 4 ^ B := by rw [pow_succ, h2]; ring
  rcases Nat.even_or_odd d with ⟨t, ht⟩ | ⟨t, ht⟩
  · have := excess_ge (d := d) hn hn0 (2 * B) (by omega) (by omega)
    omega
  · have := excess_ge (d := d) hn hn0 (2 * B + 1) (by omega) (by omega)
    omega

/-- **Excess over the pair bound.** For even `n`, `2 (r(n,d) - P(n,d)) ≥ j - [d odd]` for every
`j` with `2^j ≤ d` and `j ≡ d (mod 2)`; in particular `r(n,d) ≥ P(n,d) + B` once
`d ≥ 2 · 4^B`, so the excess is unbounded in `d`. -/
theorem localityRadius_sub_pairBound (hn : Even n) (hn0 : 0 < n) :
    (∀ j : ℕ, 2 ^ j ≤ d → j % 2 = d % 2 →
      (j : ℤ) - ((d % 2 : ℕ) : ℤ) ≤ 2 * ((localityRadius n d : ℤ) - pairBound n d)) ∧
    (∀ B : ℕ, 2 * 4 ^ B ≤ d → pairBound n d + B ≤ localityRadius n d) :=
  ⟨excess_ge hn hn0, pairBound_add_le_localityRadius hn hn0⟩

end D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityValues
