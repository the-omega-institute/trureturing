/- GID: D5/S3/Quantum/Recovery/Repetition/OddInverse
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Repetition/OddInverse
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: The exact channel parameters compatible with labelled pair data at odd length. -/

import D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw

/-! The labelled pair data constrain all distinct products of the site cosines.
A positive triangle determines the entire cosine vector. -/

noncomputable section
open Finset
open scoped BigOperators Matrix

namespace D5.S3.Quantum.Recovery.Repetition.OddInverse

open OddRound InverseCompatibility OddSyndromeLaw
set_option autoImplicit false

/-- A pair array stores observations off the diagonal. -/
abbrev PairData (r : ℕ) := Fin (2 * r + 1) → Fin (2 * r + 1) → ℝ

/-- The admissible cosine vectors for the labelled pair data. -/
def Factors {r : ℕ} (m : PairData r) (x : Fin (2 * r + 1) → ℝ) : Prop :=
  (∀ i, x i ∈ Set.Icc 0 1) ∧ ∀ i j, i ≠ j → x i * x j = m i j

/-- A common physical angle range for the inverse problem. -/
def Angles {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) : Prop :=
  ∀ i, θ i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)

/-- The labels of a positive triangle are ordered only for the reconstruction. -/
def Triangle {r : ℕ} (m : PairData r) (i j k : Fin (2 * r + 1)) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < m i j ∧ 0 < m i k ∧ 0 < m j k

/-- The unique candidate in the presence of a positive triangle. -/
def reconstructed {r : ℕ} (m : PairData r) (i j k l : Fin (2 * r + 1)) : ℝ :=
  let a := Real.sqrt (m i j * m i k / m j k)
  if l = i then a else m i l / a

private theorem factors_eq_reconstructed {r : ℕ} {m : PairData r} {x : Fin (2 * r + 1) → ℝ}
    {i j k : Fin (2 * r + 1)} (ht : Triangle m i j k) (hx : Factors m x) :
    x = reconstructed m i j k := by
  obtain ⟨hij, hik, hjk, hp, _, hq⟩ := ht
  have hn : x i ≠ 0 := by
    intro h
    rw [← hx.2 i j hij, h, zero_mul] at hp
    exact (lt_irrefl 0) hp
  have hden : x j * x k ≠ 0 := by rw [hx.2 j k hjk]; exact hq.ne'
  have hi : Real.sqrt (m i j * m i k / m j k) = x i := by
    rw [← hx.2 i j hij, ← hx.2 i k hik, ← hx.2 j k hjk,
      show x i * x j * (x i * x k) / (x j * x k) = x i ^ 2 by
        apply (div_eq_iff hden).2
        ring, Real.sqrt_sq (hx.1 i).1]
  funext l
  by_cases hl : l = i
  · simp [reconstructed, hl, hi]
  · rw [reconstructed, ite_eq_right hl, hi, ← hx.2 i l (Ne.symm hl)]
    exact (eq_div_iff hn).2 (mul_comm _ _)

/-- Fixed-coherence magnitude of a cosine vector. -/
def radius {r : ℕ} (x : Fin (2 * r + 1) → ℝ) : ℝ :=
  tie r / 2 * ∏ j, Real.sqrt (1 - x j ^ 2)

private theorem cos_mem {r : ℕ} {θ : Fin (2 * r + 1) → ℝ} (hθ : Angles θ) :
    ∀ j, Real.cos (θ j) ∈ Set.Icc 0 1 :=
  fun j => ⟨Real.cos_nonneg_of_mem_Icc (hθ j), Real.cos_le_one _⟩

private theorem angle_cos {r : ℕ} {x : Fin (2 * r + 1) → ℝ} (hx : ∀ j, x j ∈ Set.Icc 0 1) :
    Angles (fun j => Real.arccos (x j)) ∧ (fun j => Real.cos (Real.arccos (x j))) = x := by
  refine ⟨fun j => ⟨?_, Real.arccos_le_pi_div_two.mpr (hx j).1⟩, funext fun j => ?_⟩
  · linarith [Real.arccos_nonneg (x j), Real.pi_pos]
  · exact Real.cos_arccos (by linarith [(hx j).1]) (hx j).2

private theorem signed_coherence {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) :
    let x := fun j => Real.cos (θ j)
    let κ := -(tie r / 2) * ∏ j, Real.sin (θ j)
    κ = radius x ∨ κ = -radius x := by
  dsimp only
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  unfold radius
  rw [mul_pow, mul_pow, neg_sq, ← prod_pow, ← prod_pow]
  congr 1
  apply prod_congr rfl
  intro j _
  have hs := Real.sin_sq_add_cos_sq (θ j)
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg (Real.sin (θ j))] : 0 ≤ 1 - Real.cos (θ j) ^ 2)]
  linarith

private theorem negate_at_head {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) :
    ∏ j, Real.sin (Function.update θ 0 (-θ 0) j) = -(∏ j, Real.sin (θ j)) := by
  classical
  rw [← mul_prod_erase univ _ (mem_univ (0 : Fin (2 * r + 1))),
    ← mul_prod_erase univ (fun j => Real.sin (θ j)) (mem_univ (0 : Fin (2 * r + 1)))]
  simp only [Function.update_self, Real.sin_neg, neg_mul]
  congr 2
  exact prod_congr rfl fun j hj => by simp [Function.update_of_ne (ne_of_mem_erase hj)]

private theorem coordinates_injective {τ κ τ' κ' : ℝ}
    (h : ∀ ρ, normalChannel τ κ ρ = normalChannel τ' κ' ρ) : τ = τ' ∧ κ = κ' := by
  have ht := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) (h !![1, 0; 0, 0])
  have hk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).im) (h !![1, 0; 0, 0])
  norm_num [normalChannel, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Complex.mul_re, Complex.mul_im] at ht hk
  exact ⟨by linarith, by linarith⟩

private theorem angles_for_radius {r : ℕ} {x : Fin (2 * r + 1) → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc 0 1) (κ : ℝ) (hκ : κ = radius x ∨ κ = -radius x) :
    ∃ θ, Angles θ ∧ (fun j => Real.cos (θ j)) = x ∧
      -(tie r / 2) * ∏ j, Real.sin (θ j) = κ := by
  classical
  obtain ⟨ha, hc⟩ := angle_cos hx
  let θ := fun j => Real.arccos (x j)
  have hneg : -(tie r / 2) * ∏ j, Real.sin (θ j) = -radius x := by
    simp [θ, Real.sin_arccos, radius]
  rcases hκ with rfl | rfl
  · let θ' := Function.update θ 0 (-θ 0)
    refine ⟨θ', ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = 0
      · subst j
        simpa only [θ', Function.update_self, Set.mem_Icc, neg_le_neg_iff, neg_le] using
          And.intro (ha 0).2 (ha 0).1
      · simpa only [θ', Function.update_of_ne hj] using ha j
    · funext j
      have h := congrFun hc j
      by_cases hj : j = 0
      · subst j
        simpa [θ', θ] using h
      · simpa [θ', θ, Function.update_of_ne hj] using h
    · change -(tie r / 2) * ∏ j, Real.sin (Function.update θ 0 (-θ 0) j) = _
      rw [negate_at_head, mul_neg, hneg, neg_neg]
  · exact ⟨θ, ha, hc, hneg⟩

/-- The pair data and the channel are observed in the same actual round. -/
def PairChannel {r : ℕ} (m : PairData r) (τ κ : ℝ) : Prop :=
  ∃ θ, Angles θ ∧ Factors m (fun j => Real.cos (θ j)) ∧
    ∀ ρ, decodedRound θ ρ = normalChannel τ κ ρ

private theorem pair_channel_iff_factors {r : ℕ} (m : PairData r) (τ κ : ℝ) :
    PairChannel m τ κ ↔ ∃ x, Factors m x ∧ τ = majority x ∧ (κ = radius x ∨ κ = -radius x) := by
  constructor
  · rintro ⟨θ, _, hx, hdec⟩
    obtain ⟨ht, hk⟩ := coordinates_injective fun ρ =>
      (hdec ρ).symm.trans ((decoded_round_normal θ).2 ρ)
    exact ⟨_, hx, ht, hk ▸ signed_coherence θ⟩
  · rintro ⟨x, hx, rfl, hk⟩
    obtain ⟨θ, ha, hc, hκ⟩ := angles_for_radius hx.1 κ hk
    exact ⟨θ, ha, hc.symm ▸ hx, fun ρ => by rw [(decoded_round_normal θ).2, hc, hκ]⟩

/-- In a positive triangle the reconstructed vector must pass every observed
product check, including zeros, and exactly the two signed coherences are attained. -/
theorem positive_triangle_channel_iff {r : ℕ} {m : PairData r} {i j k : Fin (2 * r + 1)}
    (h : Triangle m i j k) (τ κ : ℝ) :
    PairChannel m τ κ ↔
      let x := reconstructed m i j k
      Factors m x ∧ τ = majority x ∧ (κ = radius x ∨ κ = -radius x) := by
  rw [pair_channel_iff_factors]
  constructor
  · rintro ⟨x, hx, ht, hk⟩
    exact factors_eq_reconstructed h hx ▸ And.intro hx (And.intro ht hk)
  · exact fun h => ⟨_, h⟩

#print axioms positive_triangle_channel_iff

private def sign {r : ℕ} (E : Word r) (j : Fin (2 * r + 1)) : ℝ :=
  if j ∈ E then -1 else 1

private theorem low_weight_sign_sum {r : ℕ} (j : Fin (2 * r + 1)) :
    ∑ E : Representative r, sign E.val j = (Nat.choose (2 * r) r : ℝ) := by
  let rest := (univ : Word r).erase j
  have hn : j ∉ rest := notMem_erase _ _
  have hu : insert j rest = univ := insert_erase (mem_univ _)
  have hr : rest.card = 2 * r := by simp [rest, card_erase_of_mem]
  have hcount (k : ℕ) :
      (∑ E ∈ (univ : Word r).powersetCard (k + 1), sign E j) =
        (Nat.choose (2 * r) (k + 1) : ℝ) - Nat.choose (2 * r) k := by
    rw [← hu, powersetCard_succ_insert hn, sum_union]
    · rw [sum_image]
      · have ha : (∑ E ∈ rest.powersetCard (k + 1), sign E j) =
            (rest.powersetCard (k + 1)).card := by
          calc
            _ = ∑ _E ∈ rest.powersetCard (k + 1), (1 : ℝ) :=
              sum_congr rfl fun E he => by
                have hE : j ∉ E := fun hj => hn ((mem_powersetCard.mp he).1 hj)
                simp [sign, hE]
            _ = _ := by simp
        rw [ha]
        simp [sign, card_powersetCard, hr, sub_eq_add_neg]
      · intro E he F hf h
        have hE : j ∉ E := fun hj => hn ((mem_powersetCard.mp he).1 hj)
        have hF : j ∉ F := fun hj => hn ((mem_powersetCard.mp hf).1 hj)
        simpa [hE, hF] using congrArg (fun T : Word r => T.erase j) h
    · refine disjoint_left.mpr fun E he hg => ?_
      obtain ⟨F, _, rfl⟩ := mem_image.mp hg
      exact hn ((mem_powersetCard.mp he).1 (mem_insert_self _ _))
  have hall (k : ℕ) :
      (∑ a ∈ range (k + 1), ∑ E ∈ (univ : Word r).powersetCard a, sign E j) =
        (Nat.choose (2 * r) k : ℝ) := by
    induction k with
    | zero => simp [powersetCard_zero, sign]
    | succ k ih => rw [sum_range_succ, ih, hcount]; ring
  have hgroup := sum_fiberwise_eq_sum_filter (univ : Finset (Word r)) (range (r + 1))
    Finset.card (fun E => sign E j)
  have hfilter (k : ℕ) :
      (univ.filter (fun E : Word r => E.card = k)) = (univ : Word r).powersetCard k := by
    ext E
    simp [mem_powersetCard]
  simp_rw [hfilter] at hgroup
  simp only [mem_range, Nat.lt_succ_iff] at hgroup
  rw [hall] at hgroup
  exact ((sum_subtype _ (fun E => mem_filter_univ E) (fun E => sign E j)).symm).trans hgroup.symm

private theorem weight_sparse {r : ℕ} {x : Fin (2 * r + 1) → ℝ}
    {i j : Fin (2 * r + 1)} (hij : i ≠ j)
    (hx : ∀ l, l ≠ i → l ≠ j → x l = 0) (E : Word r) :
    weight x E = ((1 + sign E i * x i) * (1 + sign E j * x j)) / 2 ^ (2 * r + 1) := by
  have htwo (l : Fin (2 * r + 1)) : (if l ∈ E then -x l else x l) = sign E l * x l := by
    by_cases h : l ∈ E <;> simp [sign, h]
  unfold weight
  simp_rw [htwo]
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
  have hrest : ∏ l ∈ (univ.erase i).erase j, (1 + sign E l * x l) = 1 := by
    apply prod_eq_one
    intro l hl
    rw [hx l (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl), mul_zero, add_zero]
  rw [hrest, mul_one]

private theorem sparse_majority {r : ℕ} {x : Fin (2 * r + 1) → ℝ}
    {i j : Fin (2 * r + 1)} (hij : i ≠ j)
    (hx : ∀ l, l ≠ i → l ≠ j → x l = 0) :
    majority x = tie r * (x i + x j) := by
  have hs (E : Word r) (l : Fin (2 * r + 1)) : sign Eᶜ l = -sign E l := by
    by_cases h : l ∈ E <;> simp [sign, h]
  have hterm (E : Representative r) : weight x E.val - weight x E.valᶜ =
      (sign E.val i * x i + sign E.val j * x j) / 2 ^ (2 * r) := by
    rw [weight_sparse hij hx, weight_sparse hij hx, hs, hs, pow_succ]
    ring
  simp only [majority, hterm, div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← sum_mul,
    low_weight_sign_sum, tie]
  ring

private theorem sparse_radius {r : ℕ} {x : Fin (2 * r + 1) → ℝ}
    {i j : Fin (2 * r + 1)} (hij : i ≠ j)
    (hx : ∀ l, l ≠ i → l ≠ j → x l = 0) :
    radius x = tie r / 2 * (Real.sqrt (1 - x i ^ 2) * Real.sqrt (1 - x j ^ 2)) := by
  unfold radius
  rw [← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
  have hrest : ∏ l ∈ (univ.erase i).erase j, Real.sqrt (1 - x l ^ 2) = 1 := by
    apply prod_eq_one
    intro l hl
    simp [hx l (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl)]
  rw [hrest, mul_one]

/-- The only possibly nonzero unordered edge has the indicated value. -/
def Sparse {r : ℕ} (m : PairData r) (i j : Fin (2 * r + 1)) (a : ℝ) : Prop :=
  i ≠ j ∧ m i j = a ∧ m j i = a ∧
    ∀ p q, p ≠ q → ¬ ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) → m p q = 0

/-- The interval and ellipse equation on a sparse pair array. -/
def SparseChannel (r : ℕ) (a τ κ : ℝ) : Prop :=
  a ∈ Set.Icc 0 1 ∧
    τ ∈ Set.Icc (2 * tie r * Real.sqrt a) (tie r * (1 + a)) ∧
    τ ^ 2 + 4 * κ ^ 2 = tie r ^ 2 * (1 + a) ^ 2

private theorem tie_pos (r : ℕ) : 0 < tie r := by
  unfold tie
  exact div_pos (by exact_mod_cast Nat.choose_pos (show r ≤ 2 * r by omega)) (by positivity)

private theorem sparse_rescale {r : ℕ} {a τ κ : ℝ} :
    SparseChannel r a τ κ ↔ SingularFiber a (τ / (2 * tie r)) (κ / (2 * tie r)) := by
  have hb := tie_pos r
  have h2 : 0 < 2 * tie r := by positivity
  unfold SparseChannel SingularFiber
  simp only [Set.mem_Icc, le_div_iff₀ h2, div_le_iff₀ h2]
  rw [show (1 + a) / 2 * (2 * tie r) = tie r * (1 + a) by ring,
    show Real.sqrt a * (2 * tie r) = 2 * tie r * Real.sqrt a by ring]
  constructor <;> rintro ⟨ha, ht, hk⟩ <;> refine ⟨ha, ht, ?_⟩
  · field_simp
    nlinarith
  · field_simp at hk
    nlinarith

private theorem sparse_three {a t c : ℝ} (ha : 0 ≤ a) :
    Compatible a 0 0 t c ↔ SingularFiber a t c := by
  rw [compatible_iff_inverseCases]
  rcases ha.eq_or_lt with rfl | hp
  · simp [InverseCases, PositiveFiber]
  · simp [InverseCases, PositiveFiber, hp, hp.ne']

private theorem singular_parameters {a t c : ℝ} (ha : 0 ≤ a) :
    SingularFiber a t c ↔
      ∃ u v : ℝ, u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 ∧
        u * v = a ∧ t = (u + v) / 2 ∧
        16 * c ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := by
  rw [← sparse_three ha]
  constructor
  · rintro ⟨u, v, w, p, q, z, hu, hv, hw, huv, huw, hvw, hp, hq, hz, ht, hc⟩
    have hs : 16 * c ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) * (1 - w ^ 2) := by
      have he : (4 * c) ^ 2 = (-(p * q * z)) ^ 2 := congrArg (· ^ 2) hc
      simp only [neg_sq, mul_pow, hp, hq, hz] at he
      nlinarith only [he]
    by_cases h : w = 0
    · subst w
      exact ⟨u, v, hu, hv, huv, by simpa using ht, by simpa using hs⟩
    · have hu0 := (mul_eq_zero.mp huw).resolve_right h
      have hv0 := (mul_eq_zero.mp hvw).resolve_right h
      subst u
      subst v
      refine ⟨w, 0, hw, by simp, ?_, ?_, ?_⟩
      · simpa using huv
      · simpa using ht
      · simpa using hs
  · rintro ⟨u, v, hu, hv, huv, ht, hc⟩
    let p := Real.sqrt (1 - u ^ 2)
    let q := Real.sqrt (1 - v ^ 2)
    have hp : p ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith [hu.1, hu.2])
    have hq : q ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by nlinarith [hv.1, hv.2])
    have hs : (4 * c) ^ 2 = (p * q) ^ 2 := by
      rw [mul_pow p, hp, hq]
      nlinarith only [hc]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · refine ⟨u, v, 0, p, q, -1, hu, hv, by simp, huv, by simp, by simp,
        hp, hq, by norm_num, ?_, ?_⟩
      · simpa using ht
      · rw [h]
        ring
    · exact ⟨u, v, 0, p, q, 1, hu, hv, by simp, huv, by simp, by simp, hp, hq,
        by norm_num, by simpa using ht, by simpa using h⟩

private theorem sparse_factors_supported {r : ℕ} {m : PairData r} {x : Fin (2 * r + 1) → ℝ}
    {i j : Fin (2 * r + 1)} {a : ℝ} (hm : Sparse m i j a) (hx : Factors m x) :
    ∃ p q : Fin (2 * r + 1), p ≠ q ∧ x p * x q = a ∧
      ∀ l, l ≠ p → l ≠ q → x l = 0 := by
  by_cases hi : x i = 0
  · have ha : a = 0 := by rw [← hm.2.1, ← hx.2 i j hm.1, hi, zero_mul]
    have hor (p q : Fin (2 * r + 1)) (hpq : p ≠ q) : x p * x q = 0 := by
      rw [hx.2 p q hpq]
      by_cases he : (p = i ∧ q = j) ∨ (p = j ∧ q = i)
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hm.2.1.trans ha
        · exact hm.2.2.1.trans ha
      · exact hm.2.2.2 p q hpq he
    by_cases ex : ∃ p, x p ≠ 0
    · obtain ⟨p, hp⟩ := ex
      have hpi : p ≠ i := fun h => hp (h ▸ hi)
      exact ⟨p, i, hpi, (hor p i hpi).trans ha.symm,
        fun l hl _ => (mul_eq_zero.mp (hor l p hl)).resolve_right hp⟩
    · exact ⟨i, j, hm.1, (hor i j hm.1).trans ha.symm, fun l _ _ => by
        by_contra h; exact ex ⟨l, h⟩⟩
  · refine ⟨i, j, hm.1, (hx.2 i j hm.1).trans hm.2.1, fun l hi' hj' => ?_⟩
    have h := (hx.2 l i hi').trans (hm.2.2.2 l i hi' (by tauto))
    exact (mul_eq_zero.mp h).resolve_right hi

/-- The exact interval and ellipse for a possibly zero single edge.
The scaling identifies the same algebraic fiber as the three-site singular case. -/
theorem sparse_channel_iff {r : ℕ} {m : PairData r} {i j : Fin (2 * r + 1)} {a : ℝ}
    (hm : Sparse m i j a) (τ κ : ℝ) :
    PairChannel m τ κ ↔ SparseChannel r a τ κ := by
  rw [pair_channel_iff_factors, sparse_rescale]
  have hb := (tie_pos r).ne'
  constructor
  · rintro ⟨x, hx, ht, hk⟩
    obtain ⟨p, q, hpq, hpq', hs⟩ := sparse_factors_supported hm hx
    have ha : 0 ≤ a := hpq' ▸ mul_nonneg (hx.1 p).1 (hx.1 q).1
    rw [singular_parameters ha]
    refine ⟨x p, x q, hx.1 p, hx.1 q, hpq', ?_, ?_⟩
    · rw [ht, sparse_majority hpq hs]
      field_simp
    · have hsκ : κ ^ 2 = (radius x) ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hk
      rw [sparse_radius hpq hs, mul_pow, mul_pow,
        Real.sq_sqrt (by nlinarith [(hx.1 p).1, (hx.1 p).2]),
        Real.sq_sqrt (by nlinarith [(hx.1 q).1, (hx.1 q).2])] at hsκ
      field_simp
      nlinarith only [hsκ]
  · intro h
    obtain ⟨u, v, hu, hv, huv, ht, hk⟩ := (singular_parameters h.1.1).mp h
    let x : Fin (2 * r + 1) → ℝ := fun l => if l = i then u else if l = j then v else 0
    have hi : x i = u := by simp [x]
    have hj : x j = v := by simp [x, Ne.symm hm.1]
    have hs (l : Fin (2 * r + 1)) (hi : l ≠ i) (hj : l ≠ j) : x l = 0 := by simp [x, hi, hj]
    have hx : Factors m x := by
      refine ⟨fun l => ?_, fun p q hpq => ?_⟩
      · by_cases hli : l = i <;> by_cases hlj : l = j <;> simp [x, hli, hlj, hu, hv, Ne.symm hm.1]
      · by_cases hpi : p = i <;> by_cases hpj : p = j <;>
          by_cases hqi : q = i <;> by_cases hqj : q = j
        all_goals
          first
          | exfalso; grind [hm.1]
          | rw [hpi, hqj, hi, hj, hm.2.1, huv]
          | rw [hpj, hqi, hj, hi, hm.2.2.1, mul_comm, huv]
          | rw [hm.2.2.2 p q hpq (by tauto)]; simp [x, hpi, hpj, hqi, hqj]
    refine ⟨x, hx, ?_, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    · rw [sparse_majority hm.1 hs, hi, hj]
      field_simp at ht
      linarith only [ht]
    · rw [sparse_radius hm.1 hs, hi, hj, mul_pow, mul_pow,
        Real.sq_sqrt (by nlinarith [hu.1, hu.2]), Real.sq_sqrt (by nlinarith [hv.1, hv.2])]
      field_simp at hk ⊢
      nlinarith only [hk]

#print axioms sparse_channel_iff

private theorem sparse_of_no_triangle {r : ℕ} (hr : 1 ≤ r) {m : PairData r}
    {x : Fin (2 * r + 1) → ℝ} (hx : Factors m x)
    (ht : ¬ ∃ i j k, Triangle m i j k) :
    ∃ i j a, Sparse m i j a := by
  have hnon (i j : Fin (2 * r + 1)) (hij : i ≠ j) : 0 ≤ m i j :=
    hx.2 i j hij ▸ mul_nonneg (hx.1 i).1 (hx.1 j).1
  by_cases he : ∃ i j : Fin (2 * r + 1), i ≠ j ∧ 0 < m i j
  · obtain ⟨i, j, hij, hp⟩ := he
    have hv : 0 < x i * x j := hx.2 i j hij ▸ hp
    have hi : 0 < x i := by
      have hn := (hx.1 i).1
      by_contra! h
      rw [le_antisymm h hn, zero_mul] at hv
      exact (lt_irrefl 0) hv
    have hj : 0 < x j := by
      have hn := (hx.1 j).1
      by_contra! h
      rw [le_antisymm h hn, mul_zero] at hv
      exact (lt_irrefl 0) hv
    have hz (l : Fin (2 * r + 1)) (hli : l ≠ i) (hlj : l ≠ j) : x l = 0 := by
      by_contra h
      have hl : 0 < x l := lt_of_le_of_ne (hx.1 l).1 (Ne.symm h)
      exact ht ⟨i, j, l, hij, Ne.symm hli, Ne.symm hlj, hp,
        hx.2 i l (Ne.symm hli) ▸ mul_pos hi hl, hx.2 j l (Ne.symm hlj) ▸ mul_pos hj hl⟩
    refine ⟨i, j, m i j, hij, rfl, ?_, fun p q hpq hnot => ?_⟩
    · rw [← hx.2 i j hij, ← hx.2 j i (Ne.symm hij), mul_comm]
    · rw [← hx.2 p q hpq]
      by_cases hp : p = i ∨ p = j
      · have hq : q ≠ i ∧ q ≠ j := by aesop
        rw [hz q hq.1 hq.2, mul_zero]
      · push Not at hp
        rw [hz p hp.1 hp.2, zero_mul]
  · have hz (i j : Fin (2 * r + 1)) (hij : i ≠ j) : m i j = 0 :=
      le_antisymm (le_of_not_gt (fun hp => he ⟨i, j, hij, hp⟩)) (hnon i j hij)
    let j : Fin (2 * r + 1) := ⟨1, by omega⟩
    have hj : (0 : Fin (2 * r + 1)) ≠ j := by intro h; have he := congrArg Fin.val h; simp [j] at he
    exact ⟨0, j, 0, hj, hz 0 j hj, hz j 0 (Ne.symm hj), fun p q hpq _ => hz p q hpq⟩

/-- The exhaustive inverse cases for all off-diagonal observations. -/
def ChannelCases {r : ℕ} (m : PairData r) (τ κ : ℝ) : Prop :=
  (∃ i j k, Triangle m i j k ∧
    let x := reconstructed m i j k
    Factors m x ∧ τ = majority x ∧ (κ = radius x ∨ κ = -radius x)) ∨
  (∃ i j a, Sparse m i j a ∧ SparseChannel r a τ κ)

private theorem pair_cases {r : ℕ} (hr : 1 ≤ r) (m : PairData r) (τ κ : ℝ) :
    PairChannel m τ κ ↔ ChannelCases m τ κ := by
  constructor
  · intro hc
    by_cases ht : ∃ i j k, Triangle m i j k
    · obtain ⟨i, j, k, ht⟩ := ht
      exact Or.inl ⟨i, j, k, ht, (positive_triangle_channel_iff ht τ κ).1 hc⟩
    · obtain ⟨x, hx, _, _⟩ := (pair_channel_iff_factors m τ κ).1 hc
      obtain ⟨i, j, a, hm⟩ := sparse_of_no_triangle hr hx ht
      exact Or.inr ⟨i, j, a, hm, (sparse_channel_iff hm τ κ).1 hc⟩
  · rintro (⟨i, j, k, ht, h⟩ | ⟨i, j, a, hm, h⟩)
    · exact (positive_triangle_channel_iff ht τ κ).2 h
    · exact (sparse_channel_iff hm τ κ).2 h

/-- Exact inverse jointly for the entire syndrome law and the unconditional channel. -/
theorem syndrome_channel_iff {r : ℕ} (hr : 1 ≤ r) (μ : Syndrome r → ℝ) (τ κ : ℝ) :
    (∃ θ, Angles θ ∧ μ = syndromeLaw (fun j => Real.cos (θ j)) ∧
      ∀ ρ, decodedRound θ ρ = normalChannel τ κ ρ) ↔
    CharacterIdentities μ ∧ ChannelCases (pairMoment μ) τ κ := by
  rw [← pair_cases hr]
  constructor
  · rintro ⟨θ, ha, hlaw, hch⟩
    obtain ⟨hp, hchar⟩ := (syndrome_law_iff μ _).1 hlaw
    exact ⟨hchar, θ, ha, ⟨cos_mem ha, fun i j hij => (hp i j hij).symm⟩, hch⟩
  · rintro ⟨hchar, θ, ha, hx, hch⟩
    exact ⟨θ, ha, (syndrome_law_iff μ _).2 ⟨fun i j hij => (hx.2 i j hij).symm, hchar⟩, hch⟩

#print axioms syndrome_channel_iff

/-- Uniform syndromes admit exactly the all-zero pair-data arc of actual channels. -/
theorem uniform_channel_iff {r : ℕ} (hr : 1 ≤ r) (τ κ : ℝ) :
    (∃ θ, Angles θ ∧
      (fun _ : Syndrome r => (2 : ℝ)⁻¹ ^ (2 * r)) = syndromeLaw (fun j => Real.cos (θ j)) ∧
      ∀ ρ, decodedRound θ ρ = normalChannel τ κ ρ) ↔ SparseChannel r 0 τ κ := by
  let μ : Syndrome r → ℝ := fun _ => (2 : ℝ)⁻¹ ^ (2 * r)
  have hp := (syndrome_law_iff μ (fun _ => 0)).mp uniform_syndrome.symm
  let j : Fin (2 * r + 1) := ⟨1, by omega⟩
  have hj : (0 : Fin (2 * r + 1)) ≠ j := by
    intro h
    have he := congrArg Fin.val h
    simp [j] at he
  have hz (i j : Fin (2 * r + 1)) (h : i ≠ j) : pairMoment μ i j = 0 := by
    simpa using hp.1 i j h
  have hs : Sparse (pairMoment μ) 0 j 0 :=
    ⟨hj, hz 0 j hj, hz j 0 (Ne.symm hj), fun p q hpq _ => hz p q hpq⟩
  change (∃ θ, Angles θ ∧ μ = syndromeLaw (fun j => Real.cos (θ j)) ∧
    ∀ ρ, decodedRound θ ρ = normalChannel τ κ ρ) ↔ _
  rw [syndrome_channel_iff hr, ← pair_cases hr, sparse_channel_iff hs, and_iff_right hp.2]

#print axioms uniform_channel_iff

end D5.S3.Quantum.Recovery.Repetition.OddInverse
