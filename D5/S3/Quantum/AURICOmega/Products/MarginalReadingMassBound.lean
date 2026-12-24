/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingMassBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For nonnegative flip values, few sets of cells carry weight below a power of two. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws

/-! The windows `2 ^ k - 3 ≤ N ≤ 2 ^ k` in terms of one number, and a bound on the weight of few
sets under a law with nonnegative flip values.

The number `windowModulus N` is `N`, `(N + 3) / 2`, `(N + 2) / 2` or `N + 1` for
`N ≡ 0, 1, 2, 3 (mod 4)`. It is a power of two exactly when `N` lies in a window.

Let `c` be weights on the sets of cells whose flip values `∑ S, c S * (-1) ^ |S ∩ A|` are
nonnegative. For families `K ⊆ L` closed under symmetric difference, with `∅ ∈ K`, the mean of
`c` over `L` is at most its mean over `K`: the mean over `K` is `2 ^ (-N)` times the sum of the
flip values at the sets that meet every member of `K` evenly, and there are fewer such sets for
`L`.

Let `c` also be nonnegative, let `Bl` be a family of `m` nonempty sets, and let `W` be the weight
of the other nonempty sets. Starting from `{∅}`, a family closed under symmetric difference that
avoids `Bl` can be doubled as long as it has fewer than `2 ^ N / (m + 1)` members, and averaging
over the possible doublings finds one that adds little weight. Doubling until the family has
`2 ^ N / 2 ^ p` members, where `m + 1 < 2 ^ (p + 1)`, and comparing its mean with the mean over all
sets bounds the weight of `Bl` by `(2 ^ p - 1) * c ∅` plus a multiple of `W`. -/

noncomputable section

open scoped symmDiff Finset

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws

variable {N : ℕ}

/-! ### The windows -/

/-- The number that decides the windows: `N`, `(N + 3) / 2`, `(N + 2) / 2` or `N + 1` for
`N ≡ 0, 1, 2, 3 (mod 4)`. All divisions are exact. -/
def windowModulus (N : ℕ) : ℕ :=
  if N % 4 = 0 then N else if N % 4 = 1 then (N + 3) / 2 else if N % 4 = 2 then (N + 2) / 2
    else N + 1

/-- The number `windowModulus N` is a power of two exactly when `N` lies in a window
`2 ^ k - 3 ≤ N ≤ 2 ^ k` with `k ≥ 2`. -/
theorem windowModulus_eq_two_pow_iff (N : ℕ) :
    (∃ k, windowModulus N = 2 ^ k) ↔ ∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k := by
  have hmod : ∀ k, 2 ≤ k → 2 ^ k % 4 = 0 := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    omega
  constructor
  · rintro ⟨k, hk⟩
    have h0 : k = 0 → 2 ^ k = 1 := by
      rintro rfl
      rfl
    have h1 : k = 1 → 2 ^ k = 2 := by
      rintro rfl
      rfl
    have h2 := pow_succ 2 k
    unfold windowModulus at hk
    split_ifs at hk
    · exact ⟨k, by omega, by omega, by omega⟩
    · exact ⟨k + 1, by omega, by omega, by omega⟩
    · exact ⟨k + 1, by omega, by omega, by omega⟩
    · exact ⟨k, by omega, by omega, by omega⟩
  · rintro ⟨k, hk, h1, h2⟩
    have h4 := hmod k hk
    have h3 : 2 ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have hN4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
    rcases hN4 with h | h | h | h
    · exact ⟨k, by simp only [windowModulus, h]; norm_num; omega⟩
    · exact ⟨k - 1, by simp only [windowModulus, h]; norm_num; omega⟩
    · exact ⟨k - 1, by simp only [windowModulus, h]; norm_num; omega⟩
    · exact ⟨k, by simp only [windowModulus, h]; norm_num; omega⟩

/-! ### Means over families closed under symmetric difference -/

/-- `2 ^ N` times the weight of a family `K` closed under symmetric difference is `|K|` times the
sum of the flip values at the sets that meet every member of `K` evenly. -/
private theorem two_pow_mul_sum {c : Finset (Fin N) → ℝ} {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) :
    2 ^ N * ∑ S ∈ K, c S =
      #K * ∑ A with ∀ S ∈ K, Even #(S ∩ A), mixture c 1 (signFlip A) := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun S _ => (sum_mixture_one_flip c S).symm,
    Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_mul, sum_sign hK A]
  split_ifs <;> simp

/-- Means decrease along families closed under symmetric difference. If all flip values are
nonnegative and `K ⊆ L` are closed under symmetric difference, the mean of `c` over `L` is at most
its mean over `K`; here multiplied by `|K| * |L|`. -/
theorem card_mul_sum_le {c : Finset (Fin N) → ℝ} (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    {K L : Finset (Finset (Fin N))} (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K)
    (hL : ∀ S ∈ L, ∀ T ∈ L, S ∆ T ∈ L) (hKL : K ⊆ L) :
    #K * ∑ S ∈ L, c S ≤ #L * ∑ S ∈ K, c S := by
  have h : ∑ A with ∀ S ∈ L, Even #(S ∩ A), mixture c 1 (signFlip A) ≤
      ∑ A with ∀ S ∈ K, Even #(S ∩ A), mixture c 1 (signFlip A) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.monotone_filter_right _ fun A _ hA S hS => hA S (hKL hS)) fun A _ _ => hf A
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ #K * #L)
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ N)
  calc 2 ^ N * (#K * ∑ S ∈ L, c S) = #K * (2 ^ N * ∑ S ∈ L, c S) := by ring
    _ = #K * #L * ∑ A with ∀ S ∈ L, Even #(S ∩ A), mixture c 1 (signFlip A) := by
      rw [two_pow_mul_sum hL, mul_assoc]
    _ ≤ #K * #L * ∑ A with ∀ S ∈ K, Even #(S ∩ A), mixture c 1 (signFlip A) := h1
    _ = #L * (2 ^ N * ∑ S ∈ K, c S) := by
      rw [two_pow_mul_sum hK]
      ring
    _ = 2 ^ N * (#L * ∑ S ∈ K, c S) := by ring

/-! ### Doubling a family that avoids given sets -/

/-- One doubling. Let `K` be closed under symmetric difference, contain `∅` and avoid `Bl`, with
`(|Bl| + 1) * |K| < 2 ^ N`. Then some family with the same properties has `2 |K|` members and
weight at most that of `K` plus `|K| / (2 ^ N - (|Bl| + 1) * |K|)` times the weight of the nonempty
sets outside `Bl`. -/
private theorem exists_double {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S)
    {Bl K : Finset (Finset (Fin N))} (h0 : ∅ ∈ K) (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K)
    (hd : Disjoint K Bl) (hlt : (#Bl + 1) * #K < 2 ^ N) :
    ∃ K' : Finset (Finset (Fin N)), ∅ ∈ K' ∧ (∀ S ∈ K', ∀ T ∈ K', S ∆ T ∈ K') ∧
      Disjoint K' Bl ∧ #K' = 2 * #K ∧ ∑ S ∈ K', c S ≤ ∑ S ∈ K, c S +
        #K / (2 ^ N - (#Bl + 1) * #K) * ∑ S with S ≠ ∅ ∧ S ∉ Bl, c S := by
  set W := ∑ S with S ≠ ∅ ∧ S ∉ Bl, c S with hW
  set bad : Finset (Finset (Fin N)) := K ∪ (Bl ×ˢ K).image fun q => q.2 ∆ q.1 with hbad
  have hbadcard : #bad ≤ (#Bl + 1) * #K := by
    refine (Finset.card_union_le _ _).trans ?_
    have := (Finset.card_image_le (s := Bl ×ˢ K) (f := fun q => q.2 ∆ q.1))
    rw [Finset.card_product] at this
    linarith
  have hgood : ∀ T, T ∈ badᶜ ↔ T ∉ K ∧ ∀ S ∈ K, S ∆ T ∉ Bl := by
    intro T
    simp only [hbad, Finset.mem_compl, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Prod.exists, not_or, not_exists, not_and, and_imp]
    refine and_congr_right fun _ => ⟨fun h S hS hB => ?_, fun h B S hB hS he => ?_⟩
    · exact h _ S hB hS (symmDiff_symmDiff_cancel_left _ _)
    · exact h S hS (he ▸ (symmDiff_symmDiff_cancel_left S B).symm ▸ hB)
  have hcard : (2 : ℝ) ^ N - (#Bl + 1) * #K ≤ #badᶜ := by
    have h1 := Finset.card_compl_add_card bad
    rw [Fintype.card_finset, Fintype.card_fin] at h1
    have h2 : (2 : ℝ) ^ N = #badᶜ + #bad := by exact_mod_cast h1.symm
    have h3 : (#bad : ℝ) ≤ (#Bl + 1) * #K := by exact_mod_cast hbadcard
    linarith
  have hD : (0 : ℝ) < 2 ^ N - (#Bl + 1) * #K := by
    have : ((#Bl + 1) * #K : ℝ) < 2 ^ N := by exact_mod_cast hlt
    linarith
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun S _ => hc S
  have hsum : ∑ T ∈ badᶜ, ∑ S ∈ K, c (S ∆ T) ≤ #K * W := by
    rw [Finset.sum_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun S hS => ?_
    rw [← Finset.sum_image (f := c) (g := fun T => S ∆ T)
      fun T _ T' _ h => symmDiff_right_injective S h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun U hU => ?_) fun U _ _ => hc U
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨hT1, hT2⟩ := (hgood T).mp hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hT1 ?_, hT2 S hS⟩
    rwa [← symmDiff_eq_bot.mp h]
  obtain ⟨T, hT, hTle⟩ : ∃ T ∈ badᶜ, ∑ S ∈ K, c (S ∆ T) ≤
      #K / (2 ^ N - (#Bl + 1) * #K) * W := by
    refine Finset.exists_le_of_sum_le ?_ (hsum.trans ?_)
    · exact Finset.card_pos.mp (by exact_mod_cast hD.trans_le hcard)
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc (#K : ℝ) * W = (2 ^ N - (#Bl + 1) * #K) * (#K / (2 ^ N - (#Bl + 1) * #K) * W) := by
            rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hD.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hD.le) hW0)
  obtain ⟨hT1, hT2⟩ := (hgood T).mp hT
  have hinj : Set.InjOn (fun S => S ∆ T) K := fun S _ S' _ h => symmDiff_left_injective T h
  have hdis : Disjoint K (K.image fun S => S ∆ T) := by
    rw [Finset.disjoint_left]
    intro U hU hU'
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU'
    exact hT1 (by simpa using hK S hS _ hU)
  refine ⟨K ∪ K.image fun S => S ∆ T, Finset.mem_union_left _ h0, ?_, ?_, ?_, ?_⟩
  · intro S hS U hU
    simp only [Finset.mem_union, Finset.mem_image] at hS hU ⊢
    rcases hS with hS | ⟨S, hS, rfl⟩ <;> rcases hU with hU | ⟨U, hU, rfl⟩
    · exact Or.inl (hK S hS U hU)
    · exact Or.inr ⟨S ∆ U, hK S hS U hU, symmDiff_assoc _ _ _⟩
    · exact Or.inr ⟨S ∆ U, hK S hS U hU, symmDiff_right_comm _ _ _⟩
    · left
      rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]
      exact hK S hS U hU
  · refine Finset.disjoint_union_left.mpr ⟨hd, Finset.disjoint_left.mpr fun U hU => ?_⟩
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
    exact hT2 S hS
  · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj, two_mul]
  · rw [Finset.sum_union hdis, Finset.sum_image hinj]
    linarith

/-- Repeated doubling. If `|Bl| + 1 ≤ 2 ^ (p + 1)`, `∅ ∉ Bl` and `t + p + 1 ≤ N`, some family
closed under symmetric difference that contains `∅` and avoids `Bl` has `2 ^ t` members and weight
at most `c ∅` plus `2 ^ (t + 1) / 2 ^ N` times the weight of the nonempty sets outside `Bl`. -/
private theorem exists_family {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S)
    {Bl : Finset (Finset (Fin N))} (hBl : ∅ ∉ Bl) {p : ℕ} (hp : #Bl + 1 ≤ 2 ^ (p + 1)) (t : ℕ)
    (ht : t + (p + 1) ≤ N) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      Disjoint K Bl ∧ #K = 2 ^ t ∧
      ∑ S ∈ K, c S ≤ c ∅ + 2 * 2 ^ t / 2 ^ N * ∑ S with S ≠ ∅ ∧ S ∉ Bl, c S := by
  have hW0 : 0 ≤ ∑ S with S ≠ ∅ ∧ S ∉ Bl, c S := Finset.sum_nonneg fun S _ => hc S
  induction t with
  | zero =>
    refine ⟨{∅}, by simp, by simp, by simpa using hBl, by simp, ?_⟩
    rw [Finset.sum_singleton]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hW0)
  | succ t ih =>
    obtain ⟨K, h0, hK, hd, hcard, hle⟩ := ih (by omega)
    have h1 : 2 * ((#Bl + 1) * 2 ^ t) ≤ 2 ^ N :=
      calc 2 * ((#Bl + 1) * 2 ^ t) ≤ 2 * (2 ^ (p + 1) * 2 ^ t) := by gcongr
        _ = 2 ^ (t + 1 + (p + 1)) := by ring
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) ht
    have h2 : (2 * ((#Bl + 1) * 2 ^ t) : ℝ) ≤ 2 ^ N := by exact_mod_cast h1
    have h3 : (0 : ℝ) < 2 ^ N := by positivity
    obtain ⟨K', h0', hK', hd', hcard', hle'⟩ := exists_double hc h0 hK hd (by
      rw [hcard]
      have : 0 < 2 ^ N := by positivity
      omega)
    refine ⟨K', h0', hK', hd', by rw [hcard', hcard, pow_succ, mul_comm], hle'.trans ?_⟩
    have h4 : (#K : ℝ) / (2 ^ N - (#Bl + 1) * #K) ≤ 2 * 2 ^ t / 2 ^ N := by
      rw [hcard]
      push_cast
      rw [div_le_div_iff₀ (by linarith) h3]
      have : (0 : ℝ) < 2 ^ t := by positivity
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hW0
    have h6 : (2 : ℝ) * 2 ^ (t + 1) / 2 ^ N = 2 * 2 ^ t / 2 ^ N + 2 * 2 ^ t / 2 ^ N := by ring
    rw [h6, add_mul (2 * 2 ^ t / 2 ^ N : ℝ)]
    linarith

/-- The mass bound. Let `c` be nonnegative weights with nonnegative flip values, `Bl` a family of
nonempty sets of cells and `|Bl| + 1 < 2 * 2 ^ p`. The weight of `Bl` is at most
`(2 ^ p - 1) * c ∅` plus `2 ^ p / (2 * 2 ^ p - 1 - |Bl|)` times the weight of the other nonempty
sets of positive weight. -/
theorem sum_le_of_card_lt {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) {Bl : Finset (Finset (Fin N))} (hBl : ∅ ∉ Bl)
    {p : ℕ} (hp : #Bl + 1 < 2 * 2 ^ p) :
    ∑ S ∈ Bl, c S ≤ (2 ^ p - 1) * c ∅ + 2 ^ p / (2 * 2 ^ p - 1 - #Bl) *
      ∑ S with 0 < c S ∧ S ≠ ∅ ∧ S ∉ Bl, c S := by
  have hWeq : ∑ S with 0 < c S ∧ S ≠ ∅ ∧ S ∉ Bl, c S = ∑ S with S ≠ ∅ ∧ S ∉ Bl, c S := by
    refine Finset.sum_subset (Finset.monotone_filter_right _ fun S _ h => h.2) fun S _ hS => ?_
    refine ((hc S).eq_or_lt.resolve_right fun h => hS ?_).symm
    simp_all
  have hW0 : 0 ≤ ∑ S with S ≠ ∅ ∧ S ∉ Bl, c S := Finset.sum_nonneg fun S _ => hc S
  have htot : ∑ S, c S = c ∅ + ∑ S ∈ Bl, c S + ∑ S with S ≠ ∅ ∧ S ∉ Bl, c S := by
    rw [← Finset.sum_insert hBl, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (· ∈ insert ∅ Bl)]
    congr 1
    · exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
    · simp only [Finset.mem_insert, not_or]
  rw [hWeq]
  set W := ∑ S with S ≠ ∅ ∧ S ∉ Bl, c S
  have hg : (0 : ℝ) < 2 * 2 ^ p - 1 - #Bl := by
    have : ((#Bl : ℝ) + 1) < 2 * 2 ^ p := by exact_mod_cast hp
    linarith
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hc0 : 0 ≤ c ∅ := hc ∅
  rcases le_or_gt N p with hNp | hNp
  · have h1 : ∑ S, c S ≤ 2 ^ N * c ∅ := by
      have := Finset.sum_le_card_nsmul Finset.univ c (c ∅) fun S _ => le_empty hf S
      simpa [Finset.card_univ, Fintype.card_finset] using this
    have h2 : (2 : ℝ) ^ N ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hNp
    have h3 := mul_le_mul_of_nonneg_right h2 hc0
    have h4 : 0 ≤ 2 ^ p / (2 * 2 ^ p - 1 - #Bl) * W := by positivity
    linarith
  · obtain ⟨t, rfl⟩ : ∃ t, N = t + (p + 1) := ⟨N - (p + 1), by omega⟩
    have hq : (0 : ℝ) < 2 ^ t := by positivity
    have hpow : 2 ^ (t + (p + 1)) = 2 * 2 ^ p * 2 ^ t := by ring
    have hpowR : (2 : ℝ) ^ (t + (p + 1)) = 2 * 2 ^ p * 2 ^ t := by ring
    obtain ⟨K, h0, hK, hd, hcard, hle⟩ := exists_family hc hBl (p := p)
      (by rw [pow_succ]; omega) t le_rfl
    obtain ⟨K', h0', hK', hd', hcard', hle'⟩ := exists_double hc h0 hK hd (by
      rw [hcard, hpow]
      exact Nat.mul_lt_mul_of_pos_right hp (by positivity))
    have hA := card_mul_sum_le hf hK' (L := Finset.univ) (fun _ _ _ _ => Finset.mem_univ _)
      (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hcard', hcard, hpow] at hA
    rw [hcard, hpowR] at hle'
    push_cast at hA hle'
    rw [hpowR] at hle
    have e1 : (2 : ℝ) * 2 ^ t / (2 * 2 ^ p * 2 ^ t) = 1 / 2 ^ p := by field_simp
    have e2 : (2 : ℝ) ^ t / (2 * 2 ^ p * 2 ^ t - (#Bl + 1) * 2 ^ t) =
        1 / (2 * 2 ^ p - 1 - #Bl) := by
      rw [← sub_mul, div_eq_div_iff (mul_pos (by linarith) hq).ne' hg.ne']
      ring
    rw [e1] at hle
    rw [e2] at hle'
    have h1 : ∑ S, c S ≤ 2 ^ p * ∑ S ∈ K', c S := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * 2 ^ t)
      linarith
    have h2 := mul_le_mul_of_nonneg_left (hle'.trans (add_le_add_left hle _)) hP.le
    have h3 : 2 ^ p * (c ∅ + 1 / 2 ^ p * W + 1 / (2 * 2 ^ p - 1 - #Bl) * W) =
        2 ^ p * c ∅ + W + 2 ^ p / (2 * 2 ^ p - 1 - #Bl) * W := by
      field_simp
    linarith

/-- The mass bound for the weights relative to the empty set. Let `c` be nonnegative
weights with nonnegative flip values and `Bl` a family of nonempty sets of cells with
`|Bl| + 1 < 2 * 2 ^ p`. The sum of `c S / c ∅` over `Bl` is at most `2 ^ p - 1` plus
`2 ^ p / (2 * 2 ^ p - 1 - |Bl|)` times the same sum over the other nonempty sets of positive
weight. -/
theorem sum_div_le_of_card_lt {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) {Bl : Finset (Finset (Fin N))} (hBl : ∅ ∉ Bl)
    {p : ℕ} (hp : #Bl + 1 < 2 * 2 ^ p) :
    ∑ S ∈ Bl, c S / c ∅ ≤ 2 ^ p - 1 + 2 ^ p / (2 * 2 ^ p - 1 - #Bl) *
      ∑ S with 0 < c S ∧ S ≠ ∅ ∧ S ∉ Bl, c S / c ∅ := by
  rcases (hc ∅).eq_or_lt with h0 | h0
  · have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    simp only [← h0, div_zero, Finset.sum_const_zero, mul_zero]
    linarith
  · rw [← Finset.sum_div, ← Finset.sum_div, div_le_iff₀ h0, add_mul, mul_assoc,
      div_mul_cancel₀ _ h0.ne']
    exact sum_le_of_card_lt hc hf hBl hp

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
