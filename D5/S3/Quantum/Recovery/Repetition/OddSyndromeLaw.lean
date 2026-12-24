/- GID: D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Repetition/OddSyndromeLaw
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Product moments and exact observability of odd repetition syndromes. -/

import D5.S3.Quantum.Recovery.Repetition.OddRound

/-! The characters of the quotient by simultaneous bit flip are indexed by even
sets of endpoints. Their moments factor under the independent sign law. -/

noncomputable section
open Finset
open scoped BigOperators symmDiff

namespace D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw

open OddRound
set_option autoImplicit false

/-- An observed syndrome is the tuple of adjacent parity bits. -/
abbrev Syndrome (r : ℕ) := Fin (2 * r) → Bool

/-- The physical sign at one site of the error word. -/
def siteSign {r : ℕ} (E : Word r) (j : Fin (2 * r + 1)) : ℝ :=
  Round.siteSign E j

/-- The product of signs at the selected endpoints. -/
def endpointCharacter {r : ℕ} (T E : Word r) : ℝ :=
  Round.endpointCharacter T E

private theorem sign_sq {r : ℕ} (E : Word r) (j : Fin (2 * r + 1)) :
    Round.siteSign E j * Round.siteSign E j = 1 := by
  unfold Round.siteSign
  split <;> norm_num

private theorem char_compl {r : ℕ} (T E : Word r) (hT : Even T.card) :
    Round.endpointCharacter T Eᶜ = Round.endpointCharacter T E := by
  have h (j : Fin (2 * r + 1)) : Round.siteSign Eᶜ j = -1 * Round.siteSign E j := by
    by_cases hj : j ∈ E <;> simp [Round.siteSign, hj]
  simp only [Round.endpointCharacter, h, prod_mul_distrib, prod_const, hT.neg_one_pow, one_mul]

private theorem char_symmDiff {r : ℕ} (T U E : Word r) :
    Round.endpointCharacter (T ∆ U) E = Round.endpointCharacter T E * Round.endpointCharacter U E := by
  classical
  simp only [Round.endpointCharacter]
  rw [symmDiff_def, sup_eq_union, prod_union (disjoint_sdiff_sdiff : Disjoint (T \ U) (U \ T))]
  have h (s t : Word r) :
      (∏ j ∈ s, Round.siteSign E j) = (∏ j ∈ s \ t, Round.siteSign E j) * ∏ j ∈ s ∩ t, Round.siteSign E j := by
    rw [← prod_union (disjoint_sdiff_inter s t), sdiff_union_inter]
  rw [h T U, h U T, inter_comm U T]
  have hs : (∏ j ∈ T ∩ U, Round.siteSign E j) * (∏ j ∈ T ∩ U, Round.siteSign E j) = 1 := by
    rw [← prod_mul_distrib]
    simp_rw [sign_sq, prod_const_one]
  rw [mul_mul_mul_comm, hs, mul_one]

private def parityPrefix {r : ℕ} (s : Syndrome r) : Fin (2 * r + 1) → Bool :=
  Fin.induction false (fun j b => b ^^ s j)

private theorem prefix_checks {r : ℕ} (E : Word r) (i : Fin (2 * r + 1)) :
    parityPrefix (checks E) i = (decide ((0 : Fin (2 * r + 1)) ∈ E) ^^ decide (i ∈ E)) := by
  induction i using Fin.induction with
  | zero => simp [parityPrefix, Fin.induction_zero]
  | succ j ih =>
    rw [parityPrefix, Fin.induction_succ, ← parityPrefix, ih]
    unfold checks
    generalize decide ((0 : Fin (2 * r + 1)) ∈ E) = a
    generalize decide (j.castSucc ∈ E) = b
    generalize decide (j.succ ∈ E) = c
    cases a <;> cases b <;> cases c <;> rfl

private theorem representative_checks_surjective (r : ℕ) :
    Function.Surjective (fun E : Representative r => checks E.val) := by
  intro s
  obtain ⟨w, hw⟩ := Round.checks_surjective (2 * r) s
  obtain ⟨⟨E, j⟩, he⟩ := (wordEquiv r).surjective w
  refine ⟨E, ?_⟩
  have hc := ((complementary_syndrome_recovery r).1 E.val w).2
    (by fin_cases j <;> simp [wordEquiv, word] at he <;> simp [← he])
  exact hc.trans hw

/-- The syndrome law is the pushforward of the independent sign weights. -/
def syndromeLaw {r : ℕ} (x : Fin (2 * r + 1) → ℝ) (s : Syndrome r) : ℝ :=
  ∑ E : Word r with checks E = s, weight x E

/-- The expectation of the even endpoint character, using the unique minimum-weight
representative to evaluate it. -/
def moment {r : ℕ} (μ : Syndrome r → ℝ) (T : Word r) : ℝ :=
  ∑ E : Representative r, μ (checks E.val) * Round.endpointCharacter T E.val

private theorem representative_checks_injective (r : ℕ) :
    Function.Injective (fun E : Representative r => checks E.val) := by
  intro E F h
  rcases ((complementary_syndrome_recovery r).1 E.val F.val).mp h with h' | h'
  · exact (Subtype.ext h').symm
  · have hc := congrArg Finset.card h'
    simp [card_compl] at hc
    have := E.property
    have := F.property
    omega

private def syndromeEquiv (r : ℕ) : Representative r ≃ Syndrome r :=
  Equiv.ofBijective _ ⟨representative_checks_injective r, representative_checks_surjective r⟩

private theorem sum_words {r : ℕ} (f : Word r → ℝ) :
    ∑ w, f w = ∑ E : Representative r, (f E.val + f E.valᶜ) := by
  rw [← Fintype.sum_equiv (wordEquiv r) (fun p => f (word p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, word]

private theorem syndrome_at {r : ℕ} (x : Fin (2 * r + 1) → ℝ) (E : Representative r) :
    syndromeLaw x (checks E.val) = weight x E.val + weight x E.valᶜ := by
  unfold syndromeLaw
  have hf : (univ.filter fun F : Word r => checks F = checks E.val) = {E.val, E.valᶜ} := by
    ext w
    rw [mem_filter_univ, eq_comm, (complementary_syndrome_recovery r).1]
    simp
  have hn : E.val ∉ ({E.valᶜ} : Finset (Word r)) := by
    simp only [mem_singleton]
    intro h
    have hc := congrArg Finset.card h
    simp [card_compl] at hc
    omega
  rw [hf, sum_insert hn, sum_singleton]

/-- The corrected branch probabilities give the adjacent-check pushforward.
Every even character has the corresponding product moment. -/
theorem syndrome_law_moments {r : ℕ} (θ : Fin (2 * r + 1) → ℝ) :
    (∀ E : Representative r,
      syndromeLaw (fun j => Real.cos (θ j)) (checks E.val) = syndromeWeight θ E) ∧
    ∀ T : Word r, Even T.card →
      moment (syndromeLaw (fun j => Real.cos (θ j))) T = ∏ j ∈ T, Real.cos (θ j) := by
  refine ⟨fun E => syndrome_at _ E, fun T hT => ?_⟩
  rw [← Round.weighted_character _ T, sum_words]
  unfold moment
  simp_rw [syndrome_at, char_compl T _ hT, add_mul]
  rfl

/-- All endpoint pair moments, including pairs of nonadjacent sites. -/
def pairMoment {r : ℕ} (μ : Syndrome r → ℝ) (i j : Fin (2 * r + 1)) : ℝ :=
  moment μ {i, j}

private theorem product_moment {r : ℕ} (x : Fin (2 * r + 1) → ℝ) (T : Word r)
    (hT : Even T.card) : moment (syndromeLaw x) T = ∏ j ∈ T, x j := by
  rw [← Round.weighted_character _ T, sum_words]
  unfold moment
  simp_rw [syndrome_at, char_compl T _ hT, add_mul]
  rfl

private theorem pair_moment_product {r : ℕ} (x : Fin (2 * r + 1) → ℝ)
    {i j : Fin (2 * r + 1)} (hij : i ≠ j) :
    pairMoment (syndromeLaw x) i j = x i * x j := by
  have h : j ∉ ({i} : Word r) := by simpa using Ne.symm hij
  unfold pairMoment
  rw [product_moment, prod_insert (by simpa using hij), prod_singleton]
  simp [card_insert_of_notMem (by simpa using hij : i ∉ ({j} : Word r))]

private def evenize {r : ℕ} (T : Word r) : Word r :=
  if Even T.card then T else insert 0 T

private theorem evenize_even {r : ℕ} {T : Word r} (hT : 0 ∉ T) :
    Even (evenize T).card := by
  by_cases h : Even T.card
  · simp [evenize, h]
  · simp [evenize, h, card_insert_of_notMem hT, Nat.even_add_one]

private theorem sign_pow {r : ℕ} (E : Word r) (i : Fin (2 * r + 1)) (k : ℕ) :
    Round.siteSign E i ^ k = if Even k then 1 else Round.siteSign E i := by
  by_cases h : i ∈ E
  · rcases Nat.even_or_odd k with he | ho
    · simp [Round.siteSign, h, he, he.neg_one_pow]
    · have hn : ¬ Even k := Nat.not_even_iff_odd.mpr ho
      simp [Round.siteSign, h, hn, ho.neg_one_pow]
  · simp [Round.siteSign, h]

private theorem char_evenize {r : ℕ} {T : Word r} (hT : 0 ∉ T) (E : Word r) :
    Round.endpointCharacter (evenize T) E = ∏ j ∈ T, Round.siteSign E 0 * Round.siteSign E j := by
  rw [prod_mul_distrib, prod_const, sign_pow]
  by_cases he : Even T.card
  · simp [Round.endpointCharacter, evenize, he]
  · simp [Round.endpointCharacter, evenize, he, prod_insert hT]

private theorem relative_separates {r : ℕ} {E F : Representative r}
    (h : ∀ j, j ≠ 0 → Round.siteSign E.val 0 * Round.siteSign E.val j = Round.siteSign F.val 0 * Round.siteSign F.val j) :
    E = F := by
  have h0 : Round.siteSign E.val 0 * Round.siteSign E.val 0 = Round.siteSign F.val 0 * Round.siteSign F.val 0 := by
    rw [sign_sq, sign_sq]
  have hall (j : Fin (2 * r + 1)) :
      Round.siteSign E.val 0 * Round.siteSign E.val j = Round.siteSign F.val 0 * Round.siteSign F.val j := by
    by_cases hj : j = 0
    · simpa [hj] using h0
    · exact h j hj
  have hprod (j : Fin (2 * r + 1)) :
      Round.siteSign E.val j * Round.siteSign F.val j = Round.siteSign E.val 0 * Round.siteSign F.val 0 := by
    calc
      _ = Round.siteSign E.val j * Round.siteSign F.val j * (Round.siteSign E.val 0 * Round.siteSign E.val 0) := by
        rw [sign_sq, mul_one]
      _ = (Round.siteSign E.val 0 * Round.siteSign E.val j) * Round.siteSign F.val j * Round.siteSign E.val 0 := by ring
      _ = _ := by rw [hall, mul_assoc (Round.siteSign F.val 0), sign_sq]; ring
  have hword : F.val = E.val ∨ F.val = E.valᶜ := by
    by_cases hE : (0 : Fin (2 * r + 1)) ∈ E.val <;>
      by_cases hF : (0 : Fin (2 * r + 1)) ∈ F.val
    · left
      ext j
      have hj := hprod j
      by_cases he : j ∈ E.val <;> by_cases hf : j ∈ F.val <;>
        norm_num [Round.siteSign, hE, hF, he, hf] at hj
      all_goals simp_all
    · right
      ext j
      have hj := hprod j
      by_cases he : j ∈ E.val <;> by_cases hf : j ∈ F.val <;>
        norm_num [Round.siteSign, hE, hF, he, hf] at hj
      all_goals simp_all
    · right
      ext j
      have hj := hprod j
      by_cases he : j ∈ E.val <;> by_cases hf : j ∈ F.val <;>
        norm_num [Round.siteSign, hE, hF, he, hf] at hj
      all_goals simp_all
    · left
      ext j
      have hj := hprod j
      by_cases he : j ∈ E.val <;> by_cases hf : j ∈ F.val <;>
        norm_num [Round.siteSign, hE, hF, he, hf] at hj
      all_goals simp_all
  rcases hword with hword | hword
  · exact (Subtype.ext hword).symm
  · have hc := congrArg Finset.card hword
    simp [card_compl] at hc
    have := E.property
    have := F.property
    omega

private theorem moment_kernel {r : ℕ} (E F : Representative r) :
    let rest : Word r := univ.erase 0
    (∑ T ∈ rest.powerset,
      Round.endpointCharacter (evenize T) E.val * Round.endpointCharacter (evenize T) F.val) =
      if E = F then (2 : ℝ) ^ rest.card else 0 := by
  dsimp only
  let rest : Word r := univ.erase 0
  let g := fun j => (Round.siteSign E.val 0 * Round.siteSign E.val j) * (Round.siteSign F.val 0 * Round.siteSign F.val j)
  calc
    _ = ∑ T ∈ rest.powerset, ∏ j ∈ T, g j := by
      apply sum_congr rfl
      intro T hT
      have hn : (0 : Fin (2 * r + 1)) ∉ T := fun hh =>
        notMem_erase 0 univ ((mem_powerset.mp hT) hh)
      rw [char_evenize hn, char_evenize hn]
      exact (prod_mul_distrib).symm
    _ = ∏ j ∈ rest, (1 + g j) := (prod_one_add (f := g) rest).symm
    _ = _ := by
      by_cases hEF : E = F
      · subst F
        have h (j : Fin (2 * r + 1)) : g j = 1 := by
          dsimp [g]
          rw [mul_mul_mul_comm, sign_sq, sign_sq, one_mul]
        simp [h, one_add_one_eq_two, rest]
      · obtain ⟨j,hj,hd⟩ : ∃ j, j ≠ 0 ∧
            Round.siteSign E.val 0 * Round.siteSign E.val j ≠ Round.siteSign F.val 0 * Round.siteSign F.val j := by
          by_contra! hn
          exact hEF (relative_separates hn)
        have hg : g j = -1 := by
          dsimp [g]
          by_cases hE0 : (0 : Fin (2 * r + 1)) ∈ E.val <;>
            by_cases hEj : j ∈ E.val <;>
            by_cases hF0 : (0 : Fin (2 * r + 1)) ∈ F.val <;>
            by_cases hFj : j ∈ F.val <;> norm_num [Round.siteSign, hE0, hEj, hF0, hFj] at hd
          all_goals norm_num [Round.siteSign, hE0, hEj, hF0, hFj]
        rw [ite_eq_right hEF]
        exact prod_eq_zero (mem_erase.mpr ⟨hj, mem_univ _⟩) (by rw [hg, add_neg_cancel])

private theorem law_eq {r : ℕ} {μ ν : Syndrome r → ℝ}
    (h : ∀ T : Word r, Even T.card → moment μ T = moment ν T) : μ = ν := by
  funext s
  obtain ⟨E, rfl⟩ := representative_checks_surjective r s
  let rest : Word r := univ.erase 0
  have hprojection (μ : Syndrome r → ℝ) :
      (∑ T ∈ rest.powerset, Round.endpointCharacter (evenize T) E.val * moment μ (evenize T)) =
        (2 : ℝ) ^ rest.card * μ (checks E.val) := by
    simp only [moment, mul_sum]
    rw [sum_comm]
    have hp (F : Representative r) :
        (∑ T ∈ rest.powerset, Round.endpointCharacter (evenize T) E.val *
          (μ (checks F.val) * Round.endpointCharacter (evenize T) F.val)) =
          (if E = F then (2 : ℝ) ^ rest.card else 0) * μ (checks F.val) := by
      simp_rw [show ∀ a b c : ℝ, a * (b * c) = (a * c) * b by intros; ring]
      rw [← sum_mul, moment_kernel]
    simp_rw [hp, ite_mul, zero_mul]
    simp
  have he : (2 : ℝ) ^ rest.card * μ (checks E.val) =
      (2 : ℝ) ^ rest.card * ν (checks E.val) := by
    rw [← hprojection μ, ← hprojection ν]
    exact sum_congr rfl fun T hT => by
      rw [h _ (evenize_even (fun hn => notMem_erase 0 univ ((mem_powerset.mp hT) hn)))]
  exact mul_left_cancel₀ (by positivity) he

/-- A disjoint partition of a finite endpoint set into labelled pairs. -/
inductive Pairing {r : ℕ} : Word r → Type
  | empty : Pairing ∅
  | cons {T : Word r} (i j : Fin (2 * r + 1)) (hij : i ≠ j)
      (hi : i ∉ T) (hj : j ∉ T) (remaining : Pairing T) : Pairing (insert i (insert j T))

/-- Multiply a pair array over the pairs of the partition. -/
def Pairing.evaluate {r : ℕ} (m : Fin (2 * r + 1) → Fin (2 * r + 1) → ℝ) :
    {T : Word r} → Pairing T → ℝ
  | _, .empty => 1
  | _, .cons i j _ _ _ remaining => m i j * remaining.evaluate m

private theorem Pairing.even_card {r : ℕ} {T : Word r} (p : Pairing T) :
    Even T.card := by
  induction p with
  | empty => simp
  | @cons T i j hij hi hj _ ih =>
    rw [card_insert_of_notMem (by simp [hij, hi]), card_insert_of_notMem hj]
    simpa [Nat.even_add_one] using ih

private theorem even_pairing {r : ℕ} (T : Word r) (hT : Even T.card) : Nonempty (Pairing T) := by
  revert hT
  induction T using Finset.strongInduction with
  | H T ih =>
    intro hT
    by_cases h : T = ∅
    · subst T
      exact ⟨.empty⟩
    · have hp : 0 < T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      obtain ⟨k, hk⟩ := hT
      have hsize : 1 < T.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hsize
      let U := (T.erase i).erase j
      have hji : j ∈ T.erase i := mem_erase.mpr ⟨Ne.symm hij, hj⟩
      have hc : U.card + 2 = T.card := by
        dsimp [U]
        rw [card_erase_of_mem hji, card_erase_of_mem hi]
        omega
      have hsub : U ⊂ T := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
      have hU : Even U.card := ⟨k - 1, by omega⟩
      obtain ⟨p⟩ := ih U hsub hU
      have hrest : insert i (insert j U) = T := by rw [insert_erase hji, insert_erase hi]
      exact ⟨hrest ▸ Pairing.cons i j hij
        (fun hn => notMem_erase i T (mem_of_mem_erase hn))
        (notMem_erase j _) p⟩

/-- The higher moments must match the product of pair moments for any
partition into disjoint pairs. The empty partition checks normalization. -/
def CharacterIdentities {r : ℕ} (μ : Syndrome r → ℝ) : Prop :=
  ∀ (T : Word r) (p : Pairing T), moment μ T = p.evaluate (pairMoment μ)

private theorem paired_moment {r : ℕ} {μ : Syndrome r → ℝ} {T : Word r} (p : Pairing T)
    (x : Fin (2 * r + 1) → ℝ) (h : ∀ i j, i ≠ j → pairMoment μ i j = x i * x j) :
    p.evaluate (pairMoment μ) = ∏ j ∈ T, x j := by
  induction p with
  | empty => simp [Pairing.evaluate]
  | @cons T i j hij hi hj _ ih =>
    rw [Pairing.evaluate, h i j hij, ih, prod_insert (by simp [hij, hi]), prod_insert hj, mul_assoc]

/-- For a candidate vector of site means, the exact law agrees with its
product pushforward precisely when the pair data and all character identities agree. -/
theorem syndrome_law_iff {r : ℕ} (μ : Syndrome r → ℝ) (x : Fin (2 * r + 1) → ℝ) :
    μ = syndromeLaw x ↔
      (∀ i j, i ≠ j → pairMoment μ i j = x i * x j) ∧ CharacterIdentities μ := by
  constructor
  · rintro rfl
    have hp := fun i j hij => pair_moment_product x (i := i) (j := j) hij
    refine ⟨hp, fun T p => ?_⟩
    rw [product_moment x T p.even_card, paired_moment p x hp]
  · rintro ⟨hp, hchars⟩
    apply law_eq
    intro T hT
    obtain ⟨p⟩ := even_pairing T hT
    rw [hchars T p, paired_moment p x hp, product_moment x T hT]

#print axioms syndrome_law_moments
#print axioms syndrome_law_iff

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

private theorem bitSign_xor (a b : Bool) : bitSign (a ^^ b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

private theorem site_sign_bit {r : ℕ} (E : Word r) (i : Fin (2 * r + 1)) :
    bitSign (decide (i ∈ E)) = Round.siteSign E i := by
  by_cases h : i ∈ E <;> simp [bitSign, Round.siteSign, h]

/-- Product of the check signs along a path, encoded by the XOR of two prefixes. -/
def pathSign {r : ℕ} (s : Syndrome r) (i j : Fin (2 * r + 1)) : ℝ :=
  bitSign (parityPrefix s i ^^ parityPrefix s j)

private theorem path_at_word {r : ℕ} (E : Word r) (i j : Fin (2 * r + 1)) :
    pathSign (checks E) i j = Round.siteSign E i * Round.siteSign E j := by
  unfold pathSign
  rw [prefix_checks, prefix_checks]
  simp only [bitSign_xor, site_sign_bit]
  rw [mul_mul_mul_comm, sign_sq, one_mul]

/-- A pair moment is the observable expectation of the adjacent-check path product. -/
theorem pair_moment_path {r : ℕ} (μ : Syndrome r → ℝ)
    {i j : Fin (2 * r + 1)} (hij : i ≠ j) :
    pairMoment μ i j = ∑ s, μ s * pathSign s i j := by
  unfold pairMoment moment
  refine Fintype.sum_equiv (syndromeEquiv r) _ _ fun E => ?_
  change μ (checks E.val) * Round.endpointCharacter {i,j} E.val =
    μ (checks E.val) * pathSign (checks E.val) i j
  rw [path_at_word, Round.endpointCharacter, prod_insert (by simpa using hij), prod_singleton]

/-- Uniform check probabilities are exactly the law obtained with all sites fair. -/
theorem uniform_syndrome {r : ℕ} :
    syndromeLaw (fun _ : Fin (2 * r + 1) => 0) = fun _ => (2 : ℝ)⁻¹ ^ (2 * r) := by
  funext s
  obtain ⟨E, rfl⟩ := representative_checks_surjective r s
  rw [syndrome_at]
  simp only [weight, neg_zero, ite_self, prod_const, card_univ, Fintype.card_fin,
    pow_succ]
  ring

private theorem uniform_character {r : ℕ} (T : Word r) (hT : Even T.card) :
    moment (fun _ => (2 : ℝ)⁻¹ ^ (2 * r)) T = if T = ∅ then 1 else 0 := by
  rw [← uniform_syndrome, product_moment _ _ hT]
  by_cases ht : T = ∅
  · simp [ht]
  · rw [ite_eq_right ht]
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr ht
    exact prod_eq_zero hj rfl

private theorem moment_uniform_perturbation {r : ℕ} (A T : Word r)
    (hA : Even A.card) (hT : Even T.card) :
    moment (fun s => (2 : ℝ)⁻¹ ^ (2 * r) *
      (1 + Round.endpointCharacter A ((syndromeEquiv r).symm s).val / 2)) T =
      (if T = ∅ then 1 else 0) + (if A = T then 1 else 0) / 2 := by
  have he (E : Representative r) : (syndromeEquiv r).symm (checks E.val) = E :=
    (syndromeEquiv r).symm_apply_apply E
  have hAT : Even (A ∆ T).card := by
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]
    have ha := card_sdiff_add_card_inter A T
    have ht := card_sdiff_add_card_inter T A
    rw [inter_comm T A] at ht
    obtain ⟨a, ha'⟩ := hA
    obtain ⟨t, ht'⟩ := hT
    refine ⟨a + t - (A ∩ T).card, by omega⟩
  have hprod (E : Representative r) :
      (2 : ℝ)⁻¹ ^ (2 * r) * (1 + Round.endpointCharacter A E.val / 2) * Round.endpointCharacter T E.val =
        (2 : ℝ)⁻¹ ^ (2 * r) * Round.endpointCharacter T E.val +
          ((2 : ℝ)⁻¹ ^ (2 * r) * Round.endpointCharacter (A ∆ T) E.val) / 2 := by
    rw [char_symmDiff]
    ring
  simp only [moment, he, hprod, sum_add_distrib, ← sum_div]
  change moment (fun _ => (2 : ℝ)⁻¹ ^ (2 * r)) T +
    moment (fun _ => (2 : ℝ)⁻¹ ^ (2 * r)) (A ∆ T) / 2 = _
  rw [uniform_character T hT, uniform_character (A ∆ T) hAT]
  simp only [show A ∆ T = ∅ ↔ A = T from symmDiff_eq_bot]

#print axioms pair_moment_path
#print axioms uniform_syndrome

private def firstEdge (r : ℕ) (hr : 2 ≤ r) : Fin (2 * r) := ⟨0, by omega⟩
private def thirdEdge (r : ℕ) (hr : 2 ≤ r) : Fin (2 * r) := ⟨2, by omega⟩

/-- The biased four-endpoint character leaves each pair moment at zero. -/
def perturbedLaw (r : ℕ) (s : Syndrome r) : ℝ :=
  if hr : 2 ≤ r then
    (2 : ℝ)⁻¹ ^ (2 * r) * (1 + bitSign (s (firstEdge r hr)) * bitSign (s (thirdEdge r hr)) / 2)
  else (2 : ℝ)⁻¹ ^ (2 * r)

/-- The positive normalized perturbation of the uniform law fails the full-law
test even though all its pair moments are those of the uniform law. -/
theorem perturbed_law_counterexample (r : ℕ) (hr : 2 ≤ r) :
    (∀ s, 0 < perturbedLaw r s) ∧
    (∑ s, perturbedLaw r s) = 1 ∧
    (∀ i j, i ≠ j → pairMoment (perturbedLaw r) i j = 0) ∧
    ¬ CharacterIdentities (perturbedLaw r) := by
  let e := firstEdge r hr
  let f := thirdEdge r hr
  let A : Word r := {e.castSucc, e.succ, f.castSucc, f.succ}
  have h01 : e.castSucc ≠ e.succ := by
    intro h
    have := congrArg Fin.val h
    simp [e, firstEdge] at this
  have h02 : e.castSucc ≠ f.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp [e, f, firstEdge, thirdEdge] at this
  have h03 : e.castSucc ≠ f.succ := by
    intro h
    have := congrArg Fin.val h
    simp [e, f, firstEdge, thirdEdge] at this
  have h12 : e.succ ≠ f.castSucc := by
    intro h
    have := congrArg Fin.val h
    simp [e, f, firstEdge, thirdEdge] at this
  have h13 : e.succ ≠ f.succ := by
    intro h
    have := congrArg Fin.val h
    simp [e, f, firstEdge, thirdEdge] at this
  have h23 : f.castSucc ≠ f.succ := by
    intro h
    have := congrArg Fin.val h
    simp [f, thirdEdge] at this
  have hA : A.card = 4 := by
    simp [A, card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
  have hM (T : Word r) (hT : Even T.card) :
      moment (perturbedLaw r) T = (if T = ∅ then 1 else 0) + (if A = T then 1 else 0) / 2 := by
    have hchar (s : Syndrome r) :
        Round.endpointCharacter A ((syndromeEquiv r).symm s).val = bitSign (s e) * bitSign (s f) := by
      let E := (syndromeEquiv r).symm s
      have he : checks E.val = s := (syndromeEquiv r).apply_symm_apply s
      change Round.endpointCharacter A E.val = _
      rw [← he]
      simp [A, Round.endpointCharacter, prod_insert, h01, h02, h03, h12, h13, h23,
        checks, bitSign_xor, site_sign_bit]
      ring
    have hfun : perturbedLaw r = fun s =>
        (2 : ℝ)⁻¹ ^ (2 * r) * (1 + bitSign (s e) * bitSign (s f) / 2) := by
      funext s
      simp only [perturbedLaw, dite_eq_left hr, e, f]
    rw [hfun]
    simpa only [hchar] using moment_uniform_perturbation A T (by rw [hA]; decide) hT
  have hpair (i j : Fin (2 * r + 1)) (hij : i ≠ j) :
      pairMoment (perturbedLaw r) i j = 0 := by
    have hc : ({i,j} : Word r).card = 2 := by simp [card_insert_of_notMem, hij]
    have hn : A ≠ {i,j} := by intro h; rw [h, hc] at hA; omega
    unfold pairMoment
    rw [hM _ (by rw [hc]; decide)]
    simp [hn]
  refine ⟨fun s => ?_, ?_, hpair, ?_⟩
  · simp only [perturbedLaw, dite_eq_left hr]
    apply mul_pos (by positivity)
    cases s (firstEdge r hr) <;> cases s (thirdEdge r hr) <;> norm_num [bitSign]
  · have h := hM ∅ (by simp)
    have hne : A ≠ ∅ := by intro h; simp [h] at hA
    rw [ite_eq_right hne] at h
    have hsum : (∑ s, perturbedLaw r s) = moment (perturbedLaw r) ∅ := by
      symm
      refine Fintype.sum_equiv (syndromeEquiv r) _ _ (fun E => ?_)
      simp [Round.endpointCharacter]
      rfl
    simpa [hsum] using h
  · intro hid
    let p : Pairing A := .cons e.castSucc e.succ h01
      (by simp [h02, h03]) (by simp [h12, h13])
      (.cons f.castSucc f.succ h23 (by simp) (by simp) .empty)
    have hz := hid A p
    have hm := hM A (by rw [hA]; decide)
    have hne : A ≠ ∅ := by intro h; simp [h] at hA
    simp only [hne, zero_add, one_div, ↓reduceIte] at hm
    change moment (perturbedLaw r) A =
      pairMoment (perturbedLaw r) e.castSucc e.succ *
        (pairMoment (perturbedLaw r) f.castSucc f.succ * 1) at hz
    rw [hpair _ _ h01, zero_mul] at hz
    linarith

#print axioms perturbed_law_counterexample

end D5.S3.Quantum.Recovery.Repetition.OddSyndromeLaw
