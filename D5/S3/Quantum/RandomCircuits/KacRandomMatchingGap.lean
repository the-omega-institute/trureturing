/- GID: D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap
   generality: G
   mirror-B: D5/B/S3/Quantum/RandomCircuits/KacRandomMatchingGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Conditional matching-average Loewner gap > 1/4 and subnormalized block clipping. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Powerset

/-!
# Conditional spectral gap induction for random-matching averaging and block clipping

For any finite-dimensional complex matrix algebra and finite ground set `S`
with orthogonal projections `P B` (`B ⊆ S`) commuting on disjoint subsets,
the random-matching operator `N S` equals `1` for `|S| < 2` and satisfies
`N S = (1 / C(|S|, 2)) ∑_{|e|=2} P e * N (S \ e)` for `|S| ≥ 2`. Under the
conditional hypothesis that `P` satisfies the Alon–Puder `k`-subset Loewner
bounds with `g_k(n) = (n + 1) k (k - 1) / ((k + 1) n (n - 1))` at `k = 2` and
`k = |T| - 2` for every even `T` with `|T| ≥ 4`, the exact rational identity
`(3/4) g_2(d) + (1/4) g_{d-2}(d) = 1/4 + 1 / (d (d - 1)^2)` yields by
Loewner-order induction
`N S ≤ (3/4 - 1 / (d (d - 1)^2)) (1 - P S) + P S` for every even `d = |S| ≥ 2`
(giving `1/4` at `d = 2` and uniform gap strictly above `1/4` for every even `d ≥ 2`).

We also formalize the fiber excess transfer and subnormalized block clipping
lemmas: clipping each positive semidefinite block of a unit-trace block-diagonal
matrix `σ = ⊕ σ_a` at threshold `cap ≥ 0` yields `0 ≤ τ_a ≤ σ_a`, clipped trace
mass `∑ Tr(σ_a - τ_a) = ∑ max(Tr σ_a - cap, 0)`, and uncentered squared
Hilbert–Schmidt sum `∑ Tr(τ_a^2) ≤ cap`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder

namespace D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap

section SpectralGapInduction

/-- Alon–Puder hypergraph spectral gap `g_k(n) = (n + 1) k (k - 1) / ((k + 1) n (n - 1))`. -/
def alonPuderGap (k n : ℕ) : ℝ :=
  (((n : ℝ) + 1) * (k : ℝ) * ((k : ℝ) - 1)) / (((k : ℝ) + 1) * (n : ℝ) * ((n : ℝ) - 1))

/-- Exact rational induction identity:
`(3/4) g_2(d) + (1/4) g_{d-2}(d) = 1/4 + 1 / (d (d - 1)^2)` for all `d ≥ 2`. -/
theorem alonPuder_matching_gap_identity {d : ℕ} (hd : 2 ≤ d) :
    (3 / 4 : ℝ) * alonPuderGap 2 d + (1 / 4 : ℝ) * alonPuderGap (d - 2) d =
      1 / 4 + 1 / ((d : ℝ) * ((d : ℝ) - 1) ^ 2) := by
  unfold alonPuderGap
  have hd_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
  rw [hd_cast]
  have hd_add : (d : ℝ) - 2 + 1 = (d : ℝ) - 1 := by ring
  rw [hd_add]
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  norm_num only
  field_simp [hd0, hd1]
  ring

variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Uniform average of projections `P B` over all `k`-element subsets `B ⊆ S`. -/
def subsetAvg (P : Finset α → Matrix ι ι ℂ) (k : ℕ) (S : Finset α) : Matrix ι ι ℂ :=
  (((S.powersetCard k).card : ℝ)⁻¹ : ℂ) • ∑ B ∈ S.powersetCard k, P B

/-- Random-matching block-Haar averaging operator `N_S` defined recursively on finite sets:
`N_∅ = 1`, and for `|S| ≥ 2`, `N_S = (1 / C(|S|, 2)) ∑_{e ⊆ S, |e| = 2} P e * N (S \ e)`. -/
def matchingAvg (P : Finset α → Matrix ι ι ℂ) (S : Finset α) : Matrix ι ι ℂ :=
  if 2 ≤ S.card then
    (((S.powersetCard 2).card : ℝ)⁻¹ : ℂ) •
      ∑ e ∈ (S.powersetCard 2).attach, P e.1 * matchingAvg P (S \ e.1)
  else 1
termination_by S.card
decreasing_by
  have he : e.1 ⊆ S ∧ e.1.card = 2 := Finset.mem_powersetCard.mp e.2
  have hsub : (S \ e.1).card = S.card - e.1.card := Finset.card_sdiff_of_subset he.1
  omega

private lemma matchingAvg_of_two_le (P : Finset α → Matrix ι ι ℂ) {S : Finset α}
    (h2 : 2 ≤ S.card) :
    matchingAvg P S =
      (((S.powersetCard 2).card : ℝ)⁻¹ : ℂ) •
        ∑ e ∈ S.powersetCard 2, P e * matchingAvg P (S \ e) := by
  rw [matchingAvg, ite_eq_left h2]
  congr 1
  exact Finset.sum_attach (S.powersetCard 2) (fun e => P e * matchingAvg P (S \ e))

private lemma matchingAvg_card_two (P : Finset α → Matrix ι ι ℂ) {S : Finset α}
    (hS : S.card = 2) : matchingAvg P S = P S := by
  rw [matchingAvg_of_two_le P (by omega)]
  have hp : S.powersetCard 2 = {S} := by
    ext B; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩; exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · rintro rfl; exact ⟨Subset.rfl, hS⟩
  rw [hp, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, Complex.ofReal_one,
    inv_one, one_smul, Finset.sdiff_self, matchingAvg, ite_eq_right (by simp), Matrix.mul_one]

private lemma matchingAvg_comm_disjoint (P : Finset α → Matrix ι ι ℂ)
    (hcomm : ∀ A B : Finset α, Disjoint A B → P A * P B = P B * P A)
    {A S : Finset α} (hdisj : Disjoint A S) :
    P A * matchingAvg P S = matchingAvg P S * P A := by
  have haux : ∀ n : ℕ, ∀ S : Finset α, S.card = n → Disjoint A S →
      P A * matchingAvg P S = matchingAvg P S * P A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hcard hdisj
      by_cases h2 : 2 ≤ S.card
      · rw [matchingAvg_of_two_le P h2, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply Finset.sum_congr rfl; intro e he
        have ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp he
        have hdisj_e : Disjoint A e := Finset.disjoint_of_subset_right he_sub hdisj
        have hdisj_rem : Disjoint A (S \ e) :=
          Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj
        have hlt : (S \ e).card < n := by
          rw [Finset.card_sdiff_of_subset he_sub]; omega
        calc
          P A * (P e * matchingAvg P (S \ e))
            = (P A * P e) * matchingAvg P (S \ e) := by rw [Matrix.mul_assoc]
          _ = (P e * P A) * matchingAvg P (S \ e) := by rw [hcomm A e hdisj_e]
          _ = P e * (P A * matchingAvg P (S \ e)) := by rw [Matrix.mul_assoc]
          _ = P e * (matchingAvg P (S \ e) * P A) := by rw [ih _ hlt (S \ e) rfl hdisj_rem]
          _ = (P e * matchingAvg P (S \ e)) * P A := by rw [Matrix.mul_assoc]
      · rw [matchingAvg, ite_eq_right h2]; simp
  exact haux S.card S rfl hdisj

omit [DecidableEq ι] in
private lemma posSemidef_sub_comm_proj {E Q : Matrix ι ι ℂ}
    (hEadj : Eᴴ = E) (hEidem : E * E = E) (hQpos : Q.PosSemidef) (hEQ : E * Q = Q * E) :
    (Q - E * Q).PosSemidef := by
  classical
  have h1 : Q - E * Q = (1 - E) * Q * (1 - E)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEadj, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_assoc E Q E, ← hEQ, ← Matrix.mul_assoc E E Q, hEidem]
    abel
  rw [h1]
  exact hQpos.mul_mul_conjTranspose_same (1 - E)

omit [DecidableEq ι] in
private lemma posSemidef_conj_proj_le {E A B : Matrix ι ι ℂ}
    (hEadj : Eᴴ = E) (hEidem : E * E = E)
    (hAB : (B - A).PosSemidef) (hEA : E * A = A * E) (hEB : E * B = B * E) :
    (E * B - E * A).PosSemidef := by
  have h1 : E * B - E * A = E * (B - A) * Eᴴ := by
    rw [hEadj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc E B E, ← hEB,
      ← Matrix.mul_assoc E E B, hEidem, Matrix.mul_assoc E A E, ← hEA,
      ← Matrix.mul_assoc E E A, hEidem]
  rw [h1]
  exact hAB.mul_mul_conjTranspose_same E

private lemma sdiff_compl_self {S B : Finset α} (hB : B ⊆ S) : S \ (S \ B) = B := by
  ext x; simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hxS, hnot⟩
    by_contra hxB
    exact hnot ⟨hxS, hxB⟩
  · intro hxB
    exact ⟨hB hxB, fun h => h.2 hxB⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma subsetAvg_compl_eq (P : Finset α → Matrix ι ι ℂ) (S : Finset α)
    {k : ℕ} (hk : k ≤ S.card) :
    (((S.powersetCard k).card : ℝ)⁻¹ : ℂ) • ∑ e ∈ S.powersetCard k, P (S \ e) =
      subsetAvg P (S.card - k) S := by
  unfold subsetAvg
  have hcard : (S.powersetCard k).card = (S.powersetCard (S.card - k)).card := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Nat.choose_symm hk]
  rw [hcard]
  congr 1
  refine Finset.sum_bij (fun e _ => S \ e) ?_ ?_ ?_ ?_
  · intro e he
    have ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp he
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hsub, hc]⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := (Finset.mem_powersetCard.mp he₁).1
    have h2 := (Finset.mem_powersetCard.mp he₂).1
    have := congrArg (fun T => S \ T) heq
    simpa only [sdiff_compl_self h1, sdiff_compl_self h2] using this
  · intro B hB
    have ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hB
    refine ⟨S \ B, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩,
      sdiff_compl_self hsub⟩
    rw [Finset.card_sdiff_of_subset hsub, hc]; omega
  · intro _ _; rfl

/-- Conditional Loewner-order spectral gap induction for random-matching averaging:
if orthogonal projections `P B` commute on disjoint subsets and satisfy the
Alon–Puder `k`-subset Loewner bounds at `k = 2` and `k = |T| - 2` for every even
finite set `T` with `4 ≤ |T|`, then
`N S ≤ (3/4 - 1 / (d (d - 1)^2)) (1 - P S) + P S` for every even `d = |S| ≥ 2`. -/
theorem random_matching_uniform_spectral_gap
    (P : Finset α → Matrix ι ι ℂ)
    (hProj : ∀ B : Finset α, (P B)ᴴ = P B ∧ P B * P B = P B)
    (hComm : ∀ A B : Finset α, Disjoint A B → P A * P B = P B * P A)
    (hAlonPuder : ∀ T : Finset α, ∀ k : ℕ, 4 ≤ T.card → Even T.card →
      (k = 2 ∨ k = T.card - 2) →
      ((((1 - alonPuderGap k T.card : ℝ) : ℂ) • (1 - P T) + P T) - subsetAvg P k T).PosSemidef) :
    ∀ S : Finset α, 2 ≤ S.card → Even S.card →
      ((((3 / 4 - 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S) + P S) -
        matchingAvg P S).PosSemidef := by
  have hweak : ∀ n : ℕ, ∀ S : Finset α, S.card = n → 2 ≤ S.card → Even S.card →
      ((((3 / 4 : ℝ) : ℂ) • (1 - P S) + P S) - matchingAvg P S).PosSemidef ∧
      ((((3 / 4 - 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S) + P S) -
        matchingAvg P S).PosSemidef := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hcard h2 heven
      by_cases h4 : 4 ≤ S.card
      · have hstep_bound :
            ((((3 / 4 : ℝ) : ℂ) • subsetAvg P 2 S +
                ((1 / 4 : ℝ) : ℂ) • subsetAvg P (S.card - 2) S) -
              matchingAvg P S).PosSemidef := by
          rw [matchingAvg_of_two_le P h2, ← subsetAvg_compl_eq P S (by omega : 2 ≤ S.card)]
          unfold subsetAvg
          have hrew :
              (((3 / 4 : ℝ) : ℂ) • ((((S.powersetCard 2).card : ℝ)⁻¹ : ℂ) •
                  ∑ e ∈ S.powersetCard 2, P e) +
                ((1 / 4 : ℝ) : ℂ) • ((((S.powersetCard 2).card : ℝ)⁻¹ : ℂ) •
                  ∑ e ∈ S.powersetCard 2, P (S \ e))) -
              (((S.powersetCard 2).card : ℝ)⁻¹ : ℂ) •
                ∑ e ∈ S.powersetCard 2, P e * matchingAvg P (S \ e) =
              (((S.powersetCard 2).card : ℝ)⁻¹ : ℂ) •
                ∑ e ∈ S.powersetCard 2,
                  (((3 / 4 : ℝ) : ℂ) • P e + ((1 / 4 : ℝ) : ℂ) • P (S \ e) -
                    P e * matchingAvg P (S \ e)) := by
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
              smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro e _; ring
          rw [hrew]
          have hc_nn : (0 : ℝ) ≤ ((S.powersetCard 2).card : ℝ)⁻¹ := by positivity
          have hsum_psd :
              (∑ e ∈ S.powersetCard 2,
                (((3 / 4 : ℝ) : ℂ) • P e + ((1 / 4 : ℝ) : ℂ) • P (S \ e) -
                  P e * matchingAvg P (S \ e))).PosSemidef := by
            apply Matrix.nonneg_iff_posSemidef.mp
            refine Finset.sum_nonneg fun e he => ?_
            apply Matrix.nonneg_iff_posSemidef.mpr
            have ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp he
            have hrem_card : (S \ e).card = S.card - 2 := by
              rw [Finset.card_sdiff_of_subset he_sub, he_card]
            have hrem_even : Even (S \ e).card := by
              rcases heven with ⟨q, hq⟩
              refine ⟨q - 1, ?_⟩; omega
            have hIH := (ih (S \ e).card (by omega) (S \ e) rfl (by omega) hrem_even).1
            have hIH' : ((((3 / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((1 / 4 : ℝ) : ℂ) • P (S \ e)) -
                matchingAvg P (S \ e)).PosSemidef := by
              have hrew2 : ((3 / 4 : ℝ) : ℂ) • (1 - P (S \ e)) + P (S \ e) =
                  ((3 / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((1 / 4 : ℝ) : ℂ) • P (S \ e) := by
                ext i j
                simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
                push_cast; ring
              rwa [hrew2] at hIH
            have hdisj : Disjoint e (S \ e) :=
              Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
            have hcommN := matchingAvg_comm_disjoint P hComm hdisj
            have hcommP := hComm e (S \ e) hdisj
            have hcommRHS :
                P e * (((3 / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
                    ((1 / 4 : ℝ) : ℂ) • P (S \ e)) =
                (((3 / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
                    ((1 / 4 : ℝ) : ℂ) • P (S \ e)) * P e := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, Matrix.one_mul, hcommP]
            have hstep1 := posSemidef_conj_proj_le (hProj e).1 (hProj e).2 hIH' hcommN hcommRHS
            have hP_pos : (P (S \ e)).PosSemidef := by
              have : P (S \ e) = P (S \ e) * (P (S \ e))ᴴ := by rw [(hProj _).1, (hProj _).2]
              rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
            have hstep2 := posSemidef_sub_comm_proj (hProj e).1 (hProj e).2 hP_pos hcommP
            have hstep2' : (((1 / 4 : ℝ) : ℂ) • (P (S \ e) - P e * P (S \ e))).PosSemidef :=
              hstep2.smul (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 4))
            have hadd := hstep1.add hstep2'
            have hcomb :
                (P e * (((3 / 4 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((1 / 4 : ℝ) : ℂ) • P (S \ e)) -
                  P e * matchingAvg P (S \ e)) +
                ((1 / 4 : ℝ) : ℂ) • (P (S \ e) - P e * P (S \ e)) =
                ((3 / 4 : ℝ) : ℂ) • P e + ((1 / 4 : ℝ) : ℂ) • P (S \ e) -
                  P e * matchingAvg P (S \ e) := by
              simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_sub]
              abel
            rwa [hcomb] at hadd
          exact hsum_psd.smul (by rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr hc_nn)
        have hAP2 := (hAlonPuder S 2 h4 heven (Or.inl rfl)).smul
          (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 3 / 4))
        have hAPd := (hAlonPuder S (S.card - 2) h4 heven (Or.inr rfl)).smul
          (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 4))
        have htight :
            ((((3 / 4 - 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S) + P S) -
              matchingAvg P S).PosSemidef := by
          have hsum := (hAP2.add hAPd).add hstep_bound
          have hid := alonPuder_matching_gap_identity (by omega : 2 ≤ S.card)
          have hlin :
              ((3 / 4 : ℝ) : ℂ) • ((((1 - alonPuderGap 2 S.card : ℝ) : ℂ) • (1 - P S) + P S) -
                  subsetAvg P 2 S) +
                ((1 / 4 : ℝ) : ℂ) •
                  ((((1 - alonPuderGap (S.card - 2) S.card : ℝ) : ℂ) • (1 - P S) + P S) -
                  subsetAvg P (S.card - 2) S) +
                (((3 / 4 : ℝ) : ℂ) • subsetAvg P 2 S +
                  ((1 / 4 : ℝ) : ℂ) • subsetAvg P (S.card - 2) S -
                  matchingAvg P S) =
              (((3 / 4 - 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S) + P S) -
                matchingAvg P S := by
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            have hidc : ((3 / 4 : ℝ) : ℂ) * ((alonPuderGap 2 S.card : ℝ) : ℂ) +
                ((1 / 4 : ℝ) : ℂ) * ((alonPuderGap (S.card - 2) S.card : ℝ) : ℂ) =
                ((1 / 4 + 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) := by
              exact_mod_cast hid
            push_cast at hidc ⊢
            linear_combination -(((1 : Matrix ι ι ℂ) i j) - P S i j) * hidc
          rwa [hlin] at hsum
        have hIsubP : (1 - P S).PosSemidef := by
          have h1 : (1 : Matrix ι ι ℂ) - P S = (1 - P S) * (1 - P S)ᴴ := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hProj S).1,
              Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, (hProj S).2]
            abel
          rw [h1]; exact Matrix.posSemidef_self_mul_conjTranspose _
        have hslack :
            ((((1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S))).PosSemidef := by
          have hpos : (0 : ℝ) ≤ 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) := by
            have : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h4
            positivity
          exact hIsubP.smul (Complex.zero_le_real.mpr hpos)
        have hw : ((((3 / 4 : ℝ) : ℂ) • (1 - P S) + P S) - matchingAvg P S).PosSemidef := by
          have hadd := htight.add hslack
          have hlin :
              ((((3 / 4 - 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S) + P S) -
                matchingAvg P S) +
              (((1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S)) =
              (((3 / 4 : ℝ) : ℂ) • (1 - P S) + P S) - matchingAvg P S := by
            ext i j; simp; ring
          rwa [hlin] at hadd
        exact ⟨hw, htight⟩
      · have hcard2 : S.card = 2 := by
          rcases heven with ⟨q, hq⟩; omega
        rw [matchingAvg_card_two P hcard2]
        have hIsubP : (1 - P S).PosSemidef := by
          have h1 : (1 : Matrix ι ι ℂ) - P S = (1 - P S) * (1 - P S)ᴴ := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hProj S).1,
              Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, (hProj S).2]
            abel
          rw [h1]; exact Matrix.posSemidef_self_mul_conjTranspose _
        have hw : ((((3 / 4 : ℝ) : ℂ) • (1 - P S) + P S) - P S).PosSemidef := by
          rw [add_sub_cancel_right]
          exact hIsubP.smul (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 3 / 4))
        have htight2 :
            ((((3 / 4 - 1 / ((S.card : ℝ) * ((S.card : ℝ) - 1) ^ 2) : ℝ) : ℂ) • (1 - P S) + P S) -
              P S).PosSemidef := by
          rw [add_sub_cancel_right, hcard2]
          exact hIsubP.smul (Complex.zero_le_real.mpr (by norm_num))
        exact ⟨hw, htight2⟩
  intro S h2 heven
  exact (hweak S.card S rfl h2 heven).2

end SpectralGapInduction

section PieriBlockClipping

/-- Total-occupation excess transfer from a marginal distribution on `A` to any
partition of `A × W` whose fibers inject into `W`:
`∑_a (p(a) - |W| c)_+ ≤ ∑_α (q(α) - c)_+`. -/
theorem fiber_excess_le_marginal_excess
    {A W Γ : Type*} [Fintype A] [Fintype W] [Fintype Γ] [DecidableEq Γ]
    (r : A → W → ℝ) (hr : ∀ α w, 0 ≤ r α w)
    (f : A × W → Γ) (hfinj : ∀ α₁ α₂ w, f (α₁, w) = f (α₂, w) → α₁ = α₂)
    {c : ℝ} (hc : 0 ≤ c) :
    let q : A → ℝ := fun α => ∑ w : W, r α w
    let p : Γ → ℝ := fun a => ∑ x ∈ Finset.univ.filter (fun x : A × W => f x = a), r x.1 x.2
    ∑ a : Γ, max (p a - (Fintype.card W : ℝ) * c) 0 ≤ ∑ α : A, max (q α - c) 0 := by
  intro q p
  classical
  let qM : A → ℝ := fun α => min (q α) c
  let qP : A → ℝ := fun α => max (q α - c) 0
  let rM : A → W → ℝ := fun α w => if q α = 0 then 0 else (qM α / q α) * r α w
  let rP : A → W → ℝ := fun α w => if q α = 0 then 0 else (qP α / q α) * r α w
  have hq_nn : ∀ α, 0 ≤ q α := fun α => Finset.sum_nonneg fun w _ => hr α w
  have hq_split : ∀ α, qM α + qP α = q α := by
    intro α
    dsimp only [qM, qP]
    rcases le_total (q α) c with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hr_split : ∀ α w, rM α w + rP α w = r α w := by
    intro α w
    dsimp only [rM, rP]
    by_cases h0 : q α = 0
    · simp only [h0, ↓reduceIte, add_zero]
      have hle : r α w ≤ q α :=
        Finset.single_le_sum (fun w' _ => hr α w') (Finset.mem_univ w)
      linarith [hr α w]
    · simp only [h0, ↓reduceIte]
      rw [← add_mul, ← add_div, hq_split α, div_self h0, one_mul]
  have hrM_le : ∀ α w, rM α w ≤ c := by
    intro α w
    dsimp only [rM]
    split_ifs with h0
    · exact hc
    · have hqpos : 0 < q α := lt_of_le_of_ne (hq_nn α) (Ne.symm h0)
      have hqM_nn : 0 ≤ qM α := le_min (hq_nn α) hc
      have hqM_le : qM α ≤ c := min_le_right _ _
      have hr_le : r α w ≤ q α :=
        Finset.single_le_sum (fun w' _ => hr α w') (Finset.mem_univ w)
      calc
        (qM α / q α) * r α w ≤ (qM α / q α) * q α :=
          mul_le_mul_of_nonneg_left hr_le (div_nonneg hqM_nn hqpos.le)
        _ = qM α := div_mul_cancel₀ _ h0
        _ ≤ c := hqM_le
  have hrP_nn : ∀ α w, 0 ≤ rP α w := by
    intro α w
    dsimp only [rP]
    split_ifs with h0
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (le_max_right _ _) (hq_nn α)) (hr α w)
  have hterm : ∀ a : Γ,
      max (p a - (Fintype.card W : ℝ) * c) 0 ≤
        ∑ x ∈ Finset.univ.filter (fun x : A × W => f x = a), rP x.1 x.2 := by
    intro a
    set Fa := Finset.univ.filter (fun x : A × W => f x = a)
    have hcard : Fa.card ≤ Fintype.card W := by
      have hinj : Set.InjOn Prod.snd (Fa : Set (A × W)) := by
        intro x hx y hy hxy
        have hfx : f x = a := (Finset.mem_filter.mp hx).2
        have hfy : f y = a := (Finset.mem_filter.mp hy).2
        ext
        · exact hfinj x.1 y.1 x.2 (by rw [hfx, ← hfy, hxy])
        · exact hxy
      calc
        Fa.card = (Fa.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset W).card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card W := Finset.card_univ
    have hM_le : ∑ x ∈ Fa, rM x.1 x.2 ≤ (Fintype.card W : ℝ) * c := by
      calc
        ∑ x ∈ Fa, rM x.1 x.2 ≤ ∑ _x ∈ Fa, c := Finset.sum_le_sum fun x _ => hrM_le x.1 x.2
        _ = (Fa.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card W : ℝ) * c :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
    have hp_eq : p a = (∑ x ∈ Fa, rM x.1 x.2) + ∑ x ∈ Fa, rP x.1 x.2 := by
      dsimp only [p]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => (hr_split x.1 x.2).symm
    exact max_le (by linarith) (Finset.sum_nonneg fun x _ => hrP_nn x.1 x.2)
  calc
    ∑ a : Γ, max (p a - (Fintype.card W : ℝ) * c) 0
      ≤ ∑ a : Γ, ∑ x ∈ Finset.univ.filter (fun x : A × W => f x = a), rP x.1 x.2 :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = ∑ x : A × W, rP x.1 x.2 :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = ∑ α : A, ∑ w : W, rP α w := Fintype.sum_prod_type _
    _ = ∑ α : A, qP α := by
        apply Finset.sum_congr rfl; intro α _
        dsimp only [rP]
        by_cases h0 : q α = 0
        · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
          dsimp only [qP]
          rw [h0, zero_sub, max_eq_right (by linarith)]
        · simp only [h0, ↓reduceIte, ← Finset.mul_sum]
          change (qP α / q α) * q α = qP α
          exact div_mul_cancel₀ _ h0

/-- Clipping weight `θ(p, cap) = min(1, cap / p)` for `p > 0` (and `1` for `p ≤ 0`). -/
def clipWeight (p cap : ℝ) : ℝ :=
  if p ≤ 0 then 1 else min 1 (cap / p)

/-- Subnormalized clipped block `θ(Tr σ, cap) • σ`. -/
def clippedBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι ℂ) (cap : ℝ) : Matrix ι ι ℂ :=
  ((clipWeight σ.trace.re cap : ℝ) : ℂ) • σ

private lemma posSemidef_trace_sq_le_sq_trace {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (A * A).trace.re ≤ (A.trace.re) ^ 2 := by
  classical
  have htr1 : A.trace.re = ∑ i : ι, hA.1.eigenvalues i := by
    have := hA.1.trace_eq_sum_eigenvalues
    rw [this, Complex.re_sum]
    simp
  have htr2 : (A * A).trace.re = ∑ i : ι, (hA.1.eigenvalues i) ^ 2 := by
    let U : Matrix ι ι ℂ := hA.1.eigenvectorUnitary
    let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues)
    have hspec : A = U * D * Uᴴ := hA.1.spectral_theorem
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.prop
    have hsq : A * A = U * (D * D) * Uᴴ := by
      rw [hspec]
      calc
        U * D * Uᴴ * (U * D * Uᴴ) = U * D * ((Uᴴ * U) * D) * Uᴴ := by
          simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    have htr_sq : (A * A).trace = (D * D).trace := by
      rw [hsq, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [htr_sq]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
      Complex.re_sum]
    apply Finset.sum_congr rfl; intro i _
    change (((hA.1.eigenvalues i : ℂ) * (hA.1.eigenvalues i : ℂ)).re) = (hA.1.eigenvalues i) ^ 2
    rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
  rw [htr1, htr2]
  have hnn : ∀ i : ι, 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg
  have hdiff : 0 ≤ (∑ i : ι, hA.1.eigenvalues i) ^ 2 - ∑ i : ι, (hA.1.eigenvalues i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    have hrewrite :
        (∑ i : ι, hA.1.eigenvalues i * ∑ j : ι, hA.1.eigenvalues j) -
          ∑ i : ι, (hA.1.eigenvalues i) ^ 2 =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, hA.1.eigenvalues i * hA.1.eigenvalues j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      ring
    rw [hrewrite]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hnn i) (hnn j)
  linarith

/-- Subnormalized occupation-block clipping: clipping every positive semidefinite block
`σ a` to trace at most `cap` preserves `0 ≤ τ a ≤ σ a`, removes total trace mass
`∑ max(Tr(σ a) - cap, 0)`, and yields `∑ Tr(τ a ^ 2) ≤ cap` whenever `∑ Tr(σ a) = 1`. -/
theorem subnormalized_block_clipping
    {Γ : Type*} [Fintype Γ]
    {ι : Γ → Type*} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (σ : ∀ a : Γ, Matrix (ι a) (ι a) ℂ) (hσ : ∀ a, (σ a).PosSemidef)
    (htr : (∑ a : Γ, (σ a).trace.re) = 1)
    {cap : ℝ} (hcap : 0 ≤ cap) :
    (∀ a : Γ, (clippedBlock (σ a) cap).PosSemidef ∧ (σ a - clippedBlock (σ a) cap).PosSemidef) ∧
    (∑ a : Γ, (σ a - clippedBlock (σ a) cap).trace.re) =
      ∑ a : Γ, max ((σ a).trace.re - cap) 0 ∧
    (∑ a : Γ, (clippedBlock (σ a) cap * clippedBlock (σ a) cap).trace.re) ≤ cap := by
  have hθ_bounds :
      ∀ a : Γ, 0 ≤ clipWeight (σ a).trace.re cap ∧ clipWeight (σ a).trace.re cap ≤ 1 := by
    intro a; unfold clipWeight
    split_ifs with hp
    · exact ⟨zero_le_one, le_rfl⟩
    · have hp_pos : 0 < (σ a).trace.re := lt_of_not_ge hp
      exact ⟨le_min zero_le_one (div_nonneg hcap hp_pos.le), min_le_left _ _⟩
  have htr_nn : ∀ a : Γ, 0 ≤ (σ a).trace.re := fun a => by
    have := (hσ a).1.trace_eq_sum_eigenvalues
    rw [this, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => by simpa using (hσ a).eigenvalues_nonneg i
  have htr_clip : ∀ a : Γ, (clippedBlock (σ a) cap).trace.re =
      clipWeight (σ a).trace.re cap * (σ a).trace.re := by
    intro a
    simp only [clippedBlock, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr_clip_le : ∀ a : Γ, (clippedBlock (σ a) cap).trace.re ≤ cap := by
    intro a
    rw [htr_clip a]
    unfold clipWeight
    split_ifs with hp
    · have h0 : (σ a).trace.re = 0 := le_antisymm hp (htr_nn a)
      rw [h0, mul_zero]; exact hcap
    · have hp_pos : 0 < (σ a).trace.re := lt_of_not_ge hp
      calc
        min 1 (cap / (σ a).trace.re) * (σ a).trace.re
          ≤ (cap / (σ a).trace.re) * (σ a).trace.re :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hp_pos.le
        _ = cap := div_mul_cancel₀ _ hp_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro a
    refine ⟨(hσ a).smul (Complex.zero_le_real.mpr (hθ_bounds a).1), ?_⟩
    have hsub : σ a - clippedBlock (σ a) cap =
        ((1 - clipWeight (σ a).trace.re cap : ℝ) : ℂ) • σ a := by
      unfold clippedBlock
      ext i j; simp; ring
    rw [hsub]
    exact (hσ a).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (hθ_bounds a).2))
  · apply Finset.sum_congr rfl; intro a _
    rw [Matrix.trace_sub, Complex.sub_re, htr_clip a]
    unfold clipWeight
    split_ifs with hp
    · have h0 : (σ a).trace.re = 0 := le_antisymm hp (htr_nn a)
      rw [h0, mul_zero, sub_zero, zero_sub, max_eq_right (by linarith)]
    · have hp_pos : 0 < (σ a).trace.re := lt_of_not_ge hp
      rcases le_total ((σ a).trace.re) cap with hle | hge
      · have h1 : 1 ≤ cap / (σ a).trace.re := (one_le_div hp_pos).mpr hle
        rw [min_eq_left h1, one_mul, sub_self, max_eq_right (by linarith)]
      · have h1 : cap / (σ a).trace.re ≤ 1 := (div_le_one hp_pos).mpr hge
        rw [min_eq_right h1, div_mul_cancel₀ _ hp_pos.ne', max_eq_left (by linarith)]
  · calc
      ∑ a : Γ, (clippedBlock (σ a) cap * clippedBlock (σ a) cap).trace.re
        ≤ ∑ a : Γ, ((clippedBlock (σ a) cap).trace.re) ^ 2 :=
          Finset.sum_le_sum fun a _ =>
            posSemidef_trace_sq_le_sq_trace ((hσ a).smul (Complex.zero_le_real.mpr (hθ_bounds a).1))
      _ ≤ ∑ a : Γ, cap * (clippedBlock (σ a) cap).trace.re := by
          apply Finset.sum_le_sum; intro a _
          rw [sq]
          exact mul_le_mul_of_nonneg_right (htr_clip_le a)
            (by rw [htr_clip a]; exact mul_nonneg (hθ_bounds a).1 (htr_nn a))
      _ = cap * ∑ a : Γ, (clippedBlock (σ a) cap).trace.re := by rw [← Finset.mul_sum]
      _ ≤ cap * ∑ a : Γ, (σ a).trace.re := by
          apply mul_le_mul_of_nonneg_left _ hcap
          apply Finset.sum_le_sum; intro a _
          rw [htr_clip a]
          nlinarith [(hθ_bounds a).2, htr_nn a]
      _ = cap := by rw [htr, mul_one]

end PieriBlockClipping

example :
    ((3 / 4 : ℝ) * alonPuderGap 2 2 + (1 / 4 : ℝ) * alonPuderGap 0 2) =
      1 / 4 + 1 / ((2 : ℝ) * ((2 : ℝ) - 1) ^ 2) :=
  alonPuder_matching_gap_identity (d := 2) le_rfl

example :
    ((1 : Matrix Unit Unit ℂ) -
      matchingAvg (fun _ : Finset (Fin 2) => (1 : Matrix Unit Unit ℂ)) Finset.univ).PosSemidef := by
  let P : Finset (Fin 2) → Matrix Unit Unit ℂ := fun _ => 1
  have h := random_matching_uniform_spectral_gap P
    (fun _ => ⟨by simp [P], by simp [P]⟩) (fun _ _ _ => rfl)
    (fun T _ h4 => by have := Finset.card_le_univ T; simp at this; omega)
    Finset.univ (by decide) ⟨1, by decide⟩
  simpa [P] using h

end D5.S3.Quantum.RandomCircuits.KacRandomMatchingGap
