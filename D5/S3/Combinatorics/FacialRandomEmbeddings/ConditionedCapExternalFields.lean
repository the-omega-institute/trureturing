/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/ConditionedCapExternalFields
   mirror-E: none(waiver:literal-signed-diamond-sampler)
   anchors: []
   utility: none
   digest: Exhausting all but two cap coordinates creates exact positive conditional association robust to arbitrary positive activities. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.ExchangeableCapExtension
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact conditional two-site response of the deficit-ten diamond transfer table. -/

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapExternalFields

def zeroWeight (m : ℚ) : ℚ := m * (m - 1) * (128 * m - 158)
def oneWeight (m : ℚ) : ℚ := 252 * (m - 1)
def twoWeight : ℚ := 324

/-- With the other cap sites forbidden, count two deficit-five through
choices or three/three/four through choices in the zero-cap cell. The one-cap
cell has a chosen cap and a through-five tile anywhere else. -/
theorem refined_table_counts (m : ℚ) :
    14 ^ 2 * (m * (m - 1) / 2) +
      3 * 16 ^ 2 * (m * (m - 1) * (m - 2) / 6) = zeroWeight m ∧
    18 * 14 * (m - 1) = oneWeight m ∧ 18 ^ 2 = twoWeight := by
  unfold zeroWeight oneWeight twoWeight
  exact ⟨by ring, by ring, by norm_num⟩

theorem count_table_determinant (m : ℚ) :
    zeroWeight m * twoWeight - oneWeight m ^ 2 =
      324 * (m - 1) * (m - 2) * (128 * m - 98) := by
  unfold zeroWeight twoWeight oneWeight
  ring

theorem field_tilt_preserves_attraction (m x y : ℚ)
    (hm : 3 ≤ m) (hx : 0 < x) (hy : 0 < y) :
    0 < zeroWeight m * (x * y * twoWeight) -
      (x * oneWeight m) * (y * oneWeight m) := by
  have h₁ : 0 < m - 1 := by linarith
  have h₂ : 0 < m - 2 := by linarith
  have h₃ : 0 < 128 * m - 98 := by linarith
  have h₄ : 0 < (324 : ℚ) := by norm_num
  calc
    0 < x * y * (324 * (m - 1) * (m - 2) * (128 * m - 98)) :=
      mul_pos (mul_pos hx hy) (mul_pos (mul_pos (mul_pos h₄ h₁) h₂) h₃)
    _ = x * y * (zeroWeight m * twoWeight - oneWeight m ^ 2) := by
      rw [count_table_determinant]
    _ = zeroWeight m * (x * y * twoWeight) -
       (x * oneWeight m) * (y * oneWeight m) := by ring

/-- Increase in the conditional probability of the second cap when the first
is present rather than absent, at arbitrary strictly positive cap activities. -/
theorem field_tilt_strict_response (m x y : ℚ)
    (hm : 3 ≤ m) (hx : 0 < x) (hy : 0 < y) :
    y * oneWeight m / (zeroWeight m + y * oneWeight m) <
      (x * y * twoWeight) / (x * oneWeight m + x * y * twoWeight) := by
  have hm₀ : 0 < m := by linarith
  have h₁ : 0 < m - 1 := by linarith
  have h₂ : 0 < 128 * m - 158 := by linarith
  have ha : 0 < zeroWeight m := by unfold zeroWeight; positivity
  have hb : 0 < oneWeight m := by unfold oneWeight; positivity
  have hc : 0 < twoWeight := by norm_num [twoWeight]
  have hd₁ : 0 < zeroWeight m + y * oneWeight m := by positivity
  have hd₂ : 0 < x * oneWeight m + x * y * twoWeight := by positivity
  apply (div_lt_div_iff₀ hd₁ hd₂).2
  have h := field_tilt_preserves_attraction m x y hm hx hy
  nlinarith only [h]

theorem no_attraction_at_two (x y : ℚ) :
    zeroWeight 2 * (x * y * twoWeight) =
      (x * oneWeight 2) * (y * oneWeight 2) := by
  unfold zeroWeight twoWeight oneWeight
  ring

open ExchangeableCapExtension (literalMaskCount literalMaskCount_div_scale)

private noncomputable def normalizedLiteralCount {n : ℕ} (R S : Finset (Fin (n + 2))) : ℚ :=
  (literalMaskCount R S : ℚ) / (18 ^ R.card * 8 ^ (n + 2 - R.card - 2))

private def countAt (m : ℚ) : ℕ → ℚ
  | 0 => zeroWeight m
  | 1 => oneWeight m
  | 2 => twoWeight
  | _ => 0

private theorem normalizedLiteralCount_eq {n : ℕ} (R S : Finset (Fin (n + 2)))
    (hd : Disjoint R S) (hR : 2 ≤ R.card) (hm : 3 ≤ n + 2 - R.card) :
    normalizedLiteralCount R S = countAt (↑(n + 2 - R.card : ℕ)) S.card := by
  have h := literalMaskCount_div_scale R S hd hR hm
  apply Rat.cast_injective (α := ℝ)
  generalize S.card = k at h ⊢
  rcases k with _ | _ | _ | k <;>
    simpa [normalizedLiteralCount, countAt, zeroWeight, oneWeight, twoWeight,
      ExchangeableCapExtension.table, ExchangeableCapExtension.a,
      ExchangeableCapExtension.b, ExchangeableCapExtension.c] using h

/-- Conditioning all other free cap sites to be absent gives strict attraction
for the two chosen sites on the original flag words at the retained-pin deficit. -/
theorem literal_two_site_strict_response {n : ℕ} (R : Finset (Fin (n + 2)))
    (hR : 2 ≤ R.card) (hm : 3 ≤ n + 2 - R.card)
    {i j : Fin (n + 2)} (hi : i ∉ R) (hj : j ∉ R) (hij : i ≠ j)
    (x y : ℚ) (hx : 0 < x) (hy : 0 < y) :
    let u := normalizedLiteralCount R ∅
    let v := y * normalizedLiteralCount R {j}
    let w := x * normalizedLiteralCount R {i}
    let z := x * y * normalizedLiteralCount R {i, j}
    v / (u + v) < z / (w + z) := by
  dsimp only
  have hdij : Disjoint R ({i, j} : Finset _) :=
    Finset.disjoint_insert_right.mpr ⟨hi, Finset.disjoint_singleton_right.mpr hj⟩
  have hcij : ({i, j} : Finset (Fin (n + 2))).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hij), Finset.card_singleton]
  rw [normalizedLiteralCount_eq R ∅ (Finset.disjoint_empty_right R) hR hm,
    normalizedLiteralCount_eq R {j} (Finset.disjoint_singleton_right.mpr hj) hR hm,
    normalizedLiteralCount_eq R {i} (Finset.disjoint_singleton_right.mpr hi) hR hm,
    normalizedLiteralCount_eq R {i, j} hdij hR hm,
    Finset.card_empty, Finset.card_singleton, Finset.card_singleton, hcij]
  exact field_tilt_strict_response _ x y (by exact_mod_cast hm) hx hy

#print axioms literal_two_site_strict_response
#print axioms refined_table_counts
#print axioms count_table_determinant
#print axioms field_tilt_preserves_attraction
#print axioms field_tilt_strict_response
#print axioms no_attraction_at_two


/-- Half of the determinant loss after shifting by the one-site weight.
We use undivided moments to avoid any square root or normalization. -/
def loss {ι : Type*} (x : ι → ℚ) (S : Finset ι) : ℚ :=
  (∑ i ∈ S, x i)^2 + ∑ i ∈ S, (x i)^2

lemma loss_insert {ι : Type*} [DecidableEq ι] (x : ι → ℚ)
    {S : Finset ι} {i : ι} (hi : i ∉ S) :
    loss x (insert i S) =
      loss x S + 2 * (∑ j ∈ S, x j) * x i + 2 * (x i)^2 := by
  simp only [loss, Finset.sum_insert hi]
  ring

lemma loss_swap {ι : Type*} [DecidableEq ι] (x : ι → ℚ)
    {S : Finset ι} {i j : ι} (hi : i ∉ S) (hj : j ∉ S)
    (hx : ∀ q ∈ S, 0 ≤ x q) (hxi : 0 ≤ x i) (hij : x i ≤ x j) :
    loss x (insert i S) ≤ loss x (insert j S) := by
  rw [loss_insert _ hi, loss_insert _ hj]
  have hs : 0 ≤ ∑ q ∈ S, x q := Finset.sum_nonneg hx
  have hu := mul_nonneg (sub_nonneg.mpr hij) (show 0 ≤ x j + x i by linarith)
  have hv := mul_nonneg hs (sub_nonneg.mpr hij)
  nlinarith only [hu, hv]

def pairLoss {ι : Type*} [DecidableEq ι] (x : ι → ℚ) (S : Finset ι) (i j : ι) : ℚ :=
  loss x ((S.erase i).erase j)

lemma pairLoss_comm {ι : Type*} [DecidableEq ι] (x : ι → ℚ) (S : Finset ι)
    (i j : ι) : pairLoss x S i j = pairLoss x S j i := by
  unfold pairLoss
  congr 1
  ext q
  simp [and_left_comm]

/-- For a fixed target, making the second target heavier cannot hurt attraction:
the heavier target is taken out of the complementary field. -/
theorem pairLoss_order {ι : Type*} [DecidableEq ι] (x : ι → ℚ) {S : Finset ι}
    {i j k : ι} (hj : j ∈ S) (hk : k ∈ S) (hji : j ≠ i) (hki : k ≠ i)
    (hjk : j ≠ k) (hx : ∀ q ∈ S, 0 ≤ x q) (hord : x j ≤ x k) :
    pairLoss x S i k ≤ pairLoss x S i j := by
  let A := ((S.erase i).erase j).erase k
  have hjA : j ∉ A := by simp [A]
  have hkA : k ∉ A := by simp [A]
  have h₁ : insert j A = (S.erase i).erase k := by
    ext q
    by_cases hq : q = j
    · subst q; simp [A, hj, hji, hjk]
    · simp [A, hq, and_left_comm]
  have h₂ : insert k A = (S.erase i).erase j := by
    ext q
    by_cases hq : q = k
    · subst q; simp [A, hk, hki, Ne.symm hjk]
    · simp [A, hq, and_left_comm]
  have hs : ∀ q ∈ A, 0 ≤ x q := by
    intro q hq
    exact hx q (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)))
  simpa only [pairLoss, h₁, h₂] using loss_swap x hjA hkA hs (hx j hj) hord

/-- Every induced subgraph of the attraction graph has an isolated or
universal vertex. The full ambient complement stays fixed. -/
theorem induced_extreme {ι : Type*} [DecidableEq ι] (x : ι → ℚ)
    {S U : Finset ι} (hUS : U ⊆ S) {a b : ι} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) (haMin : ∀ i ∈ U, x a ≤ x i) (hbMax : ∀ i ∈ U, x i ≤ x b)
    (hx : ∀ i ∈ S, 0 ≤ x i) (K : ℚ) :
    (∀ i ∈ U, i ≠ a → K ≤ pairLoss x S a i) ∨
      (∀ i ∈ U, i ≠ b → pairLoss x S b i < K) := by
  by_cases h : pairLoss x S a b < K
  · right
    intro i hi hib
    by_cases hia : i = a
    · subst i; rwa [pairLoss_comm]
    · calc
        pairLoss x S b i ≤ pairLoss x S b a :=
          pairLoss_order x (hUS ha) (hUS hi) hab hib (Ne.symm hia) hx (haMin i hi)
        _ < K := by rwa [pairLoss_comm]
  · left
    intro i hi hia
    by_cases hib : i = b
    · subst i; exact le_of_not_gt h
    · exact (le_of_not_gt h).trans
        (pairLoss_order x (hUS hi) (hUS hb) hia (Ne.symm hab) hib hx (hbMax i hi))

/-- Completing squares in the actual degree-two count law from the transfer
table. Positive values of this difference mean negative association. -/
theorem literal_shifted_loss (m s q : ℚ) :
    (252*(m-1)+324*s)^2 -
      324*(m*(m-1)*(128*m-158)+252*(m-1)*s+162*(s^2-q)) =
    (324:ℚ)^2/2 * ((s+(7:ℚ)/9*(m-2))^2 + q +
      (14:ℚ)/9*s + (49:ℚ)/81*(m-2)) - 128*324*m*(m-1)*(m-2) := by
  ring

lemma loss_shift {ι : Type*} (x : ι → ℚ) (S : Finset ι) :
    loss (fun i => x i + 7/9) S =
    ((∑ i ∈ S, x i) + (7:ℚ)/9*S.card)^2 +
      (∑ i ∈ S, (x i)^2) + (14:ℚ)/9*(∑ i ∈ S, x i) + (49:ℚ)/81*S.card := by
  have he :
      (∑ i ∈ S, (x i + (7:ℚ)/9)^2) =
      ∑ i ∈ S, ((x i)^2 + (14:ℚ)/9*x i + (49:ℚ)/81) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold loss
  rw [Finset.sum_add_distrib, he, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

def countLoss (m s q : ℚ) : ℚ :=
  (oneWeight m+twoWeight*s)^2 -
      twoWeight*(zeroWeight m+oneWeight m*s+(twoWeight/2)*(s^2-q))

/-- The activity-weighted two-by-two mass table has this determinant.
Thus positive target activities do not change its sign. -/
theorem count_weighted_determinant (m s q u v : ℚ) :
    (zeroWeight m+oneWeight m*s+(twoWeight/2)*(s^2-q)) * (u*v*twoWeight) -
      (u*(oneWeight m+twoWeight*s))*(v*(oneWeight m+twoWeight*s)) =
      -(u*v)*countLoss m s q := by
  unfold countLoss
  ring

def countPairLoss {ι : Type*} [DecidableEq ι] (x : ι → ℚ)
    (S : Finset ι) (i j : ι) : ℚ :=
  let T := (S.erase i).erase j
  countLoss S.card (∑ e ∈ T, x e) (∑ e ∈ T, (x e)^2)

def limit (m : ℚ) : ℚ := (128*324*m*(m-1)*(m-2)) / ((324:ℚ)^2/2)

theorem countPairLoss_bridge {ι : Type*} [DecidableEq ι] (x : ι → ℚ)
    {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hji : j ≠ i)
    (hS : 2 ≤ S.card) :
    countPairLoss x S i j =
      ((324:ℚ)^2/2) * (pairLoss (fun e => x e + 7/9) S i j - limit S.card) := by
  have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
  have hc : ((S.erase i).erase j).card = S.card - 2 := by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi]
    omega
  unfold countPairLoss countLoss pairLoss oneWeight twoWeight zeroWeight
  norm_num only [show (324:ℚ)/2 = 162 by norm_num]
  rw [literal_shifted_loss, loss_shift, hc, Nat.cast_sub hS]
  unfold limit
  ring

/-- Threshold structure for the literal transfer-law determinant: every
induced subgraph of positive pairs has an isolated or universal vertex. -/
theorem count_positive_pair_threshold {ι : Type*} [DecidableEq ι] (x : ι → ℚ)
    {S U : Finset ι} (hUS : U ⊆ S) {a b : ι} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a ≠ b) (haMin : ∀ i ∈ U, x a ≤ x i) (hbMax : ∀ i ∈ U, x i ≤ x b)
    (hx : ∀ i ∈ S, 0 ≤ x i) (hS : 2 ≤ S.card) :
    (∀ i ∈ U, i ≠ a → 0 ≤ countPairLoss x S a i) ∨
      (∀ i ∈ U, i ≠ b → countPairLoss x S b i < 0) := by
  let y : ι → ℚ := fun i => x i + 7/9
  have hl : ∀ i ∈ U, y a ≤ y i := by intro i h; dsimp [y]; linarith [haMin i h]
  have hr : ∀ i ∈ U, y i ≤ y b := by intro i h; dsimp [y]; linarith [hbMax i h]
  have hpos : ∀ i ∈ S, 0 ≤ y i := by
    intro i hi
    dsimp [y]
    linarith [hx i hi]
  have hc : (0:ℚ) < (324:ℚ)^2/2 := by norm_num
  rcases induced_extreme y hUS ha hb hab hl hr hpos (limit S.card) with h | h
  · left
    intro i hi hia
    rw [countPairLoss_bridge x (hUS ha) (hUS hi) hia hS]
    exact mul_nonneg hc.le (sub_nonneg.mpr (h i hi hia))
  · right
    intro i hi hib
    rw [countPairLoss_bridge x (hUS hb) (hUS hi) hib hS]
    exact mul_neg_of_pos_of_neg hc (sub_neg.mpr (h i hi hib))

#print axioms count_positive_pair_threshold


section DisjointBlockOR

/-- Under exchangeability and support on at most two caps, inclusion-exclusion
for a block of size a uses only the first two specified-site moments. -/
def blockOrMean (a p q : ℚ) : ℚ := a * p - a * (a - 1) / 2 * q

/-- Two nonempty disjoint OR blocks are simultaneously active only through
one selected site in each block. -/
def blockOrCov (a b p q : ℚ) : ℚ :=
  a * b * q - blockOrMean a p q * blockOrMean b p q

def pinnedMarginal (m : ℚ) : ℚ := 9 / (2 * m * (m + 2))
def pinnedPair (m : ℚ) : ℚ := 81 / (32 * m * (m - 1) * (m + 2))

theorem pinned_disjoint_or_formula (m : ℚ) (hm : 3 ≤ m) :
    blockOrCov 1 2 (pinnedMarginal m) (pinnedPair m) =
      81 * (4 * (m - 3)^2 + 5) / (64 * m^2 * (m - 1) * (m + 2)^2) := by
  have hm₀ : m ≠ 0 := by linarith
  have hm₁ : m-1 ≠ 0 := by linarith
  have hm₂ : m+2 ≠ 0 := by linarith
  unfold blockOrCov blockOrMean pinnedMarginal pinnedPair
  field_simp [hm₀,hm₁,hm₂]
  ring

theorem pinned_disjoint_or_positive (m : ℚ) (hm : 3 ≤ m) :
    0 < blockOrCov 1 2 (pinnedMarginal m) (pinnedPair m) := by
  rw [pinned_disjoint_or_formula m hm]
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have hm₂ : 0 < m+2 := by linarith
  positivity

/-- After division by q squared, the OR covariance for a full partition
depends just on the product of the block sizes. -/
def fullOrCoeff (m : ℚ) : ℚ :=
  32*m*(m-1)*(m+2)/81 - (16*(m-1)/9)^2 +
    (16*(m-1)/9)*(m-2)/2 + (m-1)/4

def fullOrScore (m t : ℚ) : ℚ := t * (fullOrCoeff m - t/4)

theorem full_or_partition_formula (m a b : ℚ) (hm : 3 ≤ m) (h : a+b=m) :
    blockOrCov a b (pinnedMarginal m) (pinnedPair m) =
      (pinnedPair m)^2 * fullOrScore m (a*b) := by
  have hm₀ : m ≠ 0 := by linarith
  have hm₁ : m-1 ≠ 0 := by linarith
  have hm₂ : m+2 ≠ 0 := by linarith
  unfold blockOrCov blockOrMean pinnedMarginal pinnedPair fullOrScore fullOrCoeff
  field_simp [hm₀,hm₁,hm₂]
  rw [show b=m-a by linarith]
  ring

theorem full_or_score_increases (m u v : ℚ)
    (hm : 3 ≤ m) (huv : u < v) (hv : v ≤ m^2/4) :
    fullOrScore m u < fullOrScore m v := by
  have hz : 0 ≤ m-3 := by linarith
  have hcoeff : 0 < fullOrCoeff m - m^2/8 := by
    have he : fullOrCoeff m - m^2/8 =
        32*(m-3)^3/81 + 1007*(m-3)^2/648 +
          287*(m-3)/162 + 235/648 := by unfold fullOrCoeff; ring
    rw [he]
    positivity
  have h : 0 < fullOrCoeff m - (u+v)/4 := by linarith
  have hp := mul_pos (sub_pos.mpr huv) h
  have he : fullOrScore m v - fullOrScore m u =
      (v-u) * (fullOrCoeff m - (u+v)/4) := by unfold fullOrScore; ring
  linarith only [hp,he]

#print axioms pinned_disjoint_or_formula
#print axioms pinned_disjoint_or_positive
#print axioms full_or_partition_formula
#print axioms full_or_score_increases

end DisjointBlockOR

end D5.S3.Combinatorics.FacialRandomEmbeddings.ConditionedCapExternalFields
