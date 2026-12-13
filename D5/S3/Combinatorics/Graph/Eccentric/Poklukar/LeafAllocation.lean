/- GID: D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafAllocation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Optimal bounded leaf allocations for ordered eccentricities. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-diameter leaf allocation

This is the allocation problem in Section 4.1 of Darja Rupnik Poklukar's *Extremal Trees for
Degree-Eccentricity Indices* (arXiv:2612.16448v1), specialized to the inverse connective
eccentricity index. The positions represent internal roots in nonincreasing eccentricity order.
The two fixed endpoint contributions can be added to both sides of the allocation comparison.
-/

open scoped BigOperators

/-- The attachment coefficient in Proposition 5.1. -/
def Poklukar.attachment (k : ℚ) : ℚ := k + 1 / (k + 2) - 1 / 2

namespace Poklukar.Allocation

/-- An internal root and its attached leaves contribute this rational score. -/
def contribution (e : ℚ) (k : ℕ) : ℚ :=
  e / ((k : ℚ) + 2) + (k : ℚ) * (e + 1)

/-- The gain from adding one leaf to a root that already has `k` leaves. -/
def marginal (e : ℚ) (k : ℕ) : ℚ :=
  contribution e (k + 1) - contribution e k

private theorem marginal_formula (e : ℚ) (k : ℕ) :
    marginal e k = e + 1 - e / (((k : ℚ) + 2) * ((k : ℚ) + 3)) := by
  unfold marginal contribution
  push_cast
  have h₂ : (k : ℚ) + 2 ≠ 0 := by positivity
  have h₃ : (k : ℚ) + 3 ≠ 0 := by positivity
  have h₁₂ : (k : ℚ) + 1 + 2 = (k : ℚ) + 3 := by ring
  rw [h₁₂]
  field_simp
  ring

private theorem marginal_strictMono_count {e : ℚ} (he : 0 < e) : StrictMono (marginal e) := by
  intro k l hkl
  have hcast : (k : ℚ) < l := by exact_mod_cast hkl
  have hden : ((k : ℚ) + 2) * ((k : ℚ) + 3) <
      ((l : ℚ) + 2) * ((l : ℚ) + 3) := by
    gcongr
  rw [marginal_formula, marginal_formula]
  exact sub_lt_sub_left (div_lt_div_of_pos_left he (by positivity) hden) _

private theorem marginal_strictMono_eccentricity (k : ℕ) : StrictMono (fun e => marginal e k) := by
  intro e₁ e₂ he
  change marginal e₁ k < marginal e₂ k
  rw [marginal_formula, marginal_formula]
  let d : ℚ := ((k : ℚ) + 2) * ((k : ℚ) + 3)
  change e₁ + 1 - e₁ / d < e₂ + 1 - e₂ / d
  have hd : 1 < d := by
    dsimp [d]
    nlinarith [show (0 : ℚ) ≤ k by positivity, sq_nonneg (k : ℚ)]
  have hslope : 0 < 1 - 1 / d := by
    rw [sub_pos, div_lt_iff₀ (by linarith : 0 < d), one_mul]
    exact hd
  have h := mul_lt_mul_of_pos_right he hslope
  linarith [show e₁ * (1 - 1 / d) = e₁ - e₁ / d by ring,
    show e₂ * (1 - 1 / d) = e₂ - e₂ / d by ring]

/-- Swapping a larger count into a position of greater eccentricity strictly improves the score. -/
private theorem contribution_swap_lt {e₁ e₂ : ℚ} (he : e₂ < e₁) {a b : ℕ} (hab : a < b) :
    contribution e₁ a + contribution e₂ b < contribution e₁ b + contribution e₂ a := by
  have h : ∀ t : ℕ, a < t →
      contribution e₁ a + contribution e₂ t < contribution e₁ t + contribution e₂ a := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      intro ht
      have hstep := marginal_strictMono_eccentricity t he
      unfold marginal at hstep
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
      · linarith [ih hlt]
      · linarith
  exact h b hab

/-- Two partially filled positions admit a strict improvement by a one-leaf transfer. -/
private theorem contribution_transfer_lt_or {e₁ e₂ : ℚ} (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    contribution e₁ a + contribution e₂ b <
        contribution e₁ (a + 1) + contribution e₂ (b - 1) ∨
      contribution e₁ a + contribution e₂ b <
        contribution e₁ (a - 1) + contribution e₂ (b + 1) := by
  have h₁ := marginal_strictMono_count he₁ (show a - 1 < a by omega)
  have h₂ := marginal_strictMono_count he₂ (show b - 1 < b by omega)
  unfold marginal at h₁ h₂
  rw [show a - 1 + 1 = a by omega] at h₁
  rw [show b - 1 + 1 = b by omega] at h₂
  by_contra! h
  linarith [h.1, h.2]

variable {m : ℕ}

/-- Total score of the internal roots and their attachments. -/
def score (e : Fin m → ℚ) (k : Fin m → ℕ) : ℚ :=
  ∑ i, contribution (e i) (k i)

/-- At most one root carries a positive count strictly below the cap. -/
def Concentrated (c : ℕ) (k : Fin m → ℕ) : Prop :=
  ∀ ⦃i j⦄, 0 < k i → k i < c → 0 < k j → k j < c → i = j

/-- A root of strictly greater eccentricity carries at least as many leaves. -/
def RespectsEccentricity (e : Fin m → ℚ) (k : Fin m → ℕ) : Prop :=
  ∀ ⦃i j⦄, e j < e i → k j ≤ k i

/-- Fill each root to capacity before proceeding to the next in eccentricity order. -/
def canonical (c K : ℕ) (i : Fin m) : ℕ :=
  min c (K - c * i.val)

/-- A greedy allocation fills the ranks before the quotient, assigns the
remainder to that rank and leaves all later ranks empty. -/
theorem count_at_rank {c K : ℕ} (hc : 0 < c) (i : ℕ) :
    min c (K - c * i) =
      if i < K / c then c else if i = K / c then K % c else 0 := by
  have hmod := Nat.mod_lt K hc
  have hsum := Nat.mod_add_div K c
  by_cases hi : i < K / c
  · rw [ite_eq_left hi, min_eq_left]
    have hm := Nat.mul_le_mul_left c (show i + 1 ≤ K / c by omega)
    rw [Nat.mul_succ] at hm
    omega
  · rw [ite_eq_right hi]
    by_cases he : i = K / c
    · rw [ite_eq_left he, he]
      have hs : K - c * (K / c) = K % c := by omega
      rw [hs, min_eq_right hmod.le]
    · have hm := Nat.mul_le_mul_left c (show K / c + 1 ≤ i by omega)
      rw [Nat.mul_succ] at hm
      rw [ite_eq_right he, show K - c * i = 0 by omega, min_zero]

theorem canonical_le_cap (c K : ℕ) (i : Fin m) : canonical c K i ≤ c :=
  min_le_left _ _

private theorem canonical_succ (c K : ℕ) (i : Fin m) :
    canonical c K i.succ = canonical c (K - c) i := by
  simp [canonical, Nat.mul_succ, Nat.sub_sub, Nat.add_comm]

theorem canonical_sum (c K : ℕ) (hK : K ≤ m * c) :
    (∑ i : Fin m, canonical c K i) = K := by
  induction m generalizing K with
  | zero =>
    simp at hK
    simp [hK]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [canonical_succ]
    have htail : K - c ≤ m * c := by
      rw [Nat.succ_mul] at hK
      omega
    rw [ih (K - c) htail]
    change min c K + (K - c) = K
    omega

theorem canonical_attains_cap {c K : ℕ} (hm : 0 < m) (hK : c ≤ K) :
    ∃ i : Fin m, canonical c K i = c :=
  ⟨⟨0, hm⟩, by simp [canonical, min_eq_left hK]⟩

private def Packed (c : ℕ) (k : Fin m → ℕ) : Prop :=
  ∀ ⦃i j⦄, i < j → k i = c ∨ k j = 0

theorem eq_canonical_of_packed {c : ℕ} {k : Fin m → ℕ}
    (hcap : ∀ i, k i ≤ c) (hpacked : Packed c k) :
    k = canonical c (∑ i, k i) := by
  induction m with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    have hsum : (∑ i, k i) = k 0 + ∑ i : Fin m, k i.succ :=
      Fin.sum_univ_succ k
    have hhead : k 0 = min c (∑ i, k i) := by
      by_cases hfull : k 0 = c
      · omega
      · have htail : ∀ i : Fin m, k i.succ = 0 := by
          intro i
          exact (hpacked (Fin.succ_pos i)).resolve_left hfull
        simp only [htail, Finset.sum_const_zero, Nat.add_zero] at hsum
        rw [hsum, min_eq_right (hcap 0)]
    have htail : (∑ i : Fin m, k i.succ) = (∑ i, k i) - c := by omega
    have hpackedTail : Packed c (fun i : Fin m => k i.succ) :=
      fun _ _ hij => hpacked (Fin.succ_lt_succ_iff.mpr hij)
    have hind := ih (fun i => hcap i.succ) hpackedTail
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hhead
    · rw [canonical_succ]
      rw [← htail]
      exact congrFun hind j

private def replacePair (k : Fin m → ℕ) (i j : Fin m) (a b : ℕ) : Fin m → ℕ :=
  Function.update (Function.update k j b) i a

private theorem sum_replacePair {R : Type*} [AddCommMonoid R] (f : Fin m → ℕ → R)
    (k : Fin m → ℕ) {i j : Fin m} (hij : i ≠ j) (a b : ℕ) :
    (∑ t, f t (replacePair k i j a b t)) + (f i (k i) + f j (k j)) =
      (∑ t, f t (k t)) + (f i a + f j b) := by
  let rest := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hsplit (g : Fin m → R) :
      (∑ t, g t) = (∑ t ∈ rest, g t) + g j + g i := by
    rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : (∑ t ∈ rest, f t (replacePair k i j a b t)) = ∑ t ∈ rest, f t (k t) := by
    apply Finset.sum_congr rfl
    intro t ht
    have htj := (Finset.mem_erase.mp ht).1
    have hti := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp [replacePair, Function.update_of_ne, hti, htj]
  rw [hsplit (fun t => f t (replacePair k i j a b t)), hrest, hsplit (fun t => f t (k t))]
  simp only [replacePair, Function.update_self, Function.update_of_ne hij.symm]
  ac_rfl

private theorem replacePair_le_cap {c : ℕ} {k : Fin m → ℕ} (hk : ∀ i, k i ≤ c)
    {i j : Fin m} {a b : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    ∀ t, replacePair k i j a b t ≤ c := by
  intro t
  by_cases hti : t = i
  · subst t
    simpa [replacePair] using ha
  by_cases htj : t = j
  · subst t
    simpa [replacePair, Function.update_of_ne hti] using hb
  · simpa [replacePair, Function.update_of_ne hti, Function.update_of_ne htj] using hk t

private theorem sum_replacePair_eq {k : Fin m → ℕ} {i j : Fin m} (hij : i ≠ j)
    {a b : ℕ} (hab : a + b = k i + k j) :
    (∑ t, replacePair k i j a b t) = ∑ t, k t := by
  have h := sum_replacePair (fun _ x => x) k hij a b
  omega

private theorem score_replacePair {e : Fin m → ℚ} {k : Fin m → ℕ} {i j : Fin m}
    (hij : i ≠ j) (a b : ℕ) :
    score e (replacePair k i j a b) + (contribution (e i) (k i) + contribution (e j) (k j)) =
      score e k + (contribution (e i) a + contribution (e j) b) :=
  sum_replacePair (fun i => contribution (e i)) k hij a b

/-- Moving leaves to an earlier position strictly decreases this sum, even in a score tie. -/
private def positionSum (k : Fin m → ℕ) : ℕ :=
  ∑ i, i.val * k i

private theorem positionSum_replacePair_lt {k : Fin m → ℕ} {i j : Fin m} (hij : i < j)
    {a b : ℕ} (ha : k i < a) (hab : a + b = k i + k j) :
    positionSum (replacePair k i j a b) < positionSum k := by
  obtain ⟨d, hd, hia⟩ : ∃ d : ℕ, 0 < d ∧ a = k i + d :=
    ⟨a - k i, by omega, by omega⟩
  have hjb : k j = b + d := by omega
  have hmul : i.val * d < j.val * d :=
    Nat.mul_lt_mul_of_pos_right (Fin.lt_def.mp hij) hd
  have hpair : i.val * a + j.val * b < i.val * k i + j.val * k j := by
    rw [hia, hjb, Nat.mul_add, Nat.mul_add]
    omega
  have h := sum_replacePair (fun t x => t.val * x) k hij.ne a b
  change positionSum (replacePair k i j a b) + (i.val * k i + j.val * k j) =
    positionSum k + (i.val * a + j.val * b) at h
  omega

private theorem replacePair_swap {k : Fin m → ℕ} {i j : Fin m} (hij : i ≠ j) :
    replacePair k i j (k j) (k i) = k ∘ Equiv.swap i j := by
  funext t
  rcases eq_or_ne t i with rfl | hti
  · simp [replacePair]
  rcases eq_or_ne t j with rfl | htj
  · simp [replacePair, Function.update_of_ne, hij.symm]
  simp [replacePair, Function.update_of_ne, hti, htj, Equiv.swap_apply_of_ne_of_ne hti htj]

private theorem eccentricity_swap_eq {e : Fin m → ℚ} {i j : Fin m} (he : e i = e j) :
    ∀ t, e (Equiv.swap i j t) = e t := by
  intro t
  rcases eq_or_ne t i with rfl | hti
  · simpa using he.symm
  rcases eq_or_ne t j with rfl | htj
  · simpa using he
  rw [Equiv.swap_apply_of_ne_of_ne hti htj]

private theorem score_canonical_aux {c : ℕ} {e : Fin m → ℚ}
    (he : ∀ i, 0 < e i) (hsorted : Antitone e) (k : Fin m → ℕ) (hcap : ∀ i, k i ≤ c) :
    score e k ≤ score e (canonical c (∑ i, k i)) ∧
      (Concentrated c k → RespectsEccentricity e k →
        score e k = score e (canonical c (∑ i, k i))) := by
  generalize hw : positionSum k = w
  induction w using Nat.strong_induction_on generalizing k with
  | h w ih =>
    by_cases hpacked : Packed c k
    · rw [← eq_canonical_of_packed hcap hpacked]
      exact ⟨le_rfl, fun _ _ => rfl⟩
    have reduce {i j : Fin m} (hij : i < j) {a b : ℕ} (ha : a ≤ c) (hb : b ≤ c)
        (hmove : k i < a) (htotal : a + b = k i + k j)
        (hgain : score e k ≤ score e (replacePair k i j a b))
        (hkeep : Concentrated c k → RespectsEccentricity e k →
          score e k = score e (replacePair k i j a b) ∧
            Concentrated c (replacePair k i j a b) ∧
            RespectsEccentricity e (replacePair k i j a b)) :
        score e k ≤ score e (canonical c (∑ i, k i)) ∧
          (Concentrated c k → RespectsEccentricity e k →
            score e k = score e (canonical c (∑ i, k i))) := by
      have hweight := positionSum_replacePair_lt hij hmove htotal
      rw [hw] at hweight
      obtain ⟨hle, heq⟩ := ih _ hweight _ (replacePair_le_cap hcap ha hb) rfl
      rw [sum_replacePair_eq hij.ne htotal] at hle heq
      refine ⟨hgain.trans hle, fun hc ho => ?_⟩
      obtain ⟨hscore, hconcentrated, hordered⟩ := hkeep hc ho
      exact hscore.trans (heq hconcentrated hordered)
    unfold Packed at hpacked
    push Not at hpacked
    obtain ⟨i, j, hij, hi, hj⟩ := hpacked
    have hip : k i < c := lt_of_le_of_ne (hcap i) hi
    have hjp : 0 < k j := Nat.pos_of_ne_zero hj
    rcases lt_or_ge (k i) (k j) with hcounts | hcounts
    · have hchange := score_replacePair (e := e) (k := k) hij.ne (k j) (k i)
      have hswap : score e k ≤ score e (replacePair k i j (k j) (k i)) := by
        rcases lt_or_eq_of_le (hsorted hij.le) with heij | heij
        · linarith [contribution_swap_lt heij hcounts]
        · rw [heij] at hchange
          linarith
      refine reduce hij (hcap j) (hcap i) hcounts (Nat.add_comm _ _) hswap ?_
      intro hc ho
      have htie : e i = e j := by
        rcases lt_or_eq_of_le (hsorted hij.le) with heij | heij
        · exact (not_le_of_gt hcounts (ho heij)).elim
        · exact heij.symm
      have hscore : score e k = score e (replacePair k i j (k j) (k i)) := by
        rw [htie] at hchange
        linarith
      refine ⟨hscore, ?_⟩
      rw [replacePair_swap hij.ne]
      refine ⟨?_, ?_⟩
      · intro x y hx hx' hy hy'
        exact (Equiv.swap i j).injective (hc hx hx' hy hy')
      · intro x y hxy
        apply ho
        simpa only [eccentricity_swap_eq htie] using hxy
    · have hmove : k i < k i + 1 := Nat.lt_succ_self _
      have htotal : k i + 1 + (k j - 1) = k i + k j := by omega
      have hcount := marginal_strictMono_count (he i) (show k j - 1 < k i by omega)
      have hecc := (marginal_strictMono_eccentricity (k j - 1)).monotone (hsorted hij.le)
      have hgain := hecc.trans_lt hcount
      unfold marginal at hgain
      rw [show k j - 1 + 1 = k j by omega] at hgain
      have hchange := score_replacePair (e := e) (k := k) hij.ne (k i + 1) (k j - 1)
      refine reduce hij (by omega) (by omega : k j - 1 ≤ c) hmove htotal (by linarith) ?_
      intro hc _
      exact (hij.ne (hc (by omega) hip hjp (by omega))).elim

/-- The canonical allocation maximizes the score for every feasible vector of the same total. -/
theorem score_le_canonical {c K : ℕ} {e : Fin m → ℚ}
    (he : ∀ i, 0 < e i) (hsorted : Antitone e) {k : Fin m → ℕ}
    (hcap : ∀ i, k i ≤ c) (htotal : (∑ i, k i) = K) :
    score e k ≤ score e (canonical c K) := by
  have h := (score_canonical_aux he hsorted k hcap).1
  rwa [htotal] at h

/-- Equality permits different counts at tied eccentricities. Its exact conditions are
concentration and absence of a strict eccentricity inversion. -/
theorem score_eq_canonical_iff {c K : ℕ} {e : Fin m → ℚ}
    (he : ∀ i, 0 < e i) (hsorted : Antitone e) {k : Fin m → ℕ}
    (hcap : ∀ i, k i ≤ c) (htotal : (∑ i, k i) = K) :
    score e k = score e (canonical c K) ↔ Concentrated c k ∧ RespectsEccentricity e k := by
  constructor
  · intro hmax
    have noImprovement {i j : Fin m} (hij : i ≠ j) {a b : ℕ} (ha : a ≤ c) (hb : b ≤ c)
        (hab : a + b = k i + k j) :
        ¬ (contribution (e i) (k i) + contribution (e j) (k j) <
          contribution (e i) a + contribution (e j) b) := by
      have hle := score_le_canonical he hsorted (replacePair_le_cap hcap ha hb)
        ((sum_replacePair_eq hij hab).trans htotal)
      have hchange := score_replacePair (e := e) (k := k) hij a b
      rw [← hmax] at hle
      intro hstrict
      linarith
    refine ⟨?_, ?_⟩
    · intro i j hi hic hj hjc
      by_contra hne
      rcases contribution_transfer_lt_or (he i) (he j) hi hj with h | h
      · exact noImprovement hne (by omega : k i + 1 ≤ c) (by omega : k j - 1 ≤ c)
          (by omega) h
      · exact noImprovement hne (by omega : k i - 1 ≤ c) (by omega : k j + 1 ≤ c)
          (by omega) h
    · intro i j heij
      by_contra! hcounts
      have hij : i ≠ j := by
        intro h
        subst j
        exact lt_irrefl _ heij
      exact noImprovement hij (hcap j) (hcap i) (Nat.add_comm _ _)
        (contribution_swap_lt heij hcounts)
  · rintro ⟨hc, ho⟩
    have h := (score_canonical_aux he hsorted k hcap).2 hc ho
    rwa [htotal] at h

end Poklukar.Allocation
