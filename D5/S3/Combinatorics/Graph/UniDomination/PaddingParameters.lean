/- GID: D5/S3/Combinatorics/Graph/UniDomination/PaddingParameters
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Padding Parameters for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.AdjacencyEncoding
import Mathlib.Data.Nat.Sqrt

namespace GraphDomination45946

/-- Integer implementation of the source threshold ceiling. -/
def sourceCutoffNat (m : ℕ) : ℕ :=
  let s := Nat.sqrt (16 * m)
  if 16 * m ≤ s ^ 2 then s else s + 1

theorem sourceCutoffNat_eq (m : ℕ) : sourceCutoffNat m = sourceCutoff m := by
  unfold sourceCutoffNat
  dsimp only
  have hhi := Nat.lt_succ_sqrt' (16 * m)
  have hx := (sourceCutoff_le_iff_squared m (sourceCutoff m)).mp le_rfl
  have hs : (16 * m).sqrt ≤ sourceCutoff m := by
    by_contra! hs
    have hnext : (sourceCutoff m + 1) ^ 2 ≤ 16 * m := Nat.le_sqrt'.mp (by omega)
    have hlt : sourceCutoff m ^ 2 < (sourceCutoff m + 1) ^ 2 := by nlinarith
    exact (not_lt_of_ge hx) (hlt.trans_le hnext)
  split
  next h =>
    exact le_antisymm hs ((sourceCutoff_le_iff_squared _ _).mpr h)
  next h =>
    apply le_antisymm _ ((sourceCutoff_le_iff_squared _ _).mpr hhi.le)
    have hne : sourceCutoff m ≠ (16 * m).sqrt := by
      intro he
      rw [he] at hx
      exact h hx
    omega

def paddingPrimeBound (d m : ℕ) : ℕ := max 16 (d * (sourceCutoffNat m + 2))

private theorem exists_paddingPrime (d m : ℕ) :
    ∃ q, paddingPrimeBound d m < q ∧ q.Prime ∧ q ≤ 2 * paddingPrimeBound d m := by
  have hb : 16 ≤ paddingPrimeBound d m := le_max_left _ _
  obtain ⟨q, hp, hq, hbq⟩ := Nat.exists_prime_lt_and_le_two_mul (paddingPrimeBound d m) (by omega)
  exact ⟨q, hq, hp, hbq⟩

/-- Select a prime by searching from zero, with a proved Bertrand bound. -/
def paddingPrime (d m : ℕ) : ℕ :=
  Nat.find (show ∃ q, paddingPrimeBound d m < q ∧ q.Prime from
    (exists_paddingPrime d m).imp fun _ h => ⟨h.1, h.2.1⟩)

theorem paddingPrime_spec (d m : ℕ) :
    paddingPrimeBound d m < paddingPrime d m ∧ (paddingPrime d m).Prime ∧
      paddingPrime d m ≤ 2 * paddingPrimeBound d m := by
  let h : ∃ q, paddingPrimeBound d m < q ∧ q.Prime :=
    (exists_paddingPrime d m).imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨q, hq, hp, hhi⟩ := exists_paddingPrime d m
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, (Nat.find_min' h ⟨hq, hp⟩).trans hhi⟩

theorem paddingPrime_large (a d m : ℕ) (hd : 0 < d) (had : d < a) :
    16 < paddingPrime d m ∧
      (sourceCutoff m : ℝ) + 2 <
        ((((a : ℚ) / d : ℚ) : ℝ) - 1) * (paddingPrime d m : ℝ) := by
  have hp := (paddingPrime_spec d m).1
  refine ⟨(le_max_left _ _ : 16 ≤ paddingPrimeBound d m).trans_lt hp, ?_⟩
  have hbound : d * (sourceCutoff m + 2) < paddingPrime d m := by
    rw [← sourceCutoffNat_eq]
    exact (le_max_right _ _ : d * (sourceCutoffNat m + 2) ≤ paddingPrimeBound d m).trans_lt hp
  have hboundR : (d : ℝ) * ((sourceCutoff m : ℝ) + 2) < (paddingPrime d m : ℝ) := by
    exact_mod_cast hbound
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hadR : (1 : ℝ) ≤ (a : ℝ) - d := by
    have h : (d : ℝ) + 1 ≤ a := by exact_mod_cast (show d + 1 ≤ a by omega)
    linarith
  have heq : (a : ℝ) / d - 1 = ((a : ℝ) - d) / d := by
    rw [sub_div, div_self hdR.ne']
  push_cast
  rw [heq, div_mul_eq_mul_div, lt_div_iff₀ hdR, mul_comm _ (d : ℝ)]
  exact hboundR.trans_le (le_mul_of_one_le_left (by positivity) hadR)

def IntegerCrossing (a d m q t : ℕ) : Prop :=
  a ^ 2 * paddedOrder m q t ≤ d ^ 2 * (sourceCutoffNat m + q + 2 + t) ^ 2

instance (a d m q t : ℕ) : Decidable (IntegerCrossing a d m q t) := by
  unfold IntegerCrossing
  infer_instance

theorem integerCrossing_iff (a d m q t : ℕ) (hd : 0 < d) :
    IntegerCrossing a d m q t ↔ Crosses ((a : ℚ) / d) m q t := by
  rw [crosses_iff_threshold (by positivity), threshold_le_iff_integer _ _ _ _ hd]
  simp [IntegerCrossing, paddedCutoff, sourceCutoffNat_eq]

private theorem exists_integerCrossing (a d m : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) :
    ∃ t, IntegerCrossing a d m (paddingPrime d m) t := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have had : d < a := by
    have h := (lt_div_iff₀ hdQ).mp h₁
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨hq16, hq⟩ := paddingPrime_large a d m hd had
  obtain ⟨t, _, _, ht, _, _⟩ := exists_first_crossing h₁ h₄ m (paddingPrime d m) hq16 hq
  exact ⟨t, (integerCrossing_iff _ _ _ _ _ hd).mpr ht⟩

/-- Select the first crossing by searching natural numbers with the integer test. -/
def paddingIsolates (a d m : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) : ℕ :=
  Nat.find (exists_integerCrossing a d m hd h₁ h₄)

theorem paddingIsolates_spec (a d m : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4) :
    let q := paddingPrime d m
    let t := paddingIsolates a d m hd h₁ h₄
    0 < t ∧ t ≤ 8 * q ∧ IntegerCrossing a d m q t ∧
      (∀ s < t, ¬ IntegerCrossing a d m q s) ∧
      ⌈targetThreshold ((a : ℚ) / d) (paddedOrder m q t)⌉₊ = paddedCutoff m q t := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have had : d < a := by
    have h := (lt_div_iff₀ hdQ).mp h₁
    rw [one_mul] at h
    exact_mod_cast h
  obtain ⟨hq16, hq⟩ := paddingPrime_large a d m hd had
  obtain ⟨t, ht0, ht8, ht, hmin, hceil⟩ :=
    exists_first_crossing h₁ h₄ m (paddingPrime d m) hq16 hq
  have hex := exists_integerCrossing a d m hd h₁ h₄
  have hti := (integerCrossing_iff _ _ _ _ _ hd).mpr ht
  have he : paddingIsolates a d m hd h₁ h₄ = t := by
    apply le_antisymm (Nat.find_min' hex hti)
    apply Nat.le_of_not_gt
    intro hlt
    exact hmin _ hlt ((integerCrossing_iff _ _ _ _ _ hd).mp (Nat.find_spec hex))
  dsimp only
  rw [he]
  exact ⟨ht0, ht8, hti, fun s hs h => hmin s hs ((integerCrossing_iff _ _ _ _ _ hd).mp h), hceil⟩

def paddingPrimeCoefficient (d : ℕ) : ℕ := 2 * (16 + 6 * d)

def paddingOrderCoefficient (d : ℕ) : ℕ :=
  1 + 4 * paddingPrimeCoefficient d ^ 2 + 9 * paddingPrimeCoefficient d

theorem paddingPrime_le (d m : ℕ) :
    paddingPrime d m ≤ paddingPrimeCoefficient d * (m.sqrt + 1) := by
  have hs : m ≤ (m.sqrt + 1) ^ 2 := (Nat.lt_succ_sqrt' m).le
  have hk : sourceCutoffNat m ≤ 4 * (m.sqrt + 1) := by
    rw [sourceCutoffNat_eq, sourceCutoff_le_iff_squared, mul_pow]
    norm_num
    exact hs
  have hk2 : sourceCutoffNat m + 2 ≤ 6 * (m.sqrt + 1) := by omega
  have hb : paddingPrimeBound d m ≤ (16 + 6 * d) * (m.sqrt + 1) := by
    apply max_le
    · calc
        16 = 16 * 1 := by simp
        _ ≤ (16 + 6 * d) * (m.sqrt + 1) := by gcongr <;> omega
    · calc
        d * (sourceCutoffNat m + 2) ≤ d * (6 * (m.sqrt + 1)) := Nat.mul_le_mul_left d hk2
        _ = (6 * d) * (m.sqrt + 1) := by ring
        _ ≤ _ := by gcongr; omega
  exact (paddingPrime_spec d m).2.2.trans (by
    simpa only [paddingPrimeCoefficient, Nat.mul_assoc] using Nat.mul_le_mul_left 2 hb)

theorem paddedOrder_le_linear (d m t : ℕ) (ht : t ≤ 8 * paddingPrime d m) :
    paddedOrder m (paddingPrime d m) t ≤ paddingOrderCoefficient d * (m + 1) := by
  let q := paddingPrime d m
  let K := paddingPrimeCoefficient d
  have hq : q ≤ K * (m.sqrt + 1) := paddingPrime_le d m
  have hs : (m.sqrt + 1) ^ 2 ≤ 4 * (m + 1) := by
    have hlo := Nat.sqrt_le' m
    nlinarith [sq_nonneg ((m.sqrt : ℤ) - 1)]
  have hq2 : q ^ 2 ≤ 4 * K ^ 2 * (m + 1) := by
    calc
      q ^ 2 ≤ (K * (m.sqrt + 1)) ^ 2 := Nat.pow_le_pow_left hq 2
      _ = K ^ 2 * (m.sqrt + 1) ^ 2 := by ring
      _ ≤ K ^ 2 * (4 * (m + 1)) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  have hqm : q ≤ K * (m + 1) :=
    hq.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_self m) 1))
  change m + (q ^ 2 + q + 1) + t ≤ (1 + 4 * K ^ 2 + 9 * K) * (m + 1)
  rw [add_mul, add_mul, one_mul, mul_assoc 9]
  change t ≤ 8 * q at ht
  omega

theorem paddedEncoding_length_le_linear {m : ℕ} (d t : ℕ)
    (ht : t ≤ 8 * paddingPrime d m) (A : AdjacencyMatrix m)
    (B : AdjacencyMatrix (paddedOrder m (paddingPrime d m) t)) :
    B.encode.length ≤ 2 * (paddingOrderCoefficient d + 1) ^ 2 * A.encode.length := by
  let n := paddedOrder m (paddingPrime d m) t
  let C := paddingOrderCoefficient d
  have hn : n ≤ C * (m + 1) := paddedOrder_le_linear d m t ht
  have hn' : n + 1 ≤ (C + 1) * (m + 1) := by
    rw [add_mul, one_mul]
    omega
  have hm : (m + 1) ^ 2 ≤ 2 * (m + 1 + m * m) := by nlinarith
  simp only [AdjacencyMatrix.encode_length]
  change n + 1 + n * n ≤ 2 * (C + 1) ^ 2 * (m + 1 + m * m)
  calc
    n + 1 + n * n ≤ (n + 1) ^ 2 := by nlinarith
    _ ≤ ((C + 1) * (m + 1)) ^ 2 := Nat.pow_le_pow_left hn' 2
    _ = (C + 1) ^ 2 * (m + 1) ^ 2 := by ring
    _ ≤ (C + 1) ^ 2 * (2 * (m + 1 + m * m)) := Nat.mul_le_mul_left _ hm
    _ = _ := by ring

end GraphDomination45946
