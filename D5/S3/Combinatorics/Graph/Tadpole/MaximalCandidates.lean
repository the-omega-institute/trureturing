/- GID: D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tadpole/MaximalCandidates
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A finite inclusion sieve and least-order formulas for tadpole candidates. -/

module

public import D5.S3.Combinatorics.Graph.Tadpole.NativeClosure
public import D5.S3.Combinatorics.Graph.Tadpole.TailPrefix
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Minimal

/-! Finite candidates and the least maximal order in the tadpole clause of Problem 4.3. -/

@[expose] public section

namespace AlsinaiAhmed.Tadpole

open scoped BigOperators

namespace FiniteCandidates

variable {ι α : Type*} [DecidableEq α]
variable (indices : Finset ι) (candidate : ι → Finset α)

/-- Retain the distinct realized candidates with no strict candidate superset. -/
def maximalCandidates : Finset (Finset α) :=
  let realized := indices.image candidate
  realized.filter fun S => (realized.filter fun T => S ⊂ T) = ∅

private theorem mem_maximalCandidates {S : Finset α} :
    S ∈ maximalCandidates indices candidate ↔ Maximal (· ∈ indices.image candidate) S := by
  rw [maximalCandidates, Finset.mem_filter, Finset.filter_eq_empty_iff, maximal_iff_forall_gt]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, ?_⟩
    intro T hST hT
    exact hmax hT hST
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, ?_⟩
    intro T hT hST
    exact hmax hST hT

/-- Sound candidates that cover every admissible set recover all inclusion-maximal sets. -/
theorem maximal_iff_mem_maximalCandidates {P : Finset α → Prop}
    (hsound : ∀ i ∈ indices, P (candidate i))
    (hcover : ∀ S, P S → ∃ i ∈ indices, S ⊆ candidate i)
    {S : Finset α} : Maximal P S ↔ S ∈ maximalCandidates indices candidate := by
  rw [mem_maximalCandidates]
  constructor
  · intro hS
    obtain ⟨i, hi, hSi⟩ := hcover S hS.1
    have heq := Finset.Subset.antisymm hSi (hS.2 (hsound i hi) hSi)
    refine ⟨Finset.mem_image.mpr ⟨i, hi, heq.symm⟩, ?_⟩
    intro T hT hST
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT
    exact hS.2 (hsound j hj) hST
  · intro hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS.1
    refine ⟨hsound i hi, ?_⟩
    intro T hT hST
    obtain ⟨j, hj, hTj⟩ := hcover T hT
    exact hTj.trans (hS.2 (Finset.mem_image_of_mem _ hj) (hST.trans hTj))

/-- The number of indices realizing strict supersets of the candidate at `i`. -/
def extensionCount (i : ι) : ℕ :=
  ∑ j ∈ indices, if (candidate i).card < (candidate j).card ∧
    candidate i ⊆ candidate j then 1 else 0

theorem extensionCount_eq_zero_iff {i : ι} (hi : i ∈ indices) :
    extensionCount indices candidate i = 0 ↔ candidate i ∈ maximalCandidates indices candidate := by
  simp only [extensionCount, Finset.sum_boole, Nat.cast_id, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rw [mem_maximalCandidates, maximal_iff_forall_gt]
  constructor
  · intro h
    refine ⟨Finset.mem_image_of_mem _ hi, ?_⟩
    intro T hST hT
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT
    exact h hj ⟨Finset.card_lt_card hST, hST.le⟩
  · rintro ⟨_, hmax⟩ j hj ⟨hc, hsub⟩
    have hlt : candidate i < candidate j :=
      lt_of_le_not_ge hsub fun hrev => hc.not_ge (Finset.card_le_card hrev)
    exact hmax hlt (Finset.mem_image_of_mem _ hj)

theorem extensionCount_eq_zero_iff_maximal {P : Finset α → Prop}
    (hsound : ∀ i ∈ indices, P (candidate i))
    (hcover : ∀ S, P S → ∃ i ∈ indices, S ⊆ candidate i)
    {i : ι} (hi : i ∈ indices) :
    extensionCount indices candidate i = 0 ↔ Maximal P (candidate i) :=
  (extensionCount_eq_zero_iff indices candidate hi).trans
    (maximal_iff_mem_maximalCandidates indices candidate hsound hcover).symm

/-- Distinct cardinalities of the retained candidates. -/
def candidateOrders : Finset ℕ :=
  (maximalCandidates indices candidate).image Finset.card

theorem mem_candidateOrders_iff {k : ℕ} :
    k ∈ candidateOrders indices candidate ↔
      ∃ i ∈ indices, extensionCount indices candidate i = 0 ∧ (candidate i).card = k := by
  constructor
  · intro hk
    change k ∈ (maximalCandidates indices candidate).image Finset.card at hk
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((mem_maximalCandidates indices candidate).mp hS).1
    exact ⟨i, hi, (extensionCount_eq_zero_iff indices candidate hi).mpr hS, rfl⟩
  · rintro ⟨i, hi, he, rfl⟩
    exact Finset.mem_image_of_mem _ ((extensionCount_eq_zero_iff indices candidate hi).mp he)

/-- Finite minimum of the retained orders, with zero as the empty-family value. -/
def arithmeticNumber : ℕ :=
  if h : (candidateOrders indices candidate).Nonempty then
    (candidateOrders indices candidate).min' h
  else 0

theorem isLeast_candidateOrders (hne : indices.Nonempty) :
    IsLeast (↑(candidateOrders indices candidate) : Set ℕ) (arithmeticNumber indices candidate) := by
  obtain ⟨S, hS, hcard⟩ :=
    Finset.exists_max_image (indices.image candidate) Finset.card (hne.image candidate)
  have hmax : S ∈ maximalCandidates indices candidate := by
    apply (mem_maximalCandidates indices candidate).mpr
    refine ⟨hS, ?_⟩
    intro T hT hST
    exact (Finset.eq_of_subset_of_card_le hST (hcard T hT)).ge
  have horders : (candidateOrders indices candidate).Nonempty :=
    ⟨S.card, Finset.mem_image_of_mem _ hmax⟩
  rw [arithmeticNumber, dif_pos horders]
  exact Finset.isLeast_min' _ _

/-- The zero indicator in the arithmetic formula. -/
def zeroIndicator (b : ℕ) : ℕ := 1 / (1 + b)

theorem zeroIndicator_eq_if (b : ℕ) : zeroIndicator b = if b = 0 then 1 else 0 := by
  by_cases hb : b = 0
  · simp [zeroIndicator, hb]
  · rw [zeroIndicator, if_neg hb, Nat.div_eq_of_lt (show 1 < 1 + b by omega)]

/-- The number of maximal indices whose order is at most `k`. -/
def levelCount (k : ℕ) : ℕ :=
  ∑ i ∈ indices, (if (candidate i).card ≤ k then 1 else 0) *
    zeroIndicator (extensionCount indices candidate i)

private theorem levelCount_eq_card_filter (k : ℕ) :
    levelCount indices candidate k = (indices.filter fun i =>
      (candidate i).card ≤ k ∧ extensionCount indices candidate i = 0).card := by
  calc
    levelCount indices candidate k =
        ∑ i ∈ indices,
          (if (candidate i).card ≤ k ∧ extensionCount indices candidate i = 0 then 1 else 0) := by
      unfold levelCount
      apply Finset.sum_congr rfl
      intro i _
      simp only [zeroIndicator_eq_if, ite_zero_mul_ite_zero, Nat.one_mul]
    _ = _ := by simp only [Finset.sum_boole, Nat.cast_id]

theorem levelCount_eq_zero_iff {d : ℕ}
    (hd : IsLeast (↑(candidateOrders indices candidate) : Set ℕ) d) (k : ℕ) :
    levelCount indices candidate k = 0 ↔ k < d := by
  rw [levelCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hk
    by_contra hkd
    obtain ⟨i, hi, he, hw⟩ := (mem_candidateOrders_iff indices candidate).mp hd.1
    exact hk hi ⟨hw.trans_le (Nat.le_of_not_gt hkd), he⟩
  · intro hk i hi h
    have hmem := (mem_candidateOrders_iff indices candidate).mpr ⟨i, hi, h.2, rfl⟩
    exact hk.not_ge ((hd.2 hmem).trans h.1)

theorem zeroIndicator_levelCount {d : ℕ}
    (hd : IsLeast (↑(candidateOrders indices candidate) : Set ℕ) d) (k : ℕ) :
    zeroIndicator (levelCount indices candidate k) = if k < d then 1 else 0 := by
  simp only [zeroIndicator_eq_if, levelCount_eq_zero_iff indices candidate hd k]

/-- The arithmetic sum over positive levels through `n`. -/
def outerFormula (n : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.Icc 1 n, zeroIndicator (levelCount indices candidate k)

theorem outerFormula_eq_of_isLeast {d n : ℕ}
    (hd : IsLeast (↑(candidateOrders indices candidate) : Set ℕ) d)
    (hpos : 0 < d) (hbound : d ≤ n + 1) :
    outerFormula indices candidate n = d := by
  have hfilter : (Finset.Icc 1 n).filter (fun k => k < d) = Finset.Ico 1 d := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    omega
  unfold outerFormula
  simp_rw [zeroIndicator_levelCount indices candidate hd]
  simp only [Finset.sum_boole, Nat.cast_id, hfilter, Nat.card_Ico]
  omega

end FiniteCandidates

section ArithmeticContainment

open TailPrefix

private theorem prefixHeight_strictMono (a : ℕ) {s : ℕ} (hs : 0 < s) :
    StrictMono (height a s) := by
  intro i j hij
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hs) a

private def tailLabel {n h : ℕ} (hh : 1 ≤ h ∧ h ≤ n) : Fin n :=
  ⟨h - 1, by omega⟩

private theorem tailLabel_height {n h : ℕ} (hh : 1 ≤ h ∧ h ≤ n) :
    (tailLabel hh).val + 1 = h := by
  change h - 1 + 1 = h
  omega

theorem card_selectedTail {n a s L : ℕ} (hs : 0 < s)
    (hvalid : ∀ k < L, 1 ≤ height a s k ∧ height a s k ≤ n) :
    (selectedTail n a s L).card = L := by
  let label (k : Fin L) := tailLabel (hvalid k.val k.isLt)
  have hlabel (k : Fin L) : (label k).val + 1 = height a s k.val :=
    tailLabel_height (hvalid k.val k.isLt)
  let e : Fin L ↪ Fin n :=
    ⟨label, by
      intro i j hij
      have hh := congrArg (fun v : Fin n => v.val + 1) hij
      change (label i).val + 1 = (label j).val + 1 at hh
      rw [hlabel i, hlabel j] at hh
      exact Fin.ext ((prefixHeight_strictMono a hs).injective hh)⟩
  have hset : selectedTail n a s L = (Finset.univ : Finset (Fin L)).map e := by
    ext x
    rw [mem_selectedTail_iff, Finset.mem_map]
    constructor
    · rintro ⟨k, hk, hx⟩
      refine ⟨⟨k, hk⟩, Finset.mem_univ _, Fin.ext ?_⟩
      exact Nat.add_right_cancel ((hlabel ⟨k, hk⟩).trans hx.symm)
    · rintro ⟨k, _, rfl⟩
      exact ⟨k.val, k.isLt, hlabel k⟩
  rw [hset, Finset.card_map, Finset.card_fin]

/-- The endpoint and divisibility test for containment of two tail prefixes. -/
def TailIncluded (a s L b t M : ℕ) : Prop :=
  L = 0 ∨ (0 < M ∧ b ≤ a ∧ height a s (L - 1) ≤ height b t (M - 1) ∧
    t ∣ a - b ∧ (L = 1 ∨ t ∣ s))

instance (a s L b t M : ℕ) : Decidable (TailIncluded a s L b t M) := by
  unfold TailIncluded
  infer_instance

theorem selectedTail_subset_iff {n a s L b t M : ℕ} (ht : 0 < t)
    (hvalid : ∀ k < L, 1 ≤ height a s k ∧ height a s k ≤ n) :
    selectedTail n a s L ⊆ selectedTail n b t M ↔ TailIncluded a s L b t M := by
  by_cases hL : L = 0
  · simp [TailIncluded, hL]
  unfold TailIncluded
  constructor
  · intro hsub
    have hindex (k : ℕ) (hk : k < L) :
        ∃ j < M, height a s k = height b t j := by
      let x := tailLabel (hvalid k hk)
      have hx : x.val + 1 = height a s k := tailLabel_height (hvalid k hk)
      have hmem : x ∈ selectedTail n a s L := mem_selectedTail_iff.mpr ⟨k, hk, hx⟩
      obtain ⟨j, hj, he⟩ := mem_selectedTail_iff.mp (hsub hmem)
      exact ⟨j, hj, hx.symm.trans he⟩
    have hdvd {x j : ℕ} (h : x = height b t j) : t ∣ x - b := by
      unfold height at h
      refine ⟨j, ?_⟩
      rw [Nat.mul_comm t j]
      omega
    obtain ⟨first, hf, hfirst⟩ := hindex 0 (Nat.pos_of_ne_zero hL)
    have hfirst' : a = height b t first := by simpa [height] using hfirst
    have hba : b ≤ a := by
      rw [hfirst', height]
      omega
    have hstart : t ∣ a - b := hdvd hfirst'
    obtain ⟨last, hl, hlast⟩ := hindex (L - 1) (by omega)
    have hend : height a s (L - 1) ≤ height b t (M - 1) :=
      hlast.trans_le ((prefixHeight_strictMono b ht).monotone (by omega))
    refine Or.inr ⟨by omega, hba, hend, hstart, ?_⟩
    by_cases hsingle : L = 1
    · exact Or.inl hsingle
    · obtain ⟨second, _, hsecond⟩ := hindex 1 (by omega)
      have hdiff : (height a s 1 - b) - (a - b) = s := by
        simp only [height, Nat.one_mul]
        omega
      exact Or.inr (hdiff ▸ Nat.dvd_sub (hdvd hsecond) hstart)
  · rintro (hzero | ⟨hM, hba, hend, hstart, hstep⟩)
    · exact (hL hzero).elim
    intro x hx
    obtain ⟨k, hk, hheight⟩ := mem_selectedTail_iff.mp hx
    have hkstep : t ∣ k * s := by
      rcases hstep with hsingle | hstride
      · have hkzero : k = 0 := by omega
        simp [hkzero]
      · exact dvd_mul_of_dvd_right hstride k
    have hdiff : height a s k - b = (a - b) + k * s := by
      unfold height
      omega
    obtain ⟨j, hj⟩ : t ∣ height a s k - b := hdiff.symm ▸ Nat.dvd_add hstart hkstep
    have he : height a s k = height b t j := by
      unfold height at hj ⊢
      rw [Nat.mul_comm t j] at hj
      omega
    have hle : height b t j ≤ height b t (M - 1) := by
      rw [← he]
      unfold height at hend ⊢
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right s (show k ≤ L - 1 by omega)) a).trans hend
    have hjlt : j < M := by
      by_contra h
      exact ((prefixHeight_strictMono b ht) (show M - 1 < j by omega)).not_ge hle
    exact mem_selectedTail_iff.mpr ⟨j, hjlt, hheight.trans he⟩

/-- Realize the cycle part and bounded progression of an index as native vertices. -/
def prefixCandidate {m : ℕ} (n : ℕ) (C : Finset (Fin m)) (a s L : ℕ) :
    Finset (Vertex m n) :=
  C.disjSum (selectedTail n a s L)

theorem prefixCandidate_card {m n a s L : ℕ} (C : Finset (Fin m)) (hs : 0 < s)
    (hvalid : ∀ k < L, 1 ≤ height a s k ∧ height a s k ≤ n) :
    (prefixCandidate n C a s L).card = C.card + L := by
  rw [prefixCandidate, Finset.card_disjSum, card_selectedTail hs hvalid]

/-- The indexed extension count sums the indicators for strict size and inclusion of both parts. -/
theorem extensionCount_eq_arithmetic_sum {m n : ℕ} {ι : Type*}
    (indices : Finset ι) (C : ι → Finset (Fin m)) (a s L : ι → ℕ)
    (hvalid : ∀ i ∈ indices, 0 < s i ∧
      ∀ k < L i, 1 ≤ height (a i) (s i) k ∧ height (a i) (s i) k ≤ n)
    {i : ι} (hi : i ∈ indices) :
    FiniteCandidates.extensionCount indices (fun j => prefixCandidate n (C j) (a j) (s j) (L j)) i =
      ∑ j ∈ indices, (if (C i).card + L i < (C j).card + L j then 1 else 0) *
        (if C i ⊆ C j then 1 else 0) *
        (if TailIncluded (a i) (s i) (L i) (a j) (s j) (L j) then 1 else 0) := by
  unfold FiniteCandidates.extensionCount
  apply Finset.sum_congr rfl
  intro j hj
  have hsub : selectedTail n (a i) (s i) (L i) ⊆ selectedTail n (a j) (s j) (L j) ↔
      TailIncluded (a i) (s i) (L i) (a j) (s j) (L j) :=
    selectedTail_subset_iff (hvalid j hj).1 (hvalid i hi).2
  simp only [prefixCandidate_card (C i) (hvalid i hi).1 (hvalid i hi).2,
    prefixCandidate_card (C j) (hvalid j hj).1 (hvalid j hj).2]
  simp only [prefixCandidate, Finset.subset_disjSum,
    Finset.toLeft_disjSum, Finset.toRight_disjSum, hsub,
    ite_zero_mul_ite_zero, Nat.one_mul, and_assoc]

end ArithmeticContainment

section Native

open FiniteCandidates

variable {m n : ℕ} {ι : Type*}
variable (indices : Finset ι) (candidate : ι → Finset (Vertex m n))
variable (hsound : ∀ i ∈ indices, IsDDD (candidate i))
variable (hcover : ∀ S : Finset (Vertex m n), IsDDD S → ∃ i ∈ indices, S ⊆ candidate i)

include hsound hcover

theorem maximalOrders_eq_candidateOrders :
    maximalOrders m n = (↑(candidateOrders indices candidate) : Set ℕ) := by
  ext k
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact Finset.mem_image_of_mem _
      ((maximal_iff_mem_maximalCandidates indices candidate hsound hcover).mp hS)
  · intro hk
    change k ∈ (maximalCandidates indices candidate).image Finset.card at hk
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨S, (maximal_iff_mem_maximalCandidates indices candidate hsound hcover).mpr hS, rfl⟩

theorem mem_maximalOrders_iff {k : ℕ} :
    k ∈ maximalOrders m n ↔
      ∃ i ∈ indices, extensionCount indices candidate i = 0 ∧ (candidate i).card = k := by
  rw [maximalOrders_eq_candidateOrders indices candidate hsound hcover]
  exact mem_candidateOrders_iff indices candidate

theorem isLeast_maximalOrders (hne : indices.Nonempty) :
    IsLeast (maximalOrders m n) (arithmeticNumber indices candidate) := by
  rw [maximalOrders_eq_candidateOrders indices candidate hsound hcover]
  exact isLeast_candidateOrders indices candidate hne

theorem arithmeticNumber_eq_outerFormula (hne : indices.Nonempty)
    (hbound : arithmeticNumber indices candidate ≤ n + 1) :
    arithmeticNumber indices candidate = outerFormula indices candidate n := by
  have hleast := isLeast_maximalOrders indices candidate hsound hcover hne
  obtain ⟨S, hS, hcard⟩ := hleast.1
  have hpos : 0 < arithmeticNumber indices candidate :=
    (Finset.card_pos.mpr hS.1.1).trans_eq hcard
  exact (outerFormula_eq_of_isLeast indices candidate
    (isLeast_candidateOrders indices candidate hne) hpos hbound).symm

theorem isLeast_maximalOrders_outerFormula (hne : indices.Nonempty)
    (hbound : arithmeticNumber indices candidate ≤ n + 1) :
    IsLeast (maximalOrders m n) (outerFormula indices candidate n) := by
  rw [← arithmeticNumber_eq_outerFormula indices candidate hsound hcover hne hbound]
  exact isLeast_maximalOrders indices candidate hsound hcover hne

end Native

end AlsinaiAhmed.Tadpole
