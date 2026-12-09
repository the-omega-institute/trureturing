/- GID: D5/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/NathansonDoubleSumsetPolynomialBound
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Ordinary and restricted double-sumset sizes have quartic coordinate bounds. -/

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Ordinary double sums of an interval plus one point

The interval calculation follows Theorem 5 in Nathanson,
*Problems in Additive Number Theory, VI: Sizes of Sumsets of Finite Sets*,
arXiv:2411.02365v5. The deficit interpolation uses the interval family with one added point.
-/

namespace D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound

namespace NathansonP6

open scoped Pointwise

/-- The interval `[0,m-1]` together with the point `m-1+d`. -/
private def intervalPlusPoint (m d : ℕ) : Finset ℕ :=
  insert (m - 1 + d) (Finset.Icc 0 (m - 1))

private theorem add_insert_Icc {a b : ℕ} (hab : a < b) (hb : b ≤ 2 * a + 1) :
    insert b (Finset.Icc 0 a) + insert b (Finset.Icc 0 a) =
      insert (b + b) (Finset.Icc 0 (b + a)) := by
  ext n
  rw [Finset.mem_add]
  simp only [Finset.mem_insert, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  · rintro (rfl | hn)
    · exact ⟨b, Or.inl rfl, b, Or.inl rfl, rfl⟩
    · by_cases hlow : n ≤ 2 * a
      · by_cases hsmall : n ≤ a
        · exact ⟨n, Or.inr hsmall, 0, Or.inr (Nat.zero_le _), Nat.add_zero _⟩
        · exact ⟨a, Or.inr le_rfl, n - a, Or.inr (by omega), by omega⟩
      · exact ⟨b, Or.inl rfl, n - b, Or.inr (by omega), by omega⟩

private theorem card_intervalPlusPoint {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (intervalPlusPoint m d).card = m + 1 := by
  have hfresh : m - 1 + d ∉ Finset.Icc 0 (m - 1) := by
    intro h
    have hle := (Finset.mem_Icc.mp h).2
    omega
  rw [intervalPlusPoint, Finset.card_insert_of_notMem hfresh, Nat.card_Icc]
  omega

private theorem intervalPlusPoint_subset {m d : ℕ} (hdm : d ≤ m) :
    intervalPlusPoint m d ⊆ Finset.Icc 0 (2 * m - 1) := by
  intro x hx
  rw [intervalPlusPoint, Finset.mem_insert] at hx
  refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
  rcases hx with rfl | hx
  · omega
  · have hle := (Finset.mem_Icc.mp hx).2
    omega

private theorem doubleSum_intervalPlusPoint {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) :
    let b := m - 1 + d
    intervalPlusPoint m d + intervalPlusPoint m d =
      insert (b + b) (Finset.Icc 0 (b + (m - 1))) := by
  exact add_insert_Icc (a := m - 1) (b := m - 1 + d) (by omega) (by omega)

private theorem card_doubleSum_intervalPlusPoint {m d : ℕ}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) :
    (intervalPlusPoint m d + intervalPlusPoint m d).card = (m - 1 + d) + m + 1 := by
  let b := m - 1 + d
  have hfresh : b + b ∉ Finset.Icc 0 (b + (m - 1)) := by
    intro h
    have hle := (Finset.mem_Icc.mp h).2
    dsimp only [b] at hle
    omega
  have hsum : intervalPlusPoint m d + intervalPlusPoint m d =
      insert (b + b) (Finset.Icc 0 (b + (m - 1))) :=
    doubleSum_intervalPlusPoint hm hd hdm
  rw [hsum, Finset.card_insert_of_notMem hfresh, Nat.card_Icc]
  dsimp only [b]
  omega

private theorem choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.add_comm m (m.choose 2)]

/-- Adding the specified deficit to the double-sum count recovers the pair count. -/
private theorem intervalPlusPoint_deficit {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m) :
    let A := intervalPlusPoint m d
    (A + A).card + (m.choose 2 + 1 - d) = (A.card + 1).choose 2 := by
  have hroom : m ≤ m.choose 2 + 1 := by
    have hprev := choose_two_succ (m - 1)
    have hindex : m - 1 + 1 = m := by omega
    rw [hindex] at hprev
    omega
  dsimp only
  rw [card_doubleSum_intervalPlusPoint hm hd hdm, card_intervalPlusPoint hm hd,
    choose_two_succ (m + 1), choose_two_succ m]
  omega

/-- Search the interval lengths up to `m` for a base of the requested deficit.
The zero-deficit base is the singleton `{0}`. -/
private def deficitBase : ℕ → ℕ → Finset ℕ
  | 0, _ => {0}
  | m + 1, deficit =>
    if deficit ≤ m.choose 2 then
      deficitBase m deficit
    else
      intervalPlusPoint (m + 1) ((m + 1).choose 2 + 1 - deficit)

private theorem deficitBase_spec {m deficit : ℕ} (hdeficit : deficit ≤ m.choose 2) :
    let A := deficitBase m deficit
    0 < A.card ∧ A.card ≤ m + 1 ∧ A ⊆ Finset.Icc 0 (2 * m - 1) ∧
      (A + A).card + deficit = (A.card + 1).choose 2 := by
  induction m with
  | zero =>
    have hcap : (0 : ℕ).choose 2 = 0 := rfl
    rw [hcap] at hdeficit
    have hzero : deficit = 0 := Nat.eq_zero_of_le_zero hdeficit
    subst deficit
    simp only [deficitBase]
    refine ⟨by decide, by decide, ?_, ?_⟩
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    · rw [Finset.singleton_add_singleton]
      decide
  | succ m ih =>
    by_cases hprev : deficit ≤ m.choose 2
    · simp only [deficitBase, ite_eq_left hprev]
      obtain ⟨hpos, hsize, hsubset, hcount⟩ := ih hprev
      refine ⟨hpos, by omega, ?_, hcount⟩
      intro x hx
      have hle := (Finset.mem_Icc.mp (hsubset hx)).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · simp only [deficitBase, ite_eq_right hprev]
      let d := (m + 1).choose 2 + 1 - deficit
      have hstep := choose_two_succ m
      have hm : 1 ≤ m + 1 := by omega
      have hd : 1 ≤ d := by
        dsimp only [d]
        omega
      have hdm : d ≤ m + 1 := by
        dsimp only [d]
        omega
      have hcard := card_intervalPlusPoint hm hd
      refine ⟨by rw [hcard]; omega, by rw [hcard], intervalPlusPoint_subset hdm, ?_⟩
      have hselected : (m + 1).choose 2 + 1 - d = deficit := by
        dsimp only [d]
        omega
      simpa only [hselected] using intervalPlusPoint_deficit hm hd hdm

/-- Convert the target count from Theorem 5 to the deficit consumed by the base constructor. -/
private theorem target_deficit {k t : ℕ} (hk : 1 ≤ k)
    (htmin : 2 * k - 1 ≤ t) (htmax : t ≤ (k + 1).choose 2) :
    (k + 1).choose 2 - t ≤ (k - 1).choose 2 ∧
      t + ((k + 1).choose 2 - t) = (k + 1).choose 2 := by
  have hprev := choose_two_succ (k - 1)
  have hindex : k - 1 + 1 = k := by omega
  rw [hindex] at hprev
  have hnext := choose_two_succ k
  constructor <;> omega

end NathansonP6


/-!
# Restricted double sums of an interval plus one point

The interval calculation follows Theorem 6 in Nathanson,
*Problems in Additive Number Theory, VI: Sizes of Sumsets of Finite Sets*,
arXiv:2411.02365v5. The deficit interpolation uses the interval family with one added point.
-/

namespace NathansonP7

/-- The image of strictly ordered pairs under addition. -/
def restrictedDoubleSums (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).filter (fun p => p.1 < p.2)).image (fun p => p.1 + p.2)

private theorem mem_restrictedDoubleSums {A : Finset ℕ} {z : ℕ} :
    z ∈ restrictedDoubleSums A ↔ ∃ x ∈ A, ∃ y ∈ A, x < y ∧ x + y = z := by
  unfold restrictedDoubleSums
  constructor
  · intro hz
    obtain ⟨⟨x, y⟩, hpair, hsum⟩ := Finset.mem_image.mp hz
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hpair
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
    exact ⟨x, hx, y, hy, hlt, hsum⟩
  · rintro ⟨x, hx, y, hy, hlt, hsum⟩
    exact Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩, hsum⟩

/-- The interval `[0,m-1]` together with the point `m-1+d`. -/
private def intervalPlusPoint (m d : ℕ) : Finset ℕ :=
  insert (m - 1 + d) (Finset.Icc 0 (m - 1))

private theorem restrictedDoubleSums_insert_Icc {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2 * a) :
    restrictedDoubleSums (insert b (Finset.Icc 0 a)) = Finset.Icc 1 (b + a) := by
  ext z
  rw [mem_restrictedDoubleSums]
  simp only [Finset.mem_insert, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨x, hx, y, hy, hlt, hsum⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega
  · rintro ⟨hzmin, hzmax⟩
    by_cases hlow : z ≤ 2 * a - 1
    · by_cases hsmall : z ≤ a
      · exact ⟨0, Or.inr (Nat.zero_le _), z, Or.inr hsmall, by omega, Nat.zero_add _⟩
      · exact ⟨z - a, Or.inr (by omega), a, Or.inr le_rfl, by omega, by omega⟩
    · exact ⟨z - b, Or.inr (by omega), b, Or.inl rfl, by omega, by omega⟩

private theorem card_intervalPlusPoint {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (intervalPlusPoint m d).card = m + 1 := by
  have hfresh : m - 1 + d ∉ Finset.Icc 0 (m - 1) := by
    intro h
    have hle := (Finset.mem_Icc.mp h).2
    omega
  rw [intervalPlusPoint, Finset.card_insert_of_notMem hfresh, Nat.card_Icc]
  omega

private theorem intervalPlusPoint_subset {m d : ℕ} (hm : 1 ≤ m) (hdm : d ≤ m - 1) :
    intervalPlusPoint m d ⊆ Finset.Icc 0 (2 * m - 2) := by
  intro x hx
  rw [intervalPlusPoint, Finset.mem_insert] at hx
  refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
  rcases hx with rfl | hx
  · omega
  · have hle := (Finset.mem_Icc.mp hx).2
    omega

private theorem restrictedDoubleSums_intervalPlusPoint {m d : ℕ}
    (_hm : 2 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m - 1) :
    restrictedDoubleSums (intervalPlusPoint m d) = Finset.Icc 1 (2 * (m - 1) + d) := by
  have hsum := restrictedDoubleSums_insert_Icc (a := m - 1) (b := m - 1 + d)
    (by omega) (by omega) (by omega)
  rw [show m - 1 + d + (m - 1) = 2 * (m - 1) + d by omega] at hsum
  exact hsum

private theorem card_restrictedDoubleSums_intervalPlusPoint {m d : ℕ}
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m - 1) :
    (restrictedDoubleSums (intervalPlusPoint m d)).card = 2 * (m - 1) + d := by
  rw [restrictedDoubleSums_intervalPlusPoint hm hd hdm, Nat.card_Icc]
  omega

private theorem choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.add_comm m (m.choose 2)]

/-- Adding the specified deficit to the restricted sum count recovers the pair count. -/
private theorem intervalPlusPoint_deficit {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (hdm : d ≤ m - 1) :
    let A := intervalPlusPoint m d
    (restrictedDoubleSums A).card + ((m - 1).choose 2 + 1 - d) = A.card.choose 2 := by
  have hprev := choose_two_succ (m - 2)
  rw [show m - 2 + 1 = m - 1 by omega] at hprev
  have hstep := choose_two_succ (m - 1)
  rw [show m - 1 + 1 = m by omega] at hstep
  dsimp only
  rw [card_restrictedDoubleSums_intervalPlusPoint hm hd hdm,
    card_intervalPlusPoint (m := m) (by omega) hd, choose_two_succ m, hstep]
  omega

/-- Search for a base of the requested deficit with at most `m+2` elements.
The zero-deficit base is `{0,1}`. -/
private def deficitBase : ℕ → ℕ → Finset ℕ
  | 0, _ => {0, 1}
  | m + 1, deficit =>
    if deficit ≤ m.choose 2 then
      deficitBase m deficit
    else
      intervalPlusPoint (m + 2) ((m + 1).choose 2 + 1 - deficit)

private theorem deficitBase_spec {m deficit : ℕ} (hdeficit : deficit ≤ m.choose 2) :
    let A := deficitBase m deficit
    2 ≤ A.card ∧ A.card ≤ m + 2 ∧ A ⊆ Finset.Icc 0 (2 * m + 1) ∧
      (restrictedDoubleSums A).card + deficit = A.card.choose 2 := by
  induction m with
  | zero =>
    have hcap : (0 : ℕ).choose 2 = 0 := rfl
    rw [hcap] at hdeficit
    have hzero : deficit = 0 := Nat.eq_zero_of_le_zero hdeficit
    subst deficit
    decide
  | succ m ih =>
    by_cases hprev : deficit ≤ m.choose 2
    · simp only [deficitBase, ite_eq_left hprev]
      obtain ⟨hpos, hsize, hsubset, hcount⟩ := ih hprev
      refine ⟨hpos, by omega, ?_, hcount⟩
      intro x hx
      have hle := (Finset.mem_Icc.mp (hsubset hx)).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · simp only [deficitBase, ite_eq_right hprev]
      let d := (m + 1).choose 2 + 1 - deficit
      have hstep := choose_two_succ m
      have hm : 2 ≤ m + 2 := by omega
      have hd : 1 ≤ d := by
        dsimp only [d]
        omega
      have hdm : d ≤ m + 2 - 1 := by
        dsimp only [d]
        omega
      have hcard := card_intervalPlusPoint (m := m + 2) (by omega) hd
      refine ⟨by rw [hcard]; omega, by rw [hcard], ?_, ?_⟩
      · intro x hx
        have hle := (Finset.mem_Icc.mp (intervalPlusPoint_subset (by omega) hdm hx)).2
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
      · have hselected : (m + 2 - 1).choose 2 + 1 - d = deficit := by
          rw [show m + 2 - 1 = m + 1 by omega]
          dsimp only [d]
          omega
        simpa only [hselected] using intervalPlusPoint_deficit hm hd hdm

/-- Convert a restricted target count to the deficit consumed by the base constructor. -/
private theorem target_deficit {k t : ℕ} (hk : 2 ≤ k)
    (htmin : 2 * k - 3 ≤ t) (htmax : t ≤ k.choose 2) :
    k.choose 2 - t ≤ (k - 2).choose 2 ∧ t + (k.choose 2 - t) = k.choose 2 := by
  have hprev := choose_two_succ (k - 2)
  rw [show k - 2 + 1 = k - 1 by omega] at hprev
  have hstep := choose_two_succ (k - 1)
  rw [show k - 1 + 1 = k by omega] at hstep
  constructor <;> omega

end NathansonP7


/-! Polynomial padding for Nathanson Problems 6 and 7, preregistration #42067. -/

open scoped Pointwise

namespace NathansonPadding

private abbrev Ordered (restricted : Bool) (a b : ℕ) : Prop :=
  a + (if restricted then 1 else 0) ≤ b

@[simp] private theorem ordered_false_iff {a b : ℕ} : Ordered false a b ↔ a ≤ b := by
  simp [Ordered]

@[simp] private theorem ordered_true_iff {a b : ℕ} : Ordered true a b ↔ a < b := by
  exact Nat.succ_le_iff

private theorem le_of_ordered {restricted : Bool} {a b : ℕ}
    (h : Ordered restricted a b) : a ≤ b := by
  unfold Ordered at h
  omega

private theorem ordered_of_lt (restricted : Bool) {a b : ℕ}
    (h : a < b) : Ordered restricted a b := by
  cases restricted with
  | false => exact ordered_false_iff.mpr h.le
  | true => exact ordered_true_iff.mpr h

private def pairSum (p : ℕ × ℕ) : ℕ := p.1 + p.2

/-- One representative per unordered pair, with the diagonal in ordinary mode. -/
private def sumPairs (restricted : Bool) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A.product A).filter (fun p => Ordered restricted p.1 p.2)

private theorem mem_sumPairs {restricted : Bool} {A : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ sumPairs restricted A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ Ordered restricted p.1 p.2 := by
  simp only [sumPairs, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, and_assoc]

private def doubleSums (restricted : Bool) (A : Finset ℕ) : Finset ℕ :=
  (sumPairs restricted A).image pairSum

private theorem mem_doubleSums {restricted : Bool} {A : Finset ℕ} {z : ℕ} :
    z ∈ doubleSums restricted A ↔
      ∃ a ∈ A, ∃ b ∈ A, Ordered restricted a b ∧ a + b = z := by
  constructor
  · intro hz
    change z ∈ (sumPairs restricted A).image pairSum at hz
    obtain ⟨⟨a, b⟩, hp, hsum⟩ := Finset.mem_image.mp hz
    obtain ⟨ha, hb, hab⟩ := mem_sumPairs.mp hp
    exact ⟨a, ha, b, hb, hab, hsum⟩
  · rintro ⟨a, ha, b, hb, hab, hsum⟩
    exact Finset.mem_image.mpr ⟨(a, b), mem_sumPairs.mpr ⟨ha, hb, hab⟩, hsum⟩

private theorem doubleSums_ordinary (A : Finset ℕ) : doubleSums false A = A + A := by
  ext z
  rw [mem_doubleSums, Finset.mem_add]
  constructor
  · rintro ⟨a, ha, b, hb, _, hsum⟩
    exact ⟨a, ha, b, hb, hsum⟩
  · rintro ⟨a, ha, b, hb, hsum⟩
    rcases le_total a b with hab | hba
    · exact ⟨a, ha, b, hb, ordered_false_iff.mpr hab, hsum⟩
    · exact ⟨b, hb, a, ha, ordered_false_iff.mpr hba, (Nat.add_comm b a).trans hsum⟩

private def pairCount (restricted : Bool) (n : ℕ) : ℕ :=
  (n + if restricted then 0 else 1).choose 2

private theorem card_sumPairs (restricted : Bool) (A : Finset ℕ) :
    (sumPairs restricted A).card = pairCount restricted A.card := by
  have hstrict : (sumPairs true A).card = A.card.choose 2 := by
    have hfilter : sumPairs true A =
        (A.product A).filter (fun p => p.1 < p.2) := by
      unfold sumPairs
      exact Finset.filter_congr (fun _ _ => ordered_true_iff)
    rw [hfilter, Finset.product_eq_sprod, Finset.card_product_filter_lt]
  cases restricted with
  | true => simpa [pairCount] using hstrict
  | false =>
    have hsplit : sumPairs false A = sumPairs true A ∪ A.diag := by
      ext p
      simp only [mem_sumPairs, ordered_false_iff, ordered_true_iff, Finset.mem_union,
        Finset.mem_diag]
      constructor
      · rintro ⟨ha, hb, hab⟩
        rcases lt_or_eq_of_le hab with hlt | heq
        · exact Or.inl ⟨ha, hb, hlt⟩
        · exact Or.inr ⟨ha, heq⟩
      · rintro (⟨ha, hb, hab⟩ | ⟨ha, heq⟩)
        · exact ⟨ha, hb, hab.le⟩
        · exact ⟨ha, heq ▸ ha, heq.le⟩
    have hd : Disjoint (sumPairs true A) A.diag := by
      refine Finset.disjoint_left.mpr ?_
      intro p hp hd
      have hlt := ordered_true_iff.mp (mem_sumPairs.mp hp).2.2
      have heq := (Finset.mem_diag.mp hd).2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hd, hstrict, Finset.diag_card]
    change A.card.choose 2 + A.card = (A.card + 1).choose 2
    simpa only [Nat.choose_one_right, Nat.add_comm] using
      (Nat.choose_succ_succ' A.card 1).symm

/-- Split the sums according to how many summands come from the upper set. -/
private theorem doubleSums_union (restricted : Bool) {A B : Finset ℕ}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    doubleSums restricted (A ∪ B) =
      (doubleSums restricted A ∪ (A + B)) ∪ doubleSums restricted B := by
  ext z
  simp only [Finset.mem_union, mem_doubleSums, Finset.mem_add]
  constructor
  · rintro ⟨a, ha, b, hb, hab, hsum⟩
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (Or.inl ⟨a, ha, b, hb, hab, hsum⟩)
    · exact Or.inl (Or.inr ⟨a, ha, b, hb, hsum⟩)
    · exact ((not_lt_of_ge (le_of_ordered hab)) (hsep b hb a ha)).elim
    · exact Or.inr ⟨a, ha, b, hb, hab, hsum⟩
  · rintro ((⟨a, ha, b, hb, hab, hsum⟩ | ⟨a, ha, b, hb, hsum⟩) |
      ⟨a, ha, b, hb, hab, hsum⟩)
    · exact ⟨a, Or.inl ha, b, Or.inl hb, hab, hsum⟩
    · exact ⟨a, Or.inl ha, b, Or.inr hb, ordered_of_lt restricted (hsep a ha b hb), hsum⟩
    · exact ⟨a, Or.inr ha, b, Or.inr hb, hab, hsum⟩

/-- When the three layers are disjoint, the mixed and upper layers contribute one sum per pair. -/
private theorem card_doubleSums_union (restricted : Bool) {A B : Finset ℕ}
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a < b)
    (hLowerMixed : Disjoint (doubleSums restricted A) (A + B))
    (hLowerUpper : Disjoint (doubleSums restricted A) (doubleSums restricted B))
    (hMixedUpper : Disjoint (A + B) (doubleSums restricted B))
    (hMixed : Set.InjOn pairSum (↑(A.product B) : Set (ℕ × ℕ)))
    (hUpper : Set.InjOn pairSum (↑(sumPairs restricted B) : Set (ℕ × ℕ))) :
    (doubleSums restricted (A ∪ B)).card =
      (doubleSums restricted A).card + A.card * B.card + pairCount restricted B.card := by
  have hMixedCard : (A + B).card = A.card * B.card := by
    rw [Finset.add_def, ← Finset.card_product]
    exact Finset.card_image_of_injOn hMixed
  have hUpperCard : (doubleSums restricted B).card = pairCount restricted B.card :=
    (Finset.card_image_of_injOn hUpper).trans (card_sumPairs restricted B)
  rw [doubleSums_union restricted hsep, Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.mpr ⟨hLowerUpper, hMixedUpper⟩),
    Finset.card_union_of_disjoint hLowerMixed, hMixedCard, hUpperCard]

private def code (k i : ℕ) : ℕ := (2 * k ^ 2 + 1) * i + i ^ 2

private def paddingEntry (k i : ℕ) : ℕ := 16 * k ^ 4 + (2 * k + 1) * code k i

private def padding (k n : ℕ) : Finset ℕ := (Finset.range n).image (paddingEntry k)

private def padded (A : Finset ℕ) (k n : ℕ) : Finset ℕ := A ∪ padding k n

private theorem mem_padding {k n x : ℕ} :
    x ∈ padding k n ↔ ∃ i < n, paddingEntry k i = x := by
  simp only [padding, Finset.mem_image, Finset.mem_range]

private theorem code_strictMono (k : ℕ) : StrictMono (code k) := by
  intro i j hij
  have hlinear := Nat.mul_lt_mul_of_pos_left hij (by omega : 0 < 2 * k ^ 2 + 1)
  have hsquare := Nat.pow_le_pow_left (Nat.le_of_lt hij) 2
  unfold code
  omega

private theorem paddingEntry_gap {k i j : ℕ} (hij : i < j) :
    paddingEntry k i + (2 * k + 1) ≤ paddingEntry k j := by
  have hcode : code k i + 1 ≤ code k j := code_strictMono k hij
  have hscale := Nat.mul_le_mul_left (2 * k + 1) hcode
  rw [Nat.mul_add, Nat.mul_one] at hscale
  unfold paddingEntry
  omega

private theorem paddingEntry_strictMono (k : ℕ) : StrictMono (paddingEntry k) := by
  intro i j hij
  have h := paddingEntry_gap (k := k) hij
  omega

private theorem card_padding (k n : ℕ) : (padding k n).card = n := by
  rw [padding, Finset.card_image_of_injective _ (paddingEntry_strictMono k).injective,
    Finset.card_range]

private theorem radix_quotient_unique {b u v x y : ℕ}
    (hx : x < b) (hy : y < b) (h : b * u + x = b * v + y) : u = v := by
  rcases lt_trichotomy u v with huv | heq | hvu
  · have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt huv)
    rw [Nat.mul_succ] at hmul
    omega
  · exact heq
  · have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hvu)
    rw [Nat.mul_succ] at hmul
    omega

private theorem ordered_pair_of_moments {i j u v : ℕ} (hij : i ≤ j) (huv : u ≤ v)
    (hsum : i + j = u + v) (hsquares : i ^ 2 + j ^ 2 = u ^ 2 + v ^ 2) :
    i = u ∧ j = v := by
  have hsumInt : (i : ℤ) + j = (u : ℤ) + v := by exact_mod_cast hsum
  have hsquaresInt : (i : ℤ) ^ 2 + (j : ℤ) ^ 2 = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by
    exact_mod_cast hsquares
  have hsumSquare := congrArg (fun z : ℤ => z ^ 2) hsumInt
  have hprod : (i : ℤ) * j = (u : ℤ) * v := by
    nlinarith only [hsumSquare, hsquaresInt]
  have hroot : ((i : ℤ) - u) * ((i : ℤ) - v) = 0 := by
    calc
      ((i : ℤ) - u) * ((i : ℤ) - v) =
          (i : ℤ) ^ 2 - (i : ℤ) * ((u : ℤ) + v) + (u : ℤ) * v := by ring
      _ = (i : ℤ) ^ 2 - (i : ℤ) * ((i : ℤ) + j) + (i : ℤ) * j := by
        rw [← hsumInt, ← hprod]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hroot with hiu | hiv
  · have : i = u := by exact_mod_cast (sub_eq_zero.mp hiu)
    omega
  · have : i = v := by exact_mod_cast (sub_eq_zero.mp hiv)
    omega

/-- A padding–padding sum determines the weakly ordered index pair. -/
private theorem paddingEntry_pair_inj {k i j u v : ℕ}
    (hi : i < k) (hj : j < k) (hu : u < k) (hv : v < k)
    (hij : i ≤ j) (huv : u ≤ v)
    (h : paddingEntry k i + paddingEntry k j = paddingEntry k u + paddingEntry k v) :
    i = u ∧ j = v := by
  have hscaled : (2 * k + 1) * (code k i + code k j) =
      (2 * k + 1) * (code k u + code k v) := by
    rw [Nat.mul_add, Nat.mul_add]
    unfold paddingEntry at h
    omega
  have hcode := Nat.mul_left_cancel (by omega : 0 < 2 * k + 1) hscaled
  have hencoded : (2 * k ^ 2 + 1) * (i + j) + (i ^ 2 + j ^ 2) =
      (2 * k ^ 2 + 1) * (u + v) + (u ^ 2 + v ^ 2) := by
    rw [Nat.mul_add, Nat.mul_add]
    unfold code at hcode
    omega
  have hsquare_bound : ∀ {a b : ℕ}, a < k → b < k → a ^ 2 + b ^ 2 < 2 * k ^ 2 + 1 := by
    intro a b ha hb
    have ha' := Nat.pow_le_pow_left ha.le 2
    have hb' := Nat.pow_le_pow_left hb.le 2
    omega
  have hsum := radix_quotient_unique (hsquare_bound hi hj) (hsquare_bound hu hv) hencoded
  rw [hsum] at hencoded
  exact ordered_pair_of_moments hij huv hsum (by omega)

/-- A base–padding sum determines both summands when the base lies in `[0, 2*k]`. -/
private theorem paddingEntry_mixed_inj {k a b i j : ℕ} (ha : a ≤ 2 * k) (hb : b ≤ 2 * k)
    (h : a + paddingEntry k i = b + paddingEntry k j) : a = b ∧ i = j := by
  rcases lt_trichotomy i j with hij | heq | hji
  · have hgap := paddingEntry_gap (k := k) hij
    omega
  · subst j
    omega
  · have hgap := paddingEntry_gap (k := k) hji
    omega

private theorem paddingEntry_lower (k i : ℕ) : 16 * k ^ 4 ≤ paddingEntry k i := by
  unfold paddingEntry
  omega

private theorem le_fourth {k : ℕ} (hk : 0 < k) : k ≤ k ^ 4 := by
  simpa only [pow_one] using (Nat.pow_le_pow_right hk (by decide : 1 ≤ 4))

private theorem paddingEntry_upper {k i : ℕ} (hk : 0 < k) (hi : i < k) :
    paddingEntry k i ≤ 28 * k ^ 4 := by
  have hk2 : k ≤ k ^ 2 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hk (by decide : 1 ≤ 2))
  have hk3 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by decide : 2 ≤ 3)
  have hcode : code k i ≤ 4 * k ^ 3 := calc
    code k i ≤ (2 * k ^ 2 + 1) * k + k ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hi.le) (Nat.pow_le_pow_left hi.le 2)
    _ = 2 * k ^ 3 + k + k ^ 2 := by ring
    _ ≤ 4 * k ^ 3 := by omega
  have hscale : (2 * k + 1) * code k i ≤ (3 * k) * (4 * k ^ 3) :=
    Nat.mul_le_mul (by omega) hcode
  rw [show (3 * k) * (4 * k ^ 3) = 12 * k ^ 4 by ring] at hscale
  unfold paddingEntry
  omega

private theorem disjoint_of_bounds {S T : Finset ℕ} {c : ℕ}
    (hS : ∀ z ∈ S, z < c) (hT : ∀ z ∈ T, c ≤ z) : Disjoint S T :=
  Finset.disjoint_left.mpr fun _ hzS hzT => (not_lt_of_ge (hT _ hzT)) (hS _ hzS)

private theorem card_padded {A : Finset ℕ} {k n : ℕ} (hk : 0 < k)
    (hA : ∀ a ∈ A, a ≤ 2 * k) : (padded A k n).card = A.card + n := by
  have hk4 := le_fourth hk
  have hd : Disjoint A (padding k n) :=
    disjoint_of_bounds (c := 16 * k ^ 4)
      (fun a ha => by have := hA a ha; omega)
      (fun b hb => by
        obtain ⟨i, _, rfl⟩ := mem_padding.mp hb
        exact paddingEntry_lower k i)
  rw [padded, Finset.card_union_of_disjoint hd, card_padding]

private theorem padded_subset_Icc {A : Finset ℕ} {k n : ℕ} (hk : 0 < k) (hn : n ≤ k)
    (hA : ∀ a ∈ A, a ≤ 2 * k) : padded A k n ⊆ Finset.Icc 0 (32 * k ^ 4) := by
  intro x hx
  change x ∈ A ∪ padding k n at hx
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have hk4 := le_fourth hk
  rcases Finset.mem_union.mp hx with hx | hx
  · have := hA x hx
    omega
  · obtain ⟨i, hi, rfl⟩ := mem_padding.mp hx
    have := paddingEntry_upper hk (hi.trans_le hn)
    omega

/-- The same padded set gives the exact cardinality increment in either mode. -/
private theorem card_doubleSums_padded (restricted : Bool) {A : Finset ℕ} {k n : ℕ}
    (hk : 0 < k) (hn : n ≤ k) (hA : ∀ a ∈ A, a ≤ 2 * k) :
    (doubleSums restricted (padded A k n)).card =
      (doubleSums restricted A).card + A.card * n + pairCount restricted n := by
  let B := padding k n
  have hk4 := le_fourth hk
  have hB_lower : ∀ b ∈ B, 16 * k ^ 4 ≤ b := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_padding.mp hb
    exact paddingEntry_lower k i
  have hB_upper : ∀ b ∈ B, b ≤ 28 * k ^ 4 := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_padding.mp hb
    exact paddingEntry_upper hk (hi.trans_le hn)
  have hsep : ∀ a ∈ A, ∀ b ∈ B, a < b := by
    intro a ha b hb
    have := hA a ha
    have := hB_lower b hb
    omega
  have hLower : ∀ z ∈ doubleSums restricted A, z < 16 * k ^ 4 := by
    intro z hz
    obtain ⟨a, ha, b, hb, _, rfl⟩ := mem_doubleSums.mp hz
    have := hA a ha
    have := hA b hb
    omega
  have hMixed_lower : ∀ z ∈ A + B, 16 * k ^ 4 ≤ z := by
    intro z hz
    obtain ⟨a, _, b, hb, rfl⟩ := Finset.mem_add.mp hz
    have := hB_lower b hb
    omega
  have hMixed_upper : ∀ z ∈ A + B, z < 32 * k ^ 4 := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    have := hA a ha
    have := hB_upper b hb
    omega
  have hUpper : ∀ z ∈ doubleSums restricted B, 32 * k ^ 4 ≤ z := by
    intro z hz
    obtain ⟨a, ha, b, hb, _, rfl⟩ := mem_doubleSums.mp hz
    have := hB_lower a ha
    have := hB_lower b hb
    omega
  have hMixed_inj : Set.InjOn pairSum (↑(A.product B) : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨hqA, hqB⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hq)
    obtain ⟨i, _, hi⟩ := mem_padding.mp hpB
    obtain ⟨j, _, hj⟩ := mem_padding.mp hqB
    change p.1 + p.2 = q.1 + q.2 at h
    rw [← hi, ← hj] at h
    obtain ⟨hab, hij⟩ := paddingEntry_mixed_inj (hA _ hpA) (hA _ hqA) h
    exact Prod.ext hab (hi.symm.trans ((congrArg (paddingEntry k) hij).trans hj))
  have hUpper_inj : Set.InjOn pairSum (↑(sumPairs restricted B) : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    obtain ⟨hp₁, hp₂, hpOrder⟩ := mem_sumPairs.mp (Finset.mem_coe.mp hp)
    obtain ⟨hq₁, hq₂, hqOrder⟩ := mem_sumPairs.mp (Finset.mem_coe.mp hq)
    obtain ⟨i, hi, hip⟩ := mem_padding.mp hp₁
    obtain ⟨j, hj, hjp⟩ := mem_padding.mp hp₂
    obtain ⟨u, hu, huq⟩ := mem_padding.mp hq₁
    obtain ⟨v, hv, hvq⟩ := mem_padding.mp hq₂
    have hp' := le_of_ordered hpOrder
    have hq' := le_of_ordered hqOrder
    rw [← hip, ← hjp] at hp'
    rw [← huq, ← hvq] at hq'
    have hij := (paddingEntry_strictMono k).le_iff_le.mp hp'
    have huv := (paddingEntry_strictMono k).le_iff_le.mp hq'
    change p.1 + p.2 = q.1 + q.2 at h
    rw [← hip, ← hjp, ← huq, ← hvq] at h
    obtain ⟨hiu, hjv⟩ := paddingEntry_pair_inj
      (hi.trans_le hn) (hj.trans_le hn) (hu.trans_le hn) (hv.trans_le hn) hij huv h
    exact Prod.ext (hip.symm.trans ((congrArg (paddingEntry k) hiu).trans huq))
      (hjp.symm.trans ((congrArg (paddingEntry k) hjv).trans hvq))
  have hcard := card_doubleSums_union restricted hsep
    (disjoint_of_bounds hLower hMixed_lower)
    (disjoint_of_bounds hLower (fun z hz => by have := hUpper z hz; omega))
    (disjoint_of_bounds hMixed_upper hUpper) hMixed_inj hUpper_inj
  change (doubleSums restricted (A ∪ B)).card = _
  simpa only [B, card_padding] using hcard

private theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega,
      Nat.choose_succ_succ' (a + b) 1, Nat.choose_succ_succ' b 1]
    simp only [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, ih, Nat.mul_succ a b]
    omega

private theorem pairCount_add (restricted : Bool) (a b : ℕ) :
    pairCount restricted (a + b) =
      pairCount restricted a + a * b + pairCount restricted b := by
  cases restricted with
  | true => simpa [pairCount] using choose_two_add a b
  | false =>
    change (a + b + 1).choose 2 = (a + 1).choose 2 + a * b + (b + 1).choose 2
    rw [Nat.choose_succ_succ' (a + b) 1, Nat.choose_succ_succ' a 1,
      Nat.choose_succ_succ' b 1]
    simp only [show (1 : ℕ) + 1 = 2 by rfl, Nat.choose_one_right, choose_two_add a b]
    omega

end NathansonPadding

/-! Bounded realizations for Nathanson Problems 6 and 7. -/

namespace NathansonResults

open scoped Pointwise
open NathansonPadding

private theorem doubleSums_restricted (A : Finset ℕ) :
    doubleSums true A = NathansonP7.restrictedDoubleSums A := by
  ext z
  simp only [mem_doubleSums, NathansonP7.mem_restrictedDoubleSums, ordered_true_iff]

private theorem padded_spec (restricted : Bool) {A : Finset ℕ} {k t deficit : ℕ}
    (hk : 0 < k) (hsize : A.card ≤ k) (hsubset : A ⊆ Finset.Icc 0 (2 * k - 3))
    (hbase : (doubleSums restricted A).card + deficit = pairCount restricted A.card)
    (htarget : t + deficit = pairCount restricted k) :
    let B := padded A k (k - A.card)
    B.card = k ∧ B ⊆ Finset.Icc 0 (32 * k ^ 4) ∧ (doubleSums restricted B).card = t := by
  have hn : k - A.card ≤ k := Nat.sub_le _ _
  have hA : ∀ a ∈ A, a ≤ 2 * k := by
    intro a ha
    exact ((Finset.mem_Icc.mp (hsubset ha)).2).trans (Nat.sub_le _ _)
  have hsize_add : A.card + (k - A.card) = k := by omega
  refine ⟨(card_padded hk hA).trans hsize_add, padded_subset_Icc hk hn hA, ?_⟩
  have hpairs := pairCount_add restricted A.card (k - A.card)
  rw [hsize_add] at hpairs
  rw [card_doubleSums_padded restricted hk hn hA]
  omega

/-- The padded interval base for an ordinary target count. -/
private def ordinaryWitness (k t : ℕ) : Finset ℕ :=
  let A := NathansonP6.deficitBase (k - 1) ((k + 1).choose 2 - t)
  padded A k (k - A.card)

private theorem ordinaryWitness_spec {k t : ℕ} (hk : 1 ≤ k)
    (htmin : 2 * k - 1 ≤ t) (htmax : t ≤ (k + 1).choose 2) :
    (ordinaryWitness k t).card = k ∧ ordinaryWitness k t ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
      (ordinaryWitness k t + ordinaryWitness k t).card = t := by
  obtain ⟨hdeficit, htarget⟩ := NathansonP6.target_deficit hk htmin htmax
  obtain ⟨_, hsize, hsubset, hbase⟩ := NathansonP6.deficitBase_spec hdeficit
  have hbound : 2 * (k - 1) - 1 = 2 * k - 3 := by omega
  rw [hbound] at hsubset
  have hsize' : (NathansonP6.deficitBase (k - 1) ((k + 1).choose 2 - t)).card ≤ k := by
    omega
  have hbase' : (doubleSums false
      (NathansonP6.deficitBase (k - 1) ((k + 1).choose 2 - t))).card +
        ((k + 1).choose 2 - t) =
      pairCount false (NathansonP6.deficitBase (k - 1) ((k + 1).choose 2 - t)).card := by
    rw [doubleSums_ordinary]
    exact hbase
  simpa only [ordinaryWitness, doubleSums_ordinary] using
    padded_spec false (by omega : 0 < k) hsize' hsubset hbase' htarget

/-- The padded interval base for a restricted target count. -/
private def restrictedWitness (k t : ℕ) : Finset ℕ :=
  let A := NathansonP7.deficitBase (k - 2) (k.choose 2 - t)
  padded A k (k - A.card)

private theorem restrictedWitness_spec {k t : ℕ} (hk : 2 ≤ k)
    (htmin : 2 * k - 3 ≤ t) (htmax : t ≤ k.choose 2) :
    (restrictedWitness k t).card = k ∧ restrictedWitness k t ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
      (NathansonP7.restrictedDoubleSums (restrictedWitness k t)).card = t := by
  obtain ⟨hdeficit, htarget⟩ := NathansonP7.target_deficit hk htmin htmax
  obtain ⟨_, hsize, hsubset, hbase⟩ := NathansonP7.deficitBase_spec hdeficit
  have hbound : 2 * (k - 2) + 1 = 2 * k - 3 := by omega
  rw [hbound] at hsubset
  have hsize' : (NathansonP7.deficitBase (k - 2) (k.choose 2 - t)).card ≤ k := by
    omega
  have hbase' : (doubleSums true
      (NathansonP7.deficitBase (k - 2) (k.choose 2 - t))).card + (k.choose 2 - t) =
      pairCount true (NathansonP7.deficitBase (k - 2) (k.choose 2 - t)).card := by
    rw [doubleSums_restricted]
    simpa [pairCount] using hbase
  have htarget' : t + (k.choose 2 - t) = pairCount true k := by
    simpa [pairCount] using htarget
  simpa only [restrictedWitness, doubleSums_restricted] using
    padded_spec true (by omega : 0 < k) hsize' hsubset hbase' htarget'

private theorem ordinary_endpoint :
    ∀ k t : ℕ, 1 ≤ k → 2 * k - 1 ≤ t → t ≤ (k + 1).choose 2 →
      ∃ A : Finset ℕ, A.card = k ∧ A ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
        (A + A).card = t := by
  intro k t hk htmin htmax
  exact ⟨ordinaryWitness k t, ordinaryWitness_spec hk htmin htmax⟩

private theorem restricted_endpoint :
    ∀ k t : ℕ, 2 ≤ k → 2 * k - 3 ≤ t → t ≤ k.choose 2 →
      ∃ A : Finset ℕ, A.card = k ∧ A ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
        (NathansonP7.restrictedDoubleSums A).card = t := by
  intro k t hk htmin htmax
  exact ⟨restrictedWitness k t, restrictedWitness_spec hk htmin htmax⟩

end NathansonResults

/-- For every admissible ordinary or restricted target count, a bounded set of
cardinality `k` realizes that count. The ordinary mode counts diagonal pairs,
while the restricted mode counts strictly ordered pairs. -/
theorem result :
    (∀ k t : ℕ, 1 ≤ k → 2 * k - 1 ≤ t → t ≤ (k + 1).choose 2 →
      ∃ A : Finset ℕ, A.card = k ∧ A ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
        (A + A).card = t) ∧
    (∀ k t : ℕ, 2 ≤ k → 2 * k - 3 ≤ t → t ≤ k.choose 2 →
      ∃ A : Finset ℕ, A.card = k ∧ A ⊆ Finset.Icc 0 (32 * k ^ 4) ∧
        (NathansonP7.restrictedDoubleSums A).card = t) := by
  exact ⟨NathansonResults.ordinary_endpoint, NathansonResults.restricted_endpoint⟩

end D5.S3.Arith.Additive.NathansonDoubleSumsetPolynomialBound
