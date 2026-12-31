/- GID: D5/S3/Observer/Budget/EggFirstQuery
   generality: G
   mirror-B: D5/B/S3/Observer/Budget/EggFirstQuery
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each child capacity restricts the volume of the first intact box. -/

import D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega

/-!
# First-query bounds for multidimensional egg dropping

The total number of binary transcripts may overestimate what a geometric
query can distinguish. Each child must fit its own resource budget, and
the intact child is an upper box. We use both constraints to exclude depth
thirteen on a five-dimensional grid with six positions on each axis.

The model is due to Cao, Chen and Miller. The first-query argument is
from the-omega-institute/trureturing-research#361.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096
noncomputable section
open scoped BigOperators

namespace D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation

namespace FirstQuery

/-- Binary leaf capacity with a unit budget cost on the broken branch. -/
def capacity : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | eggs + 1, drops + 1 => capacity eggs drops + capacity (eggs + 1) drops

private theorem one_le_capacity (eggs drops : ℕ) : 1 ≤ capacity eggs drops := by
  induction drops generalizing eggs with
  | zero => cases eggs <;> simp [capacity]
  | succ drops ih =>
      cases eggs with
      | zero => simp [capacity]
      | succ eggs =>
          have h := ih eggs
          change 1 ≤ capacity eggs drops + capacity (eggs + 1) drops
          omega

private theorem capacity_mono (eggs : ℕ) : Monotone (capacity eggs) := by
  apply monotone_nat_of_le_succ
  intro drops
  cases eggs with
  | zero => simp [capacity]
  | succ eggs =>
      change capacity (eggs + 1) drops ≤ capacity eggs drops + capacity (eggs + 1) drops
      omega

/-- A correct strategy on a subset needs a distinct leaf for every member. -/
theorem leaf_bound {d : ℕ} {N : Fin d → ℕ} {eggs drops : ℕ}
    (strategy : EggStrategy N eggs drops) :
    ∀ (S : Finset (Point N)),
      (∀ (x : Point N), x ∈ S → prediction strategy x = x) →
      S.card ≤ capacity eggs drops := by
  classical
  induction strategy with
  | stop guess =>
      intro S correct
      have hs : S ⊆ {guess} :=
        fun x hx => Finset.mem_singleton.mpr (correct x hx).symm
      have hc : S.card ≤ 1 := by
        simpa only [Finset.card_singleton] using Finset.card_le_card hs
      exact hc.trans (one_le_capacity _ _)
  | @drop eggs drops q broken intact ihb ihi =>
      intro S correct
      let B := S.filter (fun x : Point N => dropOutcome q x = 0)
      have hb : B.card ≤ capacity eggs drops := ihb B (by
        intro x hx; obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
        simpa only [prediction, hx0, ite_true] using correct x hxS)
      have hi : (S \ B).card ≤ capacity (eggs + 1) drops := ihi (S \ B) (by
        intro x hx; obtain ⟨hxS, hxB⟩ := Finset.mem_sdiff.mp hx
        have hx0 : ¬ dropOutcome q x = 0 :=
          fun hz => hxB (Finset.mem_filter.mpr ⟨hxS, hz⟩)
        simpa only [prediction, hx0, ite_false] using correct x hxS)
      have hsub : B ⊆ S := fun x hx => (Finset.mem_filter.mp hx).1
      have hsum := Finset.card_sdiff_add_card_eq_card hsub
      change S.card ≤ capacity eggs drops + capacity (eggs + 1) drops
      omega

/-- The hidden points for which a query leaves the egg intact. -/
def upperBox {d : ℕ} {N : Fin d → ℕ} (q : Query N) : Finset (Point N) := by
  classical
  exact Finset.univ.filter (fun x : Point N => ∀ (i : Fin d), (q i).val ≤ (x i).val)

private theorem mem_upperBox {d : ℕ} {N : Fin d → ℕ} (q : Query N) (x : Point N) :
    x ∈ upperBox q ↔ ∀ (i : Fin d), (q i).val ≤ (x i).val := by
  classical
  simp [upperBox]

private def upperBoxEquiv {d : ℕ} {N : Fin d → ℕ} (q : Query N) :
    {x : Point N // x ∈ upperBox q} ≃ Point (fun i : Fin d => N i - (q i).val) where
  toFun x i := ⟨(x.val i).val - (q i).val, by
    have hlo := ((mem_upperBox q x.val).mp x.property) i
    have hhi := (x.val i).isLt
    change (x.val i).val - (q i).val < N i - (q i).val
    omega⟩
  invFun y := ⟨fun i => ⟨(q i).val + (y i).val, by
    have hy : (y i).val < N i - (q i).val := (y i).isLt
    omega⟩, by
    apply (mem_upperBox q _).mpr; intro i; dsimp; omega⟩
  left_inv x := by
    apply Subtype.ext; funext i; apply Fin.ext
    have hlo := ((mem_upperBox q x.val).mp x.property) i; dsimp; omega
  right_inv y := by funext i; apply Fin.ext; dsimp; omega

/-- Each coordinate of an intact point ranges over a terminal interval. -/
theorem upperBox_card {d : ℕ} {N : Fin d → ℕ} (q : Query N) :
    (upperBox q).card = ∏ i : Fin d, (N i - (q i).val) := by
  classical
  calc
    (upperBox q).card = Fintype.card {x : Point N // x ∈ upperBox q} :=
      (Fintype.card_coe (upperBox q)).symm
    _ = Fintype.card (Point (fun i : Fin d => N i - (q i).val)) :=
      Fintype.card_congr (upperBoxEquiv q)
    _ = _ := by simp [Point, Fintype.card_pi]

/-- The broken and intact child capacities impose opposite bounds on the same volume. -/
theorem first_query {d : ℕ} {N : Fin d → ℕ} {eggs drops : ℕ}
    (q : Query N) (broken : EggStrategy N eggs drops)
    (intact : EggStrategy N (eggs + 1) drops)
    (correct : Correct (EggStrategy.drop q broken intact)) :
    (∏ i : Fin d, N i) - capacity eggs drops ≤ (∏ i : Fin d, (N i - (q i).val)) ∧
      (∏ i : Fin d, (N i - (q i).val)) ≤ capacity (eggs + 1) drops := by
  classical
  have hb := leaf_bound broken (upperBox q)ᶜ (by
    intro x hx
    have hp : ¬ ∀ (i : Fin d), (q i).val ≤ (x i).val := by
      simpa only [Finset.mem_compl, mem_upperBox] using hx
    have hz : dropOutcome q x = 0 := by simp [dropOutcome, hp]
    simpa only [prediction, hz, ite_true] using correct x)
  have hi := leaf_bound intact (upperBox q) (by
    intro x hx
    have hp := (mem_upperBox q x).mp hx
    have hz : ¬ dropOutcome q x = 0 := by simp [dropOutcome, hp]
    simpa only [prediction, hz, ite_false] using correct x)
  have htotal : Fintype.card (Point N) = ∏ i : Fin d, N i := by
    simp [Point, Fintype.card_pi]
  rw [Finset.card_compl, htotal, upperBox_card] at hb
  rw [upperBox_card] at hi
  exact ⟨by omega, hi⟩

/-- A large product of bounded lengths needs at least two full sides.
No prime larger than a side can divide this positive volume. -/
theorem large_box {d n : ℕ} (hd : 0 < d) (f : Fin d → ℕ)
    (bound : ∀ i, f i ≤ n)
    (large : n * (n - 1) ^ (d - 1) < ∏ i, f i) :
    n ^ 2 ∣ (∏ i, f i) ∧
      ∀ p : ℕ, p.Prime → n < p → ¬ p ∣ (∏ i, f i) := by
  classical
  have second (i : Fin d) :
      ∃ j ∈ Finset.univ.erase i, f j = n := by
    by_contra h
    have hle : ∀ j ∈ Finset.univ.erase i, f j ≤ n - 1 := by
      intro j hj
      have hne : f j ≠ n := fun he => h ⟨j, hj, he⟩
      have := bound j
      omega
    apply (not_le_of_gt large)
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
    apply Nat.mul_le_mul (bound i)
    calc
      (∏ j ∈ Finset.univ.erase i, f j) ≤
          ∏ _j ∈ Finset.univ.erase i, (n - 1) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) hle
      _ = (n - 1) ^ (d - 1) := by simp [Finset.card_erase_of_mem]
  constructor
  · obtain ⟨i, _, hi⟩ := second ⟨0, hd⟩
    obtain ⟨j, hj, he⟩ := second i
    rw [pow_two, ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ f hj, hi, he, ← Nat.mul_assoc]
    exact dvd_mul_right _ _
  · intro p hp hn
    apply hp.prime.not_dvd_finsetProd
    intro i hi hdiv
    have hpos : 0 < f i := by
      by_contra! h
      have zero := Finset.prod_eq_zero hi (Nat.eq_zero_of_le_zero h) (f := f)
      rw [zero] at large
      omega
    exact (not_le_of_gt hn) ((Nat.le_of_dvd hpos hdiv).trans (bound i))

private theorem no_five_factors (f : Fin 5 → ℕ) (bound : ∀ i, f i ≤ 6)
    (low : 3979 ≤ ∏ i, f i) (high : (∏ i, f i) ≤ 4017) : False := by
  have big : 6 * (6 - 1) ^ (5 - 1) < ∏ i, f i :=
    lt_of_lt_of_le (by decide : 6 * (6 - 1) ^ (5 - 1) < 3979) low
  obtain ⟨square, smooth⟩ := large_box (by decide) f bound big
  have mult : 36 ∣ ∏ i, f i := square
  obtain ⟨a, ha⟩ := mult
  have unique : (∏ i, f i) = 3996 := by omega
  apply smooth 37 (by decide) (by decide)
  rw [unique]
  exact ⟨108, by decide⟩

/-- Nine eggs require at least fourteen queries on the five-dimensional cube of side six. -/
theorem cube_six_depth (drops : ℕ)
    (strategy : EggStrategy (fun (_ : Fin 5) => 6) 9 drops)
    (correct : ∀ hidden, prediction strategy hidden = hidden) : 14 ≤ drops := by
  classical
  by_contra hn
  have ht : drops ≤ 13 := by omega
  cases strategy with
  | stop guess =>
      have heq := congrFun
        ((correct (fun (_ : Fin 5) => (0 : Fin 6))).symm.trans
          (correct (fun (_ : Fin 5) => (1 : Fin 6)))) (0 : Fin 5)
      exact (by decide : (0 : Fin 6) ≠ (1 : Fin 6)) heq
  | drop q broken intact =>
      have bounds := first_query (eggs := 8) q broken intact correct
      have hsmall := Nat.le_of_succ_le_succ (show _ ≤ Nat.succ 12 from ht)
      have hb := capacity_mono 8 hsmall
      have hi := capacity_mono 9 hsmall
      have hcap : capacity 8 12 = 3797 ∧ capacity 9 12 = 4017 := by decide
      rw [hcap.1] at hb
      rw [hcap.2] at hi
      have htotal : (∏ i : Fin 5, (6 : ℕ)) = 7776 := by decide
      rw [htotal] at bounds
      have interval : 3979 ≤ (∏ i : Fin 5, (6 - (q i).val)) ∧
          (∏ i : Fin 5, (6 - (q i).val)) ≤ 4017 := by
        refine ⟨?_, bounds.2.trans hi⟩
        omega
      exact no_five_factors (fun i => 6 - (q i).val)
        (fun i => Nat.sub_le _ _) interval.1 interval.2

end FirstQuery
end D5.S3.Observer.Budget.CaoChenMillerEggDropRefutation
