/- GID: D5/S3/ConceptDynamics/CausalMoments/FiniteForbiddenMatchingCoupling
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/CausalMoments/FiniteForbiddenMatchingCoupling
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite couplings attain all diagonal minima and yield Boolean response tables. -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Marginal-preserving finite transport and consistent Boolean response tables. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling

open scoped BigOperators

variable {I K : Type*} [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A nonnegative matrix with the prescribed row and column sums. -/
structure IsCoupling (p q : I → K) (π : I → I → K) : Prop where
  nonneg : ∀ j k, 0 ≤ π j k
  row : ∀ j, ∑ k, π j k = p j
  col : ∀ k, ∑ j, π j k = q k

omit [IsStrictOrderedRing K] in
private theorem off_block_total [DecidableEq I] {p q : I → K} {π : I → I → K}
    (hπ : IsCoupling p q π) (hp : ∑ j, p j = 1) (i : I) :
    (∑ j, ∑ k, if j ≠ i ∧ k ≠ i then π j k else 0) =
      1 - p i - q i + π i i := by
  classical
  have split_cell (j k : I) :
      (if j ≠ i ∧ k ≠ i then π j k else 0) =
        π j k - (if j = i then π i k else 0) -
          (if k = i then π j i else 0) +
          (if j = i then if k = i then π i i else 0 else 0) := by
    by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]
  simp_rw [split_cell, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp [hπ.row, hπ.col, hp]

/-- The forced diagonal mass is a lower bound for every coupling. -/
theorem diagonal_lower_bound {p q : I → K} {π : I → I → K}
    (hπ : IsCoupling p q π) (hp : ∑ j, p j = 1) (i : I) :
    max 0 (p i + q i - 1) ≤ π i i := by
  classical
  have h : 0 ≤ ∑ j, ∑ k, if j ≠ i ∧ k ≠ i then π j k else 0 := by
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      by split_ifs <;> simp_all only [hπ.nonneg, le_refl]
  rw [off_block_total hπ hp i] at h
  exact max_le (hπ.nonneg i i) (by linarith)

private theorem transfer {p q : I → K} {π w : I → I → K}
    (hπ : IsCoupling p q π) (i : I) (d : K)
    (hw : ∀ j k, 0 ≤ w j k ∧ w j k ≤ π j k)
    (hwi : ∀ k, w i k = 0) (hwi' : ∀ j, w j i = 0)
    (hwtotal : ∑ j, ∑ k, w j k = d) (hd : d ≤ π i i) :
    ∃ ρ, IsCoupling p q ρ ∧ ρ i i = π i i - d ∧
      ∀ j, j ≠ i → ρ j j ≤ π j j := by
  classical
  let ρ : I → I → K := fun j k => π j k - w j k +
    (if j = i then ∑ l, w l k else 0) +
    (if k = i then ∑ l, w j l else 0) -
    (if j = i then if k = i then d else 0 else 0)
  have nonneg : ∀ j k, 0 ≤ ρ j k := by
    intro j k
    have hr : 0 ≤ ∑ l, w j l := Finset.sum_nonneg fun l _ => (hw j l).1
    have hc : 0 ≤ ∑ l, w l k := Finset.sum_nonneg fun l _ => (hw l k).1
    by_cases hj : j = i <;> by_cases hk : k = i
    · subst j; subst k
      simpa [ρ, hwi, hwi'] using sub_nonneg.mpr hd
    · subst j
      simpa [ρ, hk, hwi] using add_nonneg (hπ.nonneg i k) hc
    · subst k
      simpa [ρ, hj, hwi'] using add_nonneg (hπ.nonneg j i) hr
    · simpa [ρ, hj, hk] using sub_nonneg.mpr (hw j k).2
  have row : ∀ j, ∑ k, ρ j k = p j := by
    intro j
    have ht : (∑ k, ∑ l, w l k) = d := by rw [Finset.sum_comm]; exact hwtotal
    by_cases hj : j = i
    · subst j
      simp [ρ, hwi, Finset.sum_add_distrib, Finset.sum_sub_distrib, hπ.row, ht]
    · simp [ρ, hj, Finset.sum_add_distrib, Finset.sum_sub_distrib, hπ.row]
  have col : ∀ k, ∑ j, ρ j k = q k := by
    intro k
    by_cases hk : k = i
    · subst k
      simp [ρ, hwi', Finset.sum_add_distrib, Finset.sum_sub_distrib, hπ.col, hwtotal]
    · simp [ρ, hk, Finset.sum_add_distrib, Finset.sum_sub_distrib, hπ.col]
  refine ⟨ρ, ⟨nonneg, row, col⟩, ?_, ?_⟩
  · simp [ρ, hwi, hwi']
  · intro j hj
    simpa [ρ, hj] using sub_le_self (π j j) (hw j j).1

/-- Repair one diagonal while preserving both marginals and never increasing
any other diagonal. The proportional transfer also covers a zero off-block. -/
theorem repair_diagonal {p q : I → K} {π : I → I → K}
    (hπ : IsCoupling p q π) (hp : ∑ j, p j = 1) (i : I) :
    ∃ ρ, IsCoupling p q ρ ∧ ρ i i = max 0 (p i + q i - 1) ∧
      ∀ j, j ≠ i → ρ j j ≤ π j j := by
  classical
  let m : I → I → K := fun j k => if j ≠ i ∧ k ≠ i then π j k else 0
  let T : K := ∑ j, ∑ k, m j k
  let d : K := π i i - max 0 (p i + q i - 1)
  have hm : ∀ j k, 0 ≤ m j k := by
    intro j k
    dsimp [m]
    split_ifs
    · exact hπ.nonneg j k
    · exact le_rfl
  have hT : T = 1 - p i - q i + π i i := off_block_total hπ hp i
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hm j k
  have hd0 : 0 ≤ d := sub_nonneg.mpr (diagonal_lower_bound hπ hp i)
  have hdπ : d ≤ π i i := sub_le_self _ (le_max_left _ _)
  have hdT : d ≤ T := by
    have h := le_max_right (0 : K) (p i + q i - 1)
    dsimp [d]; linarith
  have hratio : 0 ≤ d / T ∧ d / T ≤ 1 := by
    refine ⟨div_nonneg hd0 hT0, ?_⟩
    by_cases hzero : T = 0
    · simp [hzero]
    · exact (div_le_one (lt_of_le_of_ne hT0 (Ne.symm hzero))).mpr hdT
  let w : I → I → K := fun j k => m j k * (d / T)
  have hw : ∀ j k, 0 ≤ w j k ∧ w j k ≤ π j k := by
    intro j k
    refine ⟨mul_nonneg (hm j k) hratio.1, ?_⟩
    calc
      w j k ≤ m j k := mul_le_of_le_one_right (hm j k) hratio.2
      _ ≤ π j k := by
        dsimp [m]
        split_ifs
        · exact le_rfl
        · exact hπ.nonneg j k
  have hwi : ∀ k, w i k = 0 := by intro k; simp [w, m]
  have hwi' : ∀ j, w j i = 0 := by intro j; simp [w, m]
  have hwt : (∑ j, ∑ k, w j k) = d := by
    simp only [w, ← Finset.sum_mul]
    change T * (d / T) = d
    by_cases hzero : T = 0
    · have hz : d = 0 := le_antisymm (hzero ▸ hdT) hd0
      simp [hz]
    · exact mul_div_cancel₀ d hzero
  obtain ⟨ρ, hρ, hii, hother⟩ := transfer hπ i d hw hwi hwi' hwt hdπ
  refine ⟨ρ, hρ, ?_, hother⟩
  rw [hii]; dsimp [d]; ring

/-- All diagonal lower bounds are attained by one coupling, over any ordered
field. Finite induction retains previously repaired diagonal cells. -/
theorem exists_minimal_diagonal (p q : I → K)
    (hp0 : ∀ j, 0 ≤ p j) (hq0 : ∀ j, 0 ≤ q j)
    (hp : ∑ j, p j = 1) (hq : ∑ k, q k = 1) :
    ∃ π, IsCoupling p q π ∧ ∀ i, π i i = max 0 (p i + q i - 1) := by
  classical
  have step (s : Finset I) :
      ∃ π, IsCoupling p q π ∧ ∀ i ∈ s, π i i = max 0 (p i + q i - 1) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun j k => p j * q k, ⟨fun j k => mul_nonneg (hp0 j) (hq0 k), ?_, ?_⟩,
        by simp⟩
      · intro j; rw [← Finset.mul_sum, hq, mul_one]
      · intro k; rw [← Finset.sum_mul, hp, one_mul]
    | @insert i s hi ih =>
      obtain ⟨π, hπ, hs⟩ := ih
      obtain ⟨ρ, hρ, hii, hother⟩ := repair_diagonal hπ hp i
      refine ⟨ρ, hρ, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hii
      · have hji : j ≠ i := by intro h; subst j; exact hi hj
        exact le_antisymm ((hother j hji).trans_eq (hs j hj))
          (diagonal_lower_bound hρ hp j)
  obtain ⟨π, hπ, hall⟩ := step Finset.univ
  exact ⟨π, hπ, fun i => hall i (Finset.mem_univ i)⟩

/-- A perfect matching can be forbidden exactly when each paired supply and
demand have sum at most one. Columns are transported along the bijection. -/
theorem zero_forbidden_matching_iff (p q : I → K)
    (hp0 : ∀ j, 0 ≤ p j) (hq0 : ∀ j, 0 ≤ q j)
    (hp : ∑ j, p j = 1) (hq : ∑ k, q k = 1) (e : I ≃ I) :
    (∃ π, IsCoupling p q π ∧ ∀ i, π i (e i) = 0) ↔
      ∀ i, p i + q (e i) ≤ 1 := by
  constructor
  · rintro ⟨π, hπ, hz⟩ i
    let θ : I → I → K := fun j k => π j (e k)
    have hθ : IsCoupling p (fun k => q (e k)) θ := by
      refine ⟨fun j k => hπ.nonneg j (e k), ?_, fun k => hπ.col (e k)⟩
      intro j
      exact (e.sum_comp (π j)).trans (hπ.row j)
    have h := diagonal_lower_bound hθ hp i
    have hz' : θ i i = 0 := hz i
    rw [hz'] at h
    have := (le_max_right (0 : K) (p i + q (e i) - 1)).trans h
    linarith
  · intro h
    have hq' : (∑ k, q (e k)) = 1 := (e.sum_comp q).trans hq
    obtain ⟨θ, hθ, hd⟩ := exists_minimal_diagonal p (fun k => q (e k)) hp0
      (fun k => hq0 (e k)) hp hq'
    refine ⟨fun j k => θ j (e.symm k), ?_, ?_⟩
    · refine ⟨fun j k => hθ.nonneg j (e.symm k), ?_, ?_⟩
      · intro j; exact (e.symm.sum_comp (θ j)).trans (hθ.row j)
      · intro k; simpa using hθ.col (e.symm k)
    · intro i
      simp only [e.symm_apply_apply]
      rw [hd, max_eq_left (by linarith [h i])]

/-- The forbidden column has the same Bob value and opposite Alice value. -/
def flipAlice : (Bool × Bool) ≃ (Bool × Bool) where
  toFun x := (x.1, !x.2)
  invFun x := (x.1, !x.2)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

/-- A single Alice table, used for both values of Charlie's source label. -/
def aliceResponse (x y : Bool × Bool) (b : Bool) : Bool :=
  if b = x.1 then x.2 else y.2

/-- Bob selects the potential output indexed by Charlie's independent label. -/
def bobResponse (x y : Bool × Bool) (c : Bool) : Bool :=
  if c then y.1 else x.1

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem supported_readout {π : (Bool × Bool) → (Bool × Bool) → K}
    (hz : ∀ x, π x (flipAlice x) = 0) (x y : Bool × Bool) (hs : π x y ≠ 0)
    (c : Bool) :
    (bobResponse x y c, aliceResponse x y (bobResponse x y c)) = if c then y else x := by
  have same : y.1 = x.1 → y.2 = x.2 := by
    intro hb
    by_contra ha
    have hy : y = flipAlice x := by
      rcases x with ⟨xb, xa⟩
      rcases y with ⟨yb, ya⟩
      cases xa <;> cases ya <;> simp_all [flipAlice]
    exact hs (hy ▸ hz x)
  cases c
  · simp [bobResponse, aliceResponse]
  · by_cases hb : y.1 = x.1
    · have hxy : x = y := Prod.ext hb.symm (same hb).symm
      subst y
      simp [bobResponse, aliceResponse]
    · simp [bobResponse, aliceResponse, hb]

omit [IsStrictOrderedRing K] in
private theorem readout_marginal {q₀ q₁ : (Bool × Bool) → K}
    {π : (Bool × Bool) → (Bool × Bool) → K}
    (hπ : IsCoupling q₀ q₁ π) (hz : ∀ x, π x (flipAlice x) = 0)
    (c : Bool) (z : Bool × Bool) :
    (∑ x, ∑ y, if (bobResponse x y c,
      aliceResponse x y (bobResponse x y c)) = z then π x y else 0) =
      if c then q₁ z else q₀ z := by
  have cell (x y : Bool × Bool) :
      (if (bobResponse x y c, aliceResponse x y (bobResponse x y c)) = z
        then π x y else 0) = (if (if c then y else x) = z then π x y else 0) := by
    by_cases hs : π x y = 0
    · simp [hs]
    · rw [supported_readout hz x y hs c]
  simp_rw [cell]
  cases c
  · rw [Finset.sum_comm]
    simp [hπ.row]
  · simp [hπ.col]

/-- Four-outcome coupling gives one Alice table and two Bob potentials.
The left source is the pair of potentials; its product with an arbitrary
independent Charlie label reproduces both conditional laws and the joint law. -/
theorem boolean_uc_model (q₀ q₁ : (Bool × Bool) → K) (r : Bool → K)
    (h₀ : ∀ x, 0 ≤ q₀ x) (h₁ : ∀ y, 0 ≤ q₁ y) (hr : ∀ c, 0 ≤ r c)
    (t₀ : ∑ x, q₀ x = 1) (t₁ : ∑ y, q₁ y = 1) (tr : ∑ c, r c = 1)
    (capacity : ∀ x, q₀ x + q₁ (x.1, !x.2) ≤ 1) :
    ∃ π : (Bool × Bool) → (Bool × Bool) → K,
      IsCoupling q₀ q₁ π ∧
      (∀ x y c, 0 ≤ π x y * r c) ∧
      (∑ x, ∑ y, ∑ c, π x y * r c) = 1 ∧
      (∀ x y, π x y ≠ 0 → ∀ c,
        (bobResponse x y c, aliceResponse x y (bobResponse x y c)) =
          if c then y else x) ∧
      (∀ c z, (∑ x, ∑ y, if (bobResponse x y c,
        aliceResponse x y (bobResponse x y c)) = z then π x y else 0) =
          if c then q₁ z else q₀ z) ∧
      (∀ a b c, (∑ x, ∑ y, if bobResponse x y c = b ∧ aliceResponse x y b = a
        then π x y * r c else 0) = r c * (if c then q₁ (b, a) else q₀ (b, a))) := by
  obtain ⟨π, hπ, hz⟩ := (zero_forbidden_matching_iff q₀ q₁ h₀ h₁ t₀ t₁ flipAlice).mpr capacity
  refine ⟨π, hπ, fun x y c => mul_nonneg (hπ.nonneg x y) (hr c), ?_,
    fun x y hs c => supported_readout hz x y hs c, readout_marginal hπ hz, ?_⟩
  · simp_rw [← Finset.mul_sum, tr, mul_one, hπ.row]
    exact t₀
  · intro a b c
    have event (x y : Bool × Bool) :
        (bobResponse x y c = b ∧ aliceResponse x y b = a) ↔
          (bobResponse x y c, aliceResponse x y (bobResponse x y c)) = (b, a) := by
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨hb, ha⟩; exact ⟨hb, hb.symm ▸ ha⟩
      · rintro ⟨hb, ha⟩; exact ⟨hb, hb ▸ ha⟩
    have cell (x y : Bool × Bool) :
        (if bobResponse x y c = b ∧ aliceResponse x y b = a then π x y * r c else 0) =
          (if (bobResponse x y c, aliceResponse x y (bobResponse x y c)) = (b, a)
            then π x y else 0) * r c := by
      by_cases he : bobResponse x y c = b ∧ aliceResponse x y b = a
      · simp [he]
      · simp [he, mt (event x y).mpr he]
    simp_rw [cell, ← Finset.sum_mul]
    rw [readout_marginal hπ hz, mul_comm]

#print axioms boolean_uc_model

#print axioms diagonal_lower_bound
#print axioms repair_diagonal
#print axioms exists_minimal_diagonal
#print axioms zero_forbidden_matching_iff

end D5.S3.ConceptDynamics.CausalMoments.FiniteForbiddenMatchingCoupling
