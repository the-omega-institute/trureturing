/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddPeriodThresholdWitness
   generality: I
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Affine score thresholds have bounded integer witnesses. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodScoreWitness

/-! Bounded witnesses for the grouped grid and real score thresholds. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod

open Matrix Finset Set
open scoped Matrix Nat BigOperators

open private floored_real_threshold_iff_scaled from D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodScoreWitness
namespace SmallIntegerSolutionExact

private theorem small_nonnegative_integer_solution {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (C : ℕ)
    (entry : ∀ i j, |A i j| ≤ (C : ℤ)) (rhs : ∀ i, |b i| ≤ (C : ℤ))
    (feasible : ∃ x : n → ℕ, ∀ i, ∑ j, A i j * (x j : ℤ) = b i) :
    ∃ x : n → ℕ, (∀ i, ∑ j, A i j * (x j : ℤ) = b i) ∧
      ∀ j, x j ≤ (2 * ((Fintype.card n + 1) * C) + 1) ^ Fintype.card m := by
  classical
  let solves (x : n → ℕ) := ∀ i, ∑ j, A i j * (x j : ℤ) = b i
  let P (T : ℕ) := ∃ x : n → ℕ, solves x ∧ (∑ j, x j) = T
  have existsP : ∃ T, P T := by
    obtain ⟨x, hx⟩ := feasible
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, minimum⟩ := Nat.find_spec existsP
  have least (y : n → ℕ) (hy : solves y) : (∑ j, x j) ≤ ∑ j, y j := by
    rw [minimum]
    exact Nat.find_min' existsP ⟨y, hy, rfl⟩
  refine ⟨x, hx, fun j => ?_⟩
  let d := x j
  by_cases positive : 0 < d
  · let w (t : Fin d) (u : n) := t.val * x u / d
    let read (t : Fin d) (i : m) : ℤ := ∑ u, A i u * (w t u : ℤ)
    have monotone_w {s t : Fin d} (hst : s.val ≤ t.val) (u : n) : w s u ≤ w t u :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ hst)
    have w_le (t : Fin d) (u : n) : w t u ≤ x u :=
      calc
        w t u ≤ d * x u / d := Nat.div_le_div_right (Nat.mul_le_mul_right _ t.isLt.le)
        _ = x u := Nat.mul_div_cancel_left _ positive
    have at_j (t : Fin d) : w t j = t.val := Nat.mul_div_cancel _ positive
    have separate {s t : Fin d} (hlt : s.val < t.val) (equal : read s = read t) : False := by
      let remove (u : n) := w t u - w s u
      let y (u : n) := x u - remove u
      have remove_le (u : n) : remove u ≤ x u :=
        (Nat.sub_le _ _).trans (w_le t u)
      have cast_remove (u : n) : (remove u : ℤ) = (w t u : ℤ) - (w s u : ℤ) :=
        Int.ofNat_sub (monotone_w hlt.le u)
      have cast_y (u : n) : (y u : ℤ) = (x u : ℤ) - (remove u : ℤ) :=
        Int.ofNat_sub (remove_le u)
      have ysol : solves y := by
        intro i
        have same : read s i = read t i := congrFun equal i
        simp only [cast_y, cast_remove, mul_sub, sum_sub_distrib]
        change (∑ u, A i u * (x u : ℤ)) - (read t i - read s i) = b i
        rw [hx i, same, sub_self, sub_zero]
      have smaller : (∑ u, y u) < ∑ u, x u := by
        apply sum_lt_sum (fun u _ => Nat.sub_le _ _)
        refine ⟨j, mem_univ j, ?_⟩
        have upper := remove_le j
        have lower : 0 < remove j := by dsimp only [remove]; rw [at_j, at_j]; omega
        change x j - remove j < x j
        omega
      exact smaller.not_ge (least y ysol)
    have injRead : Function.Injective read := by
      intro s t eq
      rcases lt_trichotomy s.val t.val with h | h | h
      · exact (separate h eq).elim
      · exact Fin.ext h
      · exact (separate h eq.symm).elim
    let L := (Fintype.card n + 1) * C
    have box (t : Fin d) (i : m) : |read t i| ≤ (L : ℤ) := by
      let rem (u : n) := t.val * x u % d
      have split (u : n) :
          (d : ℤ) * (w t u : ℤ) + (rem u : ℤ) = (t.val : ℤ) * (x u : ℤ) := by
        exact_mod_cast (Nat.add_comm _ _).trans (Nat.mod_add_div (t.val * x u) d)
      have rem_le (u : n) : (rem u : ℤ) ≤ (d : ℤ) :=
        Nat.cast_le.mpr (Nat.mod_lt _ positive).le
      have t_le : (t.val : ℤ) ≤ (d : ℤ) := Nat.cast_le.mpr t.isLt.le
      have scaled : (d : ℤ) * read t i =
          (t.val : ℤ) * b i - ∑ u, A i u * (rem u : ℤ) := by
        rw [← hx i]
        simp only [read, Finset.mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        linarith only [congrArg (fun z : ℤ => A i u * z) (split u)]
      have bound :
          |(d : ℤ) * read t i| ≤ (d : ℤ) * (L : ℤ) := by
        rw [scaled]
        calc
          _ ≤ |(t.val : ℤ) * b i| + |∑ u, A i u * (rem u : ℤ)| := abs_sub _ _
          _ ≤ (d : ℤ) * (C : ℤ) + ∑ _ : n, (d : ℤ) * (C : ℤ) := by
            apply add_le_add
            · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (t.val : ℤ))]
              exact mul_le_mul t_le (rhs i) (abs_nonneg _) (by positivity)
            · apply (abs_sum_le_sum_abs _ _).trans
              apply sum_le_sum
              intro u _
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (rem u : ℤ)), mul_comm]
              exact mul_le_mul (rem_le u) (entry i u) (abs_nonneg _) (by positivity)
          _ = _ := by simp [L]; ring
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (d : ℤ))] at bound
      exact le_of_mul_le_mul_left bound (by exact_mod_cast positive)
    let encode (t : Fin d) (i : m) : Fin (2 * L + 1) :=
      ⟨(read t i + (L : ℤ)).toNat, by
        obtain ⟨lo, hi⟩ := abs_le.mp (box t i)
        omega⟩
    have injective : Function.Injective encode := by
      intro s t eq
      apply injRead
      funext i
      have same := congrArg Fin.val (congrFun eq i)
      change (read s i + (L : ℤ)).toNat = (read t i + (L : ℤ)).toNat at same
      have hs := (abs_le.mp (box s i)).1
      have ht := (abs_le.mp (box t i)).1
      omega
    simpa [L, d] using Fintype.card_le_of_injective encode injective
  · have zero : x j = 0 := Nat.eq_zero_of_not_pos positive
    simp [zero]



private def score_matrix {I R : Type*} [DecidableEq I] [DecidableEq R]
    (boxSlope : I → ℕ) (scoreSlope : ℤ) (coeff : R → I → ℤ) :
    Matrix (I ⊕ R) (Option (I ⊕ (I ⊕ R))) ℤ
  | .inl i, none => -(boxSlope i : ℤ)
  | .inl i, some (.inl j) => if j = i then 1 else 0
  | .inl i, some (.inr (.inl j)) => if j = i then 1 else 0
  | .inl _, some (.inr (.inr _)) => 0
  | .inr _, none => -scoreSlope
  | .inr s, some (.inl j) => coeff s j
  | .inr _, some (.inr (.inl _)) => 0
  | .inr s, some (.inr (.inr j)) => if j = s then -1 else 0

private theorem small_parameter_for_box_and_scores
    {I R : Type*} [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R]
    (boxSlope boxOffset : I → ℕ) (scoreSlope : ℤ) (scoreOffset : R → ℤ) (coeff : R → I → ℤ)
    (C : ℕ) (hC : 1 ≤ C) (hbs : ∀ i, boxSlope i ≤ C) (hbo : ∀ i, boxOffset i ≤ C)
    (hss : |scoreSlope| ≤ (C : ℤ)) (hso : ∀ r, |scoreOffset r| ≤ (C : ℤ))
    (hc : ∀ r i, |coeff r i| ≤ (C : ℤ))
    (feasible : ∃ h : ℕ, ∃ x : I → ℕ, (∀ i, x i ≤ boxSlope i * h + boxOffset i) ∧
      ∀ r, scoreSlope * (h : ℤ) + scoreOffset r ≤ ∑ i, coeff r i * (x i : ℤ)) :
    ∃ h ≤ (2 * ((Fintype.card (Option (I ⊕ (I ⊕ R))) + 1) * C) + 1) ^
        Fintype.card (I ⊕ R),
      ∃ x : I → ℕ, (∀ i, x i ≤ boxSlope i * h + boxOffset i) ∧
        ∀ r, scoreSlope * (h : ℤ) + scoreOffset r ≤ ∑ i, coeff r i * (x i : ℤ) := by
  let A := score_matrix boxSlope scoreSlope coeff
  let b : I ⊕ R → ℤ := Sum.elim (fun i => boxOffset i) scoreOffset
  have box_eq (v : Option (I ⊕ (I ⊕ R)) → ℕ) (i : I) :
      (∑ j, A (.inl i) j * (v j : ℤ)) =
        -(boxSlope i : ℤ) * v none + v (some (.inl i)) + v (some (.inr (.inl i))) := by
    simp [A, score_matrix, Fintype.sum_option, Fintype.sum_sum_type,
      ite_mul, Finset.sum_ite_eq', add_assoc]
  have score_eq (v : Option (I ⊕ (I ⊕ R)) → ℕ) (r : R) :
      (∑ j, A (.inr r) j * (v j : ℤ)) =
        -scoreSlope * v none + (∑ i, coeff r i * (v (some (.inl i)) : ℤ)) -
          v (some (.inr (.inr r))) := by
    simp [A, score_matrix, Fintype.sum_option, Fintype.sum_sum_type,
      ite_mul, Finset.sum_ite_eq', sub_eq_add_neg, add_assoc]
  have entry (i : I ⊕ R) (j : Option (I ⊕ (I ⊕ R))) : |A i j| ≤ (C : ℤ) := by
    have one : (1 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
    have zero : (0 : ℤ) ≤ (C : ℤ) := by positivity
    rcases i with i | r <;> rcases j with _ | (j | j | s) <;>
      simp only [A, score_matrix, abs_neg, Nat.abs_cast]
    · exact_mod_cast hbs i
    · split <;> simp_all
    · split <;> simp_all
    · exact zero
    · exact hss
    · exact hc _ _
    · exact zero
    · split <;> simp_all
  have rhs (i : I ⊕ R) : |b i| ≤ (C : ℤ) := by
    cases i with
    | inl j => simpa [b] using (show (boxOffset j : ℤ) ≤ (C : ℤ) by exact_mod_cast hbo j)
    | inr r => exact hso r
  have system : ∃ v : Option (I ⊕ (I ⊕ R)) → ℕ,
      ∀ i, ∑ j, A i j * (v j : ℤ) = b i := by
    obtain ⟨h, x, box, score⟩ := feasible
    let rowSlack (r : R) := (∑ j, coeff r j * (x j : ℤ)) - (scoreSlope * h + scoreOffset r)
    let v : Option (I ⊕ (I ⊕ R)) → ℕ
      | none => h
      | some (.inl j) => x j
      | some (.inr (.inl i)) => boxSlope i * h + boxOffset i - x i
      | some (.inr (.inr r)) => (rowSlack r).toNat
    refine ⟨v, fun i => ?_⟩
    cases i with
    | inl j =>
      rw [box_eq]
      change -(boxSlope j : ℤ) * (h : ℤ) + (x j : ℤ) +
        ((boxSlope j * h + boxOffset j - x j : ℕ) : ℤ) = (boxOffset j : ℤ)
      rw [Int.ofNat_sub (box j)]
      push_cast
      ring
    | inr r =>
      rw [score_eq]
      change -scoreSlope * (h : ℤ) + (∑ j, coeff r j * (x j : ℤ)) -
        ((rowSlack r).toNat : ℤ) = scoreOffset r
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (score r))]
      ring
  obtain ⟨v, hv, bound⟩ := small_nonnegative_integer_solution A b C entry rhs system
  refine ⟨v none, bound none, fun j => v (some (.inl j)), ?_, ?_⟩
  · intro j
    have eq := (box_eq v j).symm.trans (hv (.inl j))
    change _ = (boxOffset j : ℤ) at eq
    have nonneg : (0 : ℤ) ≤ (v (some (.inr (.inl j))) : ℤ) := by positivity
    have upper : (v (some (.inl j)) : ℤ) ≤ (boxSlope j : ℤ) * (v none : ℤ) + boxOffset j := by
      linarith
    exact_mod_cast upper
  · intro r
    have eq := (score_eq v r).symm.trans (hv (.inr r))
    change _ = scoreOffset r at eq
    have nonneg : (0 : ℤ) ≤ (v (some (.inr (.inr r))) : ℤ) := by positivity
    linarith



open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill

private def groupSign {k : ℕ} {M : Finset (Finset (Fin k))}
    (S : ↥M) (g : ↥(groups M)) : ℤ := if S.val ∈ g.val then 1 else -1

private def groupSize {k : ℕ} {M : Finset (Finset (Fin k))} (g : ↥(groups M)) : ℕ :=
  (axesAt M g.val).card

private def oddOffset {k : ℕ} {M : Finset (Finset (Fin k))} (S : ↥M) : ℤ :=
  ∑ g : ↥(groups M), groupSign S g * (groupSize g : ℤ)

private theorem grid_iff_count_labels {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (n : ℕ) (z : ℤ) :
    achieves (groupedBest M (2 * n + 1) rows) z ↔
      ∃ x : ↥(groups M) → ℕ, (∀ g, x g ≤ groupSize g * n) ∧
        ∀ S : ↥M, z ≤ oddOffset S + ∑ g, (2 * groupSign S g) * (x g : ℤ) := by
  let r := 2 * n + 1
  have odd : r % 2 = 1 := by dsimp [r]; omega
  have low_eq (g : ↥(groups M)) : low M r g.val = (groupSize g : ℤ) := by
    simp [low, odd, groupSize]
  have high_eq (g : ↥(groups M)) : high M r g.val =
      (groupSize g : ℤ) + 2 * ((groupSize g * n : ℕ) : ℤ) := by
    simp [high, r, groupSize]
    ring
  have row_eq (x : ↥(groups M) → ℕ) (S : ↥M) :
      (∑ g, groupSign S g * ((groupSize g : ℤ) + 2 * (x g : ℤ))) =
        oddOffset S + ∑ g, (2 * groupSign S g) * (x g : ℤ) := by
    rw [oddOffset, ← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    ring
  change achieves (groupedBest M r rows) z ↔ _
  rw [groupedBest_correct M r rows complete]
  constructor
  · rintro ⟨y, box, score⟩
    let x (g : ↥(groups M)) := ((y g.val - low M r g.val) / 2).toNat
    have eq (g : ↥(groups M)) : y g.val = (groupSize g : ℤ) + 2 * (x g : ℤ) := by
      have fit := box g.val g.property
      have nonneg : 0 ≤ (y g.val - low M r g.val) / 2 :=
        Int.ediv_nonneg (sub_nonneg.mpr fit.1) (by decide)
      have div := Int.emod_add_mul_ediv (y g.val - low M r g.val) 2
      rw [fit.2.2, zero_add, low_eq g] at div
      dsimp only [x]
      rw [Int.toNat_of_nonneg nonneg, low_eq g]
      omega
    refine ⟨x, ?_, ?_⟩
    · intro g
      have upper := (box g.val g.property).2.1
      rw [eq g, high_eq g] at upper
      omega
    · intro S
      have hval := score S.val S.property
      rw [← Finset.sum_attach, Finset.attach_eq_univ] at hval
      change z ≤ ∑ g : ↥(groups M), groupSign S g * y g.val at hval
      simpa only [eq, row_eq] using hval
  · rintro ⟨x, box, score⟩
    let y (g : Finset (Finset (Fin k))) : ℤ :=
      if hg : g ∈ groups M then (groupSize ⟨g,hg⟩ : ℤ) + 2 * (x ⟨g,hg⟩ : ℤ) else 0
    have eq (g : ↥(groups M)) : y g.val = (groupSize g : ℤ) + 2 * (x g : ℤ) := by
      simp [y, g.property]
    refine ⟨y, ?_, ?_⟩
    · intro g hg
      let G : ↥(groups M) := ⟨g,hg⟩
      change low M r G.val ≤ y G.val ∧ y G.val ≤ high M r G.val ∧
        (y G.val - low M r G.val) % 2 = 0
      rw [eq, low_eq G, high_eq G]
      have upper := box G
      omega
    · intro S hS
      let U : ↥M := ⟨S,hS⟩
      rw [← Finset.sum_attach, Finset.attach_eq_univ]
      change z ≤ ∑ g : ↥(groups M), groupSign U g * y g.val
      simpa only [eq, row_eq] using score U



private theorem odd_offset_bound {k : ℕ} {M : Finset (Finset (Fin k))} (S : ↥M) :
    |oddOffset S| ≤ (k : ℤ) := by
  have sizes : (∑ g : ↥(groups M), groupSize g) = k := by
    rw [← Finset.attach_eq_univ]
    change (∑ g ∈ (groups M).attach, (axesAt M g.val).card) = k
    exact (Finset.sum_attach (groups M) (fun W => (axesAt M W).card)).trans (sum_axesAt M)
  rw [oddOffset]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq : (∑ g : ↥(groups M), |groupSign S g * (groupSize g : ℤ)|) =
      ∑ g : ↥(groups M), (groupSize g : ℤ) := by
    apply sum_congr rfl
    intro g _
    by_cases mem : S.val ∈ g.val <;> simp [groupSign, mem]
  rw [eq]
  exact le_of_eq (by exact_mod_cast sizes)

private theorem grid_threshold_small_parameter {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (a q : ℕ) (s b : ℤ) (C : ℕ) (hC : 2 ≤ C)
    (hq : k * q ≤ C) (ha : k * a ≤ C) (hs : |2 * s| ≤ (C : ℤ)) (hb : |b| + k ≤ (C : ℤ))
    (possible : ∃ h : ℕ, achieves (groupedBest M (2 * (a + q * h) + 1) rows) (2 * s * h + b)) :
    ∃ h ≤ (2 * ((1 + 2 * k + 2 ^ k + 1) * C) + 1) ^ (k + 2 ^ k),
      achieves (groupedBest M (2 * (a + q * h) + 1) rows) (2 * s * h + b) := by
  classical
  let I := ↥(groups M)
  let R := ↥M
  have size (g : I) : groupSize g ≤ k := Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin k)
  have grp : Fintype.card I ≤ k := by
    simp only [I, Fintype.card_coe]
    exact card_image_le.trans (by simp)
  have row : Fintype.card R ≤ 2 ^ k := by simpa [R] using M.card_le_univ
  have bridge (h : ℕ) :
      achieves (groupedBest M (2 * (a + q * h) + 1) rows) (2 * s * h + b) ↔
        ∃ x : I → ℕ, (∀ g, x g ≤ (groupSize g * q) * h + groupSize g * a) ∧
          ∀ S : R, (2 * s) * (h : ℤ) + (b - oddOffset S) ≤
            ∑ g, (2 * groupSign S g) * (x g : ℤ) := by
    rw [grid_iff_count_labels M rows complete]
    apply exists_congr
    intro x
    have box_eq (g : I) : groupSize g * (a + q * h) =
        (groupSize g * q) * h + groupSize g * a := by ring
    simp only [box_eq]
    constructor
    · rintro ⟨hBox, hScore⟩
      refine ⟨hBox, fun S => ?_⟩
      have bound := sub_le_sub_right (hScore S) (oddOffset S)
      simpa only [add_sub_cancel_left, add_sub_assoc] using bound
    · rintro ⟨hBox, hScore⟩
      refine ⟨hBox, fun S => ?_⟩
      have bound : (2 * s) * (h : ℤ) + b - oddOffset S ≤ ∑ g : I, (2 * groupSign S g) * (x g : ℤ) := by
        rw [add_sub_assoc]
        exact hScore S
      exact (sub_le_iff_le_add.mp bound).trans_eq (add_comm _ _)
  obtain ⟨h, hp⟩ := possible
  have feas : ∃ t : ℕ, ∃ x : I → ℕ,
      (∀ g, x g ≤ (groupSize g * q) * t + groupSize g * a) ∧
      ∀ S : R, (2 * s) * (t : ℤ) + (b - oddOffset S) ≤ ∑ g : I, (2 * groupSign S g) * (x g : ℤ) :=
    ⟨h, (bridge h).mp hp⟩
  have offsetBound (S : R) : |b - oddOffset S| ≤ (C : ℤ) := calc
    _ ≤ |b| + |oddOffset S| := abs_sub _ _
    _ ≤ |b| + (k : ℤ) := add_le_add_right (odd_offset_bound S) _
    _ ≤ _ := hb
  have coeffBound (S : R) (g : I) : |2 * groupSign S g| ≤ (C : ℤ) := by
    have c : (2 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
    by_cases member : S.val ∈ g.val <;> simpa [groupSign, member] using c
  have encoded := small_parameter_for_box_and_scores (I := I) (R := R)
      (fun g : I => groupSize g * q) (fun g : I => groupSize g * a)
      (2 * s) (fun S : R => b - oddOffset S) (fun S g => 2 * groupSign S g) C (by omega)
      (fun g => (Nat.mul_le_mul_right q (size g)).trans hq)
      (fun g => (Nat.mul_le_mul_right a (size g)).trans ha) hs
      offsetBound coeffBound feas
  obtain ⟨h', small, x, box, score⟩ := encoded
  have vCount : Fintype.card (Option (I ⊕ (I ⊕ R))) ≤ 1 + 2 * k + 2 ^ k := by
    simp only [Fintype.card_option, Fintype.card_sum]
    omega
  have eCount : Fintype.card (I ⊕ R) ≤ k + 2 ^ k := by
    rw [Fintype.card_sum]
    exact add_le_add grp row
  have baseBound : 2 * ((Fintype.card (Option (I ⊕ (I ⊕ R))) + 1) * C) + 1 ≤
      2 * ((1 + 2 * k + 2 ^ k + 1) * C) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right C (Nat.add_le_add_right vCount 1))) 1
  refine ⟨h', small.trans ?_, (bridge h').mpr ⟨x, box, score⟩⟩
  exact (Nat.pow_le_pow_left baseBound _).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) eCount)


end SmallIntegerSolutionExact

open SmallIntegerSolutionExact
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.RealAxisScores GroupedRounding.FourAxisOddRadiusOnset

private theorem real_threshold_small_parameter {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (a : ℕ) (s b : ℤ) (C : ℕ) (hC : 2 ≤ C)
    (hq : 2 * halfPeriod k * halfPeriod k ≤ C) (ha : 2 * halfPeriod k * a ≤ C)
    (hs : |2 * (halfPeriod k : ℤ) * s| ≤ (C : ℤ))
    (hb : (halfPeriod k : ℤ) * (|b| + k) ≤ (C : ℤ))
    (possible : ∃ h : ℕ, 2 * s * h + b ≤ ⌊sSup (realScores M (2 * (a + halfPeriod k * h) + 1) rows)⌋) :
    ∃ h ≤ (2 * ((1 + 2 * k + 2 ^ k + 1) * C) + 1) ^ (k + 2 ^ k),
      2 * s * h + b ≤ ⌊sSup (realScores M (2 * (a + halfPeriod k * h) + 1) rows)⌋ := by
  classical
  let q := halfPeriod k
  let coeff (S : ↥M) (i : Fin k) : ℤ := if i ∈ S.val then 1 else -1
  let off (S : ↥M) : ℤ := signedAxisScore S.val (fun _ => (1 : ℤ))
  have offsetBound (S : ↥M) : |off S| ≤ (k : ℤ) := by
    unfold off signedAxisScore
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [mul_one]
    have each (i : Fin k) : |(if i ∈ S.val then (1 : ℤ) else -1)| = 1 := by split <;> norm_num
    simp [each]
  have row : Fintype.card ↥M ≤ 2 ^ k := by simpa using M.card_le_univ
  have bridge (h : ℕ) :
      2 * s * h + b ≤ ⌊sSup (realScores M (2 * (a + q * h) + 1) rows)⌋ ↔
        ∃ x : Fin k → ℕ, (∀ i, x i ≤ (2 * q * q) * h + 2 * q * a) ∧
          ∀ S : ↥M, (2 * (q : ℤ) * s) * (h : ℤ) + (q : ℤ) * (b - off S) ≤
            ∑ i, coeff S i * (x i : ℤ) := by
    rw [floored_real_threshold_iff_scaled M rows complete]
    change (∃ x : Fin k → ℕ, (∀ i, x i ≤ 2 * q * (a + q * h)) ∧
      ∀ S ∈ M, (q : ℤ) * (2 * s * h + b - signedAxisScore S (fun _ => (1 : ℤ))) ≤
          signedAxisScore S (fun i => (x i : ℤ))) ↔ _
    have box_eq : 2 * q * (a + q * h) = (2 * q * q) * h + 2 * q * a := by ring
    rw [box_eq]
    apply exists_congr
    intro x
    have eq (S : ↥M) : (q : ℤ) * (2 * s * h + b - off S) =
        (2 * (q : ℤ) * s) * (h : ℤ) + (q : ℤ) * (b - off S) := by
      rw [add_sub_assoc, mul_add]
      congr 1
      ring
    constructor
    · rintro ⟨box, score⟩
      refine ⟨box, fun S => ?_⟩
      have hscore := score S.val S.property
      change (q : ℤ) * (2 * s * h + b - off S) ≤ ∑ i, coeff S i * (x i : ℤ) at hscore
      rwa [eq S] at hscore
    · rintro ⟨box, score⟩
      refine ⟨box, fun S hS => ?_⟩
      let T : ↥M := ⟨S,hS⟩
      change (q : ℤ) * (2 * s * h + b - off T) ≤ ∑ i, coeff T i * (x i : ℤ)
      rw [eq T]
      exact score T
  obtain ⟨h, hp⟩ := possible
  have coeff_bound (S : ↥M) (i : Fin k) : |coeff S i| ≤ (C : ℤ) := by
    have c : (1 : ℤ) ≤ (C : ℤ) := by exact_mod_cast (show 1 ≤ C by omega)
    unfold coeff
    split <;> simpa using c
  have rhs_bound (S : ↥M) : |(q : ℤ) * (b - off S)| ≤ (C : ℤ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℤ))]
    apply le_trans _ hb
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (abs_sub _ _).trans (add_le_add_right (offsetBound S) _)
  have encoded := small_parameter_for_box_and_scores (I := Fin k) (R := ↥M)
    (fun _ => 2 * q * q) (fun _ => 2 * q * a) (2 * (q : ℤ) * s)
    (fun S => (q : ℤ) * (b - off S)) coeff C (by omega) (fun _ => hq) (fun _ => ha) hs rhs_bound coeff_bound
    ⟨h, (bridge h).mp hp⟩
  obtain ⟨h', small, x, box, score⟩ := encoded
  have count : Fintype.card (Option (Fin k ⊕ (Fin k ⊕ ↥M))) ≤ 1 + 2 * k + 2 ^ k := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  have eCount : Fintype.card (Fin k ⊕ ↥M) ≤ k + 2 ^ k := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add_left row k
  have baseBound : 2 * ((Fintype.card (Option (Fin k ⊕ (Fin k ⊕ ↥M))) + 1) * C) + 1 ≤
      2 * ((1 + 2 * k + 2 ^ k + 1) * C) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right C (Nat.add_le_add_right count 1))) 1
  refine ⟨h', small.trans ((Nat.pow_le_pow_left baseBound _).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) eCount)), (bridge h').mpr ⟨x, box, score⟩⟩




end D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
