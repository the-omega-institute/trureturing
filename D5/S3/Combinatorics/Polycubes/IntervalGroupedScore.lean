/- GID: D5/S3/Combinatorics/Polycubes/IntervalGroupedScore
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/IntervalGroupedScore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two interval linear programs recover the grouped integer maximin score on a two-change row path. -/

import D5.S3.Combinatorics.Polycubes.IntervalRowFiber
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Polycubes.IntervalGroupedScore

open Matrix Finset
open GroupedFillTick IntervalRowFiber MembershipParityFill
open D5.S3.Fourier.CharacterSelection.SignedIncidenceTotalUnimodularity

private def firstDifference (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - if i.val = j.val + 1 then 1 else 0

private theorem firstDifference_det (m : ℕ) : (firstDifference m).det = 1 := by
  have low : (firstDifference m).BlockTriangular (OrderDual.toDual ∘ id) := by
    intro i j hij
    change i < j at hij
    simp [firstDifference, hij.ne, show i.val ≠ j.val + 1 by omega]
  rw [Matrix.det_of_isLowerTriangular _ low]
  simp [firstDifference]

private theorem difference_row {m : ℕ} {G : Type*} (A : Matrix (Fin m) G ℤ)
    (i : Fin m) (g : G) :
    (firstDifference m * A) i g = A i g -
      if h : 0 < i.val then A ⟨i.val - 1, by omega⟩ g else 0 := by
  simp only [Matrix.mul_apply, firstDifference, Matrix.of_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, mem_univ, ite_true]
  congr 1
  split
  · rename_i hpos
    rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin m)]
    · have heq : i.val = i.val - 1 + 1 := by omega
      exact ite_eq_left heq
    · intro j _ hne
      apply ite_eq_right
      intro heq
      apply hne
      apply Fin.ext
      change j.val = i.val - 1
      omega
    · simp
  · rename_i hzero
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

private theorem interval_det {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (entry : ∀ i g, A i g = 0 ∨ A i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → A i g = 1 → A k g = 1 → A j g = 1) :
    A.det ∈ Set.range SignType.cast := by
  classical
  let D := firstDifference m * A
  have repr : ∃ head tail : Fin m → Option (Fin m),
      D = (signedIncidence tail head).submatrix some id := by
    have signs (i g : Fin m) : D i g = 0 ∨ D i g = 1 ∨ D i g = -1 := by
      unfold D
      rw [difference_row]
      have Ei := entry i g
      split
      · rename_i h
        have := entry ⟨i.val - 1, by omega⟩ g
        omega
      · omega
    have head_unique (g i j : Fin m) (hi : D i g = 1) (hj : D j g = 1) (lt : i < j) : False := by
      unfold D at hi hj
      rw [difference_row] at hi hj
      have I := entry i g
      have J := entry j g
      have hpos : 0 < j.val := by omega
      rw [dite_eq_left hpos] at hj
      have prev := entry ⟨j.val - 1, by omega⟩ g
      have first : A i g = 1 := by
        split at hi
        · rename_i h
          have := entry ⟨i.val - 1, by omega⟩ g
          omega
        · omega
      have last : A j g = 1 := by omega
      have a := interval i ⟨j.val - 1, by omega⟩ j g
        (by change i.val ≤ j.val - 1; omega) (by change j.val - 1 ≤ j.val; omega) first last
      omega
    have tail_unique (g i j : Fin m) (hi : D i g = -1) (hj : D j g = -1) (lt : i < j) : False := by
      unfold D at hi hj
      rw [difference_row] at hi hj
      have I := entry i g
      have J := entry j g
      have hpos : 0 < j.val := by omega
      rw [dite_eq_left hpos] at hj
      have prev := entry ⟨j.val - 1, by omega⟩ g
      split at hi
      · rename_i h
        have ip := entry ⟨i.val - 1, by omega⟩ g
        have first : A ⟨i.val - 1, by omega⟩ g = 1 := by omega
        have last : A ⟨j.val - 1, by omega⟩ g = 1 := by omega
        have a := interval ⟨i.val - 1, by omega⟩ i ⟨j.val - 1, by omega⟩ g
          (by change i.val - 1 ≤ i.val; omega) (by change i.val ≤ j.val - 1; omega) first last
        omega
      · omega
    have choose_end (c : ℤ) (unique : ∀ g i j, D i g = c → D j g = c → i < j → False) :
        ∃ f : Fin m → Option (Fin m), ∀ g i, some i = f g ↔ D i g = c := by
      let f (g : Fin m) : Option (Fin m) :=
        if h : ∃ i, D i g = c then some h.choose else none
      use f
      intro g i
      unfold f
      split
      · rename_i h
        simp only [Option.some.injEq]
        constructor
        · intro eq
          exact eq.symm ▸ h.choose_spec
        · intro hi
          exact le_antisymm (le_of_not_gt (unique g _ _ h.choose_spec hi))
            (le_of_not_gt (unique g _ _ hi h.choose_spec))
      · rename_i h
        constructor
        · intro he
          cases he
        · intro h'
          exact False.elim (h ⟨i, h'⟩)
    obtain ⟨head, hh⟩ := choose_end 1 head_unique
    obtain ⟨tail, ht⟩ := choose_end (-1) tail_unique
    refine ⟨head,tail,?_⟩
    ext i g
    change D i g = (if some i = head g then (1 : ℤ) else 0) -
      (if some i = tail g then 1 else 0)
    rcases signs i g with h | h | h <;> simp [hh, ht, h]
  obtain ⟨head, tail, hD⟩ := repr
  have tu : D.IsTotallyUnimodular := by
    rw [hD]
    exact (signed_incidence_is_totally_unimodular tail head).submatrix some id
  have detD := tu m id id Function.injective_id Function.injective_id
  change D.det ∈ Set.range SignType.cast at detD
  simpa only [D, Matrix.det_mul, firstDifference_det, one_mul] using detD

/-- A binary matrix with interval columns in its row order is totally unimodular. -/
theorem all_interval_cols_tu {m : ℕ} {G : Type*} (A : Matrix (Fin m) G ℤ)
    (entry : ∀ i g, A i g = 0 ∨ A i g = 1)
    (interval : ∀ i j k g, i ≤ j → j ≤ k → A i g = 1 → A k g = 1 → A j g = 1) :
    A.IsTotallyUnimodular := by
  classical
  intro k f g hf _
  let rows : Finset (Fin m) := univ.image f
  have hc : rows.card = k := by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let ordering := rows.orderIsoOfFin hc
  let fRows (i : Fin k) : ↥rows := ⟨f i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  let fEquiv := Equiv.ofBijective fRows ⟨fun _ _ he => hf (congrArg Subtype.val he), by
    rintro ⟨u, hu⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact ⟨i, rfl⟩⟩
  let reorder : Equiv.Perm (Fin k) := ordering.toEquiv.trans fEquiv.symm
  have hrow (i : Fin k) : f (reorder i) = (ordering i).val := by
    exact congrArg Subtype.val (fEquiv.apply_symm_apply (ordering i))
  have sorted : Monotone (f ∘ reorder) := by
    intro i j hij
    change f (reorder i) ≤ f (reorder j)
    rw [hrow, hrow]
    exact ordering.monotone hij
  have hdet := interval_det (A.submatrix (f ∘ reorder) g)
    (fun i j => entry (f (reorder i)) (g j))
    (fun i j l t hij hjl hi hl => interval _ _ _ _ (sorted hij) (sorted hjl) hi hl)
  change ((A.submatrix f g).submatrix reorder id).det ∈ Set.range SignType.cast at hdet
  rw [Matrix.det_permute] at hdet
  rcases Int.units_eq_one_or (Equiv.Perm.sign reorder) with hs | hs
  · simpa [hs] using hdet
  · obtain ⟨sign, hsign⟩ := hdet
    have heq : (sign : ℤ) = -(A.submatrix f g).det := by simpa [hs] using hsign
    use -sign
    cases sign <;> simp_all

private theorem a_change_between {m : ℕ} (p : Fin (m + 1) → Bool) (i j : Fin (m + 1))
    (hle : i ≤ j) (hdiff : p i ≠ p j) :
    ∃ e : Fin m, i.val ≤ e.val ∧ e.val < j.val ∧ p e.castSucc ≠ p e.succ := by
  induction hval : j.val using Nat.strong_induction_on generalizing j with
  | h n ih =>
    have hlt : i.val < j.val := by
      apply lt_of_le_of_ne hle
      intro h
      exact hdiff (congrArg p h)
    let e : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hj : e.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    have hbefore : i ≤ e.castSucc := by change i.val ≤ j.val - 1; omega
    have he : e.val < j.val := by change j.val - 1 < j.val; omega
    by_cases hmatch : p e.castSucc = p j
    · have hdiff' : p i ≠ p e.castSucc := fun h => hdiff (h.trans hmatch)
      obtain ⟨f, hf₁, hf₂, hf₃⟩ := ih e.val (hval ▸ he) e.castSucc hbefore hdiff' rfl
      exact ⟨f, hf₁, hf₂.trans (hval ▸ he), hf₃⟩
    · exact ⟨e, hbefore, hval ▸ he, by simpa only [hj] using hmatch⟩

private theorem two_changes_opposite_side_interval {m : ℕ} (p : Fin (m + 1) → Bool)
    (bound : (changes (fun i (_ : Unit) => p i) ()).card ≤ 2) :
    ∀ i j k, i ≤ j → j ≤ k → p i ≠ p 0 → p k ≠ p 0 → p j ≠ p 0 := by
  intro i j k hij hjk left right middle
  obtain ⟨a, _, hai, ha⟩ := a_change_between p 0 i (Fin.zero_le _) left.symm
  obtain ⟨b, hib, hbj, hb⟩ := a_change_between p i j hij (by rwa [middle])
  obtain ⟨c, hjc, _, hc⟩ := a_change_between p j k hjk (by rw [middle]; exact right.symm)
  have hlt_ab : a < b := hai.trans_le hib
  have hlt_bc : b < c := hbj.trans_le hjc
  have hne : a ≠ c := (hlt_ab.trans hlt_bc).ne
  have inside : ({a, b, c} : Finset (Fin m)) ⊆ changes (fun i (_ : Unit) => p i) () := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [changes, ha, hb, hc]
  have sizes := Finset.card_le_card inside
  simp [hlt_ab.ne, hlt_bc.ne, hne] at sizes
  omega

private def lpEquationMatrix {m : ℕ} {G : Type*} (B : Matrix (Fin m) G ℤ) :
    Matrix (Fin m) (Option G ⊕ Fin m) ℤ :=
  (Matrix.of fun i o => o.elim 1 (B i)).fromCols (1 : Matrix (Fin m) (Fin m) ℤ)

private theorem lpMatrix_tu {m : ℕ} {G : Type*} (B : Matrix (Fin m) G ℤ)
    (hbit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (hinterval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1) :
    (lpEquationMatrix B).IsTotallyUnimodular := by
  unfold lpEquationMatrix
  rw [Matrix.fromCols_one_isTotallyUnimodular_iff]
  apply all_interval_cols_tu
  · rintro i (_ | g)
    · exact Or.inr rfl
    · exact hbit i g
  · rintro i j k (_ | g) hij hjk hi hk
    · rfl
    · exact hinterval i j k g hij hjk hi hk

private theorem lp_equality_box_integer_max {m : ℕ} {G : Type*} [Fintype G]
    (B : Matrix (Fin m) G ℤ) (rhs : Fin m → ℤ) (capacity : Option G ⊕ Fin m → ℤ)
    (hbit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (hinterval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (hne : (boxFiber (lpEquationMatrix B) rhs capacity).Nonempty)
    (score : ((Option G ⊕ Fin m) → ℝ) →L[ℝ] ℝ) :
    ∃ z : Option G ⊕ Fin m → ℤ, lpEquationMatrix B *ᵥ z = rhs ∧
      (∀ i, 0 ≤ z i ∧ z i ≤ capacity i) ∧
      ∀ y ∈ boxFiber (lpEquationMatrix B) rhs capacity, score y ≤ score (fun i => (z i : ℝ)) :=
  integer_maximizer (lpEquationMatrix B) rhs capacity (lpMatrix_tu B hbit hinterval) hne score

/-- The oriented incidence column marks disagreement with the root row. -/
def opposedCol {m : ℕ} {G : Type*} (member : Fin (m + 1) → G → Bool) :
    Matrix (Fin (m + 1)) G ℤ :=
  fun i g => if member i g ≠ member 0 g then 1 else 0

/-- With at most two adjacent changes, the rows disagreeing with the root occupy one interval. -/
theorem opposedCol_interval {m : ℕ} {G : Type*}
    (member : Fin (m + 1) → G → Bool) (bound : ∀ g, (changes member g).card ≤ 2) :
    ∀ i j k g, i ≤ j → j ≤ k → opposedCol member i g = 1 → opposedCol member k g = 1 →
      opposedCol member j g = 1 := by
  intro i j k g hij hjk hi hk
  have h : (changes (fun a (_ : Unit) => member a g) ()).card ≤ 2 := bound g
  have hm := two_changes_opposite_side_interval (fun a => member a g) h i j k hij hjk
  simpa [opposedCol] using hm (by simpa [opposedCol] using hi) (by simpa [opposedCol] using hk)

private def lpCoordinates {m : ℕ} {G : Type*} {R : Type*} [AddGroup R] (t : R) (z : G → R)
    (s : Fin m → R) : (Option G ⊕ Fin m) → R :=
  Sum.elim (fun i => i.elim t z) s

private theorem lp_matrix_eval {m : ℕ} {G : Type*} [Fintype G]
    {R : Type*} [CommRing R] (B : Matrix (Fin m) G ℤ)
    (t : R) (z : G → R) (s : Fin m → R) (j : Fin m) :
    ((lpEquationMatrix B).map (Int.castRingHom R) *ᵥ lpCoordinates t z s) j =
      t + ∑ g, (B j g : R) * z g + s j := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
    lpEquationMatrix, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply,
    lpCoordinates, Sum.elim_inl, Sum.elim_inr, Fintype.sum_option, Option.elim_none,
    Option.elim_some, map_one, one_mul, Matrix.one_apply, apply_ite, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ite_true]
  rfl

private theorem real_weighted_sum_bound {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin m) G ℤ) (hbit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (capacity : G → ℤ) (y : G → ℝ)
    (bounds : ∀ g, 0 ≤ y g ∧ y g ≤ (capacity g : ℝ)) (i : Fin m) :
    0 ≤ ∑ g, (B i g : ℝ) * y g ∧
      (∑ g, (B i g : ℝ) * y g) ≤ ∑ g, (capacity g : ℝ) := by
  constructor
  · apply Finset.sum_nonneg
    intro g _
    rcases hbit i g with h | h <;> simp [h, (bounds g).1]
  · apply Finset.sum_le_sum
    intro g _
    rcases hbit i g with h | h
    · simpa [h] using (bounds g).1.trans (bounds g).2
    · simpa [h] using (bounds g).2

private theorem interval_height_optimization {G : Type*} [Fintype G] {m : ℕ}
    (B : Matrix (Fin (m + 1)) G ℤ) (capacity : G → ℤ) (offset : Fin (m + 1) → ℤ)
    (hbit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (hinterval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (nonnegative : ∀ g, 0 ≤ capacity g) :
    ∃ (t : ℤ) (z : G → ℤ), (∀ g, 0 ≤ z g ∧ z g ≤ capacity g) ∧
      (∀ i, t + ∑ g, B i g * z g ≤ offset i) ∧
      ∀ (r : ℝ) (y : G → ℝ), (∀ g, 0 ≤ y g ∧ y g ≤ (capacity g : ℝ)) →
        (∀ i, r + ∑ g, (B i g : ℝ) * y g ≤ (offset i : ℝ)) →
        4 * r + 2 * ∑ g, y g ≤ 4 * (t : ℝ) + 2 * ∑ g, (z g : ℝ) := by
  classical
  let lower : ℤ := rowMinimum offset - ∑ g, capacity g
  let b : Fin (m + 1) → ℤ := fun i => offset i - lower
  have lower_le (i : Fin (m + 1)) :
      (lower : ℝ) + ∑ g, (capacity g : ℝ) ≤ (offset i : ℝ) := by
    have hi := (le_rowMinimum offset _).mp le_rfl i
    have hl : lower + ∑ g, capacity g ≤ offset i := by dsimp [lower]; omega
    exact_mod_cast hl
  have bnonneg (i : Fin (m + 1)) : 0 ≤ b i := by
    have hj := lower_le i
    have nonneg : (0 : ℝ) ≤ ∑ g, (capacity g : ℝ) :=
      Finset.sum_nonneg fun g _ => by exact_mod_cast nonnegative g
    have H : (0 : ℝ) ≤ (b i : ℝ) := by dsimp [b]; push_cast; linarith
    exact_mod_cast H
  let cap : Option G ⊕ Fin (m + 1) → ℤ := lpCoordinates (b 0) capacity b
  let score : ((Option G ⊕ Fin (m + 1)) → ℝ) →L[ℝ] ℝ :=
    (4 : ℝ) • ContinuousLinearMap.proj (.inl none) +
      ∑ g, (2 : ℝ) • ContinuousLinearMap.proj (.inl (some g))
  have value (u : (Option G ⊕ Fin (m + 1)) → ℝ) :
      score u = 4 * u (.inl none) + 2 * ∑ g, u (.inl (some g)) := by
    simp [score, Finset.mul_sum]
  have embed (d : ℝ) (y : G → ℝ)
      (byy : ∀ g, 0 ≤ y g ∧ y g ≤ (capacity g : ℝ))
      (td : 0 ≤ d)
      (hd : ∀ i, d + ∑ g, (B i g : ℝ) * y g ≤ (b i : ℝ)) :
      lpCoordinates d y (fun i => (b i : ℝ) - d - ∑ g, (B i g : ℝ) * y g)
        ∈ boxFiber (lpEquationMatrix B) b cap := by
    constructor
    · funext i
      rw [lp_matrix_eval]
      ring
    · rintro ((_ | g) | i)
      · have h0 := hd 0
        have hsum := (real_weighted_sum_bound B hbit capacity y byy 0).1
        exact ⟨td, by change d ≤ (b 0 : ℝ); linarith⟩
      · exact byy g
      · have hsum := (real_weighted_sum_bound B hbit capacity y byy i).1
        have hi := hd i
        change _ ≤ (b i : ℝ) - d - _ ∧ (b i : ℝ) - d - _ ≤ (b i : ℝ)
        exact ⟨by linarith, by linarith⟩
  have feasible : (boxFiber (lpEquationMatrix B) b cap).Nonempty := by
    refine ⟨_, embed 0 (fun _ => 0) (fun g => ⟨le_rfl, by exact_mod_cast nonnegative g⟩)
      le_rfl fun i => ?_⟩
    simpa using (show (0 : ℝ) ≤ (b i : ℝ) by exact_mod_cast bnonneg i)
  obtain ⟨z, eqn, bounds, optimal⟩ :=
    lp_equality_box_integer_max B b cap hbit hinterval feasible score
  refine ⟨z (.inl none) + lower, fun g => z (.inl (some g)), fun g => bounds (.inl (some g)),
    fun i => ?_, ?_⟩
  · have he : (lpEquationMatrix B *ᵥ z) i =
        z (.inl none) + ∑ g, B i g * z (.inl (some g)) + z (.inr i) := by
      convert lp_matrix_eval B (z (.inl none)) (fun g => z (.inl (some g))) (fun i => z (.inr i)) i using 1
      simp only [Int.castRingHom_int]
      congr 1
      funext w
      rcases w with (_ | _) | _ <;> rfl
    have hz := congrFun eqn i
    rw [he] at hz
    have hs := (bounds (.inr i)).1
    dsimp [b] at hz
    dsimp only
    omega
  · intro r y byy hy
    let u := max r (lower : ℝ)
    have hfit (i : Fin (m + 1)) :
        (u - (lower : ℝ)) + ∑ g, (B i g : ℝ) * y g ≤ (b i : ℝ) := by
      have hl := lower_le i
      have hs := (real_weighted_sum_bound B hbit capacity y byy i).2
      have hyi := hy i
      dsimp [b]
      push_cast
      rcases le_total r (lower : ℝ) with hr | hr
      · rw [show u = (lower : ℝ) from max_eq_right hr]
        linarith
      · rw [show u = r from max_eq_left hr]
        linarith
    let pt := lpCoordinates (u - (lower : ℝ)) y
      (fun i => (b i : ℝ) - (u - (lower : ℝ)) - ∑ g, (B i g : ℝ) * y g)
    have opt := optimal pt (embed _ _ byy (sub_nonneg.mpr (le_max_right _ _)) hfit)
    rw [value, value] at opt
    change 4 * (u - (lower : ℝ)) + 2 * ∑ g, y g ≤
      4 * (z (.inl none) : ℝ) + 2 * ∑ g, (z (.inl (some g)) : ℝ) at opt
    have hu : r ≤ u := le_max_left _ _
    push_cast
    linarith

private theorem row_minimum_attained {m : ℕ} (h : Fin (m + 1) → ℤ) :
    ∃ i, rowMinimum h = h i := by
  classical
  obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem (univ.image h) (univ_nonempty.image h))
  exact ⟨i, hi.symm⟩

private def residueScore {m : ℕ}
    (a h : Fin (m + 1) → ℤ) (s p e : ℤ) : ℤ :=
  4 * rowMinimum (fun i => h i + (a i - e) / 2) + 2 * e + p - 2 * s

private theorem residue_bound {m : ℕ}
    (a h : Fin (m + 1) → ℤ) (s p e : ℤ) :
    residueScore a h s p e ≤ rowMinimum (fun i => 4 * h i + 2 * a i + p - 2 * s) := by
  apply (le_rowMinimum _ _).mpr
  intro i
  have hv := (le_rowMinimum (fun j => h j + (a j - e) / 2) _).mp le_rfl i
  unfold residueScore
  omega

private theorem pair_residue_score {m : ℕ}
    (a h : Fin (m + 1) → ℤ) (s p : ℤ) :
    max (residueScore a h s p 0) (residueScore a h s p 1) =
      rowMinimum (fun i => 4 * h i + 2 * a i + p - 2 * s) := by
  let q := rowMinimum (fun i => 2 * h i + a i)
  let e := q % 2
  let v := q / 2
  have decomposition : q = 2 * v + e := by dsimp [v,e]; omega
  have hmin := (le_rowMinimum (fun i => 2 * h i + a i) q).mp le_rfl
  have best : rowMinimum (fun i => 4 * h i + 2 * a i + p - 2 * s) = 2 * q + p - 2 * s := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := row_minimum_attained (fun i => 2 * h i + a i)
      have H := (le_rowMinimum (fun i => 4 * h i + 2 * a i + p - 2 * s) _).mp le_rfl i
      change q = _ at hi
      omega
    · apply (le_rowMinimum _ _).mpr
      intro i
      have := hmin i
      omega
  have hle : v ≤ rowMinimum (fun i => h i + (a i - e) / 2) := by
    apply (le_rowMinimum _ _).mpr
    intro i
    have := hmin i
    omega
  have attain : 2 * q + p - 2 * s ≤ residueScore a h s p e := by
    unfold residueScore
    omega
  have residues : e = 0 ∨ e = 1 := by dsimp [e]; omega
  apply le_antisymm
  · exact max_le (residue_bound a h s p 0) (residue_bound a h s p 1)
  rw [best]
  rcases residues with he | he
  · rw [he] at attain
    exact attain.trans (le_max_left _ _)
  · rw [he] at attain
    exact attain.trans (le_max_right _ _)

/-- Reflect a coordinate about half its capacity when the root omits its column. -/
def reflect {G R : Type*} [Sub R] {m : ℕ}
    (member : Fin (m + 1) → G → Bool) (cap x : G → R) (g : G) : R :=
  if member 0 g then x g else cap g - x g

/-- Reflecting twice gives the original coordinate vector. -/
theorem reflect_involutive {G R : Type*} [AddCommGroup R] {m : ℕ}
    (member : Fin (m + 1) → G → Bool) (cap x : G → R) :
    reflect member cap (reflect member cap x) = x := by
  funext g
  by_cases h : member 0 g <;> simp [reflect, h]

/-- Reflection preserves the coordinatewise box bounds. -/
theorem reflect_bounds {G R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {m : ℕ}
    (member : Fin (m + 1) → G → Bool) (cap x : G → R)
    (hx : ∀ g, 0 ≤ x g ∧ x g ≤ cap g) :
    ∀ g, 0 ≤ reflect member cap x g ∧ reflect member cap x g ≤ cap g := by
  intro g
  by_cases h : member 0 g
  · simpa [reflect,h] using hx g
  · simpa [reflect,h,sub_nonneg,sub_le_self_iff] using And.intro (hx g).2 (hx g).1

/-- The signed coefficient of a membership bit is one for true and negative one for false. -/
def coeff (b : Bool) : ℤ := if b then 1 else -1

/-- The original row score adds an offset to twice the signed count sum. -/
def originalRows {m : ℕ} {G R : Type*} [CommRing R] [Fintype G]
    (member : Fin (m + 1) → G → Bool) (offset : Fin (m + 1) → ℤ) (x : G → R)
    (j : Fin (m + 1)) : R :=
  (offset j : R) + 2 * ∑ g, (coeff (member j g) : R) * x g

/-- The root orientation adds the offset correction from reflected coordinates. -/
def orientedOffset {m : ℕ} {G : Type*} [Fintype G]
    (member : Fin (m + 1) → G → Bool) (offset : Fin (m + 1) → ℤ)
    (cap : G → ℤ) (j : Fin (m + 1)) : ℤ :=
  offset j + 2 * ∑ g, if member 0 g then 0 else coeff (member j g) * cap g

/-- The oriented row score uses a common count sum and a penalty in columns disagreeing with the root. -/
def orientedRow {m : ℕ} {G R : Type*} [CommRing R] [Fintype G]
    (member : Fin (m + 1) → G → Bool) (offset : Fin (m + 1) → ℤ)
    (cap : G → ℤ) (y : G → R) (j : Fin (m + 1)) : R :=
  (orientedOffset member offset cap j : R) + 2 * (∑ g, y g) -
    4 * ∑ g, (if member j g ≠ member 0 g then 1 else 0) * y g

/-- The reflected original score agrees with the oriented score at every row. -/
theorem orient_exact {m : ℕ} {G R : Type*} [CommRing R] [Fintype G]
    (member : Fin (m + 1) → G → Bool) (offset : Fin (m + 1) → ℤ)
    (cap : G → ℤ) (y : G → R) (j : Fin (m + 1)) :
    originalRows member offset (reflect member (fun g => (cap g : R)) y) j =
      orientedRow member offset cap y j := by
  unfold originalRows orientedRow orientedOffset
  push_cast
  simp_rw [mul_sum]
  rw [add_assoc, add_sub_assoc, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro g _
  cases h : member 0 g <;> cases hp : member j g <;> simp [reflect, coeff, h] <;> ring

private theorem oriented_residue {m : ℕ} {G : Type*} [Fintype G]
    (member : Fin (m + 1) → G → Bool) (offset : Fin (m + 1) → ℤ)
    (cap : G → ℤ) (j : Fin (m + 1)) :
    (orientedOffset member offset cap j - orientedOffset member offset cap 0) % 4 =
      (offset j - offset 0) % 4 := by
  have div (g) : ∃ n : ℤ, (if member 0 g then 0 else coeff (member j g) * cap g) -
      (if member 0 g then 0 else coeff (member 0 g) * cap g) = 2 * n := by
    cases h : member 0 g <;> cases hp : member j g <;> simp [coeff]
    exact ⟨cap g, by ring⟩
  choose n hn using div
  have hs := sum_congr (s₁ := (univ : Finset G)) rfl (fun g _ => hn g)
  rw [sum_sub_distrib, ← mul_sum] at hs
  unfold orientedOffset
  omega

private theorem parity_class_optimal {m : ℕ} {G : Type*} [Fintype G]
    (B : Matrix (Fin (m + 1)) G ℤ) (cap : G → ℤ) (a : Fin (m + 1) → ℤ) (p e : ℤ)
    (hbit : ∀ i g, B i g = 0 ∨ B i g = 1)
    (hinterval : ∀ i j k g, i ≤ j → j ≤ k → B i g = 1 → B k g = 1 → B j g = 1)
    (nonnegative : ∀ g, 0 ≤ cap g) :
    let shifted := fun i => (a i - e) / 2
    ∃ (t : ℤ) (z : G → ℤ), (∀ g, 0 ≤ z g ∧ z g ≤ cap g) ∧
      (∀ i, t + ∑ g, B i g * z g ≤ shifted i) ∧
      (∀ (r : ℝ) (y : G → ℝ), (∀ g, 0 ≤ y g ∧ y g ≤ (cap g : ℝ)) →
        (∀ i, r + ∑ g, (B i g : ℝ) * y g ≤ (shifted i : ℝ)) →
        4 * r + 2 * ∑ g, y g + (2 * e + p : ℤ) ≤
          (4 * t + 2 * ∑ g, z g : ℤ) + (2 * e + p : ℤ)) ∧
      (∀ (w : G → ℤ), (∀ g, 0 ≤ w g ∧ w g ≤ cap g) →
        residueScore a (fun i => -(∑ g, B i g * w g)) (-(∑ g, w g)) p e ≤
          4 * t + 2 * ∑ g, z g + (2 * e + p)) := by
  intro shifted
  obtain ⟨t, z, hBox, hRow, hOpt⟩ :=
    interval_height_optimization B cap shifted hbit hinterval nonnegative
  refine ⟨t, z, hBox, hRow, ?_, ?_⟩
  · intro r y hBounds hr
    have := hOpt r y hBounds hr
    push_cast
    linarith
  · intro w hw
    let h := rowMinimum (fun i => -(∑ g, B i g * w g) + shifted i)
    have hl (i : Fin (m + 1)) : h + ∑ g, B i g * w g ≤ shifted i := by
      have hi := (le_rowMinimum _ h).mp (le_rfl : h ≤ h) i
      change h ≤ -(∑ g, B i g * w g) + shifted i at hi
      omega
    have hrow (i : Fin (m + 1)) :
        (h : ℝ) + ∑ g, (B i g : ℝ) * (w g : ℝ) ≤ (shifted i : ℝ) := by
      exact_mod_cast hl i
    have hopen := hOpt h (fun g => (w g : ℝ))
      (fun g => ⟨by exact_mod_cast (hw g).1, by exact_mod_cast (hw g).2⟩) hrow
    have hZ : 4 * h + 2 * ∑ g, w g ≤ 4 * t + 2 * ∑ g, z g := by exact_mod_cast hopen
    unfold residueScore
    change 4 * h + 2 * e + p - 2 * (-(∑ g, w g)) ≤ _
    omega

private theorem cover_oriented_threshold {k m : ℕ} (cover : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥cover) (complete : Function.Surjective rows) (w : ℤ) :
    achieves (groupedBest cover r rows) w ↔
      ∃ y : ↥(groups cover) → ℤ,
        (∀ g, 0 ≤ y g ∧ y g ≤ groupCapacity r g) ∧
        ∀ j, w ≤ orientedRow (groupMember rows) (rowOffset cover r (fun j => (rows j).val))
          (groupCapacity r) y j := by
  classical
  let member := groupMember rows
  let cap : ↥(groups cover) → ℤ := groupCapacity r
  let off := rowOffset cover r (fun j => (rows j).val)
  have hcap (g : ↥(groups cover)) :
      high cover r g.val = low cover r g.val + 2 * cap g :=
    span (axesAt cover g.val).card r
  have hsign (j : Fin (m + 1)) (g : ↥(groups cover)) :
      coeff (member j g) = if (rows j).val ∈ g.val then 1 else -1 := by
    by_cases h : (rows j).val ∈ g.val <;> simp [coeff, member, groupMember, h]
  have sum_groups (f : Finset (Finset (Fin k)) → ℤ) :
      (∑ g : ↥(groups cover), f g.val) = ∑ W ∈ groups cover, f W :=
    Finset.sum_coe_sort (groups cover) f
  have hscore (x : ↥(groups cover) → ℤ) (j : Fin (m + 1)) :
      originalRows member off x j =
        ∑ g : ↥(groups cover), (if (rows j).val ∈ g.val then 1 else -1) *
          (low cover r g.val + 2 * x g) := by
    have heq : off j = ∑ g : ↥(groups cover),
        (if (rows j).val ∈ g.val then 1 else -1) * low cover r g.val := by
      exact (sum_groups (fun W => (if (rows j).val ∈ W then 1 else -1) * low cover r W)).symm
    change off j + 2 * (∑ g, coeff (member j g) * x g) = _
    rw [heq]
    simp_rw [hsign, mul_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [groupedBest_correct cover r rows complete]
  constructor
  · rintro ⟨a, abounds, arows⟩
    let x (g : ↥(groups cover)) := (a g.val - low cover r g.val) / 2
    have ax (g : ↥(groups cover)) : a g.val = low cover r g.val + 2 * x g := by
      have hp := (abounds g.val g.property).2.2
      dsimp [x]
      omega
    have hx (g : ↥(groups cover)) : 0 ≤ x g ∧ x g ≤ cap g := by
      have hg := abounds g.val g.property
      rw [ax g, hcap g] at hg
      omega
    refine ⟨reflect member cap x, reflect_bounds member cap x hx, fun j => ?_⟩
    have eqn := orient_exact (R := ℤ) member off cap (reflect member cap x) j
    simp only [Int.cast_id, reflect_involutive] at eqn
    change w ≤ orientedRow member off cap (reflect member cap x) j
    rw [← eqn, hscore]
    simp only [← ax]
    rw [sum_groups (fun W => (if (rows j).val ∈ W then 1 else -1) * a W)]
    exact arows (rows j).val (rows j).property
  · rintro ⟨y, hy, how⟩
    let x := reflect member cap y
    let a (g : Finset (Finset (Fin k))) :=
      if hg : g ∈ groups cover then low cover r g + 2 * x ⟨g, hg⟩ else 0
    have hx := reflect_bounds member cap y hy
    refine ⟨a, ?_, ?_⟩
    · intro g hg
      have h : 0 ≤ x ⟨g, hg⟩ ∧ x ⟨g, hg⟩ ≤ cap ⟨g, hg⟩ := hx ⟨g, hg⟩
      simp only [a, dite_eq_left hg]
      have span_eq : high cover r g = low cover r g + 2 * cap ⟨g, hg⟩ := hcap ⟨g, hg⟩
      rw [span_eq]
      omega
    · intro row hr
      obtain ⟨j, jeq⟩ := complete ⟨row, hr⟩
      have hval : (rows j).val = row := congrArg Subtype.val jeq
      rw [← hval]
      have hj := how j
      change w ≤ orientedRow member off cap y j at hj
      have eqn := orient_exact (R := ℤ) member off cap y j
      simp only [Int.cast_id] at eqn
      rw [← eqn] at hj
      change w ≤ originalRows member off x j at hj
      rw [hscore] at hj
      calc
        w ≤ ∑ g : ↥(groups cover), (if (rows j).val ∈ g.val then 1 else -1) *
            (low cover r g.val + 2 * x g) := hj
        _ = ∑ g : ↥(groups cover), (if (rows j).val ∈ g.val then 1 else -1) * a g.val := by
          apply Finset.sum_congr rfl
          intro g _
          rw [show a g.val = low cover r g.val + 2 * x g by simp only [a, dite_eq_left g.property]]
        _ = _ := sum_groups (fun W => (if (rows j).val ∈ W then 1 else -1) * a W)

/-- All row offsets of a grouped cover have the root offset's parity. -/
theorem offsets_same_parity {k m : ℕ} (cover : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥cover) (i : Fin (m + 1)) :
    let off := rowOffset cover r (fun j => (rows j).val)
    off i % 2 = off 0 % 2 := by
  classical
  let row := fun j => (rows j).val
  let signed (j : Fin (m + 1)) (W : Finset (Finset (Fin k))) : ℤ :=
    (if row j ∈ W then 1 else -1) * low cover r W
  have h (W : Finset (Finset (Fin k))) :
      ∃ z : ℤ, signed i W - signed 0 W = 2 * z := by
    by_cases hi : row i ∈ W <;> by_cases h0 : row 0 ∈ W
    · exact ⟨0, by simp [signed, hi, h0]⟩
    · exact ⟨low cover r W, by simp [signed, hi, h0]; ring⟩
    · exact ⟨-low cover r W, by simp [signed, hi, h0]; ring⟩
    · exact ⟨0, by simp [signed, hi, h0]⟩
  choose z hz using h
  have eqn := sum_congr (s₁ := groups cover) rfl (fun W _ => hz W)
  rw [sum_sub_distrib, ← mul_sum] at eqn
  change rowOffset cover r row i % 2 = rowOffset cover r row 0 % 2
  change (∑ W ∈ groups cover, signed i W) % 2 = (∑ W ∈ groups cover, signed 0 W) % 2
  omega

/-- The parity of the root offset after subtracting the common row parity
and dividing by two. It selects the optimal LP when the offsets agree modulo four. -/
def rootResidue {k m : ℕ} (cover : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥cover) : ℤ :=
  let member := groupMember rows
  let off := rowOffset cover r (fun j => (rows j).val)
  ((orientedOffset member off (groupCapacity r) 0 - off 0 % 2) / 2) % 2

/-- The objective values of the real linear program for an integer height residue.
A column marks the rows whose membership differs from the root. All row right-hand
sides are rounded down before being cast to the reals. -/
def residueValues {k m : ℕ} (cover : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥cover) (e : ℤ) : Set ℝ :=
  let member := groupMember rows
  let off := rowOffset cover r (fun j => (rows j).val)
  let cap : ↥(groups cover) → ℤ := groupCapacity r
  let p := off 0 % 2
  let a := fun i => (orientedOffset member off cap i - p) / 2
  {value | ∃ (t : ℝ) (y : ↥(groups cover) → ℝ),
    (∀ g, 0 ≤ y g ∧ y g ≤ (cap g : ℝ)) ∧
    (∀ i, t + ∑ g, (opposedCol member i g : ℝ) * y g ≤
      (((a i - e) / 2 : ℤ) : ℝ)) ∧
    value = 4 * t + 2 * ∑ g, y g + (2 * e + p : ℤ)}

/-- The thresholds of the original grouped row scores on the real count box. -/
def realScores {k m : ℕ} (cover : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥cover) : Set ℝ :=
  let off := rowOffset cover r (fun j => (rows j).val)
  {w | ∃ x : ↥(groups cover) → ℝ,
    (∀ g, 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ)) ∧
    ∀ i, w ≤ originalRows (groupMember rows) off x i}

/-- Two changes per occupied membership column suffice for exact evaluation by two real
linear programs. Each optimum is an integer. If all row offsets agree modulo four,
the root residue gives the winning program, with a gap of exactly two, and the
unrounded continuous maximin has that same optimum. -/
theorem grouped_best_eq_residue_max {k m : ℕ}
    (cover : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥cover) (complete : Function.Surjective rows)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2) :
    ∃ s₀ s₁ : ℤ, IsGreatest (residueValues cover r rows 0) (s₀ : ℝ) ∧
      IsGreatest (residueValues cover r rows 1) (s₁ : ℝ) ∧
      groupedBest cover r rows = some (max s₀ s₁) ∧
      ((∀ i, (rowOffset cover r (fun j => (rows j).val) i -
          rowOffset cover r (fun j => (rows j).val) 0) % 4 = 0) →
        (if rootResidue cover r rows = 0 then s₁ + 2 = s₀ else s₀ + 2 = s₁) ∧
        IsGreatest (realScores cover r rows) (↑(max s₀ s₁) : ℝ)) := by
  classical
  let member := groupMember rows
  let off := rowOffset cover r (fun j => (rows j).val)
  let cap : ↥(groups cover) → ℤ := groupCapacity r
  let p := off 0 % 2
  let A := fun i => (orientedOffset member off cap i - p) / 2
  have offset_eq (i : Fin (m + 1)) : orientedOffset member off cap i = 2 * A i + p := by
    have hp : off i % 2 = off 0 % 2 := offsets_same_parity cover r rows i
    dsimp [A, p, orientedOffset]
    omega
  let B := opposedCol member
  have row_eq (y : ↥(groups cover) → ℤ) (i : Fin (m + 1)) :
      orientedRow member off cap y i = 4 * (-(∑ g, B i g * y g)) + 2 * A i + p - 2 * (-(∑ g, y g)) := by
    simp only [orientedRow, Int.cast_id]
    change orientedOffset member off cap i + 2 * (∑ g, y g) - 4 * (∑ g, B i g * y g) = _
    rw [offset_eq]
    ring
  have hbit (i : Fin (m + 1)) (g : ↥(groups cover)) : B i g = 0 ∨ B i g = 1 := by
    change (if member i g ≠ member 0 g then (1 : ℤ) else 0) = 0 ∨
      (if member i g ≠ member 0 g then (1 : ℤ) else 0) = 1
    split <;> simp
  have hcap (g : ↥(groups cover)) : 0 ≤ cap g := Int.natCast_nonneg _
  have optimize (e : ℤ) := parity_class_optimal B cap A p e hbit
    (opposedCol_interval member bound) hcap
  obtain ⟨t₀, y₀, box₀, rows₀, lp₀, int₀⟩ := optimize 0
  obtain ⟨t₁, y₁, box₁, rows₁, lp₁, int₁⟩ := optimize 1
  let s₀ : ℤ := 4 * t₀ + 2 * ∑ g, y₀ g + (2 * 0 + p)
  let s₁ : ℤ := 4 * t₁ + 2 * ∑ g, y₁ g + (2 * 1 + p)
  have greatest (e t : ℤ) (y : ↥(groups cover) → ℤ) (s : ℤ)
      (hs : s = 4 * t + 2 * ∑ g, y g + (2 * e + p))
      (hbox : ∀ g, 0 ≤ y g ∧ y g ≤ cap g)
      (hrow : ∀ i, t + ∑ g, B i g * y g ≤ (A i - e) / 2)
      (hopt : ∀ (v : ℝ) (x : ↥(groups cover) → ℝ),
        (∀ g, 0 ≤ x g ∧ x g ≤ (cap g : ℝ)) →
        (∀ i, v + ∑ g, (B i g : ℝ) * x g ≤ ((((A i - e) / 2) : ℤ) : ℝ)) →
        4 * v + 2 * ∑ g, x g + (2 * e + p : ℤ) ≤
          (4 * t + 2 * ∑ g, y g : ℤ) + (2 * e + p : ℤ)) :
      IsGreatest (residueValues cover r rows e) (s : ℝ) := by
    constructor
    · refine ⟨t, fun g => (y g : ℝ), fun g => ?_, fun i => ?_, ?_⟩
      · change (0 : ℝ) ≤ (y g : ℝ) ∧ (y g : ℝ) ≤ (cap g : ℝ)
        exact_mod_cast hbox g
      · change (t : ℝ) + ∑ g, (B i g : ℝ) * (y g : ℝ) ≤
          ((((A i - e) / 2) : ℤ) : ℝ)
        exact_mod_cast hrow i
      · rw [hs]
        push_cast
        ring
    · intro value hv
      obtain ⟨v, x, box, eqn, rfl⟩ := hv
      have h := hopt v x box eqn
      change _ ≤ (s : ℝ)
      rw [hs]
      push_cast at h ⊢
      linarith
  have attainment (e t : ℤ) (y : ↥(groups cover) → ℤ) (s : ℤ)
      (hs : s = 4 * t + 2 * ∑ g, y g + (2 * e + p))
      (hbox : ∀ g, 0 ≤ y g ∧ y g ≤ cap g)
      (hrow : ∀ i, t + ∑ g, B i g * y g ≤ (A i - e) / 2) :
      achieves (groupedBest cover r rows) s := by
    apply (cover_oriented_threshold cover r rows complete s).mpr
    refine ⟨y, hbox, fun i => ?_⟩
    change s ≤ orientedRow member off cap y i
    rw [row_eq, hs]
    have h := hrow i
    omega
  have upper (w : ℤ) (hw : achieves (groupedBest cover r rows) w) : w ≤ max s₀ s₁ := by
    obtain ⟨y, box, hrow⟩ := (cover_oriented_threshold cover r rows complete w).mp hw
    let negLoad := fun i => -(∑ g, B i g * y g)
    let negSum := -(∑ g, y g)
    have hmin := (le_rowMinimum (fun i => 4 * negLoad i + 2 * A i + p - 2 * negSum) w).mpr
      (fun i => by
        have h : w ≤ orientedRow member off cap y i := hrow i
        exact (row_eq y i) ▸ h)
    rw [← pair_residue_score] at hmin
    exact hmin.trans (max_le_max (int₀ y box) (int₁ y box))
  have greatest₀ := greatest 0 t₀ y₀ s₀ rfl box₀ rows₀ lp₀
  have greatest₁ := greatest 1 t₁ y₁ s₁ rfl box₁ rows₁ lp₁
  refine ⟨s₀, s₁, greatest₀, greatest₁, ?_, ?_⟩
  · have lower : achieves (groupedBest cover r rows) (max s₀ s₁) := by
      obtain h | h := le_total s₀ s₁
      · rw [max_eq_right h]
        exact attainment 1 t₁ y₁ s₁ rfl box₁ rows₁
      · rw [max_eq_left h]
        exact attainment 0 t₀ y₀ s₀ rfl box₀ rows₀
    obtain ⟨actual, heq, hlo⟩ := lower
    have hup := upper actual ⟨actual, heq, le_rfl⟩
    rwa [le_antisymm hup hlo] at heq
  · intro offsets
    have parity (i : Fin (m + 1)) : A i % 2 = A 0 % 2 := by
      have h₄ := oriented_residue member off cap i
      rw [offsets i, offset_eq i, offset_eq 0] at h₄
      omega
    have shift (i : Fin (m + 1)) : (A i - 1) / 2 =
        (A i - 0) / 2 - (if A 0 % 2 = 0 then 1 else 0) := by
      have hp := parity i
      split <;> omega
    have compare (e f t : ℤ) (y : ↥(groups cover) → ℤ) (s d : ℤ)
        (hs : s = 4 * t + 2 * ∑ g, y g + (2 * e + p))
        (hbox : ∀ g, 0 ≤ y g ∧ y g ≤ cap g)
        (hrow : ∀ i, t + ∑ g, B i g * y g ≤ (A i - e) / 2)
        (hshift : ∀ i, (A i - e) / 2 + d = (A i - f) / 2) :
        (↑(s + 4 * d + 2 * (f - e)) : ℝ) ∈ residueValues cover r rows f := by
      refine ⟨((t + d : ℤ) : ℝ), fun g => (y g : ℝ), fun g => ?_, fun i => ?_, ?_⟩
      · change (0 : ℝ) ≤ (y g : ℝ) ∧ (y g : ℝ) ≤ (cap g : ℝ)
        exact_mod_cast hbox g
      · change (↑(t + d) : ℝ) + ∑ g, (B i g : ℝ) * (y g : ℝ) ≤
          (↑((A i - f) / 2) : ℝ)
        have h := hrow i
        have hd := hshift i
        exact_mod_cast (show (t + d) + ∑ g, B i g * y g ≤ (A i - f) / 2 by omega)
      · rw [hs]
        push_cast
        ring
    have real_row (y : ↥(groups cover) → ℝ) (i : Fin (m + 1)) :
        orientedRow member off cap y i = (orientedOffset member off cap i : ℝ) +
          2 * (∑ g, y g) - 4 * ∑ g, (B i g : ℝ) * y g := by
      unfold orientedRow
      congr 2
      apply Finset.sum_congr rfl
      intro g _
      change (if member i g ≠ member 0 g then (1 : ℝ) else 0) * y g =
        (↑(if member i g ≠ member 0 g then (1 : ℤ) else 0) : ℝ) * y g
      split <;> norm_num
    have optimal (e : ℤ) (s : ℤ) (eParity : ∀ i, A i % 2 = e)
        (greatest : IsGreatest (residueValues cover r rows e) (s : ℝ))
        (attained : achieves (groupedBest cover r rows) s) :
        IsGreatest (realScores cover r rows) (s : ℝ) := by
      let realCap := fun g => (cap g : ℝ)
      constructor
      · obtain ⟨y, hy, hrow⟩ := (cover_oriented_threshold cover r rows complete s).mp attained
        let yReal : ↥(groups cover) → ℝ := fun g => y g
        have yBounds : ∀ g, 0 ≤ yReal g ∧ yReal g ≤ realCap g := fun g => by
          change (0 : ℝ) ≤ (y g : ℝ) ∧ (y g : ℝ) ≤ (cap g : ℝ)
          exact_mod_cast hy g
        refine ⟨reflect member realCap yReal, reflect_bounds member realCap yReal yBounds, fun i => ?_⟩
        change (s : ℝ) ≤ originalRows member off (reflect member realCap yReal) i
        rw [orient_exact, real_row]
        have h : s ≤ 4 * (-(∑ g, B i g * y g)) + 2 * A i + p - 2 * (-(∑ g, y g)) :=
          (row_eq y i) ▸ hrow i
        have hs : (s : ℝ) ≤ 4 * (-(∑ g, (B i g : ℝ) * yReal g)) + 2 * (A i : ℝ) +
            (p : ℝ) - 2 * (-(∑ g, yReal g)) := by
          change (s : ℝ) ≤ 4 * (-(∑ g, (B i g : ℝ) * (y g : ℝ))) + 2 * (A i : ℝ) +
            (p : ℝ) - 2 * (-(∑ g, (y g : ℝ)))
          exact_mod_cast h
        change (s : ℝ) ≤ (orientedOffset member off cap i : ℝ) + 2 * (∑ g, yReal g) -
          4 * (∑ g, (B i g : ℝ) * yReal g)
        rw [offset_eq]
        push_cast
        linarith
      · intro w hw
        obtain ⟨x, hx, hrow⟩ := hw
        let y := reflect member realCap x
        let t := (w - 2 * (∑ g, y g) - (↑(2 * e + p) : ℝ)) / 4
        have row_bound (i : Fin (m + 1)) :
            t + ∑ g, (B i g : ℝ) * y g ≤ (↑((A i - e) / 2) : ℝ) := by
          have h : w ≤ originalRows member off x i := hrow i
          rw [← reflect_involutive member realCap x] at h
          rw [orient_exact, real_row] at h
          change w ≤ (orientedOffset member off cap i : ℝ) + 2 * (∑ g, y g) -
            4 * (∑ g, (B i g : ℝ) * y g) at h
          have hi := eParity i
          have he : 2 * ((A i - e) / 2) + e = A i := by omega
          have heReal : 2 * (↑((A i - e) / 2) : ℝ) + (e : ℝ) = (A i : ℝ) := by
            exact_mod_cast he
          have ht : t = (w - 2 * (∑ g, y g) - (↑(2 * e + p) : ℝ)) / 4 := rfl
          rw [offset_eq] at h
          push_cast at h ht
          linarith
        refine greatest.2 ⟨t, y, reflect_bounds member realCap x hx, row_bound, ?_⟩
        change w = 4 * t + 2 * (∑ g, y g) + (↑(2 * e + p) : ℝ)
        change w = 4 * ((w - 2 * (∑ g, y g) - (↑(2 * e + p) : ℝ)) / 4) +
          2 * (∑ g, y g) + (↑(2 * e + p) : ℝ)
        ring
    change (if A 0 % 2 = 0 then s₁ + 2 = s₀ else s₀ + 2 = s₁) ∧ _
    by_cases he : A 0 % 2 = 0
    · rw [ite_eq_left he]
      have h₀ : s₁ + 2 ≤ s₀ := by
        have H := greatest₀.2 (compare 1 0 t₁ y₁ s₁ 1 rfl box₁ rows₁ (by
          intro i
          have h := shift i
          rw [ite_eq_left he] at h
          omega))
        exact_mod_cast (show (↑(s₁ + 2) : ℝ) ≤ (s₀ : ℝ) by (convert H using 2; ring))
      have h₁ : s₀ - 2 ≤ s₁ := by
        have H := greatest₁.2 (compare 0 1 t₀ y₀ s₀ (-1) rfl box₀ rows₀ (by
          intro i
          have h := shift i
          rw [ite_eq_left he] at h
          omega))
        exact_mod_cast (show (↑(s₀ - 2) : ℝ) ≤ (s₁ : ℝ) by (convert H using 2; ring))
      refine ⟨by omega, ?_⟩
      rw [max_eq_left (show s₁ ≤ s₀ by omega)]
      exact optimal 0 s₀ (fun i => (parity i).trans he) greatest₀
        (attainment 0 t₀ y₀ s₀ rfl box₀ rows₀)
    · rw [ite_eq_right he]
      have h₁ : s₀ + 2 ≤ s₁ := by
        have H := greatest₁.2 (compare 0 1 t₀ y₀ s₀ 0 rfl box₀ rows₀ (by
          intro i
          have h := shift i
          rw [ite_eq_right he] at h
          omega))
        exact_mod_cast (show (↑(s₀ + 2) : ℝ) ≤ (s₁ : ℝ) by (convert H using 2; ring))
      have h₀ : s₁ - 2 ≤ s₀ := by
        have H := greatest₀.2 (compare 1 0 t₁ y₁ s₁ 0 rfl box₁ rows₁ (by
          intro i
          have h := shift i
          rw [ite_eq_right he] at h
          omega))
        exact_mod_cast (show (↑(s₁ - 2) : ℝ) ≤ (s₀ : ℝ) by (convert H using 2; ring))
      refine ⟨by omega, ?_⟩
      rw [max_eq_right (show s₀ ≤ s₁ by omega)]
      exact optimal 1 s₁ (fun i => by have hp := parity i; omega) greatest₁
        (attainment 1 t₁ y₁ s₁ rfl box₁ rows₁)

end D5.S3.Combinatorics.Polycubes.IntervalGroupedScore

namespace D5.S3.Combinatorics.Polycubes

export _root_.D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
  (interval_height_optimization row_minimum_attained oriented_residue cover_oriented_threshold)

end D5.S3.Combinatorics.Polycubes
