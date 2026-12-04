/- GID: D5/S3/Geometry/UnitQuaternions/NoisyPuncturedParity
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/NoisyPuncturedParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Measured deletion total variation controls observable signed mass error with parity-dependent sharp constants. -/
import D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
open D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity (Route antisym pageMass toggle toggleInv)


namespace CubePath

abbrev Route (m : ℕ) := Finset (Fin m)

/-- Toggle the coordinates in the given order. -/
def follow {m : ℕ} : List (Fin m) → Route m → Route m
  | [], s => s
  | i :: l, s => follow l (toggle i s)

private theorem mem_follow {m : ℕ} (l : List (Fin m)) (h : l.Nodup) (s : Route m) (j : Fin m) :
    j ∈ follow l s ↔ (j ∈ s ↔ j ∉ l) := by
  induction l generalizing s with
  | nil => simp [follow]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    by_cases hji : j = i
    · subst j
      by_cases hs : i ∈ s <;> simp [follow, ih hl, toggle, hi, hs]
    · by_cases hs : i ∈ s <;> simp [follow, ih hl, toggle, hji, hs]

/-- Summed variation along a path with no repeated coordinate. -/
private theorem path_inequality {m : ℕ} (f : Route m → ℝ) (l : List (Fin m)) (h : l.Nodup) :
    (∑ s : Route m, |f s - f (follow l s)|) ≤
      ∑ i ∈ l.toFinset, ∑ s : Route m, |f s - f (toggle i s)| := by
  classical
  induction l with
  | nil => simp [follow]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    let e : Route m ≃ Route m := ⟨toggle i, toggle i, toggleInv i, toggleInv i⟩
    have reindex :
        (∑ s : Route m, |f (toggle i s) - f (follow l (toggle i s))|) =
          ∑ s : Route m, |f s - f (follow l s)| :=
      e.sum_comp (fun s => |f s - f (follow l s)|)
    have hnot : i ∉ l.toFinset := by simpa using hi
    have hcons : (i :: l).toFinset = insert i l.toFinset := by
      ext j
      simp
    calc
      (∑ s : Route m, |f s - f (follow (i :: l) s)|) ≤
          ∑ s : Route m, (|f s - f (toggle i s)| + |f (toggle i s) - f (follow l (toggle i s))|) := by
        apply Finset.sum_le_sum
        intro s _
        exact abs_sub_le _ _ _
      _ = (∑ s : Route m, |f s - f (toggle i s)|) +
          (∑ s : Route m, |f s - f (follow l s)|) := by
        rw [Finset.sum_add_distrib, reindex]
      _ ≤ (∑ s : Route m, |f s - f (toggle i s)|) +
          ∑ j ∈ l.toFinset, ∑ s : Route m, |f s - f (toggle j s)| :=
        add_le_add (le_refl _) (ih hl)
      _ = _ := by rw [hcons, Finset.sum_insert hnot]

/-- Opposite-corner variation is bounded by the sum of coordinate variations. -/
private theorem opposite_corner_path_inequality {m : ℕ} (f : Route m → ℝ) :
    (∑ s : Route m, |f s - f sᶜ|) ≤
      ∑ i : Fin m, ∑ s : Route m, |f s - f (toggle i s)| := by
  classical
  let l := (Finset.univ : Finset (Fin m)).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hcompl (s : Route m) : follow l s = sᶜ := by
    ext j
    rw [mem_follow l hl s j]
    simp [l]
  have h := path_inequality f l hl
  simp_rw [hcompl] at h
  simpa [l] using h


end CubePath

namespace Walsh

abbrev Route (m : ℕ) := Finset (Fin m)

def character {m : ℕ} (A x : Route m) : ℝ :=
  (-1 : ℝ) ^ (A ∩ x).card

private theorem character_comm {m : ℕ} (A x : Route m) : character A x = character x A := by
  simp [character, Finset.inter_comm]

theorem character_sq {m : ℕ} (A x : Route m) : character A x ^ 2 = 1 := by
  unfold character
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem character_tau {m : ℕ} (A x : Route m) (i : Fin m) :
    character A (toggle i x) = if i ∈ A then -character A x else character A x := by
  by_cases hA : i ∈ A
  · have eq : A ∩ toggle i x = toggle i (A ∩ x) := by
      by_cases hx : i ∈ x
      · ext j
        simp [toggle, hA, hx]
        tauto
      · ext j
        simp [toggle, hA, hx]
    rw [ite_eq_left hA]
    unfold character
    rw [eq]
    by_cases h : i ∈ A ∩ x
    · have hc : ((A ∩ x).erase i).card + 1 = (A ∩ x).card := by
        rw [← Finset.card_insert_of_notMem (by simp : i ∉ (A ∩ x).erase i),
          Finset.insert_erase h]
      rw [toggle, ite_eq_left h, ← hc, pow_succ]
      ring
    · rw [toggle, ite_eq_right h, Finset.card_insert_of_notMem h, pow_succ]
      ring
  · have eq : A ∩ toggle i x = A ∩ x := by
      by_cases hx : i ∈ x <;> ext j <;> by_cases hj : j = i <;>
        simp_all [toggle, Finset.mem_inter]
    simp [character, hA, eq]

/-- Unnormalized real Walsh characters form an orthogonal system. -/
private theorem character_orthogonal {m : ℕ} (A B : Route m) :
    (∑ x : Route m, character A x * character B x) =
      if A = B then (2 : ℝ) ^ m else 0 := by
  classical
  by_cases hAB : A = B
  · subst B
    simp only [ite_true, ← pow_two, character_sq, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right hAB]
    obtain ⟨i, hi⟩ : ∃ i : Fin m, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra! h
      exact hAB (Finset.ext h)
    let e : Route m ≃ Route m := ⟨toggle i, toggle i, toggleInv i, toggleInv i⟩
    have point (x : Route m) :
        character A (toggle i x) * character B (toggle i x) =
          -(character A x * character B x) := by
      rw [character_tau, character_tau]
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all
    have hs := e.sum_comp (fun x => character A x * character B x)
    change (∑ x : Route m, character A (toggle i x) * character B (toggle i x)) = _ at hs
    simp_rw [point, Finset.sum_neg_distrib] at hs
    linarith

private theorem character_orthogonal_dual {m : ℕ} (x y : Route m) :
    (∑ A : Route m, character A x * character A y) =
      if x = y then (2 : ℝ) ^ m else 0 := by
  simpa only [character_comm x, character_comm y] using character_orthogonal x y

/-- Fourier coefficients with counting measure (without a normalization factor). -/
def fourier {m : ℕ} (f : Route m → ℝ) (A : Route m) : ℝ :=
  ∑ x : Route m, f x * character A x

private theorem fourier_inversion {m : ℕ} (f : Route m → ℝ) (x : Route m) :
    (∑ A : Route m, fourier f A * character A x) = (2 : ℝ) ^ m * f x := by
  classical
  calc
    (∑ A : Route m, fourier f A * character A x)
        = ∑ A : Route m, ∑ y : Route m, f y * (character A y * character A x) := by
            simp only [fourier, Finset.sum_mul, mul_assoc]
    _ = ∑ y : Route m, f y * (∑ A : Route m, character A y * character A x) := by
          rw [Finset.sum_comm]
          simp_rw [Finset.mul_sum]
    _ = (2 : ℝ) ^ m * f x := by
          simp_rw [character_orthogonal_dual, mul_ite, mul_zero]
          simp [mul_comm]

/-- Parseval's identity for the unnormalized Walsh transform. -/
private theorem parseval {m : ℕ} (f : Route m → ℝ) :
    (∑ A : Route m, fourier f A ^ 2) = (2 : ℝ) ^ m * ∑ x : Route m, f x ^ 2 := by
  calc
    (∑ A : Route m, fourier f A ^ 2)
        = ∑ A : Route m, (∑ x : Route m, f x * character A x) * fourier f A := by
            simp only [pow_two, fourier]
    _ = ∑ x : Route m, f x * (∑ A : Route m, fourier f A * character A x) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro A _
          ring
    _ = (2 : ℝ) ^ m * ∑ x : Route m, f x ^ 2 := by
          simp_rw [fourier_inversion, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring

theorem character_compl {m : ℕ} (A x : Route m) :
    character A xᶜ = (-1 : ℝ) ^ A.card * character A x := by
  have eq : A ∩ xᶜ = A \ x := (Finset.sdiff_eq_inter_compl A x).symm
  have product : character A xᶜ * character A x = (-1 : ℝ) ^ A.card := by
    unfold character
    rw [eq, ← pow_add, Finset.card_sdiff_add_card_inter]
  calc
    character A xᶜ = (character A xᶜ * character A x) * character A x := by
      rw [mul_assoc, ← pow_two, character_sq, mul_one]
    _ = _ := by rw [product]

private theorem fourier_empty {m : ℕ} (f : Route m → ℝ) :
    fourier f ∅ = ∑ x : Route m, f x := by
  simp [fourier, character]

private theorem fourier_odd_eq_zero {m : ℕ} (f : Route m → ℝ)
    (h : ∀ x, f xᶜ = f x) (A : Route m) (hA : Odd A.card) :
    fourier f A = 0 := by
  let e : Route m ≃ Route m := ⟨fun x => xᶜ, fun x => xᶜ, compl_compl, compl_compl⟩
  have hs := e.sum_comp (fun x => f x * character A x)
  change (∑ x : Route m, f xᶜ * character A xᶜ) = fourier f A at hs
  simp_rw [h, character_compl, hA.neg_one_pow, neg_one_mul, mul_neg,
    Finset.sum_neg_distrib] at hs
  change -fourier f A = fourier f A at hs
  linarith

private theorem fourier_tau {m : ℕ} (f : Route m → ℝ) (i : Fin m) (A : Route m) :
    fourier (fun x => f (toggle i x)) A =
      if i ∈ A then -fourier f A else fourier f A := by
  let e : Route m ≃ Route m := ⟨toggle i, toggle i, toggleInv i, toggleInv i⟩
  have hs := e.sum_comp (fun x => f (toggle i x) * character A x)
  change (∑ x : Route m, f (toggle i (toggle i x)) * character A (toggle i x)) =
    fourier (fun x => f (toggle i x)) A at hs
  have inv (x : Route m) : toggle i (toggle i x) = x := toggleInv i x
  simp_rw [inv, character_tau] at hs
  rw [← hs]
  by_cases hi : i ∈ A <;> simp [hi, fourier]

private theorem fourier_difference {m : ℕ} (f : Route m → ℝ) (i : Fin m) (A : Route m) :
    fourier (fun x => f x - f (toggle i x)) A =
      if i ∈ A then 2 * fourier f A else 0 := by
  have hd : fourier (fun x => f x - f (toggle i x)) A =
      fourier f A - fourier (fun x => f (toggle i x)) A := by
    simp [fourier, sub_mul, Finset.sum_sub_distrib]
  rw [hd, fourier_tau]
  by_cases hi : i ∈ A
  · simp [hi]
    ring
  · simp [hi]

/-- Exact spectral formula for the oriented edge energy. -/
private theorem edge_energy {m : ℕ} (f : Route m → ℝ) :
    (2 : ℝ) ^ m * (∑ i : Fin m, ∑ x : Route m, (f x - f (toggle i x)) ^ 2) =
      ∑ A : Route m, 4 * (A.card : ℝ) * fourier f A ^ 2 := by
  classical
  calc
    _ = ∑ i : Fin m, ∑ A : Route m, fourier (fun x => f x - f (toggle i x)) A ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [parseval]
    _ = ∑ A : Route m, ∑ i : Fin m,
          (if i ∈ A then 2 * fourier f A else 0) ^ 2 := by
      simp_rw [fourier_difference]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      have hp (i : Fin m) :
          (if i ∈ A then 2 * fourier f A else 0) ^ 2 =
            if i ∈ A then (2 * fourier f A) ^ 2 else 0 := by
        by_cases hi : i ∈ A <;> simp [hi]
      simp_rw [hp]
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter (fun i : Fin m => i ∈ A)) = A := by
        ext i
        simp
      rw [hf, Finset.sum_const, nsmul_eq_mul]
      ring

/-- On the antipodally symmetric, mean-zero subspace the oriented edge energy
is at least eight times the squared counting-measure norm. -/
private theorem antipodal_spectral_gap {m : ℕ} (f : Route m → ℝ)
    (h : ∀ x, f xᶜ = f x) (hmean : (∑ x : Route m, f x) = 0) :
    8 * (∑ x : Route m, f x ^ 2) ≤
      ∑ i : Fin m, ∑ x : Route m, (f x - f (toggle i x)) ^ 2 := by
  have bound (A : Route m) : 8 * fourier f A ^ 2 ≤
      4 * (A.card : ℝ) * fourier f A ^ 2 := by
    by_cases hc : 2 ≤ A.card
    · have hc' : (2 : ℝ) ≤ A.card := by exact_mod_cast hc
      have hm := mul_nonneg (show 0 ≤ 4 * (A.card : ℝ) - 8 by linarith)
        (sq_nonneg (fourier f A))
      linarith
    · have hz : fourier f A = 0 := by
        by_cases he : A.card = 0
        · rw [Finset.card_eq_zero.mp he, fourier_empty, hmean]
        · have hOne : A.card = 1 := by omega
          exact fourier_odd_eq_zero f h A (by rw [hOne]; decide)
      simp [hz]
  have inequality : (∑ A : Route m, 8 * fourier f A ^ 2) ≤
      ∑ A : Route m, 4 * (A.card : ℝ) * fourier f A ^ 2 :=
    Finset.sum_le_sum (fun A _ => bound A)
  rw [← Finset.mul_sum, parseval, ← edge_energy] at inequality
  have hpos : 0 < (2 : ℝ) ^ m := by positivity
  apply le_of_mul_le_mul_left _ hpos
  calc
    (2 : ℝ) ^ m * (8 * ∑ x : Route m, f x ^ 2)
        = 8 * ((2 : ℝ) ^ m * ∑ x : Route m, f x ^ 2) := by ring
    _ ≤ _ := inequality


end Walsh

namespace DiscreteCoarea

open MeasureTheory Set

variable {X : Type*}

/-- The number of edge occurrences having exactly one endpoint in `S`.
An undirected edge is stored as a pair in either order. -/
def boundaryCard [DecidableEq X] (edges : Multiset (X × X)) (S : Finset X) : ℕ :=
  (edges.filter fun e => (e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S)).card

/-- The sum of absolute differences over the edge multiset. -/
noncomputable def edgeVariation (edges : Multiset (X × X)) (f : X → ℝ) : ℝ :=
  (edges.map fun e => |f e.1 - f e.2|).sum

/-- The strict upper level set at `t`. -/
noncomputable def strictUpper [Fintype X] (f : X → ℝ) (t : ℝ) : Finset X := by
  classical
  exact Finset.univ.filter fun x => t < f x

/-- The strict lower level set at `t`. -/
noncomputable def strictLower [Fintype X] (f : X → ℝ) (t : ℝ) : Finset X := by
  classical
  exact Finset.univ.filter fun x => f x < t

@[simp] theorem mem_strictUpper [Fintype X] {f : X → ℝ} {t : ℝ} {x : X} :
    x ∈ strictUpper f t ↔ t < f x := by
  simp [strictUpper]

@[simp] theorem mem_strictLower [Fintype X] {f : X → ℝ} {t : ℝ} {x : X} :
    x ∈ strictLower f t ↔ f x < t := by
  simp [strictLower]

/-- Each strict side of a median contains at most half of the vertices. -/
def IsMedian [Fintype X] (f : X → ℝ) (c : ℝ) : Prop :=
  2 * (strictUpper f c).card ≤ Fintype.card X ∧
    2 * (strictLower f c).card ≤ Fintype.card X

/-- The strict upper level set, extended by the empty set for negative thresholds. -/
noncomputable def nonnegLevel [Fintype X] (g : X → ℝ) (t : ℝ) : Finset X := by
  classical
  exact Finset.univ.filter fun x => t ∈ Ico 0 (g x)

@[simp] theorem mem_nonnegLevel [Fintype X] {g : X → ℝ} {t : ℝ} {x : X} :
    x ∈ nonnegLevel g t ↔ 0 ≤ t ∧ t < g x := by
  simp [nonnegLevel]

private noncomputable def intervalIndicator (a b : ℝ) : ℝ → ℝ :=
  (Ico a b).indicator 1

private theorem integrable_intervalIndicator (a b : ℝ) :
    Integrable (intervalIndicator a b) := by
  exact (integrable_indicator_iff measurableSet_Ico).2
    (integrableOn_const (C := (1 : ℝ)) measure_Ico_lt_top.ne)

private theorem integral_intervalIndicator {a b : ℝ} (hab : a ≤ b) :
    (∫ t, intervalIndicator a b t) = b - a := by
  rw [intervalIndicator, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico_of_le hab]

private theorem card_nonnegLevel_eq_sum [Fintype X] (g : X → ℝ) (t : ℝ) :
    ((nonnegLevel g t).card : ℝ) = ∑ x, intervalIndicator 0 (g x) t := by
  classical
  rw [nonnegLevel, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : t ∈ Ico 0 (g x) <;> simp [intervalIndicator, Set.indicator, hx]

/-- The integral of the strict level-set cardinality of a nonnegative function
is its vertex sum. -/
private theorem integral_levelCard [Fintype X] (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    Integrable (fun t => ((nonnegLevel g t).card : ℝ)) ∧
      (∫ t, ((nonnegLevel g t).card : ℝ)) = ∑ x, g x := by
  simp only [card_nonnegLevel_eq_sum]
  have hint (x : X) : Integrable (intervalIndicator 0 (g x)) :=
    integrable_intervalIndicator _ _
  refine ⟨integrable_finsetSum _ (fun x _ => hint x), ?_⟩
  rw [integral_finsetSum _ (fun x _ => hint x)]
  simp_rw [integral_intervalIndicator (hg _), sub_zero]

private theorem crosses_iff [Fintype X] {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (a b : X) (t : ℝ) :
    (a ∈ nonnegLevel g t ∧ b ∉ nonnegLevel g t ∨
      b ∈ nonnegLevel g t ∧ a ∉ nonnegLevel g t) ↔
    t ∈ Ico (min (g a) (g b)) (max (g a) (g b)) := by
  have ordered (u v : X) (huv : g u ≤ g v) :
      (u ∈ nonnegLevel g t ∧ v ∉ nonnegLevel g t ∨
        v ∈ nonnegLevel g t ∧ u ∉ nonnegLevel g t) ↔ g u ≤ t ∧ t < g v := by
    simp only [mem_nonnegLevel]
    constructor
    · rintro (⟨⟨ht, htu⟩, hnv⟩ | ⟨⟨ht, htv⟩, hnu⟩)
      · exact (hnv ⟨ht, htu.trans_le huv⟩).elim
      · exact ⟨le_of_not_gt (fun htu => hnu ⟨ht, htu⟩), htv⟩
    · rintro ⟨hut, htv⟩
      exact Or.inr ⟨⟨(hg u).trans hut, htv⟩, fun h => (not_lt_of_ge hut) h.2⟩
  rcases le_total (g a) (g b) with hab | hba
  · simpa [min_eq_left hab, max_eq_right hab] using ordered a b hab
  · simpa [min_eq_right hba, max_eq_left hba, or_comm] using ordered b a hba

private theorem boundaryCard_cons_level [Fintype X] [DecidableEq X] {g : X → ℝ}
    (hg : ∀ x, 0 ≤ g x) (e : X × X) (edges : Multiset (X × X)) (t : ℝ) :
    (boundaryCard (e ::ₘ edges) (nonnegLevel g t) : ℝ) =
      intervalIndicator (min (g e.1) (g e.2)) (max (g e.1) (g e.2)) t +
        (boundaryCard edges (nonnegLevel g t) : ℝ) := by
  have hcross := crosses_iff hg e.1 e.2 t
  by_cases ht : t ∈ Ico (min (g e.1) (g e.2)) (max (g e.1) (g e.2))
  · simp only [boundaryCard, Multiset.filter_cons, ite_eq_left (hcross.mpr ht), intervalIndicator,
      Set.indicator_of_mem ht, Multiset.card_add, Multiset.card_singleton, Nat.cast_add,
      Nat.cast_one, Pi.one_apply]
  · simp only [boundaryCard, Multiset.filter_cons, ite_eq_right (mt hcross.mp ht),
      intervalIndicator, Set.indicator_of_notMem ht, zero_add]

/-- The integral of the boundaries of the strict level sets of a nonnegative function
is its edge variation. -/
private theorem integral_boundaryCard [Fintype X] [DecidableEq X] (edges : Multiset (X × X))
    (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    Integrable (fun t => (boundaryCard edges (nonnegLevel g t) : ℝ)) ∧
      (∫ t, (boundaryCard edges (nonnegLevel g t) : ℝ)) = edgeVariation edges g := by
  induction edges using Multiset.induction_on with
  | empty => simp [boundaryCard, edgeVariation]
  | cons e edges ih =>
    simp only [boundaryCard_cons_level hg, edgeVariation, Multiset.map_cons, Multiset.sum_cons]
    have he := integrable_intervalIndicator (min (g e.1) (g e.2)) (max (g e.1) (g e.2))
    refine ⟨he.add ih.1, ?_⟩
    rw [integral_add he ih.1, ih.2, integral_intervalIndicator (min_le_max)]
    change _ + edgeVariation edges g = _ + edgeVariation edges g
    congr 1
    rcases le_total (g e.1) (g e.2) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Integrating cut expansion bounds the vertex sum of a nonnegative function. -/
private theorem l1_le_of_nonnegLevel_expansion [Fintype X] [DecidableEq X] (edges : Multiset (X × X))
    (g : X → ℝ) (h : ℝ) (hg : ∀ x, 0 ≤ g x)
    (hexpand : ∀ t > 0,
      h * ((nonnegLevel g t).card : ℝ) ≤ (boundaryCard edges (nonnegLevel g t) : ℝ)) :
    h * (∑ x, g x) ≤ edgeVariation edges g := by
  obtain ⟨hcard, hsum⟩ := integral_levelCard g hg
  obtain ⟨hboundary, hvariation⟩ := integral_boundaryCard edges g hg
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hle : (fun t => h * ((nonnegLevel g t).card : ℝ)) ≤ᵐ[volume]
      (fun t => (boundaryCard edges (nonnegLevel g t) : ℝ)) := by
    filter_upwards [hne] with t ht
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · have hempty : nonnegLevel g t = ∅ := by
        ext x
        simp [not_le.mpr hneg]
      simp [hempty]
    · exact hexpand t hpos
  have hIntegral := integral_mono_ae (hcard.const_mul h) hboundary hle
  rwa [integral_const_mul, hsum, hvariation] at hIntegral

private theorem abs_sub_eq_parts (a b : ℝ) :
    |a - b| = |a⁺ - b⁺| + |a⁻ - b⁻| := by
  have ordered (u v : ℝ) (huv : u ≤ v) : |u - v| = |u⁺ - v⁺| + |u⁻ - v⁻| := by
    rw [abs_of_nonpos (sub_nonpos.mpr huv),
      abs_of_nonpos (sub_nonpos.mpr (posPart_mono huv)),
      abs_of_nonneg (sub_nonneg.mpr (negPart_anti huv))]
    linarith [posPart_sub_negPart u, posPart_sub_negPart v]
  rcases le_total a b with hab | hba
  · exact ordered a b hab
  · rw [abs_sub_comm a b, abs_sub_comm a⁺ b⁺, abs_sub_comm a⁻ b⁻]
    exact ordered b a hba

/-- Expansion of the strict upper levels above `c` and the strict lower levels below
`c` gives the L1 bound around `c`. -/
private theorem l1_median_le_of_level_expansion [Fintype X] [DecidableEq X]
    (edges : Multiset (X × X)) (f : X → ℝ) (c h : ℝ)
    (hupper : ∀ t > c,
      h * ((strictUpper f t).card : ℝ) ≤ (boundaryCard edges (strictUpper f t) : ℝ))
    (hlower : ∀ t < c,
      h * ((strictLower f t).card : ℝ) ≤ (boundaryCard edges (strictLower f t) : ℝ)) :
    h * (∑ x, |f x - c|) ≤ edgeVariation edges f := by
  let gPos (x : X) := (f x - c)⁺
  let gNeg (x : X) := (f x - c)⁻
  have hpos := l1_le_of_nonnegLevel_expansion edges gPos h
    (fun x => posPart_nonneg (f x - c)) (by
      intro t ht
      have hlevel : nonnegLevel gPos t = strictUpper f (c + t) := by
        ext x
        simp only [mem_nonnegLevel, mem_strictUpper, ht.le, true_and]
        change t < max (f x - c) 0 ↔ c + t < f x
        rw [lt_max_iff, or_iff_left (not_lt_of_ge ht.le)]
        constructor <;> intro hx <;> linarith
      rw [hlevel]
      exact hupper (c + t) (by linarith))
  have hneg := l1_le_of_nonnegLevel_expansion edges gNeg h
    (fun x => negPart_nonneg (f x - c)) (by
      intro t ht
      have hlevel : nonnegLevel gNeg t = strictLower f (c - t) := by
        ext x
        simp only [mem_nonnegLevel, mem_strictLower, ht.le, true_and]
        change t < max (-(f x - c)) 0 ↔ f x < c - t
        rw [lt_max_iff, or_iff_left (not_lt_of_ge ht.le)]
        constructor <;> intro hx <;> linarith
      rw [hlevel]
      exact hlower (c - t) (by linarith))
  have hvertices : (∑ x, |f x - c|) = (∑ x, gPos x) + (∑ x, gNeg x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (posPart_add_negPart (f x - c)).symm
  have hedges : edgeVariation edges f = edgeVariation edges gPos + edgeVariation edges gNeg := by
    unfold edgeVariation
    rw [← Multiset.sum_map_add]
    congr 1
    apply Multiset.map_congr rfl
    intro e _
    simpa only [gPos, gNeg, sub_sub_sub_cancel_right] using
      abs_sub_eq_parts (f e.1 - c) (f e.2 - c)
  rw [hvertices, hedges, mul_add]
  exact add_le_add hpos hneg

/-- Only strict level sets on the two sides of the median enter the coarea integral. -/
private theorem l1_median_le [Fintype X] [DecidableEq X] (edges : Multiset (X × X))
    (f : X → ℝ) (c h : ℝ) (hc : IsMedian f c)
    (upper : ∀ t, 2*(strictUpper f t).card ≤ Fintype.card X →
      h*((strictUpper f t).card : ℝ) ≤ (boundaryCard edges (strictUpper f t) : ℝ))
    (lower : ∀ t, 2*(strictLower f t).card ≤ Fintype.card X →
      h*((strictLower f t).card : ℝ) ≤ (boundaryCard edges (strictLower f t) : ℝ)) :
    h * (∑ x, |f x - c|) ≤ edgeVariation edges f := by
  apply l1_median_le_of_level_expansion edges f c h
  · intro t ht
    apply upper
    have sub : strictUpper f t ⊆ strictUpper f c := fun _ hx =>
      mem_strictUpper.mpr (ht.trans (mem_strictUpper.mp hx))
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans hc.1
  · intro t ht
    apply lower
    have sub : strictLower f t ⊆ strictLower f c := fun _ hx =>
      mem_strictLower.mpr ((mem_strictLower.mp hx).trans ht)
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans hc.2

end DiscreteCoarea

def spin {m : ℕ} (s : Route m) : ℝ := (-1:ℝ)^s.card
def twist {m : ℕ} (w : Route m→ℝ) (s : Route m) := spin s * antisym w s

def fullTV {m : ℕ} (w : Route m→ℝ) : ℝ := (∑ s, |pageMass w false s-pageMass w true s|)/2

/-- The actual TV of the two laws after deleting i, with the state s_i=0 chosen
once per fiber. Both summands on each page are kept in the same two-route fiber. -/
def deletionTV {m : ℕ} (w : Route m→ℝ) (i : Fin m) : ℝ :=
  (∑ s : Route m, if i∈s then 0 else
    |(pageMass w false s + pageMass w false (insert i s))-
      (pageMass w true s + pageMass w true (insert i s))|)/2

private theorem spin_flip {m : ℕ} (i : Fin m) (s : Route m) : spin (toggle i s) = -spin s := by
  by_cases h : i∈s
  · have restore := Finset.insert_erase h
    have card : (s.erase i).card+1=s.card := by rw [←Finset.card_insert_of_notMem (show i∉s.erase i by simp),restore]
    simp only [toggle,ite_eq_left h,spin]
    rw [←card,pow_succ]
    ring
  · simp [toggle,h,spin,Finset.card_insert_of_notMem h,pow_succ]

private theorem abs_spin {m : ℕ} (s : Route m) : |spin s|=1 := by simp [spin,abs_pow]

private theorem spin_compl {m : ℕ} (s : Route m) : spin sᶜ=(-1:ℝ)^m * spin s := by
  have card : sᶜ.card+s.card=m := by simp
  have prod : spin sᶜ * spin s = (-1:ℝ)^m := by unfold spin; rw [←pow_add,card]
  have sq : spin s*spin s=1 := by unfold spin; rw [←mul_pow];simp
  calc
    _ = spin sᶜ*(spin s*spin s) := by rw [sq,mul_one]
    _ = _ := by rw [←mul_assoc,prod]

private theorem antipodal {m : ℕ} (w : Route m→ℝ) (s : Route m) :
    twist w sᶜ = -((-1:ℝ)^m) * twist w s := by
  simp [twist,antisym,spin_compl]
  ring

private theorem edge {m : ℕ} (w : Route m→ℝ) (i : Fin m) (s : Route m) :
    |twist w s-twist w (toggle i s)|=|antisym w s+antisym w (toggle i s)| := by
  have e : twist w s-twist w (toggle i s)=spin s*(antisym w s+antisym w (toggle i s)) := by
    unfold twist;rw [spin_flip];ring
  rw [e,abs_mul,abs_spin,one_mul]

private def halfEdge {m : ℕ} (w : Route m→ℝ) (i : Fin m) (s : Route m) :=
  if i∈s then 0 else |antisym w s+antisym w (insert i s)|

private theorem half_sum {m : ℕ} (w : Route m→ℝ) (i : Fin m) :
    (∑ s, halfEdge w i s) = 2*deletionTV w i := by
  unfold deletionTV
  have f (s : Route m) : halfEdge w i s =
      (if i∈s then 0 else |(pageMass w false s+pageMass w false (insert i s))-
        (pageMass w true s+pageMass w true (insert i s))|) := by
    by_cases hi : i∈s
    · simp [halfEdge,hi]
    · simp only [halfEdge,pageMass,hi,ite_false,ite_true,Bool.false_eq_true,antisym]
      congr 1
      ring
  simp_rw [f]
  ring

private theorem edge_total {m : ℕ} (w : Route m→ℝ) (i : Fin m) :
    (∑ s, |twist w s-twist w (toggle i s)|) = 4*deletionTV w i := by
  have point (s : Route m) : |twist w s-twist w (toggle i s)| =
      halfEdge w i s+halfEdge w i (toggle i s) := by
    rw [edge]
    by_cases h : i∈s <;> simp [halfEdge,toggle,h,add_comm]
  let perm : Route m ≃ Route m := ⟨toggle i,toggle i,toggleInv i,toggleInv i⟩
  have sumperm : (∑ s, halfEdge w i (toggle i s))=∑ s, halfEdge w i s := perm.sum_comp _
  simp_rw [point,Finset.sum_add_distrib,sumperm,half_sum]
  ring


private def below {X : Type} [Fintype X] (f : X→ℝ) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => f x<t)).card
private def atMost {X : Type} [Fintype X] (f : X→ℝ) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => f x≤t)).card
private def above {X : Type} [Fintype X] (f : X→ℝ) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => t<f x)).card

/-- An attained rank threshold with at least k observations on or below it and fewer
than k observations strictly below it. Repeated values may straddle the central rank. -/
private theorem rank_cut {X : Type} [Fintype X] [Nonempty X] (f : X→ℝ)
    {k : ℕ} (pos : 0<k) (cap : k≤Fintype.card X) :
    ∃ c : ℝ, below f c < k ∧ k ≤ atMost f c := by
  classical
  let U := (Finset.univ : Finset X).image f
  have neU : U.Nonempty := Finset.univ_nonempty.image _
  have memU (x : X) : f x∈U := Finset.mem_image_of_mem _ (Finset.mem_univ x)
  let m := U.max' neU
  have all (x : X) : f x≤m := Finset.le_max' _ _ (memU x)
  have maxBound : atMost f m=Fintype.card X := by simp [atMost,all]
  let cand := U.filter (fun t => k≤atMost f t)
  have nec : cand.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨Finset.max'_mem _ _,by simpa [maxBound] using cap⟩⟩
  let c := cand.min' nec
  have chosen := Finset.mem_filter.mp (show c∈cand from Finset.min'_mem _ _)
  refine ⟨c,?_,chosen.2⟩
  by_contra! hc
  let B := Finset.univ.filter (fun x => f x<c)
  have neB : B.Nonempty := Finset.card_pos.mp (pos.trans_le hc)
  let V := B.image f
  have neV : V.Nonempty := neB.image _
  let v := V.max' neV
  obtain ⟨x,hx,ident⟩ := Finset.mem_image.mp (show v∈V from Finset.max'_mem _ _)
  have vc : v<c := ident ▸ (Finset.mem_filter.mp hx).2
  have cover : B ⊆ Finset.univ.filter (fun x => f x≤v) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.le_max' _ _ (Finset.mem_image_of_mem _ hy)⟩
  have enough : k ≤ atMost f v := hc.trans (Finset.card_le_card cover)
  have inC : v∈cand := Finset.mem_filter.mpr ⟨ident ▸ memU x,enough⟩
  exact (not_le_of_gt vc) (Finset.min'_le _ _ inC)

private theorem median_exists {X : Type} [Fintype X] [Nonempty X] (f : X→ℝ) :
    ∃ c : ℝ, 2*below f c≤Fintype.card X ∧ 2*above f c≤Fintype.card X := by
  classical
  let n := Fintype.card X
  have hn : 0<n := Fintype.card_pos
  let k := (n+1)/2
  obtain ⟨c,under,upperRank⟩ := rank_cut f (k:=k) (by unfold k;omega) (by change k≤n;unfold k;omega)
  have sum : atMost f c + above f c=n := by
    have h := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset X)) (p:=fun x => f x≤c)
    simpa [atMost,above,n] using h
  change below f c< (n+1)/2 at under
  change (n+1)/2 ≤ atMost f c at upperRank
  exact ⟨c,by change _≤n;omega,by change _≤n;omega⟩


private theorem even_bound {m : ℕ} (w : Route m→ℝ) (hm : Even m)
    (path : ∀ f : Route m→ℝ, (∑ s, |f s-f sᶜ|)≤∑ i : Fin m,∑ s, |f s-f (toggle i s)|) :
    fullTV w ≤ ∑ i : Fin m, deletionTV w i := by
  have obs := path (twist w)
  have val (s : Route m) : |twist w s-twist w sᶜ|=2*|antisym w s| := by
    rw [antipodal,hm.neg_one_pow]
    have eql : twist w s - -(1:ℝ)*twist w s = 2*twist w s := by ring
    rw [eql,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),twist,abs_mul,abs_spin,one_mul]
  simp_rw [val,edge_total] at obs
  rw [←Finset.mul_sum,←Finset.mul_sum] at obs
  change (∑ s : Route m, |antisym w s|)/2 ≤ ∑ i, deletionTV w i
  linarith


def indicator {m : ℕ} (A : Finset (Route m)) (s : Route m) : ℝ := if s∈A then 1 else 0

private theorem indicator_sum {m : ℕ} (A : Finset (Route m)) :
    (∑ s, indicator A s) = A.card := by
  classical
  simp [indicator]

/-- The directed gradient counts each crossing edge in both directions. -/
def cut {m : ℕ} (A : Finset (Route m)) : ℝ :=
  ∑ i : Fin m, ∑ s, (indicator A s-indicator A (toggle i s))^2

private theorem antipodal_cut_density {m : ℕ}
    (gap : ∀ f : Route m→ℝ, (∀ s, f sᶜ=f s) → (∑ s, f s)=0 →
      8*(∑ s, (f s)^2) ≤ ∑ i : Fin m, ∑ s, (f s-f (toggle i s))^2)
    (A : Finset (Route m)) (sym : ∀ s, s∈A ↔ sᶜ∈A)
    : 8*((A.card:ℝ)-(A.card:ℝ)*(A.card/(Fintype.card (Route m):ℝ))) ≤ cut A := by
  classical
  let N : ℝ := Fintype.card (Route m)
  let a : ℝ := A.card
  have Npos : 0<N := by dsimp [N];exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Route m))
  let b : ℝ := a/N
  have prod : N*b=a := by unfold b;field_simp
  let f (s : Route m) := indicator A s-b
  have fsym (s : Route m) : f sᶜ=f s := by simp only [f,indicator,←sym s]
  have mean : (∑ s, f s)=0 := by
    unfold f
    rw [Finset.sum_sub_distrib,indicator_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change a-N*b=0
    linarith
  have sqi (s : Route m) : (indicator A s)^2=indicator A s := by by_cases h : s∈A <;> simp [indicator,h]
  have sqf (s : Route m) : (f s)^2=indicator A s-2*b*indicator A s+b^2 := by
    unfold f
    linear_combination sqi s
  have variance : (∑ s, (f s)^2)=a-b*a := by
    simp_rw [sqf]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,indicator_sum,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    change a-2*b*a+N*b^2=a-b*a
    linear_combination b*prod
  have energy : (∑ i : Fin m,∑ s, (f s-f (toggle i s))^2)=cut A := by simp [f,cut]
  have g := gap f fsym mean
  rw [variance,energy] at g
  change 8*(a-a*b) ≤ cut A
  linarith only [g]

private theorem antipodal_cut {m : ℕ}
    (gap : ∀ f : Route m→ℝ, (∀ s, f sᶜ=f s) → (∑ s, f s)=0 →
      8*(∑ s, (f s)^2) ≤ ∑ i : Fin m, ∑ s, (f s-f (toggle i s))^2)
    (A : Finset (Route m)) (sym : ∀ s, s∈A ↔ sᶜ∈A)
    (small : 2*A.card ≤ Fintype.card (Route m)) : 4*(A.card:ℝ) ≤ cut A := by
  let N : ℝ := Fintype.card (Route m)
  let a : ℝ := A.card
  have Npos : 0<N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Route m))
  have le : 2*a ≤ N := by dsimp [a,N]; exact_mod_cast small
  have half : a/N ≤ 1/2 := (div_le_iff₀ Npos).2 (by linarith)
  have lower := mul_nonneg (show 0≤1/2-a/N by linarith) (show 0≤a by positivity)
  have density : 8*(a-a*(a/N)) ≤ cut A := antipodal_cut_density gap A sym
  change 4*a ≤ cut A
  nlinarith only [lower,density]

/-- The signed indicator records on which side of the cut a vertex lies. -/
def cutSign {m : ℕ} (A : Finset (Route m)) (x : Route m) : ℝ := 2*indicator A x-1

/-- The Walsh coefficients of the signed cut, in counting measure. -/
def cutCoefficient {m : ℕ} (A : Finset (Route m)) := Walsh.fourier (cutSign A)

/-- Reconstruction, total energy, constant mode, edge energy and reflection symmetry
of the same measured cut. The density bound applies to a complement-invariant cut. -/
def cutSpectrumLaw {m : ℕ} (A : Finset (Route m)) (read : Route m → ℝ) : Prop :=
  let N := (2:ℝ)^m
  (∀ x, (∑ B, (read B/N)*Walsh.character B x) = cutSign A x) ∧
  (∑ B, (read B/N)^2) = 1 ∧
  read ∅ = 2*(A.card:ℝ) - N ∧
  N*(4*cut A-8*N) = ∑ B, (4*(B.card:ℝ)-8)*(read B)^2 ∧
  ((∀ x : Route m, x∈A ↔ xᶜ∈A) ↔ ∀ B, Odd B.card → read B=0) ∧
  ((∀ x : Route m, x∈A ↔ xᶜ∈A) → 8*((A.card:ℝ)-(A.card:ℝ)*(A.card/N)) ≤ cut A)

/-- A signed cut's Walsh spectrum reconstructs membership, measures its edge
energy and detects antipodal symmetry exactly by vanishing of the odd modes. -/
theorem cut_walsh_spectrum {m : ℕ} (A : Finset (Route m)) :
    cutSpectrumLaw A (cutCoefficient A) := by
  classical
  let f := cutSign A
  have count : (Fintype.card (Route m) : ℝ) = (2:ℝ)^m := by
    simp [BilateralPuncturedParity.Route]
  have unit (x : Route m) : f x ^ 2 = 1 := by
    by_cases hx : x∈A <;> norm_num [f,cutSign,indicator,hx]
  have norm : (∑ x, f x^2) = (2:ℝ)^m := by simp [unit]
  have energy : (∑ i : Fin m, ∑ x : Route m, (f x - f (toggle i x)) ^ 2) = 4*cut A := by
    unfold cut
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    unfold f cutSign
    ring
  change cutSpectrumLaw A (Walsh.fourier f)
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, Walsh.fourier_inversion]
    field_simp; rfl
  · change (∑ B, (Walsh.fourier f B/(2:ℝ)^m)^2) = 1
    simp_rw [div_pow]
    rw [← Finset.sum_div, Walsh.parseval, norm]
    field_simp
  · rw [Walsh.fourier_empty]
    simp only [f, cutSign, Finset.sum_sub_distrib, ← Finset.mul_sum, indicator_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, count]
  · rw [← energy, mul_sub, Walsh.edge_energy]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Walsh.parseval, norm]
    ring
  · intro sym B odd
    exact Walsh.fourier_odd_eq_zero f (fun x => by simp only [f,cutSign,indicator,←sym x]) B odd
  · intro odd x
    have eq : f xᶜ=f x := by
      apply mul_left_cancel₀ (show (2:ℝ)^m ≠ 0 by positivity)
      rw [← Walsh.fourier_inversion f xᶜ, ← Walsh.fourier_inversion f x]
      refine Finset.sum_congr rfl fun B _ => ?_
      rcases Nat.even_or_odd B.card with he | ho
      · simp [Walsh.character_compl, he.neg_one_pow]
      · simp [odd B ho]
    by_cases h : x∈A <;> by_cases hc : xᶜ∈A <;> simp [h,hc] <;>
      norm_num [f,cutSign,indicator,h,hc] at eq
  · intro sym
    simpa only [count] using antipodal_cut_density Walsh.antipodal_spectral_gap A sym


private def edges (m : ℕ) : Multiset (Route m×Route m) :=
  (Finset.univ : Finset (Fin m×Route m)).val.map (fun p => (p.2,toggle p.1 p.2))

private theorem edge_variation {m : ℕ} (f : Route m→ℝ) :
    DiscreteCoarea.edgeVariation (edges m) f = ∑ i : Fin m, ∑ s, |f s-f (toggle i s)| := by
  classical
  unfold DiscreteCoarea.edgeVariation edges
  rw [Multiset.map_map]
  exact Fintype.sum_prod_type (fun p : Fin m × Route m => |f p.2-f (toggle p.1 p.2)|)

private theorem cross_eq {m : ℕ} (A : Finset (Route m)) :
    ((DiscreteCoarea.boundaryCard (edges m) A : ℕ):ℝ) = cut A := by
  classical
  let crosses (e : Route m × Route m) := (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)
  have count (E : Multiset (Route m×Route m)) :
      ((E.filter crosses).card:ℝ) = (E.map fun e => (indicator A e.1-indicator A e.2)^2).sum := by
    induction E using Multiset.induction_on with
    | empty => simp
    | cons e E ih =>
      by_cases hx : e.1 ∈ A <;> by_cases hy : e.2 ∈ A <;>
        simp [crosses,indicator,hx,hy] at *
      all_goals linarith
  change (((edges m).filter crosses).card:ℝ)=cut A
  rw [count,edges,Multiset.map_map,cut]
  exact Fintype.sum_prod_type (fun p : Fin m × Route m => (indicator A p.2-indicator A (toggle p.1 p.2))^2)

private theorem centered_odd {m : ℕ} (w : Route m → ℝ) (hm : Odd m)
    (gap : ∀ f : Route m→ℝ, (∀ s, f sᶜ=f s) → (∑ s, f s)=0 →
      8*(∑ s, (f s)^2) ≤ ∑ i : Fin m, ∑ s, (f s-f (toggle i s))^2) :
    ∀ c : ℝ, DiscreteCoarea.IsMedian (twist w) c →
      (∑ s, |twist w s-c|)/2 ≤ (∑ i : Fin m, deletionTV w i)/2 := by
  classical
  intro c hc
  let f := twist w
  have evenF (s : Route m) : f sᶜ=f s := by simp only [f,antipodal,hm.neg_one_pow,neg_neg,one_mul]
  have result := DiscreteCoarea.l1_median_le (edges m) f c 4 hc
    (fun t small => by
      rw [cross_eq]
      exact antipodal_cut gap _ (fun s => by simp [evenF]) small)
    (fun t small => by
      rw [cross_eq]
      exact antipodal_cut gap _ (fun s => by simp [evenF]) small)
  rw [edge_variation] at result
  change 4*(∑ s, |twist w s-c|) ≤ ∑ i : Fin m,∑ s, |twist w s-twist w (toggle i s)| at result
  simp_rw [edge_total,←Finset.mul_sum] at result
  linarith


private def ex2 (s : Route 2) : ℝ := if 0∈s then 0 else 1/2
private def ex3 (s : Route 3) : ℝ := if 0∈s then 0 else 1/4
private theorem routes2 : (Finset.univ : Finset (Route 2)) =
    {∅,{0},{1},{0,1}} := by decide
private theorem routes3 : (Finset.univ : Finset (Route 3)) =
    {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}} := by decide

private theorem sum2 (f : Route 2 → ℝ) : (∑ s, f s) = f ∅ + f {0} + f {1} + f {0,1} := by
  rw [routes2]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  ring

private theorem sum3 (f : Route 3 → ℝ) : (∑ s, f s) = f ∅ + f {0} + f {1} + f {2} + f {0,1} + f {0,2} + f {1,2} + f {0,1,2} := by
  rw [routes3]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  ring
private theorem ex2_values : (∀ s, 0≤ex2 s) ∧ (∑ s, ex2 s)=1 ∧ fullTV ex2=1 ∧
    (∑ i : Fin 2, deletionTV ex2 i)=1 := by
  classical
  refine ⟨fun s => by unfold ex2;split <;> norm_num,?_,?_,?_⟩
  all_goals norm_num [fullTV,deletionTV,pageMass,ex2,Fin.sum_univ_two,sum2,
    Finset.sum_insert,Finset.sum_singleton]

private theorem ex3_values : (∀ s, 0≤ex3 s) ∧ (∑ s, ex3 s)=1 ∧
    (∑ i : Fin 3, deletionTV ex3 i)=2 ∧ ∀ c : ℝ, 1 ≤ (∑ s, |twist ex3 s-c|)/2 := by
  classical
  refine ⟨fun s => by unfold ex3;split <;> norm_num,?_,?_,?_⟩
  · norm_num [ex3,sum3,Finset.sum_insert,Finset.sum_singleton]
  · norm_num [deletionTV,ex3,pageMass,sum3,Fin.sum_univ_three,Finset.sum_insert,Finset.sum_singleton]
  · intro c
    have bound := abs_sub_le (1/4:ℝ) c (-1/4)
    rw [abs_sub_comm c] at bound
    norm_num at bound
    norm_num [twist,spin,antisym,ex3,sum3,Finset.sum_insert,Finset.sum_singleton]
    linarith


/-- Half of the L1 distance from the signed mass discrepancy to c times full parity. -/
def parityError {m : ℕ} (w : Route m→ℝ) (c : ℝ) :=
  (∑ s, |antisym w s-c*spin s|)/2

private theorem centered_error {m : ℕ} (w : Route m→ℝ) (c : ℝ) :
    parityError w c = (∑ s, |twist w s-c|)/2 := by
  have point (s : Route m) : |antisym w s-c*spin s|=|twist w s-c| := by
    have sq : spin s*spin s=1 := by unfold spin;rw [←mul_pow];simp
    have raw : spin s*(antisym w s-c*spin s)=twist w s-c := by
      unfold twist
      linear_combination -c*sq
    rw [←raw,abs_mul,abs_spin,one_mul]
  unfold parityError
  simp_rw [point]

abbrev Experiment := D5.S3.Geometry.UnitQuaternions.BilateralPuncturedParity.Experiment
def measured (e : Experiment) (i : Fin e.length) : ℝ := deletionTV e.masses i

open scoped symmDiff in
/-- The centered discrepancy and its variation along a coordinate mask are measured
in the same units as the deletion channels. Singleton masks have exact variation. -/
def translationLaw (e : Experiment) (v : Fin e.length → ℝ) : Prop :=
  (∀ c, parityError e.masses c = (∑ x, |twist e.masses x - c|)/2) ∧
  (∀ x, twist e.masses xᶜ = -((-1:ℝ)^e.length)*twist e.masses x) ∧
  (∀ i, (∑ x, |twist e.masses x - twist e.masses (toggle i x)|) = 4*v i) ∧
  ∀ u : Route e.length, (∑ x, |twist e.masses x - twist e.masses (x ∆ u)|) ≤ ∑ i∈u,4*v i

open scoped symmDiff in
/-- Translation by a mask costs at most the sum of its measured coordinate variations. -/
theorem twist_translation_readout (e : Experiment) : translationLaw e (measured e) := by
  refine ⟨centered_error e.masses,antipodal e.masses,edge_total e.masses,?_⟩
  intro u
  have endpoint (x : Route e.length) : CubePath.follow u.toList x = x ∆ u := by
    ext j
    rw [CubePath.mem_follow _ u.nodup_toList, Finset.mem_toList, Finset.mem_symmDiff]
    tauto
  have bound := CubePath.path_inequality (twist e.masses) u.toList u.nodup_toList
  simpa only [endpoint, Finset.toList_toFinset, edge_total, measured] using bound

def noiseLaw (e : Experiment) (obs : Fin e.length→ℝ) : Prop :=
  (∀ i, obs i=deletionTV e.masses i) ∧
  (Even e.length → fullTV e.masses ≤ ∑ i, obs i) ∧
  (Odd e.length →
    (∃ c : ℝ, DiscreteCoarea.IsMedian (twist e.masses) c) ∧
    ∀ c : ℝ, DiscreteCoarea.IsMedian (twist e.masses) c →
      parityError e.masses c ≤ (∑ i, obs i)/2) ∧
  (∃ w : Route 2→ℝ, (∀ s, 0≤w s) ∧ (∑ s,w s)=1 ∧ fullTV w=1 ∧
    (∑ i, deletionTV w i)=1) ∧
  (∃ w : Route 3→ℝ, (∀ s, 0≤w s) ∧ (∑ s,w s)=1 ∧ (∑ i, deletionTV w i)=2 ∧
    ∀ c : ℝ, 1 ≤ parityError w c)

/-- The sum of the total variations after individual deletions bounds full page error
at even lengths and the error at every median of the parity-twisted discrepancy at odd lengths.
Normalized two- and three-coordinate examples attain the respective universal constants. -/
theorem noisy_punctured_parity (e : Experiment) : noiseLaw e (measured e) := by
  refine ⟨fun _ => rfl,?_,?_,⟨ex2,ex2_values⟩,?_⟩
  · intro even
    exact even_bound e.masses even CubePath.opposite_corner_path_inequality
  · intro odd
    obtain ⟨c, left, right⟩ := median_exists (twist e.masses)
    refine ⟨⟨c, right, left⟩, ?_⟩
    intro d hd
    exact (centered_error _ _).trans_le (centered_odd e.masses odd Walsh.antipodal_spectral_gap d hd)
  · obtain ⟨nn,prob,tv,all⟩ := ex3_values
    exact ⟨ex3,nn,prob,tv,fun c => (all c).trans_eq (centered_error _ _).symm⟩

end D5.S3.Geometry.UnitQuaternions.NoisyPuncturedParity
