/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddBlockThresholdModel
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OddBlockThresholdModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five threshold-weighted rows with one odd block have explicit real and grid optima. -/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import D5.S3.Combinatorics.Polycubes.IntervalGroupedScore
import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction


set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding

namespace TwelveAxisScores

private def score {R : Type*} [Ring R] (x : Fin 6 → R) : Fin 5 → R :=
  ![-x 0 - x 1 + x 2 + x 3 + x 4 - x 5,
    -x 0 + x 1 + x 2 + x 3 - x 4 + x 5,
    x 0 + x 1 + x 2 - x 3 + x 4 - x 5,
    x 0 + x 1 - x 2 + x 3 + x 4 - x 5,
    x 0 - x 1 + x 2 + x 3 - x 4 - x 5]

end TwelveAxisScores
namespace OddBlockThresholdModel

open TwelveAxisScores (score)

/-- Five singleton groups and an occupied odd block of size `2*a+1`. -/
private def size (a : ℤ) : Fin 6 → ℤ := ![1, 1, 1, 1, 1, 2*a+1]

private def realScores (a h : ℤ) : Set ℝ :=
  {s | ∃ x : Fin 6 → ℝ,
    (∀ i, (size a i : ℝ) ≤ x i ∧ x i ≤ (2 * (h : ℝ) + 1) * (size a i : ℝ)) ∧
    ∀ j, s ≤ score x j}

private def gridScores (a h : ℤ) : Set ℤ :=
  {s | ∃ x : Fin 6 → ℤ,
    (∀ i, size a i ≤ x i ∧ x i ≤ (2*h+1) * size a i ∧ x i % 2 = 1) ∧
    ∀ j, s ≤ score x j}

def realBest (a h : ℤ) : ℤ := if h ≤ a then 4*h-2*a else 3*h+1-a

def gridBest (a h : ℤ) : ℤ :=
  if h ≤ a then 4*h-2*a else 3*h+1-a - if (h-a) % 2 = 1 then 2 else 1

private theorem realCertificate (a h : ℤ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    (realBest a h : ℝ) ∈ realScores a h := by
  have nonnegativeA : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have nonnegativeH : (0 : ℝ) ≤ h := by exact_mod_cast hh
  have product := mul_nonneg nonnegativeA nonnegativeH
  let r : ℝ := 2*(h : ℝ)+1
  let m : ℝ := 2*(a : ℝ)+1
  by_cases small : h ≤ a
  · have le : (h : ℝ) ≤ a := by exact_mod_cast small
    let x : Fin 6 → ℝ := ![r,1,r,r,r,m]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x, r, m, size, hh]; nlinarith
    · intro j
      fin_cases j <;> simp [x, r, m, score, realBest, small] <;> linarith
  · have ge : (a : ℝ) + 1 ≤ h := by exact_mod_cast (show a + 1 ≤ h by omega)
    let x : Fin 6 → ℝ := ![(h : ℝ)+a+1,(h : ℝ)-a,r,r,(h : ℝ)+a+1,m]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x, r, m, size, hh] <;> (try constructor) <;> nlinarith
    · intro j
      fin_cases j <;> simp [x, r, m, score, realBest, small] <;> linarith

private theorem real_optimum (a h : ℤ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    IsGreatest (realScores a h) (realBest a h : ℝ) := by
  refine ⟨realCertificate a h ha hh, ?_⟩
  rintro s ⟨x, box, bounds⟩
  have b := (box 1).1
  have c := (box 2).2
  have d := (box 3).2
  have u := (box 5).1
  have r0 := bounds 0
  have r1 := bounds 1
  have r2 := bounds 2
  have r4 := bounds 4
  simp [size] at b c d u
  simp [score] at r0 r1 r2 r4
  by_cases small : h ≤ a
  · simp [realBest, small]
    linarith
  · simp [realBest, small]
    linarith

private theorem gridCertificate (a h : ℤ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    gridBest a h ∈ gridScores a h := by
  have product := mul_nonneg ha hh
  have massFits : 2*a+1 ≤ (2*h+1) * (2*a+1) := by nlinarith
  let r : ℤ := 2*h+1
  let m : ℤ := 2*a+1
  by_cases small : h ≤ a
  · let x : Fin 6 → ℤ := ![r,1,r,r,r,m]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x, r, m, size] <;> omega
    · intro j
      fin_cases j <;> simp [x, r, m, score, gridBest, small] <;> omega
  · by_cases odd : (h-a) % 2 = 1
    · let x : Fin 6 → ℤ := ![h+a,h-a,r,r,h+a,m]
      refine ⟨x, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [x, r, m, size] <;> omega
      · intro j
        fin_cases j <;> simp [x, r, m, score, gridBest, small, odd] <;> omega
    · let x : Fin 6 → ℤ := ![h+a+1,h-a+1,r,r,h+a+1,m]
      refine ⟨x, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [x, r, m, size] <;> omega
      · intro j
        fin_cases j <;> simp [x, r, m, score, gridBest, small, odd] <;> omega

private theorem grid_optimum (a h : ℤ) (ha : 0 ≤ a) (hh : 0 ≤ h) :
    IsGreatest (gridScores a h) (gridBest a h) := by
  refine ⟨gridCertificate a h ha hh, ?_⟩
  rintro s ⟨x, box, bounds⟩
  have c := (box 2).2.1
  have d := (box 3).2.1
  have u := (box 5).1
  simp [size] at c d u
  by_cases small : h ≤ a
  · have r0 := bounds 0
    have r4 := bounds 4
    have b := (box 1).1
    simp [size] at b
    simp [score] at r0 r4
    simp [gridBest, small]
    omega
  · have par0 := (box 0).2.2
    have par1 := (box 1).2.2
    have par2 := (box 2).2.2
    have par3 := (box 3).2.2
    have par4 := (box 4).2.2
    have par5 := (box 5).2.2
    have scoreEven (j : Fin 5) : score x j % 2 = 0 := by
      fin_cases j <;> simp [score] <;> omega
    by_cases odd : (h-a) % 2 = 1
    · simp [gridBest, small, odd]
      by_contra! gt
      have bound (j : Fin 5) : 3*h+1-a ≤ score x j := by
        have p := scoreEven j
        have r := bounds j
        omega
      have r0 := bound 0
      have r1 := bound 1
      have r2 := bound 2
      have r4 := bound 4
      simp [score] at r0 r1 r2 r4
      omega
    · simp [gridBest, small, odd]
      by_contra! gt
      have bound (j : Fin 5) : 3*h+2-a ≤ score x j := by
        have p := scoreEven j
        have r := bounds j
        omega
      have r0 := bound 0
      have r1 := bound 1
      have r2 := bound 2
      have r4 := bound 4
      simp [score] at r0 r1 r2 r4
      omega

end OddBlockThresholdModel
namespace OddBlockGrouped

open Finset
open D5.S3.Combinatorics.Polycubes
open MembershipParityFill GroupedFillTick IntervalRowFiber IntervalGroupedScore

private def rowSets : Fin 5 → Finset (Fin 6) :=
  ![{2,3,4}, {1,2,3,5}, {0,1,2,4}, {0,1,3,4}, {0,2,3}]

private def ordinary : Fin 5 → Fin 6 := ![0,1,2,3,4]

variable (a : ℕ)

private def split : Fin (2*a+6) ≃ (Fin 5 ⊕ Fin (2*a+1)) :=
  (finCongr (by omega)).trans finSumFinEquiv.symm

private def tag (i : Fin (2*a+6)) : Fin 6 :=
  (split a i).elim ordinary (fun _ => 5)

private theorem onto_tag : Function.Surjective (tag a) := by
  let e := split a
  have right : 0 < 2*a+1 := by omega
  intro j
  fin_cases j
  · exact ⟨e.symm (.inl 0), by simp [tag, e, ordinary]⟩
  · exact ⟨e.symm (.inl 1), by simp [tag, e, ordinary]⟩
  · exact ⟨e.symm (.inl 2), by simp [tag, e, ordinary]⟩
  · exact ⟨e.symm (.inl 3), by simp [tag, e, ordinary]⟩
  · exact ⟨e.symm (.inl 4), by simp [tag, e, ordinary]⟩
  · exact ⟨e.symm (.inr ⟨0,right⟩), by simp [tag, e]⟩

private def liftRow (S : Finset (Fin 6)) : Finset (Fin (2*a+6)) :=
  univ.filter fun i => tag a i ∈ S

private theorem lift_mem (S : Finset (Fin 6)) (i : Fin (2*a+6)) :
    i ∈ liftRow a S ↔ tag a i ∈ S := by
  simp [liftRow]

private def cover : Finset (Finset (Fin (2*a+6))) := univ.image (liftRow a ∘ rowSets)

private def rows : Fin 5 → ↥(cover a) := listedRows (liftRow a ∘ rowSets)

private theorem complete : Function.Surjective (rows a) := by
  intro S
  obtain ⟨i, _, eq⟩ := mem_image.mp S.property
  exact ⟨i, Subtype.ext eq⟩

private theorem original_masks_distinct :
    Function.Injective (mask (univ.image rowSets)) := by decide +kernel

private theorem mask_eq_tag (x b : Fin (2*a+6)) :
    mask (cover a) x = mask (cover a) b ↔
      tag a x = tag a b := by
  constructor
  · intro eq
    apply original_masks_distinct
    ext S
    simp only [mask, mem_filter]
    constructor <;> rintro ⟨hS, hmem⟩ <;> refine ⟨hS, ?_⟩
    · have hl : liftRow a S ∈ cover a := by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hS
        exact (rows a j).property
      have ha : liftRow a S ∈ mask (cover a) x := by
        exact mem_filter.mpr ⟨hl, (lift_mem a S x).mpr hmem⟩
      rw [eq] at ha
      exact (lift_mem a S b).mp (mem_filter.mp ha).2
    · have hl : liftRow a S ∈ cover a := by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hS
        exact (rows a j).property
      have hb : liftRow a S ∈ mask (cover a) b := by
        exact mem_filter.mpr ⟨hl, (lift_mem a S b).mpr hmem⟩
      rw [← eq] at hb
      exact (lift_mem a S x).mp (mem_filter.mp hb).2
  · intro eq
    ext S
    simp only [mask, mem_filter]
    by_cases hS : S ∈ cover a
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      simp only [Function.comp_apply, lift_mem, eq]
    · simp [hS]

private noncomputable def representative : Fin 6 → Fin (2*a+6) :=
  Function.surjInv (onto_tag a)

private theorem representative_law (i : Fin 6) :
    tag a (representative a i) = i :=
  Function.rightInverse_surjInv (onto_tag a) i

private noncomputable def group (i : Fin 6) : ↥(groups (cover a)) :=
  ⟨mask (cover a) (representative a i), mem_image_of_mem _ (mem_univ _)⟩

private noncomputable def patterns : Fin 6 ≃ ↥(groups (cover a)) :=
  Equiv.ofBijective (group a) ⟨by
    intro i j eq
    have h := (mask_eq_tag a _ _).mp (congrArg Subtype.val eq)
    simpa only [representative_law] using h, by
    intro g
    obtain ⟨x, _, ha⟩ := mem_image.mp g.property
    refine ⟨tag a x, Subtype.ext ?_⟩
    change mask (cover a) (representative a (tag a x)) = g.val
    rw [← ha]
    exact (mask_eq_tag a _ _).mpr (representative_law a _)⟩

private theorem pattern_member (j : Fin 5) (i : Fin 6) :
    groupMember (rows a) j (patterns a i) = decide (i ∈ rowSets j) := by
  change decide ((rows a j).val ∈
    mask (cover a) (representative a i)) = _
  simp only [show ((rows a j).val ∈
      mask (cover a) (representative a i)) ↔ i ∈ rowSets j by
    simp only [mask, mem_filter, (rows a j).property, true_and]
    change representative a i ∈ liftRow a (rowSets j) ↔ _
    rw [lift_mem, representative_law]]

private theorem in_fiber (i : Fin 6) (x : Fin (2*a+6)) :
    x ∈ axesAt (cover a) (patterns a i).val ↔ tag a x = i := by
  change x ∈ univ.filter (fun y => mask (cover a) y =
    mask (cover a) (representative a i)) ↔ _
  simp only [mem_filter, mem_univ, true_and, mask_eq_tag, representative_law]

private def size (i : Fin 6) : ℕ := if i = 5 then 2*a+1 else 1

private theorem fiber_card (i : Fin 6) :
    (axesAt (cover a) (patterns a i).val).card = size a i := by
  have eq : axesAt (cover a) (patterns a i).val =
      univ.filter (fun x => tag a x = i) := by
    ext x
    simp [in_fiber]
  rw [eq]
  have tally : (∑ x : Fin (2*a+6), if tag a x = i then (1 : ℕ) else 0) =
      (univ.filter fun x => tag a x = i).card := by
    simp
  rw [← tally]
  rw [← (split a).symm.sum_comp]
  have val (j : Fin 5 ⊕ Fin (2*a+1)) :
      tag a ((split a).symm j) = j.elim ordinary (fun _ => 5) := by
    simp [tag]
  simp_rw [val]
  rw [Fintype.sum_sum_type]
  fin_cases i <;> simp [ordinary, size, Fin.sum_univ_succ] <;> decide +kernel

private theorem regular (g : ↥(groups (cover a))) (ne : g ≠ patterns a 4) :
    (changes (groupMember (rows a)) g).card ≤ 2 := by
  obtain ⟨i, rfl⟩ := (patterns a).surjective g
  have not_exception : i ≠ 4 := fun hi => ne (congrArg (patterns a) hi)
  have same : changes (groupMember (rows a)) (patterns a i) =
      changes (fun j axis => decide (axis ∈ rowSets j)) i := by
    ext j
    simp only [changes, mem_filter, pattern_member]
  rw [same]
  revert not_exception
  change i ≠ 4 → (changes (fun j axis => decide (axis ∈ rowSets j)) i).card ≤ 2
  fin_cases i <;> decide +kernel

private theorem varies : ∃ j, groupMember (rows a) j (patterns a 4) ≠
    groupMember (rows a) 0 (patterns a 4) := by
  refine ⟨1, ?_⟩
  rw [pattern_member, pattern_member]
  decide +kernel

private theorem exception_changes : (changes (groupMember (rows a)) (patterns a 4)).card = 3 := by
  have same : changes (groupMember (rows a)) (patterns a 4) =
      changes (fun j axis => decide (axis ∈ rowSets j)) 4 := by
    ext j
    simp only [changes, mem_filter, pattern_member]
  rw [same]
  decide +kernel


variable (a : ℕ)
private theorem size_coe (i : Fin 6) : (size a i : ℤ) = OddBlockThresholdModel.size a i := by
  fin_cases i <;> simp [size, OddBlockThresholdModel.size]

private theorem size_odd (i : Fin 6) : OddBlockThresholdModel.size a i % 2 = 1 := by
  fin_cases i <;> simp [OddBlockThresholdModel.size]

private theorem lower_at (h : ℕ) (i : Fin 6) :
    low (cover a) (2*h+1) (patterns a i).val =
      OddBlockThresholdModel.size (a : ℤ) i := by
  have odd : (2*h+1) % 2 = 1 := by omega
  simp [low, odd, fiber_card, size_coe a]

private theorem upper_at (h : ℕ) (i : Fin 6) :
    high (cover a) (2*h+1) (patterns a i).val =
      (2*(h : ℤ)+1) * OddBlockThresholdModel.size (a : ℤ) i := by
  simp [high, fiber_card, size_coe a]
  ring

private theorem cap_at (h : ℕ) (i : Fin 6) :
    groupCapacity (2*h+1) (patterns a i) =
      OddBlockThresholdModel.size (a : ℤ) i * (h : ℤ) := by
  have half : (2*h+1)/2 = h := by omega
  simp [groupCapacity, half, fiber_card, size_coe a]

private theorem signed_row {R : Type*} [CommRing R] (x : Fin 6 → R) (j : Fin 5) :
    (∑ i, (if i ∈ rowSets j then (1 : R) else -1) * x i) = TwelveAxisScores.score x j := by
  fin_cases j <;> norm_num [rowSets, TwelveAxisScores.score, Fin.sum_univ_succ] <;> ring

private theorem row_offset (h : ℕ) (j : Fin 5) :
    rowOffset (cover a) (2*h+1) (fun j => (rows a j).val) j =
      ∑ i, (if i ∈ rowSets j then (1 : ℤ) else -1) * OddBlockThresholdModel.size (a : ℤ) i := by
  unfold rowOffset
  rw [← Finset.sum_attach]
  change (∑ g : ↥(groups (cover a)), rowSign (fun j => (rows a j).val) g.val j *
    low (cover a) (2*h+1) g.val) = _
  rw [← (patterns a).sum_comp]
  apply sum_congr rfl
  intro i _
  rw [lower_at a]
  have mem : ((rows a) j).val ∈ (patterns a i).val ↔ i ∈ rowSets j := by
    simpa only [groupMember, decide_eq_decide] using pattern_member a j i
  simp only [rowSign, mem]

private theorem exact_real_row (h : ℕ) (u : ↥(groups (cover a)) → ℝ) (j : Fin 5) :
    originalRows (groupMember (rows a))
      (rowOffset (cover a) (2*h+1) (fun j => (rows a j).val)) u j =
    TwelveAxisScores.score (fun i => (OddBlockThresholdModel.size a i : ℝ) + 2*u (patterns a i)) j := by
  rw [← signed_row]
  unfold originalRows
  rw [row_offset a, ← (patterns a).sum_comp]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_neg]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pattern_member]
  by_cases hi : i ∈ rowSets j
  · simp [coeff, hi]
  · simp [coeff, hi]
    ring

private theorem real_bridge (h : ℕ) (z : ℝ) :
    z ∈ IntervalGroupedScore.realScores (cover a) (2*h+1) (rows a) ↔
      z ∈ OddBlockThresholdModel.realScores a h := by
  constructor
  · rintro ⟨x, box, bounds⟩
    refine ⟨fun i => (OddBlockThresholdModel.size a i : ℝ) + 2*x (patterns a i), ?_, ?_⟩
    · intro i
      have b := box (patterns a i)
      rw [cap_at a] at b
      dsimp only
      push_cast at b ⊢
      constructor <;> linarith [b.1,b.2]
    · intro j
      have hj := bounds j
      rwa [exact_real_row a] at hj
  · rintro ⟨y, box, bounds⟩
    let x (g : ↥(groups (cover a))) :=
      (y ((patterns a).symm g) - (OddBlockThresholdModel.size a ((patterns a).symm g) : ℝ)) / 2
    refine ⟨x, ?_, ?_⟩
    · intro g
      obtain ⟨i, rfl⟩ := (patterns a).surjective g
      rw [cap_at a]
      dsimp [x]
      rw [Equiv.symm_apply_apply]
      push_cast
      have b := box i
      push_cast at b
      constructor <;> linarith [b.1, b.2]
    · intro j
      rw [exact_real_row a]
      have label (i : Fin 6) : (OddBlockThresholdModel.size a i : ℝ) + 2*x (patterns a i) = y i := by
        dsimp [x]
        rw [Equiv.symm_apply_apply]
        ring
      simp_rw [label]
      exact bounds j

private theorem exact_grid_row (u : Finset (Finset (Fin (2*a+6))) → ℤ) (j : Fin 5) :
    (∑ W ∈ groups (cover a),
      (if (rows a j).val ∈ W then 1 else -1) * u W) =
    TwelveAxisScores.score (fun i => u (patterns a i).val) j := by
  rw [← signed_row, ← Finset.sum_coe_sort, ← (patterns a).sum_comp]
  apply sum_congr rfl
  intro i _
  have mem : ((rows a) j).val ∈ (patterns a i).val ↔ i ∈ rowSets j := by
    simpa only [groupMember, decide_eq_decide] using pattern_member a j i
  simp only [mem]

private theorem grid_bridge (h : ℕ) (z : ℤ) :
    achieves (groupedBest (cover a) (2*h+1) (rows a)) z ↔
      z ∈ OddBlockThresholdModel.gridScores a h := by
  classical
  rw [groupedBest_correct (cover a) (2*h+1) (rows a) (complete a)]
  constructor
  · rintro ⟨x, box, bounds⟩
    refine ⟨fun i => x (patterns a i).val, ?_, ?_⟩
    · intro i
      have b := box (patterns a i).val (patterns a i).property
      rw [lower_at a, upper_at a] at b
      have parity := b.2.2
      refine ⟨b.1,b.2.1,?_⟩
      change x (patterns a i).val % 2 = 1
      have odd := size_odd a i
      omega
    · intro j
      have b := bounds (rows a j).val (rows a j).property
      rwa [exact_grid_row a x j] at b
  · rintro ⟨y, box, bounds⟩
    let x (W : Finset (Finset (Fin (2*a+6)))) : ℤ :=
      if hp : W ∈ groups (cover a) then y ((patterns a).symm ⟨W,hp⟩) else 0
    have values (i : Fin 6) : x (patterns a i).val = y i := by simp [x]
    refine ⟨x, ?_, ?_⟩
    · intro W hp
      obtain ⟨i, eq⟩ := (patterns a).surjective ⟨W,hp⟩
      have veq : (patterns a i).val = W := congrArg Subtype.val eq
      rw [← veq, lower_at a, upper_at a, values]
      obtain ⟨lo,hi,parity⟩ := box i
      have odd := size_odd a i
      exact ⟨lo,hi,by omega⟩
    · intro W hp
      obtain ⟨j, hj⟩ := (complete a) ⟨W,hp⟩
      have eq : (rows a j).val = W := congrArg Subtype.val hj
      rw [← eq, exact_grid_row a x j]
      simp_rw [values]
      exact bounds j


private theorem real_optimum (h : ℕ) :
    IsGreatest (IntervalGroupedScore.realScores (cover a) (2*h+1) (rows a))
      (OddBlockThresholdModel.realBest a h : ℝ) := by
  have opt := OddBlockThresholdModel.real_optimum (a : ℤ) (h : ℤ) (by omega) (by omega)
  exact ⟨(real_bridge a h _).mpr opt.1, fun s hs => opt.2 ((real_bridge a h s).mp hs)⟩

private theorem grid_optimum (h : ℕ) :
    groupedBest (cover a) (2*h+1) (rows a) = some (OddBlockThresholdModel.gridBest a h) := by
  have opt := OddBlockThresholdModel.grid_optimum (a : ℤ) (h : ℤ) (by omega) (by omega)
  obtain ⟨g, eq, lower⟩ := (grid_bridge a h _).mpr opt.1
  have upper := opt.2 ((grid_bridge a h g).mp ⟨g, eq, le_rfl⟩)
  exact eq.trans (congrArg some (le_antisymm upper lower))

end OddBlockGrouped

namespace OddBlockPhysical

open Finset
open D5.S3.Combinatorics.Polycubes
open CooperativeFillTime ConvexFillRate OrderedFillProbe FillTimePeriodicity OddBoundaryCapacity
open GroupedFillTick IntervalRowFiber IntervalGroupedScore MembershipParityFill
open IntervalThresholdObstruction OddBlockGrouped

variable (a : ℕ)

private def m : ℕ := 2*a+1
private def singletonWeights : Fin 5 → ℕ := ![5,4,12,12,9]

private def weights (i : Fin (2*a+6)) : ℕ :=
  (split a i).elim (fun j => m a * singletonWeights j) (fun _ => 1)

private def distance : ℕ := 2*a+6 + 29*m a

private def smallIndex (i : Fin 5) : Fin (2*a+6) := (split a).symm (.inl i)
private def blockIndex (i : Fin (m a)) : Fin (2*a+6) := (split a).symm (.inr i)

private def smallPart (S : Finset (Fin (2*a+6))) : Finset (Fin 5) :=
  univ.filter fun i => smallIndex a i ∈ S

private def blockPart (S : Finset (Fin (2*a+6))) : Finset (Fin (m a)) :=
  univ.filter fun i => blockIndex a i ∈ S

private def smallScore (S : Finset (Fin 5)) : ℕ := ∑ i ∈ S, singletonWeights i

private theorem small_index_weight (i : Fin 5) :
    weights a (smallIndex a i) = m a * singletonWeights i := by simp [weights, smallIndex]

private theorem block_index_weight (i : Fin (m a)) :
    weights a (blockIndex a i) = 1 := by
  unfold weights blockIndex
  rw [(split a).apply_symm_apply]
  rfl

private theorem weight_total (S : Finset (Fin (2*a+6))) :
    ∑ i ∈ S, weights a i = m a * smallScore (smallPart a S) + (blockPart a S).card := by
  let e := (split a).symm
  calc
    _ = ∑ i : Fin (2*a+6), if i ∈ S then weights a i else 0 := by rw [← sum_filter]; simp
    _ = ∑ i : Fin 5 ⊕ Fin (m a), if e i ∈ S then weights a (e i) else 0 :=
      (e.sum_comp (fun i => if i ∈ S then weights a i else 0)).symm
    _ = m a * smallScore (smallPart a S) + (blockPart a S).card := by
      rw [Fintype.sum_sum_type]
      change (∑ i : Fin 5, if smallIndex a i ∈ S then weights a (smallIndex a i) else 0) +
        (∑ i : Fin (m a), if blockIndex a i ∈ S then weights a (blockIndex a i) else 0) = _
      rw [← sum_filter, ← sum_filter]
      simp [small_index_weight, block_index_weight, ← Finset.mul_sum, smallPart, blockPart, smallScore]

private theorem parts_subset (U S : Finset (Fin (2*a+6)))
    (small : smallPart a U ⊆ smallPart a S) (block : blockPart a U ⊆ blockPart a S) : U ⊆ S := by
  intro x hx
  obtain ⟨i | i, rfl⟩ := (split a).symm.surjective x
  · change smallIndex a i ∈ S
    exact (mem_filter.mp (small (mem_filter.mpr ⟨mem_univ i, hx⟩))).2
  · change blockIndex a i ∈ S
    exact (mem_filter.mp (block (mem_filter.mpr ⟨mem_univ i, hx⟩))).2

private theorem winning_iff (S : Finset (Fin (2*a+6))) :
    winning (weights a) (29*m a) S ↔ 28 < smallScore (smallPart a S) ∨
      (smallScore (smallPart a S) = 28 ∧ blockPart a S = univ) := by
  unfold winning
  rw [weight_total, Nat.mul_comm 29]
  have positive : 0 < m a := by simp [m]
  have cardBound : (blockPart a S).card ≤ m a := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (blockPart a S)
  have step : m a * 29 = m a * 28 + m a := by ring
  constructor
  · intro h
    by_cases above : 28 < smallScore (smallPart a S)
    · exact Or.inl above
    · have eq : smallScore (smallPart a S) = 28 := by
        by_contra ne
        have small : smallScore (smallPart a S) + 1 ≤ 28 := by omega
        have bound := Nat.mul_le_mul_left (m a) small
        rw [Nat.mul_add, Nat.mul_one] at bound
        omega
      rw [eq, step] at h
      have full : (blockPart a S).card = Fintype.card (Fin (m a)) := by simp; omega
      exact Or.inr ⟨eq, Finset.eq_univ_of_card _ full⟩
  · rintro (above | ⟨eq, full⟩)
    · have bound := Nat.mul_le_mul_left (m a) (show 29 ≤ smallScore (smallPart a S) by omega)
      omega
    · simpa [eq, full] using Nat.le_of_eq step

private def baseRow : Fin 5 → Finset (Fin 5) :=
  ![{2,3,4}, {1,2,3}, {0,1,2,4}, {0,1,3,4}, {0,2,3}]

private theorem small_row (j : Fin 5) : smallPart a (rows a j).val = baseRow j := by
  ext i
  change (i ∈ univ.filter (fun i => smallIndex a i ∈ liftRow a (rowSets j))) ↔ _
  simp only [mem_filter, mem_univ, true_and, lift_mem, smallIndex, tag, Equiv.apply_symm_apply, Sum.elim_inl]
  have finite : ∀ (j i : Fin 5), ordinary i ∈ rowSets j ↔ i ∈ baseRow j := by decide +kernel
  exact finite j i

private theorem block_row (j : Fin 5) : blockPart a (rows a j).val = if j = 1 then univ else ∅ := by
  ext i
  change (i ∈ univ.filter (fun i => blockIndex a i ∈ liftRow a (rowSets j))) ↔ _
  have blockTag : tag a (blockIndex a i) = 5 := by
    unfold tag blockIndex
    rw [(split a).apply_symm_apply]
    rfl
  simp only [mem_filter, mem_univ, true_and, lift_mem, blockTag]
  fin_cases j <;> simp [rowSets]

private theorem small_cover : ∀ A : Finset (Fin 5), 28 < smallScore A →
    ∃ j : Fin 5, j ≠ 1 ∧ baseRow j ⊆ A := by decide +kernel

private theorem unique_pivot : ∀ A : Finset (Fin 5), smallScore A = 28 →
    A = baseRow 1 := by decide +kernel

private theorem winning_rows (j : Fin 5) : winning (weights a) (29*m a) (rows a j).val := by
  rw [winning_iff, small_row, block_row]
  by_cases pivot : j = 1
  · subst j
    exact Or.inr ⟨by decide +kernel, by simp⟩
  · have table : ∀ j : Fin 5, j ≠ 1 → 28 < smallScore (baseRow j) := by decide +kernel
    exact Or.inl (table j pivot)

private theorem covering_rows {S : Finset (Fin (2*a+6))} (win : winning (weights a) (29*m a) S) :
    ∃ j, (rows a j).val ⊆ S := by
  rcases (winning_iff a S).mp win with above | ⟨eq, full⟩
  · obtain ⟨j, notPivot, sub⟩ := small_cover _ above
    refine ⟨j, parts_subset a _ _ ?_ ?_⟩
    · rwa [small_row]
    · simp [block_row, notPivot]
  · refine ⟨1, parts_subset a _ _ ?_ ?_⟩
    · rw [small_row, unique_pivot _ eq]
    · simp [block_row, full]

private theorem total_weight_nat : (∑ i, weights a i) = 43*m a := by
  rw [weight_total a univ]
  simp [smallPart, blockPart, smallScore, singletonWeights, Fin.sum_univ_succ, Fintype.card_fin]
  ring

end OddBlockPhysical

namespace OddBlockGrouped
open Finset D5.S3.Combinatorics.Polycubes.MembershipParityFill

private theorem no_unanimous_pattern (a : ℕ) : cover a ∉ groups (cover a) := by
  intro member
  obtain ⟨axis, _, eq⟩ := mem_image.mp member
  have omitted : ∀ g : Fin 6, ∃ j : Fin 5, g ∉ rowSets j := by decide +kernel
  obtain ⟨j, hj⟩ := omitted (tag a axis)
  have hrow : (rows a j).val ∈ mask (cover a) axis := eq.symm ▸ (rows a j).property
  have axis_mem := (mem_filter.mp hrow).2
  change axis ∈ liftRow a (rowSets j) at axis_mem
  exact hj ((lift_mem a _ _).mp axis_mem)

end OddBlockGrouped

namespace OddBlockPhysical
open Finset D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
open OddBlockGrouped

private theorem total_axis_weight (a : ℕ) : (∑ i, weights a i) = 43 * (2*a+1) := total_weight_nat a

private theorem cover_iff_weight (a : ℕ) (S : Finset (Fin (2*a+6))) :
    (∃ j, (rows a j).val ⊆ S) ↔ 29*(2*a+1) ≤ ∑ i ∈ S, weights a i := by
  constructor
  · rintro ⟨j, hs⟩
    have w := winning_rows a j
    exact w.trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _))
  · exact covering_rows a

end OddBlockPhysical

namespace OddBlockThresholdModel

open Finset D5.S3.Combinatorics.Polycubes
open MembershipParityFill GroupedFillTick IntervalRowFiber IntervalGroupedScore

/-- The exact optima and weighted-cover data for the odd-block construction. -/
structure WeightedCover (a : ℕ) where
  weights : Fin (2*a+6) → ℕ
  cover : Finset (Finset (Fin (2*a+6)))
  rows : Fin 5 → ↥cover
  exception : ↥(groups cover)
  complete : Function.Surjective rows
  regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2
  exceptionChanges : (changes (groupMember rows) exception).card = 3
  varies : ∃ j, groupMember rows j exception ≠ groupMember rows 0 exception
  noUnanimousGroup : cover ∉ groups cover
  wins : ∀ S, (∃ j, (rows j).val ⊆ S) ↔ 29*(2*a+1) ≤ ∑ i ∈ S, weights i
  gridOptimum : ∀ h : ℕ, groupedBest cover (2*h+1) rows = some (gridBest a h)
  realOptimum : ∀ h : ℕ, IsGreatest (IntervalGroupedScore.realScores cover (2*h+1) rows) (realBest a h : ℝ)

/-- Five signed rows with one odd repeated block realize the exact score break at its size. -/
theorem weighted_cover_exists (a : ℕ) :
    ∃ model : WeightedCover a, (∑ i, model.weights i) = 43*(2*a+1) :=
  ⟨{
    weights := OddBlockPhysical.weights a
    cover := OddBlockGrouped.cover a
    rows := OddBlockGrouped.rows a
    exception := OddBlockGrouped.patterns a 4
    complete := OddBlockGrouped.complete a
    regular := OddBlockGrouped.regular a
    exceptionChanges := OddBlockGrouped.exception_changes a
    varies := OddBlockGrouped.varies a
    noUnanimousGroup := OddBlockGrouped.no_unanimous_pattern a
    wins := OddBlockPhysical.cover_iff_weight a
    gridOptimum := OddBlockGrouped.grid_optimum a
    realOptimum := OddBlockGrouped.real_optimum a
  }, OddBlockPhysical.total_axis_weight a⟩

end OddBlockThresholdModel

end D5.S3.Combinatorics.Polycubes.GroupedRounding
