/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/WeightedWalks
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Inclusion–exclusion retains precisely the spanning nonzero terms of the cyclic walk sum. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.Model
import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Inclusion–exclusion retains precisely the spanning nonzero terms of the cyclic walk sum. -/

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

private def complementEquiv (α : Type*) [DecidableEq α] [Fintype α] :
    Finset α ≃ Finset α where
  toFun s := sᶜ
  invFun s := sᶜ
  left_inv s := compl_compl s
  right_inv s := compl_compl s

theorem coefficient {α : Type*} [DecidableEq α] [Fintype α] (seen : Finset α) :
    (∑ A : Finset α, if seen ⊆ A then (-1 : ℤ) ^ (Fintype.card α - A.card) else 0) =
      if seen = univ then 1 else 0 := by
  classical
  let g : α → ℤ := fun i => if i ∈ seen then 0 else 1
  calc
    _ = ∑ T : Finset α, (-1 : ℤ) ^ T.card * (∏ i ∈ T, g i) := by
      apply Fintype.sum_equiv (complementEquiv α)
      intro A
      change _ = (-1 : ℤ) ^ (Aᶜ : Finset α).card * ∏ i ∈ (Aᶜ : Finset α), g i
      rw [Finset.card_compl]
      by_cases h : seen ⊆ A
      · rw [ite_eq_left h]
        have hg : (∏ i ∈ (Aᶜ : Finset α), g i) = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          exact ite_eq_right (fun hs => (Finset.mem_compl.mp hi) (h hs))
        rw [hg, mul_one]
      · rw [ite_eq_right h]
        rw [Finset.subset_iff] at h
        push Not at h
        obtain ⟨i, hi, hiA⟩ := h
        rw [Finset.prod_eq_zero (Finset.mem_compl.mpr hiA) (show g i = 0 from ite_eq_left hi),
          mul_zero]
    _ = ∏ i : α, (1 - g i) := by
      simpa using (Finset.prod_sub (fun _ : α => (1 : ℤ)) g univ).symm
    _ = _ := by
      by_cases h : seen = univ
      · have hg (i : α) : g i = 0 := ite_eq_left (h ▸ mem_univ i)
        simp [h, hg]
      · obtain ⟨i, hi⟩ : ∃ i, i ∉ seen := by
          by_contra! H
          exact h (eq_univ_of_forall H)
        have hz : 1 - g i = 0 := by simp [g, hi]
        rw [ite_eq_right h, Finset.prod_eq_zero (mem_univ i) hz]

theorem alternating_walk_sum {α W : Type*} [DecidableEq α] [Fintype α] [Fintype W]
    (seen : W → Finset α) (weight : W → ℤ) :
    (∑ A : Finset α, (-1 : ℤ) ^ (Fintype.card α - A.card) *
        ∑ w : W, if seen w ⊆ A then weight w else 0) =
      ∑ w : W, if seen w = univ then weight w else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  have h (A : Finset α) :
      (-1 : ℤ) ^ (Fintype.card α - A.card) * (if seen w ⊆ A then weight w else 0) =
        (if seen w ⊆ A then (-1 : ℤ) ^ (Fintype.card α - A.card) else 0) * weight w := by
    split_ifs <;> simp
  simp_rw [h, ← Finset.sum_mul, coefficient]
  split_ifs <;> simp

def pathProduct {α R : Type*} [Monoid R] (M : Matrix α α R) (j : α) :
    (m : ℕ) → α → (Fin m → α) → R
  | 0, i, _ => M i j
  | m + 1, i, w => M i (w 0) * pathProduct M j m (w 0) (Fin.tail w)

theorem pow_apply_sum_path {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    (M : Matrix α α R) (m : ℕ) (i j : α) :
    (M ^ (m + 1)) i j = ∑ w : Fin m → α, pathProduct M j m i w := by
  induction m generalizing i with
  | zero => simp [pathProduct]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    let term (p : α × (Fin m → α)) := M i p.1 * pathProduct M j m p.1 p.2
    calc
      _ = ∑ p : α × (Fin m → α), term p := (Fintype.sum_prod_type term).symm
      _ = _ := (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => α)).symm
        _ term (fun w => rfl)).symm


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

def middleVertices {n : ℕ} : (m : ℕ) → Arc66 n → (Fin m → Arc66 n) → Finset (Fin n)
  | 0, e, _ => {e.2}
  | m + 1, e, w => insert e.2 (middleVertices m (w 0) (Fin.tail w))

theorem step_guard {n : ℕ} (b : ℕ) (s : Signs66 n) (g : Finset (Arc66 n))
    (A : Finset (Fin n)) (e f : Arc66 n) :
    step66 b s g A e f = if e.2 ∈ A then step66 b s g Finset.univ e f else 0 := by
  unfold step66
  simp only [Matrix.of_apply, Finset.mem_univ, and_true]
  by_cases h : e.2 ∈ A <;> simp [h]

theorem pathProduct_guard {n : ℕ} (b : ℕ) (s : Signs66 n) (g : Finset (Arc66 n))
    (A : Finset (Fin n)) (m : ℕ) (i j : Arc66 n) (w : Fin m → Arc66 n) :
    pathProduct (step66 b s g A) j m i w =
      if middleVertices m i w ⊆ A then pathProduct (step66 b s g Finset.univ) j m i w
      else 0 := by
  induction m generalizing i with
  | zero => simpa [pathProduct, middleVertices] using step_guard b s g A i j
  | succ m ih =>
    rw [pathProduct, pathProduct, middleVertices, step_guard b s g A, ih]
    simp only [Finset.insert_subset_iff]
    by_cases h : i.2 ∈ A <;>
      by_cases hw : middleVertices m (w 0) (Fin.tail w) ⊆ A <;> simp [h, hw]

theorem total66_surviving_walks (m b : ℕ) (s : Signs66 (m + 1))
    (g : Finset (Arc66 (m + 1))) :
    total66 b s g =
      ∑ w : Arc66 (m + 1) × (Fin m → Arc66 (m + 1)),
        if middleVertices m w.1 w.2 = Finset.univ then
          pathProduct (step66 b s g Finset.univ) w.1 m w.1 w.2
        else 0 := by
  have expand (A : Finset (Fin (m + 1))) :
      Matrix.trace (step66 b s g A ^ (m + 1)) =
        ∑ w : Arc66 (m + 1) × (Fin m → Arc66 (m + 1)),
          if middleVertices m w.1 w.2 ⊆ A then
            pathProduct (step66 b s g Finset.univ) w.1 m w.1 w.2 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, pow_apply_sum_path]
    rw [Fintype.sum_prod_type (fun w : Arc66 (m + 1) × (Fin m → Arc66 (m + 1)) =>
      if middleVertices m w.1 w.2 ⊆ A then
        pathProduct (step66 b s g Finset.univ) w.1 m w.1 w.2 else 0)]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_congr rfl (fun w _ => pathProduct_guard b s g A m i i w)
  unfold total66
  simp only [Finset.powerset_univ, expand]
  simpa only [Fintype.card_fin] using
    (alternating_walk_sum (fun w : Arc66 (m + 1) × (Fin m → Arc66 (m + 1)) =>
      middleVertices m w.1 w.2) (fun w => pathProduct (step66 b s g Finset.univ) w.1 m w.1 w.2))


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

private theorem next_castSucc (m : ℕ) (i : Fin m) :
    next66 i.castSucc = i.succ := by
  apply Fin.ext
  change (i.val + 1) % (m + 1) = i.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private theorem next_last (m : ℕ) : next66 (Fin.last m) = 0 := by
  apply Fin.ext
  simp [next66]

theorem pathProduct_cyclic {α R : Type*} [CommMonoid R] (M : Matrix α α R)
    (m : ℕ) (w : Fin (m + 1) → α) :
    pathProduct M (w 0) m (w 0) (Fin.tail w) = ∏ i, M (w i) (w (next66 i)) := by
  have linear (k : ℕ) (v : Fin (k+1) → α) (j : α) :
      pathProduct M j k (v 0) (Fin.tail v) =
        (∏ i : Fin k, M (v i.castSucc) (v i.succ)) * M (v (Fin.last k)) j := by
    induction k generalizing j with
    | zero => simp [pathProduct]
    | succ k ih =>
      rw [pathProduct]
      change M (v 0) (v (0 : Fin (k+1)).succ) *
        pathProduct M j k ((Fin.tail v) 0) (Fin.tail (Fin.tail v)) = _
      rw [ih, Fin.prod_univ_succ]
      simp only [Fin.tail, ← Fin.succ_last, Fin.castSucc_succ, Fin.castSucc_zero]
      ac_rfl
  rw [linear]
  rw [Fin.prod_univ_castSucc]
  simp only [next_castSucc, next_last]

theorem middleVertices_image {n : ℕ} (m : ℕ) (w : Fin (m + 1) → Arc66 n) :
    middleVertices m (w 0) (Fin.tail w) = Finset.univ.image (Prod.snd ∘ w) := by
  induction m with
  | zero => ext v; simp [middleVertices]
  | succ m ih =>
    rw [middleVertices]
    change insert (w 0).2 (middleVertices m ((Fin.tail w) 0) (Fin.tail (Fin.tail w))) = _
    rw [ih]
    ext v
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro (h | ⟨k, hk⟩)
      · exact ⟨0, h.symm⟩
      · exact ⟨k.succ, hk⟩
    · rintro ⟨k, hk⟩
      cases k using Fin.cases with
      | zero => exact Or.inl hk.symm
      | succ j => exact Or.inr ⟨j, hk⟩

theorem total66_cyclic (m b : ℕ) (s : Signs66 (m + 1))
    (g : Finset (Arc66 (m + 1))) :
    total66 b s g =
      ∑ w : Fin (m + 1) → Arc66 (m + 1),
        if Function.Surjective (Prod.snd ∘ w) then
          ∏ i, step66 b s g Finset.univ (w i) (w (next66 i))
        else 0 := by
  classical
  rw [total66_surviving_walks]
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Arc66 (m+1)))
  rintro ⟨i, tail⟩
  let w : Fin (m + 1) → Arc66 (m + 1) := Fin.cons i tail
  change (if middleVertices m i tail = Finset.univ then
        pathProduct (step66 b s g Finset.univ) i m i tail else 0) =
    if Function.Surjective (Prod.snd ∘ w) then
      ∏ j, step66 b s g Finset.univ (w j) (w (next66 j)) else 0
  have h0 : w 0 = i := rfl
  have ht : Fin.tail w = tail := by
    unfold w
    exact @Fin.tail_cons m (fun _ => Arc66 (m + 1)) i tail
  have hu : middleVertices m i tail = Finset.univ ↔ Function.Surjective (Prod.snd ∘ w) := by
    rw [← ht, ← h0, middleVertices_image]
    simp [Finset.eq_univ_iff_forall, Function.Surjective]
  simp only [hu, ← pathProduct_cyclic, h0, ht]


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

theorem next_eq_rotate {n : ℕ} (i : Fin n) : next66 i = finRotate n i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    induction i using Fin.lastCases with
    | last => rw [finRotate_last]; apply Fin.ext; simp [next66]
    | cast i =>
      rw [show finRotate (m+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
      apply Fin.ext
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)

def cyclicArcs {n : ℕ} (w : Fin n → Fin n) : Fin n → Arc66 n :=
  fun i => (w i, w (next66 i))

def compatibleWalk {n : ℕ} (w : Fin n → Arc66 n) : Prop :=
  ∀ i, (w i).2 = (w (next66 i)).1

theorem compatible_walk_eq {n : ℕ} (w : Fin n → Arc66 n) (h : compatibleWalk w) :
    w = cyclicArcs (Prod.fst ∘ w) := by
  funext i
  exact Prod.ext rfl (h i)

theorem compatible_last_surj_iff {n : ℕ} (w : Fin n → Arc66 n) (h : compatibleWalk w) :
    Function.Surjective (Prod.snd ∘ w) ↔ Function.Surjective (Prod.fst ∘ w) := by
  have he : (Prod.snd ∘ w) = (Prod.fst ∘ w) ∘ finRotate n := by
    funext i
    exact (h i).trans (congrArg (fun j => (w j).1) (next_eq_rotate i))
  rw [he]
  exact ⟨fun h2 y => let ⟨i, hi⟩ := h2 y; ⟨finRotate n i, hi⟩,
    fun h2 => h2.comp (finRotate n).surjective⟩

noncomputable def compatibleWalkEquiv (n : ℕ) :
    {w : Fin n → Arc66 n // Function.Surjective (Prod.snd ∘ w) ∧ compatibleWalk w} ≃
    Equiv.Perm (Fin n) where
  toFun w := Equiv.ofBijective (Prod.fst ∘ w.val)
    ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨(compatible_last_surj_iff w.val w.property.2).mp w.property.1, rfl⟩)
  invFun σ := ⟨cyclicArcs σ, ⟨
    by
      have h : (Prod.snd ∘ cyclicArcs σ) = σ ∘ finRotate n := by
        funext i
        exact congrArg σ (next_eq_rotate i)
      rw [h]
      exact σ.surjective.comp (finRotate n).surjective,
    fun _ => rfl⟩⟩
  left_inv w := Subtype.ext (compatible_walk_eq w.val w.property.2).symm
  right_inv σ := Equiv.ext fun _ => rfl

theorem total66_polygon_weights (m b : ℕ) (s : Signs66 (m + 1))
    (g : Finset (Arc66 (m + 1))) :
    total66 b s g =
      ∑ σ : Equiv.Perm (Fin (m + 1)),
        ∏ i, step66 b s g Finset.univ (cyclicArcs σ i) (cyclicArcs σ (next66 i)) := by
  classical
  rw [total66_cyclic]
  let P (w : Fin (m + 1) → Arc66 (m + 1)) :=
    Function.Surjective (Prod.snd ∘ w) ∧ compatibleWalk w
  let weight (w : Fin (m + 1) → Arc66 (m + 1)) :=
    ∏ i, step66 b s g Finset.univ (w i) (w (next66 i))
  have hz (w : Fin (m + 1) → Arc66 (m + 1)) (h : ¬ compatibleWalk w) :
      weight w = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [step66, hi]
  calc
    _ = ∑ w : Fin (m + 1) → Arc66 (m + 1), if P w then weight w else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : Function.Surjective (Prod.snd ∘ w)
      · by_cases hc : compatibleWalk w <;> simp [P, h, hc, weight, hz w]
      · simp [P, h]
    _ = ∑ w : {w // P w}, weight w.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter P) (fun w => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) weight
    _ = _ := Fintype.sum_equiv (compatibleWalkEquiv (m + 1)) _ _
      fun w => congrArg weight (compatible_walk_eq w.val w.property.2)


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

def turnsLeft {n : ℕ} (s : Signs66 n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Bool :=
  s (σ i) (σ (next66 i)) (σ (next66 (next66 i)))

def leftTurns {n : ℕ} (s : Signs66 n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter fun i => turnsLeft s σ i = true).card

def admitsWalk {n : ℕ} (s : Signs66 n) (g : Finset (Arc66 n))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i,
    cyclicArcs σ i ∈ g ∧
    cyclicArcs σ (next66 i) ∈ g ∧
    σ i ≠ σ (next66 (next66 i)) ∧
    (turnsLeft s σ i = true ∨ (σ (next66 i)).val ≠ 0)

theorem cyclic_product_eq {n b : ℕ} (s : Signs66 n) (g : Finset (Arc66 n))
    (σ : Equiv.Perm (Fin n)) [Decidable (admitsWalk s g σ)] :
    (∏ i, step66 b s g univ (cyclicArcs σ i) (cyclicArcs σ (next66 i))) =
      if admitsWalk s g σ then (b : ℤ) ^ (2 * leftTurns s σ) else 0 := by
  classical
  have form (i : Fin n) :
      step66 b s g univ (cyclicArcs σ i) (cyclicArcs σ (next66 i)) =
        if cyclicArcs σ i ∈ g ∧ cyclicArcs σ (next66 i) ∈ g ∧
            σ i ≠ σ (next66 (next66 i)) then
          if turnsLeft s σ i = true then (b : ℤ)^2
          else if (σ (next66 i)).val = 0 then 0 else 1
        else 0 := by
    simp only [step66, Matrix.of_apply, cyclicArcs, turnsLeft, mem_univ, and_true,
      eq_self, true_and]
    by_cases h : (σ i, σ (next66 i)) ∈ g ∧
        (σ (next66 i), σ (next66 (next66 i))) ∈ g ∧ σ i ≠ σ (next66 (next66 i))
    · rw [ite_eq_left h]
      exact (ite_eq_left (show cyclicArcs σ i ∈ g ∧
        cyclicArcs σ (next66 i) ∈ g ∧ σ i ≠ σ (next66 (next66 i)) from h)).symm
    · rw [ite_eq_right h]
      exact (ite_eq_right (show ¬ (cyclicArcs σ i ∈ g ∧
        cyclicArcs σ (next66 i) ∈ g ∧ σ i ≠ σ (next66 (next66 i))) from h)).symm
  by_cases h : admitsWalk s g σ
  · rw [ite_eq_left h]
    have entry (i : Fin n) :
        step66 b s g univ (cyclicArcs σ i) (cyclicArcs σ (next66 i)) =
          if turnsLeft s σ i = true then (b : ℤ)^2 else 1 := by
      obtain ⟨h1,h2,h3,h4⟩ := h i
      rw [form, ite_eq_left ⟨h1,h2,h3⟩]
      by_cases hl : turnsLeft s σ i = true
      · simp [hl]
      · simp [hl, h4.resolve_left hl]
    simp_rw [entry, ← Finset.prod_filter]
    rw [Finset.prod_const, ← pow_mul]
    rfl
  · rw [ite_eq_right h]
    unfold admitsWalk at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    rw [form]
    split_ifs with hgood hl hz
    · exact False.elim (hi ⟨hgood.1,hgood.2.1,hgood.2.2,Or.inl hl⟩)
    · rfl
    · exact False.elim (hi ⟨hgood.1,hgood.2.1,hgood.2.2,Or.inr hz⟩)
    · rfl

noncomputable def walkTerm {n : ℕ} (b : ℕ) (s : Signs66 n)
    (g : Finset (Arc66 n)) (σ : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact if plane66 s g = true ∧ admitsWalk s g σ then b ^ (2 * leftTurns s σ) else 0

theorem weight66_eq_sum (m b : ℕ) (s : Signs66 (m + 1)) :
    weight66 b s = ∑ g : Finset (Arc66 (m + 1)), ∑ σ : Equiv.Perm (Fin (m + 1)), walkTerm b s g σ := by
  classical
  unfold weight66
  have cast_eq (g : Finset (Arc66 (m + 1))) :
      (if plane66 s g = true then total66 b s g else 0) =
        ((∑ σ : Equiv.Perm (Fin (m + 1)), walkTerm b s g σ : ℕ) : ℤ) := by
    rw [total66_polygon_weights]
    push_cast
    by_cases h : plane66 s g = true
    · rw [ite_eq_left h]
      apply Finset.sum_congr rfl
      intro σ _
      rw [cyclic_product_eq]
      by_cases ha : admitsWalk s g σ <;> simp [walkTerm, h, ha]
    · simp [walkTerm, h]
  simp_rw [cast_eq]
  rw [← Nat.cast_sum, Int.natAbs_natCast]


end ReflexivityWalk

end

section

open scoped BigOperators

namespace ReflexivityWalk

open Finset

theorem radix_gt_term_count (n w : ℕ) :
    Fintype.card (Finset (Arc66 n)) * Fintype.card (Equiv.Perm (Fin n)) < radix66 n w := by
  rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.factorial_le_pow n))
    (by unfold radix66; omega)

theorem radix_gt_placement_count (n w : ℕ) :
    Fintype.card (Fin n → Grid66 w) < radix66 n w := by
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [← pow_two, ← pow_mul]
  unfold radix66
  omega

theorem weight66_bounds (m w : ℕ) (s : Signs66 (m + 1)) (r : ℕ)
    (hupper : ∀ g σ, plane66 s g = true → admitsWalk s g σ → leftTurns s σ ≤ r)
    (hattain : ∃ g σ, plane66 s g = true ∧ admitsWalk s g σ ∧ leftTurns s σ = r) :
    let b := radix66 (m + 1) w
    b ^ (2 * r) ≤ weight66 b s ∧ weight66 b s < b ^ (2 * r + 1) := by
  classical
  dsimp
  let b := radix66 (m + 1) w
  change b ^ (2 * r) ≤ weight66 b s ∧ weight66 b s < b ^ (2 * r + 1)
  have hcount := radix_gt_term_count (m + 1) w
  change _ < b at hcount
  have hb : 1 ≤ b := by omega
  rw [weight66_eq_sum, ← Fintype.sum_prod_type
    (fun x : Finset (Arc66 (m + 1)) × Equiv.Perm (Fin (m + 1)) => walkTerm b s x.1 x.2)]
  constructor
  · obtain ⟨g,σ,hg,hσ,hr⟩ := hattain
    have hw : walkTerm b s g σ = b ^ (2*r) := by simp [walkTerm, hg, hσ, hr]
    rw [← hw]
    exact Finset.single_le_sum (f := fun x : Finset (Arc66 (m+1)) × Equiv.Perm (Fin (m+1)) =>
      walkTerm b s x.1 x.2) (fun _ _ => Nat.zero_le _) (mem_univ (g,σ))
  · have hmax (g σ) : walkTerm b s g σ ≤ b ^ (2*r) := by
      unfold walkTerm
      split_ifs with h
      · exact Nat.pow_le_pow_right hb (Nat.mul_le_mul_left _ (hupper g σ h.1 h.2))
      · exact Nat.zero_le _
    calc
      _ ≤ ∑ _ : Finset (Arc66 (m + 1)) × Equiv.Perm (Fin (m + 1)), b ^ (2*r) :=
        Finset.sum_le_sum fun x _ => hmax x.1 x.2
      _ = (Fintype.card (Finset (Arc66 (m + 1))) * Fintype.card (Equiv.Perm (Fin (m + 1)))) *
          b ^ (2*r) := by simp [Fintype.card_prod]
      _ < b ^ (2 * r + 1) := by
        rw [pow_succ, mul_comm (b ^ (2 * r))]
        exact Nat.mul_lt_mul_of_pos_right hcount (pow_pos (by omega) _)


end ReflexivityWalk

end
