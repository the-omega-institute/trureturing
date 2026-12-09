/- GID: D5/S3/Combinatorics/Poset/PreorderPolytope/GreedyVertices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/PreorderPolytope/GreedyVertices
   mirror-E: none(waiver:symbolic-preorder-polytope-proof)
   anchors: []
   utility: none
   digest: Characterize preorder polytope vertices by strict greedy ideal increments. -/

import Mathlib.Analysis.Convex.Exposed
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Ring.Real

open scoped BigOperators
open Set

namespace ClarkeDavisHigashitani

noncomputable section

/-- Each active inequality has zero slack. The sum of the active linear forms
exposes an extreme point, because one can move a small distance away from any
other feasible point satisfying the same equalities. -/
theorem extreme_finite_inequalities {E K : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype K] (a : K → E →ₗ[ℝ] ℝ) (b : K → ℝ) (x : E) :
    x ∈ Set.extremePoints ℝ {z | ∀ i, a i z ≤ b i} ↔
      (∀ i, a i x ≤ b i) ∧
      ∀ y, (∀ i, a i y ≤ b i) →
        (∀ i, a i x = b i → a i y = b i) → y = x := by
  classical
  rw [mem_extremePoints_iff_left]
  constructor
  · rintro ⟨hx, he⟩
    refine ⟨hx, fun y hy ht => ?_⟩
    have localStep (i : K) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
        a i x + ε * (a i x - a i y) ≤ b i := by
      by_cases hi : a i x = b i
      · exact ⟨1, zero_lt_one, fun ε _ _ => by simp [hi, ht i hi]⟩
      by_cases hd : a i x - a i y ≤ 0
      · exact ⟨1, zero_lt_one, fun ε hε _ => by
          linarith [mul_nonpos_of_nonneg_of_nonpos hε hd, hx i]⟩
      · have hd' : 0 < a i x - a i y := lt_of_not_ge hd
        have hb : 0 < b i - a i x := sub_pos.mpr (lt_of_le_of_ne (hx i) hi)
        refine ⟨(b i - a i x) / (a i x - a i y), div_pos hb hd', fun ε _ hε => ?_⟩
        have hm := (le_div_iff₀ hd').mp hε
        linarith
    have uniform (s : Finset K) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, ∀ ε : ℝ,
        0 ≤ ε → ε ≤ δ → a i x + ε * (a i x - a i y) ≤ b i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, zero_lt_one, by simp⟩
      | @insert i s hi ih =>
        obtain ⟨δ, hδ, hs⟩ := ih
        obtain ⟨d, hd, hloc⟩ := localStep i
        refine ⟨min δ d, lt_min hδ hd, fun j hj ε hε hh => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hloc ε hε (hh.trans (min_le_right ..))
        · exact hs j hj ε hε (hh.trans (min_le_left ..))
    obtain ⟨ε, hε, hs⟩ := uniform Finset.univ
    let z := x + ε • (x - y)
    have hz : z ∈ {z | ∀ i, a i z ≤ b i} := by
      intro i
      simpa [z, map_add, map_sub, map_smul] using hs i (Finset.mem_univ _) ε hε.le le_rfl
    have hden : 0 < 1 + ε := by linarith
    apply he y hy z hz
    refine ⟨ε / (1 + ε), 1 / (1 + ε), div_pos hε hden, div_pos zero_lt_one hden, ?_, ?_⟩
    · field_simp
      ring
    · simp only [z, smul_add, smul_sub, smul_smul]
      have heq : 1 / (1 + ε) * ε = ε / (1 + ε) := by ring
      rw [heq]
      abel_nf
      rw [← add_smul]
      have hc : 1 / (1 + ε) + ε / (1 + ε) = 1 := by field_simp
      rw [hc, one_smul]
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy z hz hyz => h y hy (fun i hi => ?_)⟩
    obtain ⟨r, s, hr, hs, hrs, hrz⟩ := hyz
    change r • y + s • z = x at hrz
    have hval := congrArg (a i) hrz
    simp only [map_add, map_smul, smul_eq_mul, hi] at hval
    by_contra! hne
    have hlt := lt_of_le_of_ne (hy i) hne
    have hy' := mul_lt_mul_of_pos_left hlt hr
    have hz' := mul_le_mul_of_nonneg_left (hz i) hs.le
    have hbound : r * b i + s * b i = b i := by rw [← add_mul, hrs, one_mul]
    linarith

def tightObjective {E K : Type*} [AddCommGroup E] [Module ℝ E] [Fintype K]
    (a : K → E →ₗ[ℝ] ℝ) (b : K → ℝ) (x : E) : E →ₗ[ℝ] ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => a i x = b i), a i

theorem extreme_iff_unique_tight_objective {E K : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype K] (a : K → E →ₗ[ℝ] ℝ) (b : K → ℝ) (x : E) :
    x ∈ Set.extremePoints ℝ {z | ∀ i, a i z ≤ b i} ↔
      (∀ i, a i x ≤ b i) ∧
      ∀ y, (∀ i, a i y ≤ b i) →
        tightObjective a b x y ≤ tightObjective a b x x ∧
        (tightObjective a b x y = tightObjective a b x x → y = x) := by
  classical
  rw [extreme_finite_inequalities]
  let active := Finset.univ.filter (fun i => a i x = b i)
  have expr (y : E) : tightObjective a b x y = ∑ i ∈ active, a i y := LinearMap.sum_apply ..
  have feas (y : E) (hy : ∀ i, a i y ≤ b i) (i : K) (hi : i ∈ active) :
      a i y ≤ a i x := (hy i).trans_eq (Finset.mem_filter.mp hi).2.symm
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy => ⟨?_, fun he => h y hy ?_⟩⟩
    · simpa only [expr] using Finset.sum_le_sum (feas y hy)
    · intro i hi
      have he' : (∑ i ∈ active, a i y) = ∑ i ∈ active, a i x := by simpa only [expr] using he
      have hai : i ∈ active := by simp [active, hi]
      by_contra! hne
      have hlt := lt_of_le_of_ne (feas y hy i hai) (hne.trans_eq hi.symm)
      exact (Finset.sum_lt_sum (feas y hy) ⟨i, hai, hlt⟩).ne he'
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy ht => (h y hy).2 ?_⟩
    simp only [expr]
    exact Finset.sum_congr rfl fun i hi => (ht i (Finset.mem_filter.mp hi).2).trans
      (Finset.mem_filter.mp hi).2.symm

variable {α : Type*} [Fintype α] [Preorder α]

def IsLower (I : Finset α) : Prop :=
  ∀ ⦃p q⦄, p ≤ q → q ∈ I → p ∈ I

/-- Definition 1.1 of the source, with finite lower ideals represented by finsets. -/
def Q : Set (α → ℝ) :=
  {x | (∀ p, 0 ≤ x p) ∧ ∀ I : Finset α, IsLower I → ∑ p ∈ I, x p ≤ I.card}

def idealForm (I : Finset α) : (α → ℝ) →ₗ[ℝ] ℝ :=
  ∑ p ∈ I, LinearMap.proj p

omit [Fintype α] [Preorder α] in
@[simp] theorem idealForm_apply (I : Finset α) (x : α → ℝ) :
    idealForm I x = ∑ p ∈ I, x p := by simp [idealForm, LinearMap.sum_apply]

def qNormal : (α ⊕ {I : Finset α // IsLower I}) → (α → ℝ) →ₗ[ℝ] ℝ
  | .inl p => -LinearMap.proj p
  | .inr I => idealForm I.val

def qBound : (α ⊕ {I : Finset α // IsLower I}) → ℝ
  | .inl _ => 0
  | .inr I => I.val.card

omit [Fintype α] in
theorem mem_q_iff (x : α → ℝ) : x ∈ Q ↔ ∀ k, qNormal k x ≤ qBound k := by
  constructor
  · intro h k
    cases k with
    | inl p => simpa [qNormal, qBound] using h.1 p
    | inr I => simpa [qNormal, qBound] using h.2 I.val I.property
  · intro h
    exact ⟨fun p => by simpa [qNormal, qBound] using h (.inl p),
      fun I hI => by simpa [qNormal, qBound] using h (.inr ⟨I, hI⟩)⟩

def objective (w x : α → ℝ) : ℝ := ∑ p, w p * x p

omit [Preorder α] in
theorem linear_eq_objective [DecidableEq α] (l : (α → ℝ) →ₗ[ℝ] ℝ) :
    ∀ x, l x = objective (fun p => l (Pi.single p 1)) x := by
  classical
  intro x
  have hs : (∑ p, x p • Pi.single p (1 : ℝ)) = x := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hs]
  simp [objective, map_sum, map_smul, mul_comm]

/-- Dot-product weights for the sum of the normals active at `x`. -/
def exposureWeights [DecidableEq α] (x : α → ℝ) (p : α) : ℝ := by
  classical
  exact tightObjective (qNormal (α := α)) qBound x (Pi.single p 1)

theorem exposureWeights_spec [DecidableEq α] {x : α → ℝ}
    (hx : x ∈ Set.extremePoints ℝ Q) :
    ∀ y ∈ Q, objective (exposureWeights x) y ≤ objective (exposureWeights x) x ∧
      (objective (exposureWeights x) y = objective (exposureWeights x) x → y = x) := by
  classical
  have heq : (Q : Set (α → ℝ)) = {z | ∀ i, qNormal i z ≤ qBound i} :=
    Set.ext fun y => mem_q_iff y
  rw [heq, extreme_iff_unique_tight_objective] at hx
  simp only [heq]
  let l := tightObjective (qNormal (α := α)) qBound x
  intro y hy
  change objective (fun p => l (Pi.single p 1)) y ≤
    objective (fun p => l (Pi.single p 1)) x ∧
    (objective (fun p => l (Pi.single p 1)) y =
      objective (fun p => l (Pi.single p 1)) x → y = x)
  rw [← linear_eq_objective l, ← linear_eq_objective l]
  exact hx.2 y hy

theorem extreme_has_weight {x : α → ℝ} (hx : x ∈ Set.extremePoints ℝ Q) :
    ∃ w : α → ℝ, ∀ y ∈ Q, objective w y ≤ objective w x ∧
      (objective w y = objective w x → y = x) := by
  classical
  exact ⟨exposureWeights x, exposureWeights_spec hx⟩

def objectiveForm (w : α → ℝ) : (α → ℝ) →L[ℝ] ℝ :=
  ∑ p, w p • ContinuousLinearMap.proj p

omit [Preorder α] in
@[simp] theorem objectiveForm_apply (w y : α → ℝ) :
    objectiveForm w y = objective w y := by simp [objectiveForm, objective]

theorem exposedPoints_eq_extremePoints :
    (Q : Set (α → ℝ)).exposedPoints ℝ = Q.extremePoints ℝ := by
  classical
  apply exposedPoints_subset_extremePoints.antisymm
  intro x hx
  let w := exposureWeights x
  refine ⟨hx.1, objectiveForm w, fun y hy => ?_⟩
  simp only [objectiveForm_apply]
  have h := exposureWeights_spec hx y hy
  exact ⟨h.1, fun he => h.2 (le_antisymm h.1 he)⟩

section Greedy

variable [DecidableEq α] [DecidableLE α]

def down (p : α) : Finset α := Finset.univ.filter (· ≤ p)

omit [DecidableEq α] in
@[simp] theorem mem_down {p q : α} : q ∈ down p ↔ q ≤ p := by simp [down]

def step (D : Finset α) (p : α) : Finset α := D ∪ down p

def cover : Finset α → List α → Finset α
  | D, [] => D
  | D, p :: ps => cover (step D p) ps

@[simp] theorem cover_nil (D : Finset α) : cover D [] = D := rfl
@[simp] theorem cover_cons (D : Finset α) (p : α) (ps : List α) :
    cover D (p :: ps) = cover (step D p) ps := rfl

theorem cover_append (D : Finset α) (ps qs : List α) :
    cover D (ps ++ qs) = cover (cover D ps) qs := by
  induction ps generalizing D with
  | nil => rfl
  | cons p ps ih => exact ih (step D p)

theorem subset_step (D : Finset α) (p : α) : D ⊆ step D p := Finset.subset_union_left

@[simp] theorem mem_cover {D : Finset α} {ps : List α} {q : α} :
    q ∈ cover D ps ↔ q ∈ D ∨ ∃ p ∈ ps, q ≤ p := by
  induction ps generalizing D with
  | nil => simp
  | cons p ps ih => simp [ih, step, or_assoc, exists_eq_or_imp, or_left_comm]

theorem lower_cover {D : Finset α} (hD : IsLower D) (ps : List α) :
    IsLower (cover D ps) := by
  intro p q hpq hq
  rw [mem_cover] at hq ⊢
  rcases hq with hq | ⟨r, hr, hqr⟩
  · exact .inl (hD hpq hq)
  · exact .inr ⟨r, hr, hpq.trans hqr⟩

omit [Fintype α] [DecidableEq α] [DecidableLE α] in
theorem lower_empty : IsLower (∅ : Finset α) := by simp [IsLower]

def quota (D I : Finset α) : ℝ := (I \ D).card

def mass (D : Finset α) (p : α) : ℝ := quota D (down p)

def greedy : Finset α → List α → α → ℝ
  | _, [] => 0
  | D, p :: ps => Pi.single p (mass D p) + greedy (step D p) ps

@[simp] theorem greedy_nil (D : Finset α) : greedy D [] = 0 := rfl
@[simp] theorem greedy_cons (D : Finset α) (p : α) (ps : List α) :
    greedy D (p :: ps) = Pi.single p (mass D p) + greedy (step D p) ps := rfl

theorem greedy_append (D : Finset α) (ps qs : List α) :
    greedy D (ps ++ qs) = greedy D ps + greedy (cover D ps) qs := by
  induction ps generalizing D with
  | nil => simp
  | cons p ps ih => simp [ih, add_assoc]

theorem greedy_off_list {D : Finset α} {ps : List α} {q : α} (hq : q ∉ ps) :
    greedy D ps q = 0 := by
  induction ps generalizing D with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at hq
    simp [hq.1, ih hq.2]

omit [Fintype α] [Preorder α] [DecidableLE α] in
theorem quota_nonneg (D I : Finset α) : 0 ≤ quota D I := Nat.cast_nonneg _

private theorem quota_split {D I : Finset α} {p : α} (hd : down p ⊆ I) :
    quota D I = mass D p + quota (step D p) I := by
  have hsub : down p \ D ⊆ I \ D := Finset.sdiff_subset_sdiff hd (Subset.rfl)
  have hs : (I \ D) \ (down p \ D) = I \ step D p := by
    ext q
    simp [step]
    tauto
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [hs] at hc
  unfold mass quota
  exact_mod_cast (show (I \ D).card = (down p \ D).card + (I \ step D p).card by omega)

theorem greedy_nonneg (D : Finset α) (ps : List α) (q : α) : 0 ≤ greedy D ps q := by
  induction ps generalizing D with
  | nil => simp
  | cons p ps ih =>
    simp only [greedy_cons, Pi.add_apply]
    apply add_nonneg _ (ih _)
    simp only [Pi.single_apply]
    split_ifs
    · exact quota_nonneg ..
    · exact le_rfl

theorem greedy_zero_covered {D : Finset α} (hD : IsLower D) (ps : List α)
    {q : α} (hq : q ∈ D) : greedy D ps q = 0 := by
  induction ps generalizing D with
  | nil => rfl
  | cons p ps ih =>
    have hs : IsLower (step D p) := lower_cover hD [p]
    have ht := ih hs (subset_step D p hq)
    simp only [greedy_cons, Pi.add_apply, ht, add_zero, Pi.single_apply]
    split_ifs with h
    · subst q
      have hsub : down p ⊆ D := fun a ha => hD (mem_down.mp ha) hq
      simp [mass, quota, Finset.sdiff_eq_empty_iff_subset.mpr hsub]
    · rfl

omit [Fintype α] [Preorder α] [DecidableLE α] in
private theorem sum_single (I : Finset α) (p : α) (z : ℝ) :
    (∑ q ∈ I, Pi.single p z q) = if p ∈ I then z else 0 := by
  simp [Pi.single_apply, eq_comm]

theorem greedy_ideal_bound (D : Finset α) (ps : List α) (I : Finset α) (hI : IsLower I) :
    (∑ q ∈ I, greedy D ps q) ≤ quota D I := by
  induction ps generalizing D with
  | nil => simpa using quota_nonneg D I
  | cons p ps ih =>
    simp only [greedy_cons, Pi.add_apply, Finset.sum_add_distrib, sum_single]
    by_cases hp : p ∈ I
    · rw [ite_eq_left hp, quota_split (fun q hq => hI (mem_down.mp hq) hp)]
      exact add_le_add_right (ih _) _
    · rw [ite_eq_right hp, zero_add]
      refine (ih _).trans ?_
      unfold quota
      exact_mod_cast Finset.card_le_card
        (Finset.sdiff_subset_sdiff (Subset.rfl : I ⊆ I) (subset_step D p))

theorem greedy_feasible (ps : List α) : greedy ∅ ps ∈ Q := by
  exact ⟨greedy_nonneg ∅ ps, fun I hI => by simpa [quota] using greedy_ideal_bound ∅ ps I hI⟩

private theorem greedy_sum_cover (D : Finset α) (ps : List α) :
    (∑ q ∈ cover D ps, greedy D ps q) = quota D (cover D ps) := by
  induction ps generalizing D with
  | nil => simp [quota]
  | cons p ps ih =>
    have hp : p ∈ cover D (p :: ps) := mem_cover.mpr (.inr ⟨p, by simp, le_rfl⟩)
    have hd : down p ⊆ cover D (p :: ps) :=
      fun q hq => mem_cover.mpr (.inr ⟨p, by simp, mem_down.mp hq⟩)
    simp only [greedy_cons, Pi.add_apply, Finset.sum_add_distrib, sum_single, hp, ite_true]
    change mass D p + (∑ q ∈ cover (step D p) ps, greedy (step D p) ps q) =
      quota D (cover D (p :: ps))
    rw [ih, quota_split hd]
    rfl

theorem greedy_prefix_tight (ps qs : List α) :
    (∑ q ∈ ps.toFinset, greedy ∅ (ps ++ qs) q) = (cover ∅ ps).card := by
  have hsub : ps.toFinset ⊆ cover (∅ : Finset α) ps := by
    intro q hq
    exact mem_cover.mpr (.inr ⟨q, List.mem_toFinset.mp hq, le_rfl⟩)
  simp only [greedy_append, Pi.add_apply, Finset.sum_add_distrib]
  have hz : (∑ q ∈ ps.toFinset, greedy (cover ∅ ps) qs q) = 0 :=
    Finset.sum_eq_zero fun q hq => greedy_zero_covered (lower_cover lower_empty ps) qs (hsub hq)
  rw [hz, add_zero]
  have hsum : (∑ q ∈ ps.toFinset, greedy ∅ ps q) = ∑ q ∈ cover ∅ ps, greedy ∅ ps q :=
    Finset.sum_subset hsub (fun q _ hq => greedy_off_list (List.mem_toFinset.not.mp hq))
  rw [hsum]
  simpa [quota] using greedy_sum_cover (∅ : Finset α) ps

theorem endpoint_sum_bound {y : α → ℝ} (hy : y ∈ Q) (ps : List α) :
    (∑ p ∈ ps.toFinset, y p) ≤ (cover ∅ ps).card := by
  have hsub : ps.toFinset ⊆ cover (∅ : Finset α) ps := by
    intro q hq
    exact mem_cover.mpr (.inr ⟨q, List.mem_toFinset.mp hq, le_rfl⟩)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hy.1 q)).trans
    (hy.2 _ (lower_cover lower_empty ps))

omit [Fintype α] [Preorder α] [DecidableLE α] in
private theorem toFinset_snoc (ps : List α) (p : α) :
    (ps ++ [p]).toFinset = insert p ps.toFinset := by
  ext q
  simp

omit [Fintype α] [Preorder α] [DecidableLE α] in
/-- Summation by parts on decreasing weights. When all weight drops are
strict, equality forces equality in every prefix. -/
theorem telescoping_bounds (w y g : α → ℝ) (ps : List α) (t : ℝ)
    (hn : ps.Nodup) (hs : ps.Pairwise (fun p q => w q ≤ w p))
    (hf : ∀ p ∈ ps, t ≤ w p)
    (hprefix : ∀ a b : List α, a ++ b = ps →
      (∑ p ∈ a.toFinset, y p) ≤ ∑ p ∈ a.toFinset, g p) :
    let total (v : α → ℝ) := ∑ p ∈ ps.toFinset, (w p - t) * v p
    total y ≤ total g ∧
      (ps.Pairwise (fun p q => w q < w p) →
        (∀ p ∈ ps, t < w p) → total y = total g →
        ∀ a b : List α, a ++ b = ps →
          (∑ p ∈ a.toFinset, y p) = ∑ p ∈ a.toFinset, g p) := by
  induction ps using List.reverseRecOn generalizing t with
  | nil => simp
  | append_singleton ps p ih =>
    have hp : p ∉ ps.toFinset := by
      intro hm
      exact (List.nodup_append.mp hn).2.2 p (List.mem_toFinset.mp hm) p (by simp) rfl
    have hn' := (List.nodup_append.mp hn).1
    have hpair := List.pairwise_append.mp hs
    have hprevious := ih (w p) hn' hpair.1
      (fun q hq => hpair.2.2 q hq p (by simp))
      (fun a b hab => hprefix a (b ++ [p]) (by rw [← List.append_assoc, hab]))
    have previousIdentity (v : α → ℝ) :
        (∑ q ∈ (ps ++ [p]).toFinset, (w q - w p) * v q) =
          ∑ q ∈ ps.toFinset, (w q - w p) * v q := by
      simp [Finset.sum_insert hp]
    have hstep := mul_le_mul_of_nonneg_left (hprefix (ps ++ [p]) [] (by simp))
      (sub_nonneg.mpr (hf p (by simp)))
    have identity (v : α → ℝ) :
        (∑ q ∈ (ps ++ [p]).toFinset, (w q - t) * v q) =
          (∑ q ∈ ps.toFinset, (w q - w p) * v q) +
            (w p - t) * ∑ q ∈ (ps ++ [p]).toFinset, v q := by
      rw [← previousIdentity v, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    dsimp only
    rw [identity y, identity g]
    refine ⟨add_le_add hprevious.1 hstep, fun hstrict hf' heq a b hab => ?_⟩
    have hpw : 0 < w p - t := sub_pos.mpr (hf' p (by simp))
    by_cases hb : b = []
    · subst b
      have ha : a = ps ++ [p] := by simpa using hab
      subst a
      apply (eq_of_le_of_not_lt (hprefix (ps ++ [p]) [] (by simp)))
      intro hlt
      have hh := mul_lt_mul_of_pos_left hlt hpw
      exact (add_lt_add_of_le_of_lt hprevious.1 hh).ne heq
    · have ha : a.length ≤ ps.length := by
        have hlen := congrArg List.length hab
        have hpos : 0 < b.length := List.length_pos_iff.mpr hb
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have ha' : ps.take a.length = a := by
        rw [← List.take_append_of_le_length ha, ← hab, List.take_left]
      have hpp := List.pairwise_append.mp hstrict
      have hePrev :
          (∑ q ∈ ps.toFinset, (w q - w p) * y q) =
            ∑ q ∈ ps.toFinset, (w q - w p) * g q := by
        apply eq_of_le_of_not_lt hprevious.1
        intro hh
        exact (add_lt_add_of_lt_of_le hh hstep).ne heq
      apply hprevious.2 hpp.1 (fun q hq => hpp.2.2 q hq p (by simp)) hePrev a (ps.drop a.length)
      exact (congrArg (· ++ ps.drop a.length) ha'.symm).trans (List.take_append_drop ..)

omit [Fintype α] [Preorder α] [DecidableEq α] [DecidableLE α] in
def sortPositive (w : α → ℝ) (points : List α) : List α :=
  (points.filter (fun p => decide (0 < w p))).mergeSort (fun p q => decide (w q ≤ w p))

omit [Fintype α] [Preorder α] [DecidableEq α] [DecidableLE α] in
@[simp] theorem mem_sortPositive (w : α → ℝ) (points : List α) (p : α) :
    p ∈ sortPositive w points ↔ p ∈ points ∧ 0 < w p := by
  simp [sortPositive]

omit [Fintype α] [Preorder α] [DecidableEq α] [DecidableLE α] in
theorem sortPositive_nodup (w : α → ℝ) {points : List α} (h : points.Nodup) :
    (sortPositive w points).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (h.filter _)

omit [Fintype α] [Preorder α] [DecidableEq α] [DecidableLE α] in
theorem sortPositive_decreasing (w : α → ℝ) (points : List α) :
    (sortPositive w points).Pairwise (fun p q => w q ≤ w p) := by
  unfold sortPositive
  have ht (a b c : α) : decide (w b ≤ w a) = true → decide (w c ≤ w b) = true →
      decide (w c ≤ w a) = true := by simpa using fun h₁ h₂ => le_trans h₂ h₁
  have htot (a b : α) : (decide (w b ≤ w a) || decide (w a ≤ w b)) = true := by
    simp [le_total]
  simpa only [decide_eq_true_eq] using List.pairwise_mergeSort ht htot _

theorem greedy_maximizes_ordered (w y : α → ℝ) (hy : y ∈ Q) (ps : List α)
    (hn : ps.Nodup) (hs : ps.Pairwise (fun p q => w q ≤ w p))
    (hmem : ∀ p : α, p ∈ ps ↔ 0 < w p) :
    objective w y ≤ objective w (greedy ∅ ps) := by
  have ht : ∀ q ∈ ps, 0 ≤ w q := fun q hq => ((hmem q).mp hq).le
  have hh := (telescoping_bounds w y (greedy ∅ ps) ps 0 hn hs ht (fun a b hab => by
    rw [← hab, greedy_prefix_tight a b]
    exact endpoint_sum_bound hy a)).1
  simp only [sub_zero] at hh
  have hoff (p : α) (_ : p ∈ (Finset.univ : Finset α)) (hp : p ∉ ps.toFinset) :
      w p * y p ≤ 0 := by
    have hpw : ¬ 0 < w p := fun h => hp (List.mem_toFinset.mpr ((hmem p).mpr h))
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpw) (hy.1 p)
  unfold objective
  refine (Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _) hoff).trans ?_
  refine hh.trans_eq (Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => ?_))
  rw [greedy_off_list (List.mem_toFinset.not.mp hp), mul_zero]

def positiveOrder (w : α → ℝ) : List α :=
  sortPositive w (Finset.univ : Finset α).toList

omit [Preorder α] [DecidableEq α] [DecidableLE α] in
@[simp] theorem mem_positiveOrder (w : α → ℝ) (p : α) :
    p ∈ positiveOrder w ↔ 0 < w p := by simp [positiveOrder]

theorem greedy_maximizes (w y : α → ℝ) (hy : y ∈ Q) :
    objective w y ≤ objective w (greedy ∅ (positiveOrder w)) :=
  greedy_maximizes_ordered w y hy (positiveOrder w)
    (sortPositive_nodup w (Finset.nodup_toList _))
    (sortPositive_decreasing w _) (mem_positiveOrder w)

def Strict : Finset α → List α → Prop
  | _, [] => True
  | D, p :: ps => p ∉ D ∧ Strict (step D p) ps

theorem strict_iff_growing (D : Finset α) (p : α) (hD : IsLower D) :
    p ∉ D ↔ D ⊂ step D p := by
  constructor
  · intro hp
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_step D p, fun he => hp ?_⟩
    rw [he]
    exact Finset.mem_union_right _ (mem_down.mpr le_rfl)
  · intro hs hp
    exact hs.ne (Finset.union_eq_left.mpr (fun q hq => hD (mem_down.mp hq) hp)).symm

def prune : Finset α → List α → List α
  | _, [] => []
  | D, p :: ps => if p ∈ D then prune D ps else p :: prune (step D p) ps

theorem prune_spec (D : Finset α) (hD : IsLower D) (ps : List α) :
    Strict D (prune D ps) ∧ greedy D (prune D ps) = greedy D ps := by
  induction ps generalizing D with
  | nil => exact ⟨trivial, rfl⟩
  | cons p ps ih =>
    by_cases hp : p ∈ D
    · have hd : down p ⊆ D := fun q hq => hD (mem_down.mp hq) hp
      have hstep : step D p = D := Finset.union_eq_left.mpr hd
      have hm : mass D p = 0 := by
        simp [mass, quota, Finset.sdiff_eq_empty_iff_subset.mpr hd]
      simpa [prune, hp, hstep, hm] using ih D hD
    · obtain ⟨hs, he⟩ := ih (step D p) (lower_cover hD [p])
      simp only [prune, ite_eq_right hp]
      exact ⟨⟨hp, hs⟩, by simp [he]⟩

theorem strict_disjoint (D : Finset α) (ps : List α) (h : Strict D ps) :
    ∀ p ∈ ps, p ∉ D := by
  induction ps generalizing D with
  | nil => simp
  | cons p ps ih =>
    rintro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact fun hDq => ih (step D p) h.2 q hq (subset_step D p hDq)

theorem strict_nodup (D : Finset α) (ps : List α) (h : Strict D ps) : ps.Nodup := by
  induction ps generalizing D with
  | nil => simp
  | cons p ps ih =>
    refine List.nodup_cons.mpr ⟨fun hp => ?_, ih (step D p) h.2⟩
    exact strict_disjoint (step D p) ps h.2 p hp
      (Finset.mem_union_right _ (mem_down.mpr le_rfl))

theorem strict_tail {D : Finset α} {ps qs : List α} (h : Strict D (ps ++ qs)) :
    Strict (cover D ps) qs := by
  induction ps generalizing D with
  | nil => exact h
  | cons p ps ih => exact ih h.2

theorem extreme_has_strict_chain {x : α → ℝ} (hx : x ∈ Set.extremePoints ℝ Q) :
    ∃ ps : List α, Strict ∅ ps ∧ greedy ∅ ps = x := by
  obtain ⟨w, hw⟩ := extreme_has_weight hx
  let g := greedy ∅ (positiveOrder w)
  have hg : g ∈ Q := greedy_feasible _
  have he : g = x := (hw g hg).2
    (le_antisymm (hw g hg).1 (greedy_maximizes w x hx.1))
  obtain ⟨hp, hps⟩ := prune_spec ∅ lower_empty (positiveOrder w)
  exact ⟨_, hp, hps.trans he⟩

omit [Fintype α] [Preorder α] [DecidableLE α] in
private theorem prefix_sum_determine (x y : α → ℝ) (ps : List α) (hn : ps.Nodup)
    (ht : ∀ a b : List α, a ++ b = ps →
      (∑ p ∈ a.toFinset, x p) = ∑ p ∈ a.toFinset, y p) :
    ∀ p ∈ ps, x p = y p := by
  induction ps using List.reverseRecOn with
  | nil => simp
  | append_singleton ps p ih =>
    have hprev := ih (List.nodup_append.mp hn).1
      (fun a b hab => ht a (b ++ [p]) (by rw [← List.append_assoc, hab]))
    have hp : p ∉ ps.toFinset := by
      intro hm
      exact (List.nodup_append.mp hn).2.2 p (List.mem_toFinset.mp hm) p (by simp) rfl
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hprev q hq
    · have hq' : q = p := List.mem_singleton.mp hq
      subst q
      have he := ht (ps ++ [p]) [] (by simp)
      rw [toFinset_snoc, Finset.sum_insert hp, Finset.sum_insert hp] at he
      have hsum : (∑ q ∈ ps.toFinset, x q) = ∑ q ∈ ps.toFinset, y q :=
        Finset.sum_congr rfl (fun q hq => hprev q (List.mem_toFinset.mp hq))
      linarith

omit [Fintype α] [Preorder α] [DecidableLE α] in
/-- Give the chosen endpoints positive weights decreasing by one in list
order and give every unused coordinate weight minus one. -/
def chainWeights (ps : List α) (p : α) : ℝ :=
  if p ∈ ps then (ps.length : ℝ) - ps.idxOf p else -1

omit [Fintype α] [Preorder α] [DecidableLE α] in
theorem chainWeights_positive (ps : List α) (p : α) (hp : p ∈ ps) :
    0 < chainWeights ps p := by
  rw [chainWeights, ite_eq_left hp]
  exact sub_pos.mpr (by exact_mod_cast (List.idxOf_lt_length_of_mem hp))

omit [Fintype α] [Preorder α] [DecidableLE α] in
theorem chainWeights_decreasing (ps : List α) (h : ps.Nodup) :
    ps.Pairwise (fun p q => chainWeights ps q < chainWeights ps p) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [chainWeights, List.getElem_mem, ite_true, h.idxOf_getElem]
  have hlt : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  linarith

/-- A strictly decreasing positive objective on the chosen coordinates,
with negative weights on all others, uniquely exposes the greedy vector. -/
theorem greedy_unique_strict_weights (w : α → ℝ) (ps : List α)
    (hn : ps.Nodup) (hs : ps.Pairwise (fun p q => w q < w p))
    (hp : ∀ p ∈ ps, 0 < w p) (hneg : ∀ p ∉ ps, w p < 0)
    (y : α → ℝ) (hy : y ∈ Q) :
    objective w y ≤ objective w (greedy ∅ ps) ∧
      (objective w y = objective w (greedy ∅ ps) → y = greedy ∅ ps) := by
  let g := greedy (∅ : Finset α) ps
  let onList (v : α → ℝ) := ∑ p ∈ ps.toFinset, w p * v p
  let offList (v : α → ℝ) :=
    ∑ p ∈ (Finset.univ : Finset α) \ ps.toFinset, w p * v p
  have total (v : α → ℝ) : objective w v = onList v + offList v := by
    unfold objective onList offList
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
  have hg : offList g = 0 := by
    apply Finset.sum_eq_zero
    intro p hh
    change w p * greedy (∅ : Finset α) ps p = 0
    rw [greedy_off_list (List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hh).2), mul_zero]
  have ho (p : α) (hh : p ∈ (Finset.univ : Finset α) \ ps.toFinset) : w p * y p ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hneg p (List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hh).2)).le
      (hy.1 p)
  have hoy : offList y ≤ 0 := Finset.sum_nonpos ho
  have ht := telescoping_bounds w y g ps 0 hn (hs.imp fun h => h.le)
    (fun p h => (hp p h).le) (fun a b hab => by
      change (∑ p ∈ a.toFinset, y p) ≤ ∑ p ∈ a.toFinset, greedy ∅ ps p
      rw [← hab, greedy_prefix_tight]
      exact endpoint_sum_bound hy a)
  simp only [sub_zero] at ht
  have hon : onList y ≤ onList g := ht.1
  rw [total y, total g, hg, add_zero]
  refine ⟨by linarith, fun htotal => ?_⟩
  have heq : onList y = onList g := by linarith
  have hoff : offList y = 0 := by linarith
  have hprefix := ht.2 hs hp heq
  funext p
  by_cases h : p ∈ ps
  · exact prefix_sum_determine y g ps hn hprefix p h
  · rw [greedy_off_list h]
    by_contra hyne
    have hh : p ∈ (Finset.univ : Finset α) \ ps.toFinset := by simpa using h
    have hlt : w p * y p < 0 :=
      mul_neg_of_neg_of_pos (hneg p h) (lt_of_le_of_ne (hy.1 p) (Ne.symm hyne))
    have hsum := Finset.sum_lt_sum (g := fun _ => (0 : ℝ)) ho ⟨p, hh, hlt⟩
    have hnzero : offList y < 0 := by
      simpa only [Finset.sum_const_zero] using hsum
    exact hnzero.ne hoff

theorem strict_greedy_exposed (ps : List α) (hs : Strict ∅ ps) :
    greedy ∅ ps ∈ Set.exposedPoints ℝ Q := by
  let w := chainWeights ps
  refine ⟨greedy_feasible ps, objectiveForm w, fun y hy => ?_⟩
  have h := greedy_unique_strict_weights w ps (strict_nodup _ _ hs)
    (chainWeights_decreasing ps (strict_nodup _ _ hs)) (chainWeights_positive ps)
    (fun p h => by simp [w, chainWeights, h]) y hy
  simp only [objectiveForm_apply]
  exact ⟨h.1, fun he => h.2 (le_antisymm h.1 he)⟩

theorem strict_greedy_extreme (ps : List α) (hs : Strict ∅ ps) :
    greedy ∅ ps ∈ Set.extremePoints ℝ Q :=
  exposedPoints_subset_extremePoints (strict_greedy_exposed ps hs)

/-- The extreme points are exactly the vectors of strict principal-ideal
increments, including the empty list for the zero vector. -/
theorem mem_extreme_iff_strict_greedy (x : α → ℝ) :
    x ∈ Set.extremePoints ℝ Q ↔ ∃ ps : List α, Strict ∅ ps ∧ greedy ∅ ps = x :=
  ⟨extreme_has_strict_chain, fun ⟨ps, hs, he⟩ => he ▸ strict_greedy_extreme ps hs⟩

end Greedy
end
end ClarkeDavisHigashitani
