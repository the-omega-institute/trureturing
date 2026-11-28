import OmegaMath.Combinatorics.Graph.ChordalResidualExtension
import D5.S3.Combinatorics.Graph.Chordal.Characterization
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Omega original.

# Orthogonal simplex trees and supported pinned flows

Old vertices are full labels. A fresh vertex is a proper prefix. Adjacent fresh
vertices are comparable prefixes, and old neighbors extend the prefix.
Removing a deepest fresh vertex gives a simplicial elimination.

Orthogonal centered simplices identify coefficient norms and pairings with
weighted quadratic forms. Oriented flow indices may repeat a simple edge.
-/

open scoped BigOperators InnerProductSpace

namespace SimpleGraph.PinnedSimplex

noncomputable section

variable {h : ℕ}

abbrev Label (m : Fin h → ℕ) := (r : Fin h) → Fin (m r)
abbrev Prefix (m : Fin h → ℕ) (s : Fin h) :=
  (r : {r : Fin h // r.val < s.val}) → Fin (m r.val)
abbrev Fresh (m : Fin h → ℕ) := (s : Fin h) × Prefix m s
abbrev Vertex (m : Fin h → ℕ) := Label m ⊕ Fresh m

section Graph

variable (m : Fin h → ℕ)

def Extends (p : Fresh m) (x : Label m) : Prop :=
  ∀ (r : Fin h) (hr : r.val < p.1.val), p.2 ⟨r, hr⟩ = x r

def Agree (p q : Fresh m) : Prop :=
  ∀ (r : Fin h) (hp : r.val < p.1.val) (hq : r.val < q.1.val),
    p.2 ⟨r, hp⟩ = q.2 ⟨r, hq⟩

def Precedes (p q : Fresh m) : Prop := p.1.val < q.1.val ∧ Agree m p q

def Linked : Vertex m → Vertex m → Prop
  | .inl _, .inl _ => True
  | .inl x, .inr p => Extends m p x
  | .inr p, .inl x => Extends m p x
  | .inr p, .inr q => Precedes m p q ∨ Precedes m q p

private theorem agree_symm {p q : Fresh m} (hpq : Agree m p q) : Agree m q p :=
  fun r hq hp => (hpq r hp hq).symm

private theorem linked_symm {a b : Vertex m} (hab : Linked m a b) : Linked m b a := by
  cases a <;> cases b <;> simp only [Linked] at hab ⊢
  · trivial
  · exact hab
  · exact hab.symm

/-- The finite graph of old labels and proper prefixes. -/
def graph : SimpleGraph (Vertex m) where
  Adj a b := a ≠ b ∧ Linked m a b
  symm := ⟨fun _ _ hab => ⟨hab.1.symm, linked_symm m hab.2⟩⟩
  loopless := ⟨fun _ hab => hab.1 rfl⟩

def freshAt (s : Fin h) (x : Label m) : Fresh m :=
  ⟨s, fun r => x r.val⟩

@[simp] theorem extends_freshAt (s : Fin h) (x : Label m) :
    Extends m (freshAt m s x) x := fun _ _ => rfl

private theorem same_level_eq {p q : Fresh m}
    (hs : p.1 = q.1) (ha : Agree m p q) : p = q := by
  rcases p with ⟨s, p⟩
  rcases q with ⟨t, q⟩
  dsimp at hs
  subst t
  congr 1
  funext r
  exact ha r.val r.property r.property

private theorem agree_via {p q z : Fresh m}
    (hp : p.1.val ≤ z.1.val) (hq : q.1.val ≤ z.1.val)
    (hpz : Agree m p z) (hqz : Agree m q z) : Agree m p q := by
  intro r hrp hrq
  exact (hpz r hrp (hrp.trans_le hp)).trans (hqz r hrq (hrq.trans_le hq)).symm

private theorem extends_ancestor {p z : Fresh m} {x : Label m}
    (hp : p.1.val ≤ z.1.val) (hpz : Agree m p z) (hz : Extends m z x) :
    Extends m p x := by
  intro r hr
  exact (hpz r hr (hr.trans_le hp)).trans (hz r (hr.trans_le hp))

/-- Among vertices no deeper than a fresh vertex, its neighbors form a clique. -/
theorem deepest_neighbors (p : Fresh m) (S : Finset (Vertex m))
    (hdeep : ∀ q : Fresh m, Sum.inr q ∈ S → q.1.val ≤ p.1.val) :
    (graph m).IsClique {v | v ∈ S ∧ (graph m).Adj (.inr p) v} := by
  intro a ha b hb hab
  refine ⟨hab, ?_⟩
  cases a with
  | inl x =>
    cases b with
    | inl y => trivial
    | inr q =>
      have hq : Precedes m q p := by
        rcases hb.2.2 with hpq | hqp
        · exact False.elim (not_lt_of_ge (hdeep q hb.1) hpq.1)
        · exact hqp
      exact extends_ancestor m hq.1.le hq.2 ha.2.2
  | inr q =>
    have hq : Precedes m q p := by
      rcases ha.2.2 with hpq | hqp
      · exact False.elim (not_lt_of_ge (hdeep q ha.1) hpq.1)
      · exact hqp
    cases b with
    | inl x => exact extends_ancestor m hq.1.le hq.2 hb.2.2
    | inr r =>
      have hr : Precedes m r p := by
        rcases hb.2.2 with hpr | hrp
        · exact False.elim (not_lt_of_ge (hdeep r hb.1) hpr.1)
        · exact hrp
      have hqr := agree_via m hq.1.le hr.1.le hq.2 hr.2
      rcases lt_trichotomy q.1.val r.1.val with hlt | heq | hgt
      · exact Or.inl ⟨hlt, hqr⟩
      · exact False.elim (hab (congrArg Sum.inr
          (same_level_eq m (Fin.ext heq) hqr)))
      · exact Or.inr ⟨hgt, agree_symm m hqr⟩

/-- Every nonempty induced finite vertex set has a simplicial vertex. -/
theorem exists_simplicial (S : Finset (Vertex m)) (hS : S.Nonempty) :
    ∃ z ∈ S, ∀ a ∈ S, ∀ b ∈ S,
      (graph m).Adj z a → (graph m).Adj z b → a ≠ b → (graph m).Adj a b := by
  classical
  let depth : Vertex m → ℕ := Sum.elim (fun _ => 0) (fun p => p.1.val + 1)
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image S depth hS
  refine ⟨z, hz, ?_⟩
  cases z with
  | inr p =>
    have hd : ∀ q : Fresh m, Sum.inr q ∈ S → q.1.val ≤ p.1.val := by
      intro q hq
      have := hmax (.inr q) hq
      dsimp [depth] at this
      omega
    intro a ha b hb hpa hpb hab
    exact deepest_neighbors m p S hd ⟨ha, hpa⟩ ⟨hb, hpb⟩ hab
  | inl x =>
    have all_old (a : Vertex m) (ha : a ∈ S) : ∃ y, a = Sum.inl y := by
      cases a with
      | inl y => exact ⟨y, rfl⟩
      | inr q =>
        have := hmax (.inr q) ha
        dsimp [depth] at this
        omega
    intro a ha b hb _ _ hab
    obtain ⟨y, rfl⟩ := all_old a ha
    obtain ⟨z, rfl⟩ := all_old b hb
    exact ⟨hab, trivial⟩

/-- The prefix graph is chordal for every finite choice of simplex sizes. -/
theorem graph_chordal : (graph m).IsChordal := by
  obtain ⟨ord, hord⟩ := (graph m).exists_isPEO_of_simplicial_in_finset
    (exists_simplicial m)
  exact hord.isChordal

/-- The old labels form the pinned clique. -/
theorem old_clique : (graph m).IsClique (Set.range Sum.inl) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  exact ⟨hxy, trivial⟩

end Graph

section Coefficients

abbrev Row (h : ℕ) := Fin h → ℝ

def weight (m : Fin h → ℕ) (r : Fin h) : ℝ := 1 - 1 / (m r : ℝ)
def weightedPair (w a b : Row h) : ℝ := ∑ r, w r * a r * b r
def weightedSq (w a : Row h) : ℝ := ∑ r, w r * a r ^ 2
def tail (s : Fin h) (a : Row h) : Row h := fun r => if s ≤ r then a r else 0
def tailSq (s : Fin h) (a : Row h) : ℝ := ∑ r, if s ≤ r then a r ^ 2 else 0

theorem weightedSq_nonneg {w a : Row h} (hw : ∀ r, 0 ≤ w r) :
    0 ≤ weightedSq w a := Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (sq_nonneg _)

theorem weight_bounds (m : Fin h → ℕ) (hm : ∀ r, 1 ≤ m r) (r : Fin h) :
    0 ≤ weight m r ∧ weight m r ≤ 1 := by
  have hmr : (1 : ℝ) ≤ m r := by exact_mod_cast hm r
  have hpos : (0 : ℝ) < m r := by linarith
  constructor
  · dsimp [weight]
    have := (div_le_one hpos).mpr hmr
    linarith
  · dsimp [weight]
    have : (0 : ℝ) ≤ 1 / (m r : ℝ) := by positivity
    linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Centered regular simplices in pairwise orthogonal blocks. -/
structure Frame (m : Fin h → ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  vector : (r : Fin h) → Fin (m r) → E
  gram : ∀ r i j, ⟪vector r i, vector r j⟫_ℝ =
    (if i = j then 1 else 0) - 1 / (m r : ℝ)
  orthogonal : ∀ r s, r ≠ s → ∀ i j, ⟪vector r i, vector s j⟫_ℝ = 0

namespace Frame

variable {m : Fin h → ℕ} (F : Frame m E)

noncomputable def site (a : Row h) (x : Label m) : E :=
  ∑ r, a r • F.vector r (x r)

theorem site_sub (a b : Row h) (x : Label m) :
    F.site (a - b) x = F.site a x - F.site b x := by
  simp [site, sub_smul, Finset.sum_sub_distrib]

theorem site_add (a b : Row h) (x : Label m) :
    F.site (a + b) x = F.site a x + F.site b x := by
  simp [site, add_smul, Finset.sum_add_distrib]

theorem site_smul (c : ℝ) (a : Row h) (x : Label m) :
    F.site (c • a) x = c • F.site a x := by
  simp [site, mul_smul, Finset.smul_sum]

theorem site_inner (a b : Row h) (x y : Label m) :
    ⟪F.site a x, F.site b y⟫_ℝ =
      ∑ r, a r * b r * ((if x r = y r then 1 else 0) - 1 / (m r : ℝ)) := by
  classical
  simp only [site, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_eq_single r]
  · rw [F.gram]
    ring
  · intro s _ hsr
    rw [F.orthogonal s r hsr]
    ring
  · simp

theorem site_norm_sq (a : Row h) (x : Label m) :
    ‖F.site a x‖ ^ 2 = weightedSq (weight m) a := by
  rw [← real_inner_self_eq_norm_sq, F.site_inner]
  simp [weightedSq, weight, pow_two, mul_comm, mul_left_comm, mul_assoc]

theorem site_pair (a b : Row h) (x : Label m) :
    ⟪F.site a x, F.site b x⟫_ℝ = weightedPair (weight m) a b := by
  rw [F.site_inner]
  simp [weightedPair, weight, mul_comm, mul_left_comm, mul_assoc]

theorem site_sub_norm_sq (a : Row h) (x y : Label m) :
    ‖F.site a x - F.site a y‖ ^ 2 =
      ∑ r, if x r = y r then 0 else 2 * a r ^ 2 := by
  classical
  rw [norm_sub_sq_real, F.site_norm_sq, F.site_norm_sq, F.site_inner]
  simp only [weightedSq, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases heq : x r = y r <;> simp [heq, weight] <;> ring

/-- Agreement before a coordinate bounds a difference by its coefficient tail. -/
theorem site_sub_norm_sq_le (a : Row h) (x y : Label m) (s : Fin h)
    (hxy : ∀ r, r < s → x r = y r) :
    ‖F.site a x - F.site a y‖ ^ 2 ≤ 2 * tailSq s a := by
  classical
  rw [F.site_sub_norm_sq]
  simp only [tailSq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  by_cases hrs : s ≤ r
  · by_cases heq : x r = y r <;> simp [hrs, heq, sq_nonneg]
  · have heq := hxy r (lt_of_not_ge hrs)
    simp [hrs, heq]

/-- A squared coefficient bound gives the corresponding norm bound. -/
theorem site_norm_le {a : Row h} {R : ℝ} (x : Label m) (hR : 0 ≤ R)
    (ha : weightedSq (weight m) a ≤ R ^ 2) : ‖F.site a x‖ ≤ R := by
  have := F.site_norm_sq a x
  nlinarith [norm_nonneg (F.site a x)]

end Frame

/-- Coefficient feasibility for the four triangle classes. -/
structure Feasible (m : Fin h → ℕ) (a : Fin h → Row h)
    (g : Fin h → Fin h → Row h) : Prop where
  old : ∀ t, tailSq t (a t) ≤ 2
  twoOld : ∀ s t, s ≤ t → 2 * tailSq t (a s - (1 / 2 : ℝ) • a t) ≤ 1
  oneOld : ∀ s t, s < t → weightedSq (weight m) (a s - a t + g s t) ≤ 1
  fresh : ∀ s t u, s < t → t < u →
    weightedSq (weight m) (g s t + g t u - g s u) ≤ 1
  gainSupport : ∀ s t r, t ≤ r → g s t r = 0

/-- The first two caps imply the old-triangle difference cap. -/
theorem Feasible.old_triangle_tail {m : Fin h → ℕ} {a : Fin h → Row h}
    {g : Fin h → Fin h → Row h} (H : Feasible m a g)
    (s t : Fin h) (hst : s ≤ t) : tailSq t (a s - a t) ≤ 2 := by
  have hsum : tailSq t (a s - a t) ≤
      2 * tailSq t (a s - (1 / 2 : ℝ) • a t) + tailSq t (a t) / 2 := by
    simp only [tailSq, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    by_cases htr : t ≤ r
    · simp only [htr, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (a s r)]
    · simp [htr]
  linarith [H.old t, H.twoOld s t hst]

/-- Spoke prefixes are determined by fresh-edge balance; spoke tails are free. -/
def balancedSpokes (f : Fin h → Fin h → Row h) (z : Fin h → Row h)
    (s : Fin h) : Row h := fun r =>
  if r < s then (∑ t, if s < t then f s t r else 0) -
    ∑ u, if u < s then f u s r else 0 else z s r

theorem balancedSpokes_balance (f : Fin h → Fin h → Row h) (z : Fin h → Row h)
    (s r : Fin h) (hrs : r < s) :
    balancedSpokes f z s r = (∑ t, if s < t then f s t r else 0) -
      ∑ u, if u < s then f u s r else 0 := by simp [balancedSpokes, hrs]

end Coefficients

section EuclideanRealization

variable (m : Fin h → ℕ) (hm : ∀ r, 0 < m r)

abbrev Ambient := EuclideanSpace ℝ ((r : Fin h) × Fin (m r))

private noncomputable def basis (r : Fin h) (i : Fin (m r)) : Ambient m :=
  EuclideanSpace.single ⟨r, i⟩ 1

private noncomputable def blockCenter (r : Fin h) : Ambient m :=
  (1 / (m r : ℝ)) • ∑ i, basis m r i

private theorem basis_gram (r s : Fin h) (i : Fin (m r)) (j : Fin (m s)) :
    ⟪basis m r i, basis m s j⟫_ℝ =
      if (Sigma.mk r i : (r : Fin h) × Fin (m r)) = Sigma.mk s j then 1 else 0 := by
  classical
  simp [basis, EuclideanSpace.inner_single_left, PiLp.single_apply]

private theorem basis_center_same (r : Fin h) (i : Fin (m r)) :
    ⟪basis m r i, blockCenter m r⟫_ℝ = 1 / (m r : ℝ) := by
  classical
  simp [blockCenter, real_inner_smul_right, inner_sum, basis_gram, Sigma.mk.inj_iff]

private theorem center_norm (r : Fin h) (hmr : 0 < m r) :
    ⟪blockCenter m r, blockCenter m r⟫_ℝ = 1 / (m r : ℝ) := by
  classical
  change ⟪(1 / (m r : ℝ)) • (∑ i, basis m r i), blockCenter m r⟫_ℝ = _
  simp only [real_inner_smul_left, sum_inner]
  simp_rw [basis_center_same m]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmr : (m r : ℝ) ≠ 0 := by exact_mod_cast hmr.ne'
  field_simp

private theorem basis_center_cross (r s : Fin h) (hrs : r ≠ s)
    (i : Fin (m r)) : ⟪basis m r i, blockCenter m s⟫_ℝ = 0 := by
  classical
  have hne (j : Fin (m s)) :
      (Sigma.mk r i : (r : Fin h) × Fin (m r)) ≠ Sigma.mk s j :=
    fun heq => hrs (congrArg Sigma.fst heq)
  simp [blockCenter, real_inner_smul_right, inner_sum, basis_gram, hne]

/-- The centered-coordinate realization of the simplex frame. -/
noncomputable def euclideanFrame : Frame m (Ambient m) where
  vector r i := basis m r i - blockCenter m r
  gram r i j := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    rw [basis_gram m, basis_center_same m, real_inner_comm (blockCenter m r) (basis m r j),
      basis_center_same m, center_norm m r (hm r)]
    have hij : ((Sigma.mk r i : (r : Fin h) × Fin (m r)) = Sigma.mk r j) ↔ i = j :=
      sigma_mk_injective.eq_iff
    simp only [hij]
    ring
  orthogonal r s hrs i j := by
    have hne : (Sigma.mk r i : (r : Fin h) × Fin (m r)) ≠ Sigma.mk s j :=
      fun heq => hrs (congrArg Sigma.fst heq)
    have hcc : ⟪blockCenter m r, blockCenter m s⟫_ℝ = 0 := by
      change ⟪(1 / (m r : ℝ)) • (∑ i, basis m r i), blockCenter m s⟫_ℝ = _
      simp only [real_inner_smul_left, sum_inner]
      simp_rw [basis_center_cross m r s hrs]
      simp
    rw [inner_sub_left, inner_sub_right, inner_sub_right, basis_gram m,
      if_neg hne, basis_center_cross m r s hrs,
      real_inner_comm (blockCenter m r) (basis m s j), basis_center_cross m s r hrs.symm, hcc]
    ring

end EuclideanRealization


section Gains

variable {m : Fin h → ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (F : Frame m E)

private def differenceSet (x y : Label m) : Finset (Fin h) :=
  Finset.univ.filter fun r => x r ≠ y r

private theorem differenceSet_nonempty {x y : Label m} (hne : x ≠ y) :
    (differenceSet x y).Nonempty := by
  classical
  by_contra hn
  apply hne
  funext r
  by_contra hr
  exact hn ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩

/-- The first coordinate distinguishing two unequal old labels. -/
noncomputable def firstDifference (x y : Label m) (hne : x ≠ y) : Fin h :=
  (differenceSet x y).min' (differenceSet_nonempty hne)

theorem firstDifference_symm (x y : Label m) (hne : x ≠ y) :
    firstDifference x y hne = firstDifference y x hne.symm := by
  classical
  have hs : differenceSet x y = differenceSet y x := by
    ext r
    simp [differenceSet, ne_comm]
  simp only [firstDifference, hs]

theorem firstDifference_before (x y : Label m) (hne : x ≠ y) (r : Fin h)
    (hr : r < firstDifference x y hne) : x r = y r := by
  classical
  by_contra hne'
  have hmem : r ∈ differenceSet x y := by simp [differenceSet, hne']
  have hle := Finset.min'_le (differenceSet x y) r hmem
  exact (not_le_of_gt hr) hle

namespace Frame

/-- Old gains use the row selected by the first differing coordinate. -/
noncomputable def oldGain (a : Fin h → Row h) (x y : Label m) : E :=
  if hne : x ≠ y then
    let t := firstDifference x y hne
    (1 / 2 : ℝ) • (F.site (tail t (a t)) x - F.site (tail t (a t)) y)
  else 0

theorem oldGain_skew (a : Fin h → Row h) :
    ChordalResidualExtension.Skew (F.oldGain a) := by
  classical
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [oldGain]
  · simp only [oldGain, dif_pos hxy, dif_pos hxy.symm]
    rw [firstDifference_symm x y hxy]
    rw [show F.site (tail (firstDifference y x hxy.symm)
        (a (firstDifference y x hxy.symm))) y -
        F.site (tail (firstDifference y x hxy.symm)
        (a (firstDifference y x hxy.symm))) x =
        -(F.site (tail (firstDifference y x hxy.symm)
          (a (firstDifference y x hxy.symm))) x -
          F.site (tail (firstDifference y x hxy.symm)
          (a (firstDifference y x hxy.symm))) y) by abel, smul_neg]

theorem oldGain_norm_le {a : Fin h → Row h} {g : Fin h → Fin h → Row h}
    (H : Feasible m a g) (x y : Label m) : ‖F.oldGain a x y‖ ≤ 1 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [oldGain]
  · let t := firstDifference x y hxy
    have hd := F.site_sub_norm_sq_le (tail t (a t)) x y t
      (fun r hr => firstDifference_before x y hxy r hr)
    have ht : tailSq t (tail t (a t)) = tailSq t (a t) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases htr : t ≤ r <;> simp [tail, htr]
    rw [ht] at hd
    have hn : ‖F.oldGain a x y‖ ^ 2 =
        (1 / 4 : ℝ) * ‖F.site (tail t (a t)) x - F.site (tail t (a t)) y‖ ^ 2 := by
      simp only [oldGain, dif_pos hxy, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      norm_num
    nlinarith [H.old t, norm_nonneg (F.oldGain a x y)]

variable (hm : ∀ r, 0 < m r)

/-- Fill the unspecified coordinates of a prefix by their zero labels. -/
def complete (p : Fresh m) : Label m := fun r =>
  if hr : r.val < p.1.val then p.2 ⟨r, hr⟩ else ⟨0, hm r⟩

theorem complete_extends (p : Fresh m) : Extends m p (complete hm p) := by
  intro r hr
  simp [complete, hr]

/-- A prefix-supported coefficient vector is independent of the completion. -/
theorem site_prefix (p : Fresh m) (c : Row h)
    (hc : ∀ r, p.1 ≤ r → c r = 0) (x : Label m) (hx : Extends m p x) :
    F.site c (complete hm p) = F.site c x := by
  classical
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : r.val < p.1.val
  · simp only [complete, dif_pos hr, hx r hr]
  · rw [hc r (by exact le_of_not_gt hr)]
    simp

/-- Fresh gains are oriented from an ancestor toward its descendant. -/
noncomputable def freshGain (g : Fin h → Fin h → Row h) (p q : Fresh m) : E :=
  if p.1 < q.1 then F.site (g p.1 q.1) (complete hm q)
  else if q.1 < p.1 then -F.site (g q.1 p.1) (complete hm p) else 0

noncomputable def gain (a : Fin h → Row h) (g : Fin h → Fin h → Row h) :
    Vertex m → Vertex m → E
  | .inl x, .inl y => F.oldGain a x y
  | .inl x, .inr p => F.site (a p.1) x
  | .inr p, .inl x => -F.site (a p.1) x
  | .inr p, .inr q => F.freshGain hm g p q

theorem gain_skew (a : Fin h → Row h) (g : Fin h → Fin h → Row h) :
    ChordalResidualExtension.Skew (F.gain hm a g) := by
  intro u v
  cases u with
  | inl x =>
    cases v with
    | inl y => exact F.oldGain_skew a x y
    | inr p => rfl
  | inr p =>
    cases v with
    | inl x => simp [gain]
    | inr q =>
      rcases lt_trichotomy p.1 q.1 with hpq | heq | hqp
      · simp [gain, freshGain, hpq, not_lt_of_ge hpq.le]
      · simp [gain, freshGain, heq]
      · simp [gain, freshGain, hqp, not_lt_of_ge hqp.le]

/-- The curl with one old vertex and two fresh ancestors is a single site row. -/
theorem one_old_holonomy (a : Fin h → Row h) (g : Fin h → Fin h → Row h)
    (H : Feasible m a g) (x : Label m) (p q : Fresh m) (hpq : p.1 < q.1)
    (hxq : Extends m q x) :
    ChordalResidualExtension.holonomy (F.gain hm a g) (.inl x) (.inr p) (.inr q) =
      F.site (a p.1 - a q.1 + g p.1 q.1) x := by
  simp only [ChordalResidualExtension.holonomy, gain, freshGain, if_pos hpq]
  rw [F.site_prefix hm q (g p.1 q.1) (H.gainSupport p.1 q.1) x hxq]
  rw [F.site_add, F.site_sub]
  abel

theorem one_old_curl_le (a : Fin h → Row h) (g : Fin h → Fin h → Row h)
    (H : Feasible m a g) (x : Label m) (p q : Fresh m) (hpq : p.1 < q.1)
    (hxq : Extends m q x) :
    ‖ChordalResidualExtension.holonomy (F.gain hm a g)
      (.inl x) (.inr p) (.inr q)‖ ≤ 1 := by
  rw [F.one_old_holonomy hm a g H x p q hpq hxq]
  apply F.site_norm_le x (by norm_num)
  simpa using H.oneOld p.1 q.1 hpq

/-- Three fresh vertices on a prefix chain have the stated coefficient curl. -/
theorem fresh_holonomy (a : Fin h → Row h) (g : Fin h → Fin h → Row h)
    (H : Feasible m a g) (p q r : Fresh m) (hpq : Precedes m p q)
    (hqr : Precedes m q r) :
    ChordalResidualExtension.holonomy (F.gain hm a g) (.inr p) (.inr q) (.inr r) =
      F.site (g p.1 q.1 + g q.1 r.1 - g p.1 r.1) (complete hm r) := by
  have hpqlt : p.1 < q.1 := hpq.1
  have hqrlt : q.1 < r.1 := hqr.1
  have hprlt : p.1 < r.1 := hpqlt.trans hqrlt
  have hx : Extends m q (complete hm r) := by
    intro k hk
    rw [hqr.2 k hk (hk.trans hqr.1)]
    simp [complete, hk.trans hqr.1]
  simp only [ChordalResidualExtension.holonomy, gain, freshGain,
    if_pos hpqlt, if_pos hqrlt, if_pos hprlt]
  rw [F.site_prefix hm q (g p.1 q.1) (H.gainSupport p.1 q.1) (complete hm r) hx]
  rw [F.site_sub, F.site_add]

theorem fresh_curl_le (a : Fin h → Row h) (g : Fin h → Fin h → Row h)
    (H : Feasible m a g) (p q r : Fresh m) (hpq : Precedes m p q)
    (hqr : Precedes m q r) :
    ‖ChordalResidualExtension.holonomy (F.gain hm a g) (.inr p) (.inr q) (.inr r)‖ ≤ 1 := by
  rw [F.fresh_holonomy hm a g H p q r hpq hqr]
  apply F.site_norm_le (complete hm r) (by norm_num)
  simpa using H.fresh p.1 q.1 r.1 hpq.1 hqr.1

theorem firstDifference_ne (x y : Label m) (hne : x ≠ y) :
    x (firstDifference x y hne) ≠ y (firstDifference x y hne) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (differenceSet_nonempty hne))).2

/-- A difference of site rows only uses coordinates where the labels differ. -/
theorem site_tail_difference (a : Row h) (x y : Label m) (t : Fin h)
    (hxy : ∀ r, r < t → x r = y r) :
    F.site (tail t a) x - F.site (tail t a) y = F.site a x - F.site a y := by
  classical
  simp only [Frame.site, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases htr : t ≤ r
  · simp [tail, htr]
  · simp [tail, htr, hxy r (lt_of_not_ge htr)]

theorem firstDifference_level_le (p : Fresh m) (x y : Label m) (hne : x ≠ y)
    (hx : Extends m p x) (hy : Extends m p y) : p.1 ≤ firstDifference x y hne := by
  by_contra hn
  have ht : (firstDifference x y hne).val < p.1.val := lt_of_not_ge hn
  exact firstDifference_ne x y hne ((hx _ ht).symm.trans (hy _ ht))

/-- A triangle with two old labels and one common fresh prefix has unit curl. -/
theorem two_old_curl_le {a : Fin h → Row h} {g : Fin h → Fin h → Row h}
    (H : Feasible m a g) (x y : Label m) (p : Fresh m)
    (hx : Extends m p x) (hy : Extends m p y) :
    ‖ChordalResidualExtension.holonomy (F.gain hm a g) (.inl x) (.inl y) (.inr p)‖ ≤ 1 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [ChordalResidualExtension.holonomy, gain, oldGain]
  · let t := firstDifference x y hxy
    let c := a p.1 - (1 / 2 : ℝ) • a t
    have hb : ∀ r, r < t → x r = y r :=
      fun r hr => firstDifference_before x y hxy r hr
    have he : ChordalResidualExtension.holonomy (F.gain hm a g)
        (.inl x) (.inl y) (.inr p) = -(F.site c x - F.site c y) := by
      simp only [ChordalResidualExtension.holonomy, gain, oldGain, dif_pos hxy]
      change (1 / 2 : ℝ) • (F.site (tail t (a t)) x - F.site (tail t (a t)) y) +
        F.site (a p.1) y - F.site (a p.1) x = _
      rw [F.site_tail_difference (a t) x y t hb]
      simp only [c, F.site_sub, F.site_smul, smul_sub]
      abel
    rw [he, norm_neg]
    have hd := F.site_sub_norm_sq_le c x y t hb
    have hc := H.twoOld p.1 t (firstDifference_level_le p x y hxy hx hy)
    nlinarith [norm_nonneg (F.site c x - F.site c y)]

theorem firstDifference_eq (x y : Label m) (hne : x ≠ y) (t : Fin h)
    (ht : x t ≠ y t) (hb : ∀ r, r < t → x r = y r) :
    firstDifference x y hne = t := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  · by_contra hn
    exact firstDifference_ne x y hne (hb _ (lt_of_not_ge hn))

theorem oldGain_first (a : Fin h → Row h) (x y : Label m) (hne : x ≠ y)
    (t : Fin h) (ht : firstDifference x y hne = t) :
    F.oldGain a x y = (1 / 2 : ℝ) • (F.site (a t) x - F.site (a t) y) := by
  simp only [oldGain, dif_pos hne, ht]
  rw [F.site_tail_difference (a t) x y t]
  intro r hr
  exact firstDifference_before x y hne r (ht.symm ▸ hr)

private theorem holonomy_swap_first {V : Type*} (g : V → V → E)
    (hg : ChordalResidualExtension.Skew g) (x y z : V) :
    ChordalResidualExtension.holonomy g y x z =
      -ChordalResidualExtension.holonomy g x y z := by
  unfold ChordalResidualExtension.holonomy
  rw [hg x y]
  abel

private theorem holonomy_swap_last {V : Type*} (g : V → V → E)
    (hg : ChordalResidualExtension.Skew g) (x y z : V) :
    ChordalResidualExtension.holonomy g x z y =
      -ChordalResidualExtension.holonomy g x y z := by
  unfold ChordalResidualExtension.holonomy
  rw [hg y z]
  abel

private theorem old_triangle_ordered {a : Fin h → Row h}
    {g : Fin h → Fin h → Row h} (H : Feasible m a g)
    (x y z : Label m) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (s t : Fin h) (hst : s ≤ t)
    (h₁ : firstDifference x y hxy = s)
    (h₂ : firstDifference y z hyz = s)
    (h₃ : firstDifference x z hxz = t) :
    ‖ChordalResidualExtension.holonomy (F.oldGain a) x y z‖ ≤ 1 := by
  have hb : ∀ r, r < t → x r = z r := by
    intro r hr
    exact firstDifference_before x z hxz r (h₃.symm ▸ hr)
  have he : ChordalResidualExtension.holonomy (F.oldGain a) x y z =
      -(1 / 2 : ℝ) • (F.site (a t - a s) x - F.site (a t - a s) z) := by
    unfold ChordalResidualExtension.holonomy
    rw [F.oldGain_first a x y hxy s h₁, F.oldGain_first a y z hyz s h₂,
      F.oldGain_first a x z hxz t h₃, F.site_sub, F.site_sub]
    simp only [smul_sub, neg_smul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs]
  norm_num only [abs_neg, abs_ofNat, abs_div, one_div]
  have hd := F.site_sub_norm_sq_le (a t - a s) x z t hb
  have heq : tailSq t (a t - a s) = tailSq t (a s - a t) := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases htr : t ≤ r <;> simp [htr, Pi.sub_apply] <;> ring
  rw [heq] at hd
  have hc := H.old_triangle_tail s t hst
  nlinarith [norm_nonneg (F.site (a t - a s) x - F.site (a t - a s) z)]

/-- Every old triangle has unit curl, including coincident labels. -/
theorem old_curl_le {a : Fin h → Row h} {g : Fin h → Fin h → Row h}
    (H : Feasible m a g) (x y z : Label m) :
    ‖ChordalResidualExtension.holonomy (F.oldGain a) x y z‖ ≤ 1 := by
  classical
  by_cases hxy : x = y
  · subst y
    simp [ChordalResidualExtension.holonomy, oldGain]
  by_cases hyz : y = z
  · subst z
    simp [ChordalResidualExtension.holonomy, oldGain]
  by_cases hxz : x = z
  · subst z
    rw [ChordalResidualExtension.holonomy, F.oldGain_skew a x y]
    simp [oldGain]
  let s := firstDifference x y hxy
  let t := firstDifference x z hxz
  have common (r : Fin h) (hrs : r < s) (hrt : r < t) : y r = z r :=
    (firstDifference_before x y hxy r hrs).symm.trans
      (firstDifference_before x z hxz r hrt)
  rcases lt_trichotomy s t with hst | heq | hts
  · have hys : y s ≠ z s := by
      intro hh
      exact firstDifference_ne x y hxy
        ((firstDifference_before x z hxz s hst).trans hh.symm)
    have hyzs : firstDifference y z hyz = s :=
      firstDifference_eq y z hyz s hys (fun r hr => common r hr (hr.trans hst))
    exact F.old_triangle_ordered H x y z hxy hyz hxz s t hst.le rfl hyzs rfl
  · let v := firstDifference y z hyz
    have hsv : s ≤ v := by
      by_contra hn
      have hvs : v < s := lt_of_not_ge hn
      exact firstDifference_ne y z hyz (common v hvs (heq ▸ hvs))
    have hys : firstDifference y x hxy.symm = s := (firstDifference_symm x y hxy).symm
    have hxst : firstDifference x z hxz = s := heq.symm
    have hh := F.old_triangle_ordered H y x z hxy.symm hxz hyz
      s v hsv hys hxst rfl
    rw [holonomy_swap_first _ (F.oldGain_skew a), norm_neg] at hh
    exact hh
  · have hyt : y t ≠ z t := by
      intro hh
      exact firstDifference_ne x z hxz
        ((firstDifference_before x y hxy t hts).trans hh)
    have hyzt : firstDifference y z hyz = t :=
      firstDifference_eq y z hyz t hyt (fun r hr => common r (hr.trans hts) hr)
    have hzyt : firstDifference z y hyz.symm = t := by
      rw [← firstDifference_symm y z hyz, hyzt]
    have hh := F.old_triangle_ordered H x z y hxz hyz.symm hxy
      t s hts.le rfl hzyt rfl
    rw [holonomy_swap_last _ (F.oldGain_skew a), norm_neg] at hh
    exact hh

private theorem one_old_unordered {a : Fin h → Row h} {g : Fin h → Fin h → Row h}
    (H : Feasible m a g) (x : Label m) (p q : Fresh m)
    (hpq : Precedes m p q ∨ Precedes m q p) (hx : Extends m p x) (hy : Extends m q x) :
    ‖ChordalResidualExtension.holonomy (F.gain hm a g) (.inl x) (.inr p) (.inr q)‖ ≤ 1 := by
  rcases hpq with hpq | hqp
  · exact F.one_old_curl_le hm a g H x p q hpq.1 hy
  · rw [holonomy_swap_last _ (F.gain_skew hm a g) (.inl x) (.inr q) (.inr p), norm_neg]
    exact F.one_old_curl_le hm a g H x q p hqp.1 hx

private theorem fresh_unordered {a : Fin h → Row h} {g : Fin h → Fin h → Row h}
    (H : Feasible m a g) (p q r : Fresh m)
    (hpq : Precedes m p q ∨ Precedes m q p)
    (hqr : Precedes m q r ∨ Precedes m r q)
    (hpr : Precedes m p r ∨ Precedes m r p) :
    ‖ChordalResidualExtension.holonomy (F.gain hm a g) (.inr p) (.inr q) (.inr r)‖ ≤ 1 := by
  rcases hpq with hpq | hqp
  · rcases hqr with hqr | hrq
    · exact F.fresh_curl_le hm a g H p q r hpq hqr
    · rcases hpr with hpr | hrp
      · rw [holonomy_swap_last _ (F.gain_skew hm a g) (.inr p) (.inr r) (.inr q), norm_neg]
        exact F.fresh_curl_le hm a g H p r q hpr hrq
      · rw [ChordalResidualExtension.holonomy_rotate _ (F.gain_skew hm a g)
          (.inr r) (.inr p) (.inr q)]
        exact F.fresh_curl_le hm a g H r p q hrp hpq
  · rcases hqr with hqr | hrq
    · rcases hpr with hpr | hrp
      · rw [holonomy_swap_first _ (F.gain_skew hm a g) (.inr q) (.inr p) (.inr r), norm_neg]
        exact F.fresh_curl_le hm a g H q p r hqp hpr
      · rw [← ChordalResidualExtension.holonomy_rotate _ (F.gain_skew hm a g)
          (.inr p) (.inr q) (.inr r)]
        exact F.fresh_curl_le hm a g H q r p hqr hrp
    · rw [holonomy_swap_first _ (F.gain_skew hm a g) (.inr q) (.inr p) (.inr r), norm_neg,
        ChordalResidualExtension.holonomy_rotate _ (F.gain_skew hm a g)
          (.inr r) (.inr q) (.inr p)]
      exact F.fresh_curl_le hm a g H r q p hrq hqp

/-- Feasible coefficients give gains with unit curl on every graph triangle. -/
theorem gain_triangle_bound {a : Fin h → Row h} {g : Fin h → Fin h → Row h}
    (H : Feasible m a g) (u v w : Vertex m)
    (ht : ChordalResidualExtension.Triangle (graph m) u v w) :
    ‖ChordalResidualExtension.holonomy (F.gain hm a g) u v w‖ ≤ 1 := by
  cases u with
  | inl x =>
    cases v with
    | inl y =>
      cases w with
      | inl z => exact F.old_curl_le H x y z
      | inr p => exact F.two_old_curl_le hm H x y p ht.2.2.2 ht.2.1.2
    | inr p =>
      cases w with
      | inl y =>
        rw [holonomy_swap_last _ (F.gain_skew hm a g) (.inl x) (.inl y) (.inr p), norm_neg]
        exact F.two_old_curl_le hm H x y p ht.1.2 ht.2.1.2
      | inr q => exact F.one_old_unordered hm H x p q ht.2.1.2 ht.1.2 ht.2.2.2
  | inr p =>
    cases v with
    | inl x =>
      cases w with
      | inl y =>
        rw [← ChordalResidualExtension.holonomy_rotate _ (F.gain_skew hm a g)
          (.inr p) (.inl x) (.inl y)]
        exact F.two_old_curl_le hm H x y p ht.1.2 ht.2.2.2
      | inr q =>
        rw [holonomy_swap_first _ (F.gain_skew hm a g) (.inl x) (.inr p) (.inr q), norm_neg]
        exact F.one_old_unordered hm H x p q ht.2.2.2 ht.1.2 ht.2.1.2
    | inr q =>
      cases w with
      | inl x =>
        rw [ChordalResidualExtension.holonomy_rotate _ (F.gain_skew hm a g)
          (.inl x) (.inr p) (.inr q)]
        exact F.one_old_unordered hm H x p q ht.1.2 ht.2.2.2 ht.2.1.2
      | inr r => exact F.fresh_unordered hm H p q r ht.1.2 ht.2.1.2 ht.2.2.2

end Frame

end Gains

section SupportedFlow

variable {V I E : Type*} [Fintype V] [Fintype I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def divergence (tail head : I → V) (f : I → E) (v : V) : E :=
  by
    classical
    exact (∑ e, if tail e = v then f e else 0) - ∑ e, if head e = v then f e else 0

/-- Several oriented indices may be supported on the same simple edge. -/
structure SupportedFlow (G : SimpleGraph V) (old : Set V)
    (tail head : I → V) (f : I → E) : Prop where
  supported : ∀ e, G.Adj (tail e) (head e)
  balance : ∀ v, v ∉ old → divergence tail head f v = 0

theorem gradient_pairing (tail head : I → V) (f : I → E) (p : V → E) :
    (∑ e, ⟪f e, p (head e) - p (tail e)⟫_ℝ) =
      -(∑ v, ⟪divergence tail head f v, p v⟫_ℝ) := by
  classical
  simp only [divergence, inner_sub_left, sum_inner, inner_sub_right,
    Finset.sum_sub_distrib]
  have hi (P : Prop) [Decidable P] (x y : E) :
      ⟪if P then x else 0, y⟫_ℝ = if P then ⟪x, y⟫_ℝ else 0 := by
    split_ifs <;> simp
  simp_rw [hi]
  rw [Finset.sum_comm (f := fun v e => if tail e = v then ⟪f e, p v⟫_ℝ else 0),
    Finset.sum_comm (f := fun v e => if head e = v then ⟪f e, p v⟫_ℝ else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Zero fresh divergence annihilates pinned gradients. -/
theorem SupportedFlow.annihilates {G : SimpleGraph V} {old : Set V}
    {tail head : I → V} {f : I → E} (H : SupportedFlow G old tail head f)
    (p : V → E) (hp : ∀ v ∈ old, p v = 0) :
    (∑ e, ⟪f e, p (head e) - p (tail e)⟫_ℝ) = 0 := by
  rw [gradient_pairing]
  have hz : (∑ v, ⟪divergence tail head f v, p v⟫_ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v ∈ old
    · rw [hp v hv, inner_zero_right]
    · rw [H.balance v hv, inner_zero_left]
  rw [hz, neg_zero]

/-- Pairing and flow mass bound the residual of every pinned potential. -/
theorem SupportedFlow.pinned_lower {G : SimpleGraph V} {old : Set V}
    {tail head : I → V} {f : I → E} (H : SupportedFlow G old tail head f)
    (g : V → V → E) (p : V → E) (hp : ∀ v ∈ old, p v = 0) {R : ℝ}
    (hR : ∀ e, ‖ChordalResidualExtension.residual g p (tail e) (head e)‖ ≤ R) :
    (∑ e, ⟪f e, g (tail e) (head e)⟫_ℝ) ≤ (∑ e, ‖f e‖) * R := by
  have hpair : (∑ e, ⟪f e,
      ChordalResidualExtension.residual g p (tail e) (head e)⟫_ℝ) =
      ∑ e, ⟪f e, g (tail e) (head e)⟫_ℝ := by
    simp only [ChordalResidualExtension.residual, inner_sub_right, Finset.sum_sub_distrib]
    rw [H.annihilates p hp, sub_zero]
  rw [← hpair, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hR e) (norm_nonneg _))

end SupportedFlow

end

end SimpleGraph.PinnedSimplex

