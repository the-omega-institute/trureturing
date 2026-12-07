/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.claim; result=D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.result; claim=D5/S3/Combinatorics/Geometry/Ehrhart/SnakeSuffixSwapRefutation.claim
   digest: A suffix swap of an eight-element snake increases its top Ehrhart coefficient. -/

/-
proof_shape: content
escape_witness: the lattice-count bijection by ordered image and the counts of linear extensions.
admission_basis: open-problem-resolution (#40650, Refuted)
Direct frozen dependency: LatticePolytopeEhrhart at
sha256:db549be04438d30436ab274fb4f163d024c09e9bce4423ad0cf2dd2682f97eb8.
The designated refutation result is exempt from four-slot registration under CLAUDE.md §3.9.
-/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Slice
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.RingTheory.Polynomial.Pochhammer
import D5.S3.Combinatorics.Geometry.Ehrhart.LatticePolytopeEhrhart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A suffix swap increasing the top Ehrhart coefficient

Compressing the image of a lattice point gives the binomial basis of its counting polynomial.
The top term counts linear extensions. The eight-element snake and ladder have different counts.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation

open Finset Polynomial

private inductive Letter
  | L | R
  deriving DecidableEq

private def Letter.flip : Letter → Letter
  | .L => .R
  | .R => .L

-- The leading ε has index 1 and is fixed by every swap.
private def suffixSwap (w : List Letter) (i : ℕ) : List Letter :=
  w.take (i - 2) ++ (w.drop (i - 2)).map Letter.flip

private def addedCovers : ℕ → Option Letter → List Letter → List (ℕ × ℕ)
  | _, _, [] => []
  | n, previous, a :: rest =>
    let upper := if previous = none then
        if a = .L then 2 * n - 1 else 2 * n
      else if previous = some a then 2 * n else 2 * n - 1
    [(2 * n + 3, 2 * n + 1), (2 * n + 3, 2 * n + 2), (2 * n + 2, upper)] ++
      addedCovers (n + 1) (some a) rest

private abbrev size (w : List Letter) := 2 * w.length + 3 + 1

private abbrev Edges (d : ℕ) := List (Fin d × Fin d)

-- Lower endpoint first, as in Definition 2.2.
private def covers (w : List Letter) : Edges (size w) :=
  ([(1, 0), (2, 0), (3, 1), (3, 2)] ++ addedCovers 1 none w).map
    fun (a, b) => (Fin.ofNat _ a, Fin.ofNat _ b)

private def admissible {d : ℕ} (edges : Edges d) {α : Type*} [LE α]
    (f : Fin d → α) : Prop :=
  ∀ e ∈ edges, f e.1 ≤ f e.2

private instance {d : ℕ} (edges : Edges d) {α : Type*} [LE α] [DecidableLE α]
    (f : Fin d → α) : Decidable (admissible edges f) :=
  inferInstanceAs (Decidable (∀ e ∈ edges, f e.1 ≤ f e.2))

private abbrev Assignments {d : ℕ} (edges : Edges d) (m : ℕ) :=
  {f : Fin d → Fin m // admissible edges f}

private abbrev Surjections {d : ℕ} (edges : Edges d) (k : ℕ) :=
  {f : Fin d → Fin k // admissible edges f ∧ Function.Surjective f}

private abbrev ImageSets (m k : ℕ) := {s : Finset (Fin m) // s.card = k}

private noncomputable def expand {d m k : ℕ} {edges : Edges d}
    (s : ImageSets m k) (f : Surjections edges k) : Assignments edges m :=
  ⟨s.val.orderEmbOfFin s.property ∘ f.val,
    fun e he => (s.val.orderEmbOfFin s.property).monotone (f.property.1 e he)⟩

private theorem image_expand {d m k : ℕ} {edges : Edges d}
    (s : ImageSets m k) (f : Surjections edges k) :
    univ.image (expand s f).val = s.val := by
  rw [expand, ← image_image, image_univ_of_surjective f.property.2,
    image_orderEmbOfFin_univ]

private noncomputable def byImage {d m : ℕ} (edges : Edges d) :
    (Σ k : Fin (d + 1), ImageSets m k × Surjections edges k) ≃ Assignments edges m := by
  classical
  refine Equiv.ofBijective (fun x => expand x.2.1 x.2.2) ⟨?_, ?_⟩
  · rintro ⟨k, s, f⟩ ⟨l, t, g⟩ h
    change expand s f = expand t g at h
    have hs : s.val = t.val := by
      rw [← image_expand s f, ← image_expand t g, h]
    have hk : k = l := Fin.ext (s.property.symm.trans (congrArg card hs |>.trans t.property))
    subst l
    have hst : s = t := Subtype.ext hs
    subst t
    have hfg : f = g := Subtype.ext (funext fun a =>
      (s.val.orderEmbOfFin s.property).injective (congrFun (congrArg Subtype.val h) a))
    subst g
    rfl
  · intro f
    let s := univ.image f.val
    let k : Fin (d + 1) := ⟨s.card, by
      exact lt_of_le_of_lt card_image_le (by simp)⟩
    let a (j : Fin d) : s := ⟨f.val j, mem_image_of_mem _ (mem_univ _)⟩
    let e := s.orderIsoOfFin (rfl : s.card = (k : ℕ))
    let g := e.symm ∘ a
    refine ⟨⟨k, ⟨s, rfl⟩, ⟨g, ?_, ?_⟩⟩, ?_⟩
    · exact fun p hp => e.symm.monotone (f.property p hp)
    · intro i
      obtain ⟨j, _, hj⟩ := mem_image.mp (e i).property
      exact ⟨j, e.symm_apply_eq.mpr (Subtype.ext hj)⟩
    · apply Subtype.ext
      funext j
      exact congrArg Subtype.val (e.apply_symm_apply (a j))

private theorem card_assignments {d : ℕ} (edges : Edges d) (m : ℕ) :
    Nat.card (Assignments edges m) =
      ∑ k : Fin (d + 1), m.choose k * Nat.card (Surjections edges k) := by
  classical
  let (k : Fin (d + 1)) : Fintype (Surjections edges k) := Fintype.ofFinite _
  let (k : Fin (d + 1)) : Fintype (ImageSets m k) := Fintype.ofFinite _
  rw [← Nat.card_congr (byImage (m := m) edges)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod]
  apply sum_congr rfl
  intro k _
  congr 1
  rw [Fintype.card_of_subtype (univ.powersetCard k)]
  · simp
  · simp [mem_powersetCard]

open SimplexHeightGroup
open scoped Pointwise

private def orderPolytope {d : ℕ} (edges : Edges d) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ admissible edges x}

private theorem mem_dilate {d : ℕ} (edges : Edges d) (t : ℕ) (x : Fin d → ℝ) :
    x ∈ (t : ℝ) • orderPolytope edges ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ t) ∧ admissible edges x := by
  constructor
  · rintro ⟨y, ⟨hy, he⟩, rfl⟩
    refine ⟨fun i => ⟨mul_nonneg (Nat.cast_nonneg t) (hy i).1, ?_⟩, ?_⟩
    · change (t : ℝ) * y i ≤ t
      simpa using mul_le_mul_of_nonneg_left (hy i).2 (Nat.cast_nonneg t : 0 ≤ (t : ℝ))
    · intro e hem
      exact mul_le_mul_of_nonneg_left (he e hem) (Nat.cast_nonneg t)
  · rintro ⟨hx, he⟩
    by_cases ht : t = 0
    · subst t
      refine ⟨0, ⟨by simp, fun _ _ => le_rfl⟩, ?_⟩
      ext i
      simpa using (le_antisymm (by simpa using (hx i).2) (hx i).1).symm
    · have hp : 0 < (t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
      refine ⟨fun i => x i / t, ⟨fun i => ⟨div_nonneg (hx i).1 hp.le, ?_⟩,
        fun e hem => div_le_div_of_nonneg_right (he e hem) hp.le⟩, ?_⟩
      · rw [div_le_iff₀ hp, one_mul]
        exact (hx i).2
      · ext i
        change (t : ℝ) * (x i / t) = x i
        exact mul_div_cancel₀ _ hp.ne'

private theorem ehrhart_eq_assignments {d : ℕ} (edges : Edges d) (t : ℕ) :
    ehrhart (orderPolytope edges) t = Nat.card (Assignments edges (t + 1)) := by
  have bounds (z : Fin d → ℤ) :
      castVector z ∈ (t : ℝ) • orderPolytope edges ↔
        (∀ i, 0 ≤ z i ∧ z i ≤ (t : ℤ)) ∧ admissible edges z := by
    rw [mem_dilate, show (t : ℝ) = ((t : ℤ) : ℝ) by simp]
    simp only [castVector, admissible, ← Int.cast_zero (R := ℝ), Int.cast_le]
  apply Nat.card_congr
  refine
    { toFun := fun z => ⟨fun i => ⟨(z.val i).toNat, by
          have h := ((bounds z.val).mp z.property).1 i
          omega⟩, fun e he => by
          have h := ((bounds z.val).mp z.property).2 e he
          exact Int.toNat_le_toNat h⟩
      invFun := fun f => ⟨fun i => (f.val i).val, (bounds _).mpr
        ⟨fun i => ⟨by omega, by have h := (f.val i).isLt; omega⟩,
          fun e he => Int.ofNat_le.mpr (f.property e he)⟩⟩
      left_inv := fun z => Subtype.ext (funext fun i =>
        Int.toNat_of_nonneg (((bounds z.val).mp z.property).1 i).1)
      right_inv := fun f => Subtype.ext (funext fun i => Fin.ext (Int.toNat_natCast _)) }

private noncomputable def countPolynomial {d : ℕ} (edges : Edges d) : ℚ[X] :=
  ∑ k : Fin (d + 1),
    C ((Nat.card (Surjections edges k) : ℚ) / (k.val.factorial : ℚ)) *
      (descPochhammer ℚ k).comp (X + C 1)

private theorem countPolynomial_eval {d : ℕ} (edges : Edges d) (t : ℕ) :
    (countPolynomial edges).eval (t : ℚ) = ehrhart (orderPolytope edges) t := by
  rw [ehrhart_eq_assignments, card_assignments, Nat.cast_sum, countPolynomial, eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_C, Nat.cast_mul,
    Nat.cast_choose_eq_descPochhammer_div, Nat.cast_succ]
  ring

private theorem topCoeff {d : ℕ} (edges : Edges d) :
    (countPolynomial edges).coeff d = (Nat.card (Surjections edges d) : ℚ) / d.factorial := by
  let last := Fin.last d
  have term (k : Fin (d + 1)) :
      ((descPochhammer ℚ k).comp (X + C 1)).coeff d = if k = last then 1 else 0 := by
    have hd : ((descPochhammer ℚ k).comp (X + C 1)).natDegree = k := by
      simp [natDegree_comp, descPochhammer_natDegree]
    by_cases h : k = last
    · subst k
      rw [ite_eq_left rfl]
      change ((descPochhammer ℚ d).comp (X + C 1)).coeff d = 1
      let p := (descPochhammer ℚ d).comp (X + C 1)
      change p.coeff d = 1
      calc
        p.coeff d = p.leadingCoeff := (congrArg p.coeff hd.symm).trans coeff_natDegree
        _ = 1 := ((monic_descPochhammer ℚ d).comp (monic_X_add_C (1 : ℚ)) (by simp)).leadingCoeff
    · rw [ite_eq_right h, coeff_eq_zero_of_natDegree_lt]
      rw [hd]
      have hk : k.val ≠ d := fun he => h (Fin.ext he)
      omega
  simp only [countPolynomial, finsetSum_coeff, coeff_C_mul, term, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp [last]

private def snake : List Letter := [.R, .L]
private def ladder : List Letter := [.R, .R]

private theorem swap_at_three : suffixSwap snake 3 = ladder := rfl

-- The extremes force the endpoints of each linear extension.
private theorem endpoint_bounds (a : Letter) (f : Fin 8 → Fin 8)
    (h : admissible (covers [.R, a]) f) (i : Fin 8) :
    f 7 ≤ f i ∧ f i ≤ f 0 := by
  have h10 := h (1, 0) (by cases a <;> decide)
  have h20 := h (2, 0) (by cases a <;> decide)
  have h31 := h (3, 1) (by cases a <;> decide)
  have h42 := h (4, 2) (by cases a <;> decide)
  have h53 := h (5, 3) (by cases a <;> decide)
  have h54 := h (5, 4) (by cases a <;> decide)
  have h75 := h (7, 5) (by cases a <;> decide)
  have h76 := h (7, 6) (by cases a <;> decide)
  have h60 : f 6 ≤ f 0 := by
    cases a
    · exact (h (6, 3) (by decide)).trans (h31.trans h10)
    · exact (h (6, 4) (by decide)).trans (h42.trans h20)
  have low1 := h75.trans (h53.trans h31)
  have low2 := h75.trans (h54.trans h42)
  have high3 := h31.trans h10
  have high4 := h42.trans h20
  have high5 := h53.trans high3
  have high7 := h75.trans high5
  fin_cases i
  · exact ⟨high7, le_rfl⟩
  · exact ⟨low1, h10⟩
  · exact ⟨low2, h20⟩
  · exact ⟨h75.trans h53, high3⟩
  · exact ⟨h75.trans h54, high4⟩
  · exact ⟨h75, high5⟩
  · exact ⟨h76, h60⟩
  · exact ⟨le_rfl, high7⟩

private def reverseEndpoints : Equiv.Perm (Fin 8) := Equiv.swap 0 7

private def middle : Finset (Fin 8) := (univ.erase 0).erase 7

private theorem card_surjections (a : Letter) :
    Nat.card (Surjections (covers [.R, a]) 8) =
      ((permsOfFinset middle).filter (fun p : Equiv.Perm (Fin 8) =>
        admissible (covers [.R, a]) (reverseEndpoints ∘ p))).card := by
  let valid (p : Equiv.Perm (Fin 8)) :=
    p ∈ permsOfFinset middle ∧ admissible (covers [.R, a]) (reverseEndpoints ∘ p)
  let toPerm (f : Surjections (covers [.R, a]) 8) : Equiv.Perm (Fin 8) :=
    (Equiv.ofBijective f.val
      ⟨Finite.injective_iff_surjective.mpr f.property.2, f.property.2⟩).trans reverseEndpoints
  have fixed (f : Surjections (covers [.R, a]) 8) : f.val 7 = 0 ∧ f.val 0 = 7 := by
    obtain ⟨i, hi⟩ := f.property.2 0
    obtain ⟨j, hj⟩ := f.property.2 7
    have h₁ := (endpoint_bounds a f.val f.property.1 i).1
    have h₂ := (endpoint_bounds a f.val f.property.1 j).2
    rw [hi] at h₁
    rw [hj] at h₂
    exact ⟨le_antisymm h₁ (by simp), le_antisymm (by have h := (f.val 0).isLt; change (f.val 0).val ≤ 7; omega) h₂⟩
  have invol (x : Fin 8) : reverseEndpoints (reverseEndpoints x) = x :=
    Equiv.swap_apply_self _ _ _
  let fromPerm (p : {p // valid p}) : Surjections (covers [.R, a]) 8 :=
    ⟨reverseEndpoints ∘ p.val, p.property.2, reverseEndpoints.surjective.comp p.val.surjective⟩
  let e : Surjections (covers [.R, a]) 8 ≃ {p // valid p} :=
    { toFun := fun f => ⟨toPerm f, by
        refine ⟨mem_perms_of_finset_iff.mpr (fun {i} h => ?_), ?_⟩
        · have ⟨h₇, h₀⟩ := fixed f
          have h0 : toPerm f 0 = 0 := by
            change reverseEndpoints (f.val 0) = 0
            rw [h₀]
            decide
          have h7 : toPerm f 7 = 7 := by
            change reverseEndpoints (f.val 7) = 7
            rw [h₇]
            decide
          have ne7 : i ≠ 7 := fun hi => h (hi.symm ▸ h7)
          have ne0 : i ≠ 0 := fun hi => h (hi.symm ▸ h0)
          simp [middle, ne7, ne0]
        · intro edge he
          change reverseEndpoints (reverseEndpoints (f.val edge.1)) ≤
            reverseEndpoints (reverseEndpoints (f.val edge.2))
          simpa only [invol] using f.property.1 edge he⟩
      invFun := fromPerm
      left_inv := fun f => Subtype.ext (funext fun i => invol (f.val i))
      right_inv := fun p => Subtype.ext (Equiv.ext fun i => invol (p.val i)) }
  let := Fintype.ofFinite {p // valid p}
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype _ (fun p => mem_filter)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Reduce the filter on the 720 permutations of the six interior elements in the kernel.
private theorem snake_count : Nat.card (Surjections (covers snake) 8) = 12 := by
  change Nat.card (Surjections (covers [.R, .L]) 8) = 12
  rw [card_surjections]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
-- Reduce the filter on the 720 permutations of the six interior elements in the kernel.
private theorem ladder_count : Nat.card (Surjections (covers ladder) 8) = 14 := by
  change Nat.card (Surjections (covers [.R, .R]) 8) = 14
  rw [card_surjections]
  decide +kernel

private noncomputable def ehrhartPolynomial {d : ℕ} (edges : Edges d) : ℚ[X] :=
  Classical.choose (show ∃ p : ℚ[X], ∀ t : ℕ, p.eval (t : ℚ) =
      ehrhart (orderPolytope edges) t from ⟨countPolynomial edges, countPolynomial_eval edges⟩)

private theorem ehrhartPolynomial_eq {d : ℕ} (edges : Edges d) :
    ehrhartPolynomial edges = countPolynomial edges := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨t, rfl⟩
  exact (Classical.choose_spec (show ∃ p : ℚ[X], ∀ t : ℕ, p.eval (t : ℚ) =
      ehrhart (orderPolytope edges) t from ⟨countPolynomial edges, countPolynomial_eval edges⟩) t
    ).trans (countPolynomial_eval edges t).symm

/-- Conjecture 5.3 with the full index range of the printed suffix swap. -/
def claim : Prop :=
  ∀ (w : List Letter) (i k : ℕ), 1 ≤ i → i ≤ w.length + 1 → 0 < k →
    (ehrhartPolynomial (covers (suffixSwap w i))).coeff k ≤
      (ehrhartPolynomial (covers w)).coeff k

/-- The degree-eight coefficient strictly increases under the swap at index three. -/
theorem result : ¬ claim := by
  intro h
  have hc := h snake 3 8 (by decide) (by decide) (by decide)
  rw [swap_at_three, ehrhartPolynomial_eq, ehrhartPolynomial_eq] at hc
  change (countPolynomial (covers ladder)).coeff (size ladder) ≤
    (countPolynomial (covers snake)).coeff (size snake) at hc
  rw [topCoeff, topCoeff] at hc
  change (Nat.card (Surjections (covers ladder) 8) : ℚ) / (8 : ℕ).factorial ≤
    (Nat.card (Surjections (covers snake) 8) : ℚ) / (8 : ℕ).factorial at hc
  rw [snake_count, ladder_count] at hc
  norm_num at hc

end D5.S3.Combinatorics.Geometry.Ehrhart.SnakeSuffixSwapRefutation
