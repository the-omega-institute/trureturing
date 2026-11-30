/- GID: D5/S3/LinearAlgebra/Matrix/HermitianCommutatorCount
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/HermitianCommutatorCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count commutator tensor energy of ordered Hermitian matrix units. -/

import D5.S3.LinearAlgebra.Matrix.HermitianCommutatorEnergy
import Mathlib.Data.Fintype.Prod

/-! Count the diagonal and off-diagonal contributions by the incidence of the
two endpoints of each edge. -/

open Matrix
open scoped Matrix.Norms.Frobenius

namespace D5.S3.LinearAlgebra.Matrix.HermitianCommutatorCount

open HermitianCommutatorEnergy

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

variable {α κ A : Type*} [Fintype α] [LinearOrder α] [Fintype κ] [DecidableEq κ]
  [NormedDivisionRing A] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A]

/-- The strict upper-triangular index pairs. -/
abbrev Edge (α : Type*) [LinearOrder α] := {p : α × α // p.1 < p.2}

/-- The diagonal indices and one index for each scalar basis element on each edge. -/
abbrev UnitIndex (α κ : Type*) [LinearOrder α] := α ⊕ (Edge α × κ)

/-- The Hermitian matrix units indexed by diagonal positions and scalar basis indices. -/
def matrixUnit (q : κ → A) : UnitIndex α κ → Matrix α α A
  | .inl i => single i i 1
  | .inr (e,k) => edgeUnit e.val.1 e.val.2 (q k)

private def δ (i j : α) : ℝ := if i = j then 1 else 0

private def incidence (i : α) (e : Edge α) : ℝ := δ i e.val.1 + δ i e.val.2

private theorem δ_sum (j : α) : ∑ i : α, δ i j = 1 := by
  simp [δ]

private theorem incidence_sum_vertices (e : Edge α) :
    ∑ i : α, incidence i e = 2 := by
  norm_num [incidence, Finset.sum_add_distrib, δ_sum]

/-- The explicit matrix-unit index has one diagonal coordinate per vertex
and one scalar basis per unordered pair of distinct vertices. -/
theorem card_unitIndex :
    Fintype.card (UnitIndex α κ) = Fintype.card α +
      (Fintype.card α).choose 2 * Fintype.card κ := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype]
  rw [Fintype.card_product_filter_lt]

private theorem card_incident_edges (i : α) :
    Fintype.card {e : Edge α // e.val.1 = i ∨ e.val.2 = i} = Fintype.card α - 1 := by
  let f : {e : Edge α // e.val.1 = i ∨ e.val.2 = i} ≃ {j : α // j ≠ i} :=
    { toFun := fun e => ⟨if e.val.val.1 = i then e.val.val.2 else e.val.val.1, by
        split_ifs with h
        · exact fun he => e.val.property.ne (h.trans he.symm)
        · exact h⟩
      invFun := fun j => ⟨⟨(min i j.val, max i j.val), min_lt_max.mpr (Ne.symm j.property)⟩,
        by rcases le_total i j.val with h | h
           · left; exact min_eq_left h
           · right; exact max_eq_left h⟩
      left_inv := by
        intro e
        apply Subtype.ext
        apply Subtype.ext
        rcases e with ⟨⟨⟨a,b⟩, hab⟩, ha | hb⟩
        · change a = i at ha
          subst a
          change (min i (if i = i then b else i), max i (if i = i then b else i)) = (i,b)
          simp [min_eq_left hab.le, max_eq_right hab.le]
        · change b = i at hb
          subst b
          change (min i (if a = i then i else a), max i (if a = i then i else a)) = (a,i)
          simp [hab.ne, min_eq_right hab.le, max_eq_left hab.le]
      right_inv := by
        intro j
        apply Subtype.ext
        rcases lt_or_gt_of_ne j.property with h | h
        · simp [min_eq_right h.le, j.property]
        · simp [min_eq_left h.le, max_eq_right h.le] }
  rw [Fintype.card_congr f, Fintype.card_subtype_compl]
  simp

private theorem incidence_sum_edges (i : α) :
    ∑ e : Edge α, incidence i e = (Fintype.card α : ℝ) - 1 := by
  have h (e : Edge α) : incidence i e = if e.val.1 = i ∨ e.val.2 = i then 1 else 0 := by
    rcases e with ⟨⟨j,k⟩, hjk⟩
    change δ i j + δ i k = _
    by_cases hij : i = j
    · subst j
      simp [δ, hjk.ne]
    · by_cases hik : i = k
      · subst k
        simp [δ, hij]
      · simp [δ, hij, hik, Ne.symm hij, Ne.symm hik]
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
    card_incident_edges]
  have : Nonempty α := ⟨i⟩
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]

omit [LinearOrder α] [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
private theorem comm_sq_symm (X Y : Matrix α α A) :
    ‖X * Y - Y * X‖^2 = ‖Y * X - X * Y‖^2 := by
  rw [← norm_neg (X * Y - Y * X), neg_sub]

omit [NormedAlgebra ℝ A] [StarRing A] [NormedStarGroup A] in
private theorem diagonal_pair (i j : α) :
    ‖(single i i (1 : A) : Matrix α α A) * single j j 1 -
      single j j 1 * single i i 1‖^2 = 0 := by
  by_cases h : i = j
  · subst j; simp
  · simp [h, Ne.symm h]

private theorem diagonal_edge (i : α) (e : Edge α) (q : A) (hq : ‖q‖ = 1) :
    ‖(single i i (1 : A) : Matrix α α A) * edgeUnit e.val.1 e.val.2 q -
      edgeUnit e.val.1 e.val.2 q * single i i 1‖^2 = incidence i e := by
  rcases e with ⟨⟨j,k⟩, hjk⟩
  change _ = δ i j + δ i k
  by_cases hij : i = j
  · subst j
    rw [diagonal_edge_energy i k hjk.ne, hq]
    simp [δ, hjk.ne]
  · by_cases hik : i = k
    · subst k
      rw [← edgeUnit_reverse j i q, diagonal_edge_energy i j hij, norm_star, hq]
      simp [δ, hij]
    · rw [diagonal_disjoint_energy i j k hij hik]
      simp [δ, hij, hik]

private theorem different_edges (e f : Edge α) (hef : e ≠ f) (q p : A)
    (hq : ‖q‖ = 1) (hp : ‖p‖ = 1) :
    ‖edgeUnit e.val.1 e.val.2 q * edgeUnit f.val.1 f.val.2 p -
      edgeUnit f.val.1 f.val.2 p * edgeUnit e.val.1 e.val.2 q‖^2 =
      (incidence e.val.1 f + incidence e.val.2 f) / 2 := by
  rcases e with ⟨⟨i,j⟩, hij⟩
  rcases f with ⟨⟨k,l⟩, hkl⟩
  change ‖edgeUnit i j q * edgeUnit k l p - edgeUnit k l p * edgeUnit i j q‖^2 =
    (δ i k + δ i l + (δ j k + δ j l)) / 2
  by_cases hik : i = k
  · subst k
    have hjl : j ≠ l := fun h => hef (by subst l; rfl)
    rw [incident_edge_energy i j l hij.ne hkl.ne hjl, hq, hp]
    simp [δ, hkl.ne, hjl, Ne.symm hij.ne]
  · by_cases hil : i = l
    · subst l
      have hjk : j ≠ k := fun h => hkl.not_gt (h ▸ hij)
      rw [← edgeUnit_reverse k i p, incident_edge_energy i j k hij.ne hik hjk,
        norm_star, hq, hp]
      simp [δ, hik, Ne.symm hij.ne, hjk]
    · by_cases hjk : j = k
      · subst k
        rw [← edgeUnit_reverse i j q, incident_edge_energy j i l (Ne.symm hij.ne) hkl.ne hil,
          norm_star, hq, hp]
        simp [δ, hij.ne, hil, hkl.ne]
      · by_cases hjl : j = l
        · subst l
          rw [← edgeUnit_reverse i j q, ← edgeUnit_reverse k j p,
            incident_edge_energy j i k (Ne.symm hij.ne) (Ne.symm hkl.ne) hik,
            norm_star, norm_star, hq, hp]
          simp [δ, hik, hij.ne, hjk]
        · rw [disjoint_edge_energy i j k l hik hil hjk hjl]
          simp [δ, hik, hil, hjk, hjl]

omit [Fintype κ] in
private theorem same_edge (e : Edge α) (q : κ → A)
    (hpair : ∀ u v : κ, u ≠ v →
      ‖q u * star (q v) - q v * star (q u)‖^2 +
      ‖star (q u) * q v - star (q v) * q u‖^2 = 8)
    (u v : κ) :
    ‖edgeUnit e.val.1 e.val.2 (q u) * edgeUnit e.val.1 e.val.2 (q v) -
      edgeUnit e.val.1 e.val.2 (q v) * edgeUnit e.val.1 e.val.2 (q u)‖^2 =
      if u = v then 0 else 2 := by
  by_cases h : u = v
  · subst v; simp
  · rw [same_edge_energy _ _ e.property.ne, hpair u v h]
    norm_num [h]

/-- The exact ordered-pair commutator tensor energy is beta*n*(d-1)
for any scalar unit family having the stated same-edge norm identities,
where d is the cardinality of the explicit matrix-unit index type. -/
theorem tensor_energy (q : κ → A) (hunit : ∀ u, ‖q u‖ = 1)
    (hpair : ∀ u v : κ, u ≠ v →
      ‖q u * star (q v) - q v * star (q u)‖^2 +
      ‖star (q u) * q v - star (q v) * q u‖^2 = 8) :
    (∑ a : UnitIndex α κ, ∑ b : UnitIndex α κ,
      ‖matrixUnit q a * matrixUnit q b - matrixUnit q b * matrixUnit q a‖^2) =
      (Fintype.card κ : ℝ) * Fintype.card α * (Fintype.card (UnitIndex α κ) - 1) := by
  let n : ℝ := Fintype.card α
  let β : ℝ := Fintype.card κ
  let h := fun e : Edge α => fun u : κ => edgeUnit e.val.1 e.val.2 (q u)
  have hd (i : α) (e : Edge α) (u : κ) :
      ‖(single i i (1 : A) : Matrix α α A) * h e u -
        h e u * single i i 1‖^2 = incidence i e := diagonal_edge i e _ (hunit u)
  have he (e f : Edge α) (u v : κ) :
      ‖h e u * h f v - h f v * h e u‖^2 =
      (incidence e.val.1 f + incidence e.val.2 f) / 2 +
        (if e = f then (if u = v then -1 else 1) else 0) := by
    by_cases hef : e = f
    · subst f
      rw [same_edge e q hpair]
      have hn := e.property.ne
      by_cases huv : u = v <;> simp [incidence, δ, hn, Ne.symm hn, huv] <;> norm_num
    · rw [different_edges e f hef _ _ (hunit u) (hunit v)]
      simp [hef]
  have hdiag (i : α) :
      (∑ b : UnitIndex α κ,
        ‖matrixUnit q (.inl i) * matrixUnit q b - matrixUnit q b * matrixUnit q (.inl i)‖^2) =
      β * (n-1) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (∑ j : α, ‖(single i i (1 : A) : Matrix α α A) * single j j 1 -
      single j j 1 * single i i 1‖^2) +
      (∑ e : Edge α, ∑ u : κ, ‖(single i i (1 : A) : Matrix α α A) * h e u -
        h e u * single i i 1‖^2) = _
    simp_rw [diagonal_pair, hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [β, n, ← Finset.mul_sum, incidence_sum_edges]
  have hedge (e : Edge α) (u : κ) :
      (∑ b : UnitIndex α κ,
        ‖matrixUnit q (.inr (e,u)) * matrixUnit q b -
          matrixUnit q b * matrixUnit q (.inr (e,u))‖^2) = β * n := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (∑ i : α, ‖h e u * (single i i (1 : A) : Matrix α α A) -
      single i i 1 * h e u‖^2) +
      (∑ f : Edge α, ∑ v : κ, ‖h e u * h f v - h f v * h e u‖^2) = _
    have hδ (i : α) : ‖h e u * (single i i (1 : A) : Matrix α α A) -
      single i i 1 * h e u‖^2 = incidence i e := (comm_sq_symm _ _).trans (hd i e u)
    simp_rw [hδ, incidence_sum_vertices, he, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    have hsum : (∑ f : Edge α, ∑ v : κ, if e = f then (if u = v then (-1 : ℝ) else 1) else 0) =
        β - 2 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [Finset.sum_congr rfl (fun v hv => ite_eq_right (Ne.symm (Finset.mem_erase.mp hv).1))]
      have : Nonempty κ := ⟨u⟩
      simp [β, Finset.card_erase_of_mem, Nat.cast_sub Fintype.card_pos]
      ring
    rw [hsum]
    simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, incidence_sum_edges]
    change 2 + (β * ((n-1+(n-1))/2) + (β-2)) = _
    ring
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [hdiag, hedge, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Fintype.card_prod, Nat.cast_add, Nat.cast_mul]
  change n * (β*(n-1)) + (Fintype.card (Edge α) : ℝ) * (β*(β*n)) =
    β*n*(n + (Fintype.card (Edge α) : ℝ)*β - 1)
  ring

end

end D5.S3.LinearAlgebra.Matrix.HermitianCommutatorCount
