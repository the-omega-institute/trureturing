/- GID: D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The labellings of a closed ring with a map on each edge, counted by their exact set of broken edges. -/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges

open Finset

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The indicator that a step from `x` to `y` has the prescribed status:
broken when `b` holds, unbroken otherwise. -/
private def step (b : Prop) [Decidable b] (τ : F → F) (x y : F) : ℤ :=
  if (y ≠ τ x ↔ b) then 1 else 0

/-- Summing over the end of one step: a broken step replaces a weight by its total minus the
transported value, an unbroken step transports it. -/
private theorem sum_step (b : Prop) [Decidable b] (τ : F → F) (x : F) (g : F → ℤ) :
    ∑ y, step b τ x y * g y = if b then (∑ y, g y) - g (τ x) else g (τ x) := by
  by_cases hb : b
  · have h : ∀ y, step b τ x y * g y = g y - if y = τ x then g y else 0 := by
      intro y
      by_cases hy : y = τ x <;> simp [step, hb, hy]
    rw [ite_eq_left hb, Finset.sum_congr rfl fun y _ => h y, Finset.sum_sub_distrib]
    simp
  · simp [step, hb]

/-- The transfer identity for an open chain. The weighted count of labellings with a prescribed
status on every edge sees the weight only through its values along the composite map and through its
total, provided that no composite of steps changes this total. The submonoid `S` records the maps
for which the total is unchanged. -/
private theorem chain_sum (n : ℕ) (S : Submonoid (Function.End F)) (σ : Fin n → F → F)
    (hσ : ∀ i, σ i ∈ S) (b : Fin n → Prop)
    [DecidablePred b] (G : F → F → ℤ) (hG : ∀ τ ∈ S, ∑ x, ∑ y, G x (τ y) = ∑ x, ∑ y, G x y) :
    (Fintype.card F : ℤ) * ∑ f : Fin (n + 1) → F,
        (∏ i : Fin n, step (b i) (σ i) (f i.castSucc) (f i.succ)) * G (f 0) (f (Fin.last n)) =
      Fintype.card F * (∏ i, if b i then (-1 : ℤ) else 1) *
          ∑ x, G x (Fin.foldl n (fun x i => σ i x) x) +
        ((∏ i, if b i then (Fintype.card F : ℤ) - 1 else 1) - ∏ i, if b i then (-1 : ℤ) else 1) *
          ∑ x, ∑ y, G x y := by
  induction n generalizing G with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) F).symm.sum_comp]
    simp
  | succ n ih =>
    have hsplit : ∑ f : Fin (n + 2) → F,
        (∏ i : Fin (n + 1), step (b i) (σ i) (f i.castSucc) (f i.succ)) *
          G (f 0) (f (Fin.last (n + 1))) =
        ∑ f : Fin (n + 1) → F,
          (∏ i : Fin n, step (b i.castSucc) (σ i.castSucc) (f i.castSucc) (f i.succ)) *
            ∑ y, step (b (Fin.last n)) (σ (Fin.last n)) (f (Fin.last n)) y * G (f 0) y := by
      rw [← (Fin.snocEquiv fun _ : Fin (n + 2) => F).sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have h0 : (Fin.snoc f y : Fin (n + 2) → F) 0 = f 0 := by
        exact Fin.snoc_castSucc (α := fun _ => F) y f 0
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.succ_last,
        Fin.snoc_last, Fin.snoc_castSucc, h0, ← Fin.castSucc_succ]
      ring
    have hlast : ∑ x, ∑ y, G x (σ (Fin.last n) y) = ∑ x, ∑ y, G x y := hG _ (hσ _)
    rw [hsplit, ih (fun i => σ i.castSucc) (fun i => hσ _) (fun i => b i.castSucc)
      (fun x z => ∑ y, step (b (Fin.last n)) (σ (Fin.last n)) z y * G x y) (fun τ hτ => by
        have h2 : ∑ x, ∑ y, G x (σ (Fin.last n) (τ y)) = ∑ x, ∑ y, G x y :=
          hG _ (S.mul_mem (hσ (Fin.last n)) hτ)
        simp only [sum_step]
        split_ifs <;> simp only [Finset.sum_sub_distrib, h2, hlast])]
    simp only [sum_step, Fin.prod_univ_castSucc, Fin.foldl_succ_last]
    by_cases hb : b (Fin.last n)
    · simp only [hb, ite_true, Finset.sum_sub_distrib, hlast, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    · simp only [hb, ite_false, hlast]
      ring

/-- A power over the edges of a ring splits into the factors of the open chain and the last edge. -/
private theorem pow_card_split {n : ℕ} (B : Finset (Fin (n + 1))) (c : ℤ) :
    c ^ #B = (∏ i : Fin n, if i.castSucc ∈ B then c else 1) * if Fin.last n ∈ B then c else 1 := by
  rw [← Fin.prod_univ_castSucc (fun i => if i ∈ B then c else 1), Finset.prod_ite_mem]
  simp

/-- Place a map `σ i : F → F` on the edge from `i` to `i + 1` of a closed ring with `n ≥ 1` nodes. A
labelling `f` breaks that edge when `f (i + 1) ≠ σ i (f i)`. For every set `B` of edges, the number
of labellings whose broken edges are exactly those of `B` depends only on the size of `B`, the size
of `F` and the number of fixed points of the composite once around the ring, which applies `σ 0`
first and `σ (n - 1)` last. The maps need not be bijective. -/
theorem card_labellings_broken_exactly {n : ℕ} [NeZero n] (σ : Fin n → F → F)
    (B : Finset (Fin n)) :
    (#{f : Fin n → F | ∀ i, f (i + 1) ≠ σ i (f i) ↔ i ∈ B} : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ #B +
        (-1) ^ #B * ((#{x : F | Fin.foldl n (fun x i => σ i x) x = x} : ℤ) - 1) := by
  rcases isEmpty_or_nonempty F with hF | hF
  · have : IsEmpty (Fin n → F) := ⟨fun f => hF.false (f 0)⟩
    simp [Finset.univ_eq_empty]
  have hq : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hcount : (#{f : Fin (n + 1) → F | ∀ i, f (i + 1) ≠ σ i (f i) ↔ i ∈ B} : ℤ) =
      ∑ f : Fin (n + 1) → F,
        (∏ i : Fin n, step (i.castSucc ∈ B) (σ i.castSucc) (f i.castSucc) (f i.succ)) *
          step (Fin.last n ∈ B) (σ (Fin.last n)) (f (Fin.last n)) (f 0) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [step, Finset.prod_ite_zero, Finset.prod_const_one, Fin.forall_fin_succ',
      Fin.coeSucc_eq_succ, Fin.last_add_one, mul_ite, mul_one, mul_zero, Finset.mem_univ,
      forall_const]
    split_ifs <;> tauto
  have hcol : ∀ y, ∑ x, step (Fin.last n ∈ B) (σ (Fin.last n)) y x =
      if Fin.last n ∈ B then (Fintype.card F : ℤ) - 1 else 1 := fun y => by
    simpa using sum_step (Fin.last n ∈ B) (σ (Fin.last n)) y fun _ => 1
  have htot : ∀ τ : F → F, ∑ x, ∑ y, step (Fin.last n ∈ B) (σ (Fin.last n)) (τ y) x =
      Fintype.card F * if Fin.last n ∈ B then (Fintype.card F : ℤ) - 1 else 1 := fun τ => by
    rw [Finset.sum_comm]
    simp only [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcount, chain_sum n ⊤ (fun i => σ i.castSucc) (fun _ => trivial)
    (fun i => i.castSucc ∈ B) (fun x y => step (Fin.last n ∈ B) (σ (Fin.last n)) y x)
    (fun τ _ => (htot τ).trans (htot id).symm), htot fun y => y, pow_card_split,
    pow_card_split,
    Finset.card_filter]
  simp only [Fin.foldl_succ_last]
  push_cast
  by_cases hb : Fin.last n ∈ B
  · have h : ∀ x z : F, step True (σ (Fin.last n)) z x =
        1 - if σ (Fin.last n) z = x then 1 else 0 := by
      intro x z
      by_cases h : σ (Fin.last n) z = x <;> simp [step, h, Ne.symm]
    simp only [hb, h, ite_true, Finset.sum_sub_distrib]
    simp; ring
  · have h : ∀ x z : F, step False (σ (Fin.last n)) z x =
        if σ (Fin.last n) z = x then 1 else 0 := by
      intro x z
      simp [step, eq_comm]
    simp only [hb, h, ite_false]
    ring

/-- The count with the label `a` at node `0` prescribed, for a permutation `σ i` on each edge. The
number of these labellings whose broken edges are exactly those of `B`, multiplied by the size of
`F`, depends only on the size of `B`, the size of `F` and whether the composite once around the ring
fixes `a`. -/
theorem card_labellings_broken_exactly_of_initial {n : ℕ} [NeZero n]
    (σ : Fin n → Equiv.Perm F) (B : Finset (Fin n)) (a : F) :
    (Fintype.card F : ℤ) * #{f : Fin n → F | f 0 = a ∧ ∀ i, f (i + 1) ≠ σ i (f i) ↔ i ∈ B} =
      ((Fintype.card F : ℤ) - 1) ^ #B +
        (-1) ^ #B *
          (if Fin.foldl n (fun x i => σ i x) a = a then (Fintype.card F : ℤ) - 1 else -1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hcount : (#{f : Fin (n + 1) → F | f 0 = a ∧ ∀ i, f (i + 1) ≠ σ i (f i) ↔ i ∈ B} : ℤ) =
      ∑ f : Fin (n + 1) → F,
        (∏ i : Fin n, step (i.castSucc ∈ B) (σ i.castSucc) (f i.castSucc) (f i.succ)) *
          if f 0 = a then step (Fin.last n ∈ B) (σ (Fin.last n)) (f (Fin.last n)) (f 0) else 0 := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [step, Finset.prod_ite_zero, Finset.prod_const_one, Fin.forall_fin_succ',
      Fin.coeSucc_eq_succ, Fin.last_add_one, mul_ite, mul_one, mul_zero, Finset.mem_univ,
      forall_const]
    split_ifs <;> tauto
  have hrow : ∑ y, step (Fin.last n ∈ B) (σ (Fin.last n)) y a =
      if Fin.last n ∈ B then (Fintype.card F : ℤ) - 1 else 1 := by
    have h : ∀ y, step (Fin.last n ∈ B) (σ (Fin.last n)) y a =
        step (Fin.last n ∈ B) ⇑(σ (Fin.last n))⁻¹ a y * 1 := by
      intro y
      have : a = σ (Fin.last n) y ↔ y = (σ (Fin.last n))⁻¹ a := by
        rw [Equiv.Perm.eq_inv_iff_eq, eq_comm]
      simp [step, this]
    simp only [h, sum_step]
    simp
  rw [hcount, chain_sum n (MonoidHom.mrange (MulAction.toEndHom : Equiv.Perm F →* Function.End F))
    (fun i => σ i.castSucc) (fun i => ⟨σ i.castSucc, rfl⟩) (fun i => i.castSucc ∈ B)
    (fun x y => if x = a then step (Fin.last n ∈ B) (σ (Fin.last n)) y x else 0) (by
      rintro _ ⟨τ, rfl⟩
      exact Finset.sum_congr rfl fun x _ => Equiv.sum_comp τ fun y =>
        if x = a then step (Fin.last n ∈ B) (σ (Fin.last n)) y x else 0), pow_card_split,
    pow_card_split]
  have hrow' : ∑ x, ∑ y, (if x = a then step (Fin.last n ∈ B) (σ (Fin.last n)) y x else 0) =
      if Fin.last n ∈ B then (Fintype.card F : ℤ) - 1 else 1 := by
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    simpa using hrow
  rw [hrow', Finset.sum_ite_eq' Finset.univ a, Fin.foldl_succ_last]
  generalize Fin.foldl n (fun x i => σ i.castSucc x) a = z
  by_cases hb : Fin.last n ∈ B <;> by_cases hz : σ (Fin.last n) z = a
  · simp [step, hb, hz]; ring
  · simp [step, hb, hz, Ne.symm hz]; ring
  · simp [step, hb, hz]; ring
  · simp [step, hb, hz, Ne.symm hz]; ring

end D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges
