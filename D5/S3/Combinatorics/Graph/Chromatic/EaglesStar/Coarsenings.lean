/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coarsenings
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar/Coarsenings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: Coarsening sums factor over connected constraint blocks. -/

import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.ColorPartitions
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Coarsening sums factor over connected constraint blocks. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The coefficient of degree `k` sums signs over constraints with `k`
classes. -/
def constraintCountPolynomial (α : Type*) [Fintype α] [DecidableEq α] : Polynomial ℚ :=
  ∑ links ∈ (equalityPairs α).powerset,
    Polynomial.C ((-1 : ℚ) ^ links.card) * Polynomial.X ^ Fintype.card (ConstraintClass links)

private theorem eval_constraintCountPolynomial (y : ℕ) :
    (constraintCountPolynomial α).eval (y : ℚ) = (y.descFactorial (Fintype.card α) : ℚ) := by
  let evalOne : MvPolynomial (Fin y) ℚ →+* ℚ :=
    MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun _ => 1)
  have h := congrArg evalOne
    (injectiveColorSum_eq_powerSum (σ := Fin y) (fun _ : α => 1))
  have hX (i : Fin y) : evalOne (MvPolynomial.X i) = 1 := by
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hC (r : ℚ) : evalOne (MvPolynomial.C r) = r := MvPolynomial.eval₂Hom_C _ _ _
  have hp (k : ℕ) : evalOne (MvPolynomial.psum (Fin y) ℚ k) = (y : ℚ) := by
    simp [MvPolynomial.psum, map_sum, map_pow, hX]
  have hi (f : α → Fin y) :
      evalOne (if Function.Injective f then ∏ i, MvPolynomial.X (f i) ^ (1 : ℕ) else 0) =
        if Function.Injective f then 1 else 0 := by
    split_ifs <;> simp [map_prod, hX]
  simp only [map_sum, hi, map_mul, hC, map_prod, hp, Finset.prod_const, Finset.card_univ] at h
  unfold constraintCountPolynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_subtype]
  let e : {f : α → Fin y // Function.Injective f} ≃ (α ↪ Fin y) :=
    ⟨fun f => ⟨f.1, f.2⟩, fun f => ⟨f, f.injective⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]

/-- For all numbers of colors, the signed quotient count is the falling
factorial counting injective colorings. -/
theorem constraintCountPolynomial_eq (α : Type*) [Fintype α] [DecidableEq α] :
    constraintCountPolynomial α =
      ∏ i ∈ range (Fintype.card α), (Polynomial.X - Polynomial.C (i : ℚ)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  let e : ℕ → ℚ := fun k => (k + Fintype.card α : ℕ)
  apply (Set.infinite_range_of_injective (f := e) (fun i j h => by
    dsimp [e] at h
    exact Nat.add_right_cancel (Nat.cast_injective h))).mono
  rintro _ ⟨k, rfl⟩
  change (constraintCountPolynomial α).eval _ = _
  rw [eval_constraintCountPolynomial, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]

/-- In a nonempty block of size `n+1`, the total sign of the constraints
that merge all elements is `(-1)^n n!`. -/
theorem connectedConstraint_sum {n : ℕ} (h : Fintype.card α = n + 1) :
    ∑ links ∈ (equalityPairs α).powerset.filter (fun l => Fintype.card (ConstraintClass l) = 1),
      (-1 : ℚ) ^ links.card = (-1 : ℚ) ^ n * (n.factorial : ℚ) := by
  have he := congrArg (fun P : Polynomial ℚ => P.coeff 1) (constraintCountPolynomial_eq α)
  change (constraintCountPolynomial α).coeff 1 = _ at he
  unfold constraintCountPolynomial at he
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero] at he
  rw [← Finset.sum_filter] at he
  have hf : ((equalityPairs α).powerset.filter (fun l => 1 = Fintype.card (ConstraintClass l))) =
      (equalityPairs α).powerset.filter (fun l => Fintype.card (ConstraintClass l) = 1) := by
    ext l
    simp [eq_comm]
  rw [hf] at he
  rw [he, h, Finset.prod_range_succ', Nat.cast_zero, Polynomial.C_0, sub_zero, mul_comm,
    Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  have hn (i : ℕ) : -((i + 1 : ℕ) : ℚ) = (-1 : ℚ) * ((i + 1 : ℕ) : ℚ) := by ring
  simp_rw [hn]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Nat.factorial_eq_prod_range_add_one]
  simp only [Nat.cast_prod, Nat.cast_succ]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

abbrev Block (s : Setoid α) (c : Quotient s) := {i : α // Quotient.mk s i = c}

def linkSetoid (L : Finset (α × α)) : Setoid α :=
  Relation.EqvGen.setoid (fun i j => (i,j) ∈ L)

private def blockPairEmbedding (s : Setoid α) (c : Quotient s) : Block s c × Block s c ↪ α × α :=
  ⟨fun p => (p.1.1, p.2.1), fun _ _ h => Prod.ext
    (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩

private def restrictLinks (s : Setoid α) (L : Finset (α × α)) (c : Quotient s) :
    Finset (Block s c × Block s c) :=
  Finset.univ.filter fun ij => blockPairEmbedding s c ij ∈ L

private def combineLinks (s : Setoid α) (ls : (c : Quotient s) → Finset (Block s c × Block s c)) :
    Finset (α × α) :=
  Finset.univ.biUnion fun c => (ls c).map (blockPairEmbedding s c)

private theorem mem_restrictLinks (s : Setoid α) (L : Finset (α × α)) (c : Quotient s)
    (i j : Block s c) :
    (i,j) ∈ restrictLinks s L c ↔ (i.val,j.val) ∈ L := by
  simp only [restrictLinks, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private theorem combineLinks_internal (s : Setoid α)
    (ls : (c : Quotient s) → Finset (Block s c × Block s c)) {i j : α}
    (h : (i,j) ∈ combineLinks s ls) : s.r i j := by
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h
  obtain ⟨⟨x,y⟩, _, hxy⟩ := Finset.mem_map.mp hc
  change (x.val,y.val) = (i,j) at hxy
  cases hxy
  exact Quotient.exact (x.2.trans y.2.symm)

private theorem combine_restrict (s : Setoid α) (L : Finset (α × α))
    (h : ∀ i j, (i,j) ∈ L → s.r i j) :
    combineLinks s (restrictLinks s L) = L := by
  ext ij
  obtain ⟨i,j⟩ := ij
  constructor
  · intro hl
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨⟨x,y⟩, hxy, he⟩ := Finset.mem_map.mp hc
    rw [← he]
    exact (mem_restrictLinks s L c x y).mp hxy
  · intro hl
    let x : Block s (Quotient.mk s i) := ⟨i, rfl⟩
    let y : Block s (Quotient.mk s i) := ⟨j, Quotient.sound (s.symm (h i j hl))⟩
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_map.mpr
      ⟨(x,y), (mem_restrictLinks s L _ x y).mpr hl, rfl⟩⟩

private theorem restrict_combine (s : Setoid α)
    (ls : (c : Quotient s) → Finset (Block s c × Block s c)) (c : Quotient s) :
    restrictLinks s (combineLinks s ls) c = ls c := by
  ext ij
  obtain ⟨i,j⟩ := ij
  rw [mem_restrictLinks]
  constructor
  · intro hl
    obtain ⟨c', _, hc⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨⟨x,y⟩, hxy, he⟩ := Finset.mem_map.mp hc
    have hx : x.val = i.val := congrArg Prod.fst he
    have hc' : c' = c := x.2.symm.trans ((congrArg (Quotient.mk s) hx).trans i.2)
    subst c'
    have h : (x,y) = (i,j) := Prod.ext (Subtype.ext hx)
      (Subtype.ext (congrArg Prod.snd he))
    exact h ▸ hxy
  · intro hl
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_map.mpr ⟨(i,j), hl, rfl⟩⟩

omit [Fintype α] in
private theorem linkRel_internal (s : Setoid α) (L : Finset (α × α))
    (h : ∀ i j, (i,j) ∈ L → s.r i j) {i j : α} (he : (linkSetoid L).r i j) :
    s.r i j := by
  induction he with
  | rel i j h' => exact h i j h'
  | refl i => exact s.refl i
  | symm _ _ _ ih => exact s.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact s.trans ih₁ ih₂

private theorem restrict_linkRel (s : Setoid α) (L : Finset (α × α))
    (h : ∀ i j, (i,j) ∈ L → s.r i j) {i j : α} (he : (linkSetoid L).r i j)
    (c : Quotient s) (hi : Quotient.mk s i = c) (hj : Quotient.mk s j = c) :
    (linkSetoid (restrictLinks s L c)).r (⟨i,hi⟩ : Block s c) ⟨j,hj⟩ := by
  induction he with
  | rel i j hl => exact Relation.EqvGen.rel _ _ ((mem_restrictLinks s L c _ _).mpr hl)
  | refl i => exact Relation.EqvGen.refl _
  | symm i j _ ih => exact Relation.EqvGen.symm _ _ (ih hj hi)
  | trans i j k h₁ _ ih₁ ih₂ =>
    have hm : Quotient.mk s j = c := (Quotient.sound (linkRel_internal s L h h₁)).symm.trans hi
    exact Relation.EqvGen.trans _ _ _ (ih₁ hi hm) (ih₂ hm hj)

private theorem extend_linkRel (s : Setoid α) (L : Finset (α × α)) (c : Quotient s)
    {i j : Block s c} (he : (linkSetoid (restrictLinks s L c)).r i j) :
    (linkSetoid L).r i.val j.val := by
  induction he with
  | rel i j hl => exact Relation.EqvGen.rel _ _ ((mem_restrictLinks s L c i j).mp hl)
  | refl i => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem restrict_links_connected (s : Setoid α) (L : Finset (α × α))
    (h : linkSetoid L = s) (c : Quotient s) (i j : Block s c) :
    (linkSetoid (restrictLinks s L c)).r i j := by
  have hs : s.r i.val j.val := Quotient.exact (i.2.trans j.2.symm)
  have h' : (linkSetoid L).r i.val j.val := h ▸ hs
  exact restrict_linkRel s L (fun i j hh => h ▸ Relation.EqvGen.rel i j hh) h' c i.2 j.2

private theorem combine_generates (s : Setoid α)
    (ls : (c : Quotient s) → Finset (Block s c × Block s c))
    (h : ∀ c i j, (linkSetoid (ls c)).r i j) :
    linkSetoid (combineLinks s ls) = s := by
  apply Setoid.ext
  intro i j
  constructor
  · exact linkRel_internal s _ (fun _ _ ht => combineLinks_internal s ls ht)
  · intro hij
    let c : Quotient s := Quotient.mk s i
    let x : Block s c := ⟨i, rfl⟩
    let y : Block s c := ⟨j, Quotient.sound (s.symm hij)⟩
    have he := h c x y
    rw [← restrict_combine s ls c] at he
    exact extend_linkRel s _ c he

private theorem card_combineLinks (s : Setoid α)
    (ls : (c : Quotient s) → Finset (Block s c × Block s c)) :
    (combineLinks s ls).card = ∑ c, (ls c).card := by
  unfold combineLinks
  rw [Finset.card_biUnion]
  · simp
  · intro c _ c' _ hne
    apply Finset.disjoint_left.mpr
    intro ij hi hj
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hi
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hj
    apply hne
    exact x.1.2.symm.trans ((congrArg (Quotient.mk s) (congrArg Prod.fst
      (hx.trans hy.symm))).trans y.1.2)

private theorem connected_iff_card_one {β : Type*} [Fintype β] [Nonempty β]
    (L : Finset (β × β)) :
    (∀ i j, (linkSetoid L).r i j) ↔ Fintype.card (ConstraintClass L) = 1 := by
  constructor
  · intro h
    have hsub : Subsingleton (ConstraintClass L) := ⟨fun x y => by
      obtain ⟨i, rfl⟩ := toConstraintClass_surjective L x
      obtain ⟨j, rfl⟩ := toConstraintClass_surjective L y
      exact Quotient.sound (h i j)⟩
    have hnon : Nonempty (ConstraintClass L) := Nonempty.map (toConstraintClass L) inferInstance
    exact le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub)
      (Fintype.card_pos (α := ConstraintClass L))
  · intro hc i j
    have hsub := Fintype.card_le_one_iff_subsingleton.mp hc.le
    exact Quotient.exact (hsub.elim (toConstraintClass L i) (toConstraintClass L j))

omit [Fintype α] in
private theorem block_nonempty (s : Setoid α) (c : Quotient s) : Nonempty (Block s c) := by
  obtain ⟨i, hi⟩ := Quotient.mk_surjective c
  exact ⟨⟨i, hi⟩⟩

private abbrev CoarseLinks (s : Setoid α) :=
  {L : Finset (α × α) // L ⊆ equalityPairs α ∧ linkSetoid L = s}

private abbrev LocalLinks (s : Setoid α) (c : Quotient s) :=
  {L : Finset (Block s c × Block s c) //
    L ⊆ equalityPairs (Block s c) ∧ Fintype.card (ConstraintClass L) = 1}

private theorem mem_equalityPairs {β : Type*} [Fintype β] [DecidableEq β] (i j : β) :
    (i,j) ∈ equalityPairs β ↔ i ≠ j := by simp [equalityPairs]

private def coarseLinksEquiv (s : Setoid α) :
    CoarseLinks s ≃ ((c : Quotient s) → LocalLinks s c) where
  toFun L c := ⟨restrictLinks s L.1 c, by
    let := block_nonempty s c
    refine ⟨?_, (connected_iff_card_one _).mp (restrict_links_connected s L.1 L.2.2 c)⟩
    intro ij h
    obtain ⟨i,j⟩ := ij
    have he := L.2.1 ((mem_restrictLinks s L.1 c i j).mp h)
    exact (mem_equalityPairs i j).mpr (fun h' =>
      (mem_equalityPairs i.val j.val).mp he (congrArg Subtype.val h'))⟩
  invFun ls := ⟨combineLinks s (fun c => (ls c).1), by
    refine ⟨?_, combine_generates s _ (fun c => ?_)⟩
    · intro ij h
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp h
      obtain ⟨⟨i,j⟩, hi, rfl⟩ := Finset.mem_map.mp hc
      exact (mem_equalityPairs i.val j.val).mpr (fun he =>
        (mem_equalityPairs i j).mp ((ls c).2.1 hi) (Subtype.ext he))
    · let := block_nonempty s c
      exact (connected_iff_card_one _).mpr (ls c).2.2⟩
  left_inv L := Subtype.ext (combine_restrict s L.1 (fun i j h =>
    L.2.2 ▸ Relation.EqvGen.rel i j h))
  right_inv ls := funext fun c => Subtype.ext (restrict_combine s (fun c => (ls c).1) c)

/-- The exact signed constraint sum for any specified coarse equality
partition factors into the one-block factorial weights. -/
theorem constraint_sum_by_coarsening (s : Setoid α) :
    (∑ L ∈ (equalityPairs α).powerset.filter (fun L => linkSetoid L = s), (-1 : ℚ) ^ L.card) =
      ∏ c : Quotient s, (-1 : ℚ) ^ (Fintype.card (Block s c) - 1) *
        ((Fintype.card (Block s c) - 1).factorial : ℚ) := by
  rw [Finset.sum_subtype (p := fun L : Finset (α × α) => L ⊆ equalityPairs α ∧ linkSetoid L = s)
    _ (fun L => by simp)]
  change (∑ L : CoarseLinks s, (-1 : ℚ) ^ L.1.card) = _
  calc
    _ = ∑ ls : (c : Quotient s) → LocalLinks s c, (-1 : ℚ) ^
        (combineLinks s (fun c => (ls c).1)).card :=
      Fintype.sum_equiv (coarseLinksEquiv s).symm _ _ (fun _ => rfl) |>.symm
    _ = _ := by
      simp only [card_combineLinks, ← Finset.prod_pow_eq_pow_sum]
      rw [← Fintype.prod_sum (fun c (L : LocalLinks s c) => (-1 : ℚ) ^ L.1.card)]
      apply Finset.prod_congr rfl
      intro c _
      let := block_nonempty s c
      have hpos : 0 < Fintype.card (Block s c) := Fintype.card_pos
      have hc : Fintype.card (Block s c) = (Fintype.card (Block s c) - 1) + 1 := by omega
      rw [← Finset.sum_subtype (p := fun L : Finset (Block s c × Block s c) =>
        L ⊆ equalityPairs (Block s c) ∧ Fintype.card (ConstraintClass L) = 1)
        ((equalityPairs (Block s c)).powerset.filter (fun L => Fintype.card (ConstraintClass L) = 1))
        (fun L => by simp) (fun L => (-1 : ℚ) ^ L.card)]
      exact connectedConstraint_sum hc


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

/-- The multiset of total weights after coarsening the color partition. -/
def coarseningParts (s : Setoid α) (w : α → ℕ) (r : Setoid (Quotient s)) :
    Multiset ℕ :=
  Finset.univ.val.map (partitionWeights r (partitionWeights s w))

def coarseningWeight (s : Setoid α) (r : Setoid (Quotient s)) : ℚ :=
  ∏ c : Quotient r, (-1 : ℚ) ^ (Fintype.card (Block r c) - 1) *
    ((Fintype.card (Block r c) - 1).factorial : ℚ)

private theorem constraintParts_eq_coarseningParts (s : Setoid α) (w : α → ℕ)
    (links : Finset (Quotient s × Quotient s)) :
    constraintParts s w links = coarseningParts s w (linkSetoid links) := by
  unfold constraintParts coarseningParts
  have hi : (inferInstance : Fintype (ConstraintClass links)) =
      (inferInstance : Fintype (Quotient (linkSetoid links))) := Subsingleton.elim _ _
  change (Finset.univ (α := ConstraintClass links)).val.map _ = _
  congr 1
  · funext c
    unfold weightInClass partitionWeights
    apply Finset.sum_congr
    · exact congrArg (fun d : DecidablePred (fun i : Quotient s => toConstraintClass links i = c) =>
        @Finset.filter _ _ d Finset.univ) (Subsingleton.elim _ _)
    · intro _ _
      rfl
  · exact congrArg (fun I : Fintype (ConstraintClass links) => (@Finset.univ _ I).val) hi

def coarseningCoefficient {n : ℕ} (w : α → ℕ) (P : Setoid α → Prop)
    (L : ℕ) (p : n.Partition) : ℚ :=
  ∑ s : Setoid α, if P s ∧ Fintype.card (Quotient s) ≤ L then
    ∑ r : Setoid (Quotient s), if coarseningParts s w r = p.parts then
      coarseningWeight s r else 0
    else 0

theorem constraintCoefficient_eq_coarseningCoefficient {n : ℕ} (w : α → ℕ)
    (P : Setoid α → Prop) (L : ℕ) (p : n.Partition) :
    constraintCoefficient w P L p = coarseningCoefficient w P L p := by
  unfold constraintCoefficient coarseningCoefficient
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun links : Finset (Quotient s × Quotient s) => linkSetoid links)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro r _
    have he :
        (∑ links ∈ (equalityPairs (Quotient s)).powerset.filter (fun L => linkSetoid L = r),
          if constraintParts s w links = p.parts then (-1 : ℚ) ^ links.card else 0) =
          ∑ links ∈ (equalityPairs (Quotient s)).powerset.filter (fun L => linkSetoid L = r),
            if coarseningParts s w r = p.parts then (-1 : ℚ) ^ links.card else 0 := by
      apply Finset.sum_congr rfl
      intro links hl
      rw [constraintParts_eq_coarseningParts, (Finset.mem_filter.mp hl).2]
    rw [he, Finset.sum_ite_irrel]
    by_cases h : coarseningParts s w r = p.parts
    · simp only [ite_eq_left h, coarseningWeight]
      have hi : (fun a b : Quotient s => Classical.propDecidable (a = b)) =
          (inferInstance : DecidableEq (Quotient s)) := Subsingleton.elim _ _
      have hc := constraint_sum_by_coarsening r
      change (∑ ls ∈ (@equalityPairs (Quotient s) _ (fun a b => Classical.propDecidable (a = b))).powerset.filter
        (fun L => linkSetoid L = r), (-1 : ℚ) ^ ls.card) = _ at hc
      rw [hi] at hc
      exact hc
    · simp [h]
  · rfl

/-- The actual graph-to-star coefficient groups the inclusion–exclusion
sum by the coarsening of each allowed color partition. -/
theorem starPowerCoeff_eq_coarseningCoefficient {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ∃ v w, G.Adj v w) (l : ℕ) :
    letI := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
    starPowerCoeff G l = fun p => (l.factorial : ℚ) * ∑ f : G →g (⊤ : SimpleGraph Bool),
      coarseningCoefficient (starWeight (centerSize G f) (Fintype.card V - centerSize G f))
        singletonCenter (l + 1) p := by
  let := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  rw [starPowerCoeff_eq_constraintCoefficient G hG]
  simp_rw [constraintCoefficient_eq_coarseningCoefficient]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
