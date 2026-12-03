/- GID: D5/S3/Combinatorics/Poset/EhrhartZeta/MatrixEhrhartZeta
   generality: G
   mirror-B: none(waiver:explained-by-matrix-duality-blueprint)
   mirror-E: none(waiver:symbolic-finite-preorder-transportation-proof)
   anchors: []
   utility: none
   digest: Multichains of preorder lattice points and their Hall demand vectors. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Fin.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace MatrixEhrhartZeta

variable {E : Type*} [Fintype E] [Preorder E]

/-- The order ideals are taken on the original ground set. -/
def IsIdeal (I : Finset E) : Prop :=
  ∀ ⦃a b : E⦄, a ≤ b → b ∈ I → a ∈ I

/-- The nonnegative lattice points of a dilated preorder polytope. -/
def Point (l : ℕ) (p : E → ℕ) : Prop :=
  ∀ I : Finset E, IsIdeal I → ∑ e ∈ I, p e ≤ l * I.card

/-- The multichains in the coordinatewise order on the lattice points. -/
def Chains (k l : ℕ) :=
  {p : Fin k → E → ℕ // Monotone p ∧ ∀ i, Point l (p i)}

/-- Bounds on sums of increments over all copies of each order ideal. -/
def Increments (k l : ℕ) :=
  {x : Fin k → E → ℕ // ∀ I : Finset E, IsIdeal I →
    ∑ e ∈ I, ∑ i : Fin k, x i e ≤ l * I.card}

section Prefix

omit [Fintype E] [Preorder E]

private def partialSum {k : ℕ} (x : Fin k → E → ℕ) (t : ℕ) (e : E) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < t), x i e

private theorem prefix_step {k : ℕ} (x : Fin k → E → ℕ) (i : Fin k) (e : E) :
    partialSum x (i.val + 1) e = partialSum x i.val e + x i e := by
  classical
  have heq : Finset.univ.filter (fun j : Fin k => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [← Fin.val_inj]
    omega
  unfold partialSum
  rw [heq, Finset.sum_insert]
  · exact Nat.add_comm _ _
  · simp

private theorem prefix_mono {k : ℕ} (x : Fin k → E → ℕ) (e : E) :
    Monotone (fun t => partialSum x t e) := by
  intro s t hst
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hst⟩)
    (fun _ _ _ => Nat.zero_le _)

private theorem prefix_full {k : ℕ} (x : Fin k → E → ℕ) (e : E) :
    partialSum x k e = ∑ i : Fin k, x i e := by
  simp [partialSum, Fin.is_lt]

private def previous {k : ℕ} (p : Fin k → E → ℕ) (i : Fin k) (e : E) : ℕ :=
  if h : 0 < i.val then p ⟨i.val - 1, by omega⟩ e else 0

private def delta {k : ℕ} (p : Fin k → E → ℕ) (i : Fin k) (e : E) : ℕ :=
  p i e - previous p i e

private theorem previous_le {k : ℕ} {p : Fin k → E → ℕ} (hp : Monotone p)
    (i : Fin k) (e : E) : previous p i e ≤ p i e := by
  unfold previous
  split
  · exact hp (show (⟨i.val - 1, by omega⟩ : Fin k) ≤ i from Nat.sub_le ..) e
  · exact Nat.zero_le _

private theorem prefix_delta {k : ℕ} {p : Fin k → E → ℕ} (hp : Monotone p)
    (i : Fin k) (e : E) : partialSum (delta p) (i.val + 1) e = p i e := by
  have helper (t : ℕ) (ht : t < k) : partialSum (delta p) (t + 1) e = p ⟨t, ht⟩ e := by
    induction t with
    | zero =>
      rw [prefix_step (delta p) (⟨0, ht⟩ : Fin k) e]
      simp [delta, previous, partialSum]
    | succ t ih =>
      rw [prefix_step (delta p) (⟨t + 1, ht⟩ : Fin k) e]
      change partialSum (delta p) (t + 1) e + delta p ⟨t + 1, ht⟩ e = _
      rw [ih (by omega)]
      have hprev : previous p ⟨t + 1, ht⟩ e = p ⟨t, by omega⟩ e := by
        simp [previous]
      have hle := previous_le hp (⟨t + 1, ht⟩ : Fin k) e
      rw [hprev] at hle
      rw [delta, hprev, Nat.add_sub_of_le hle]
  exact helper i.val i.isLt

private theorem delta_prefix {k : ℕ} (x : Fin k → E → ℕ) (i : Fin k) (e : E) :
    delta (fun j => partialSum x (j.val + 1)) i e = x i e := by
  have hprev : previous (fun j => partialSum x (j.val + 1)) i e = partialSum x i.val e := by
    unfold previous
    split
    · change partialSum x (i.val - 1 + 1) e = partialSum x i.val e
      rw [show i.val - 1 + 1 = i.val by omega]
    · have hi : i.val = 0 := by omega
      simp [hi, partialSum]
  simp [delta, hprev, prefix_step]

end Prefix

/-- Successive coordinate differences identify chains with arrays of increments.
The inverse sums increments up to each chain index. -/
def chainsEquivIncrements (k l : ℕ) : Chains (E := E) k l ≃ Increments (E := E) k l where
  toFun p := ⟨delta p.val, by
    intro I hI
    cases k with
    | zero => simp
    | succ k =>
      have htop := p.property.2 (Fin.last k) I hI
      simpa only [← prefix_full, ← show (Fin.last k).val + 1 = k + 1 from rfl,
        prefix_delta p.property.1] using htop⟩
  invFun x := ⟨fun i => partialSum x.val (i.val + 1), by
    constructor
    · intro i j hij e
      exact prefix_mono x.val e (Nat.succ_le_succ hij)
    · intro i I hI
      calc
        ∑ e ∈ I, partialSum x.val (i.val + 1) e
          ≤ ∑ e ∈ I, partialSum x.val k e :=
            Finset.sum_le_sum (fun e _ => prefix_mono x.val e i.isLt)
        _ ≤ l * I.card := by simpa only [prefix_full] using x.property I hI⟩
  left_inv p := by
    apply Subtype.ext
    funext i e
    exact prefix_delta p.property.1 i e
  right_inv x := by
    apply Subtype.ext
    funext i e
    exact delta_prefix x.val i e


section Bipartite

variable {L R : Type*}

/-- The left vertices adjacent to a right vertex in the given subset. -/
noncomputable def neighbors [Fintype L] (r : L → R → Prop) (S : Finset R) : Finset L := by
  classical
  exact Finset.univ.filter (fun u => ∃ v ∈ S, r u v)

@[simp] theorem mem_neighbors [Fintype L] (r : L → R → Prop) (S : Finset R) (u : L) :
    u ∈ neighbors r S ↔ ∃ v ∈ S, r u v := by
  classical
  simp [neighbors]

/-- Nonnegative right demands that can be filled by distinct left vertices. -/
def HallDemands [Fintype L] (r : L → R → Prop) :=
  {x : R → ℕ // ∀ S : Finset R, ∑ v ∈ S, x v ≤ (neighbors r S).card}

end Bipartite

/-- The bipartite relation on the two sets of copies of the preorder. -/
def cloneRel {k l : ℕ} (u : Fin l × E) (v : Fin k × E) : Prop :=
  u.2 ≤ v.2

private noncomputable def downClosure {k : ℕ} (S : Finset (Fin k × E)) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ∃ v ∈ S, e ≤ v.2)

private theorem mem_downClosure {k : ℕ} (S : Finset (Fin k × E)) (e : E) :
    e ∈ downClosure S ↔ ∃ v ∈ S, e ≤ v.2 := by
  classical
  simp [downClosure]

private theorem downClosure_isIdeal {k : ℕ} (S : Finset (Fin k × E)) :
    IsIdeal (downClosure S) := by
  intro a b hab hb
  obtain ⟨v, hv, hbv⟩ := (mem_downClosure S b).mp hb
  exact (mem_downClosure S a).mpr ⟨v, hv, hab.trans hbv⟩

private theorem clone_neighbors {k l : ℕ} (S : Finset (Fin k × E)) :
    neighbors (cloneRel (l := l)) S = Finset.univ ×ˢ downClosure S := by
  ext u
  simp [cloneRel, mem_downClosure]

omit [Fintype E] [Preorder E] in
private theorem sum_clone_product {k : ℕ} (x : Fin k → E → ℕ) (I : Finset E) :
    ∑ v ∈ (Finset.univ : Finset (Fin k)) ×ˢ I, x v.1 v.2 =
      ∑ e ∈ I, ∑ i : Fin k, x i e := by
  rw [Finset.sum_product]
  exact Finset.sum_comm

/-- The ideal inequalities are equivalent to all Hall inequalities on the cloned relation. -/
def incrementsEquivHallDemands (k l : ℕ) :
    Increments (E := E) k l ≃ HallDemands (cloneRel (E := E) (k := k) (l := l)) where
  toFun x := ⟨fun v => x.val v.1 v.2, by
    intro S
    classical
    have hS : S ⊆ Finset.univ ×ˢ downClosure S := by
      intro v hv
      exact Finset.mem_product.mpr
        ⟨Finset.mem_univ _, (mem_downClosure S v.2).mpr ⟨v, hv, le_rfl⟩⟩
    calc
      ∑ v ∈ S, x.val v.1 v.2
        ≤ ∑ v ∈ Finset.univ ×ˢ downClosure S, x.val v.1 v.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => Nat.zero_le _)
      _ = ∑ e ∈ downClosure S, ∑ i : Fin k, x.val i e := sum_clone_product _ _
      _ ≤ l * (downClosure S).card := x.property _ (downClosure_isIdeal S)
      _ = (neighbors (cloneRel (l := l)) S).card := by
        rw [clone_neighbors, Finset.card_product]
        simp⟩
  invFun x := ⟨fun i e => x.val (i, e), by
    intro I hI
    have hN : neighbors (cloneRel (k := k) (l := l)) (Finset.univ ×ˢ I) ⊆ Finset.univ ×ˢ I := by
      intro u hu
      obtain ⟨v, hv, huv⟩ := (mem_neighbors ..).mp hu
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hI huv (Finset.mem_product.mp hv).2⟩
    rw [← sum_clone_product]
    calc
      _ ≤ (neighbors (cloneRel (k := k) (l := l)) (Finset.univ ×ˢ I)).card := x.property _
      _ ≤ (Finset.univ ×ˢ I : Finset (Fin l × E)).card := Finset.card_le_card hN
      _ = l * I.card := by simp [Finset.card_product]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The count of multichains equals the count of demands on the cloned relation. -/
theorem card_chains_eq_card_hallDemands (k l : ℕ) :
    Nat.card (Chains (E := E) k l) =
      Nat.card (HallDemands (cloneRel (E := E) (k := k) (l := l))) :=
  Nat.card_congr ((chainsEquivIncrements k l).trans (incrementsEquivHallDemands k l))



section Matching

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The labeled unit copies of a vector of right demands. -/
abbrev DemandCopy (x : R → ℕ) := Σ v : R, Fin (x v)

omit [Fintype R] in
private theorem card_demandCopies_over (x : R → ℕ) (S : Finset R) :
    Fintype.card (Σ v : S, Fin (x v)) = ∑ v ∈ S, x v := by
  rw [Fintype.card_sigma, Finset.univ_eq_attach]
  simp only [Fintype.card_fin, Finset.sum_attach]

/-- Hall bounds for the coordinates are equivalent to a matching of all labeled demands. -/
theorem hallDemands_iff_match (r : L → R → Prop) (x : R → ℕ) :
    (∀ S : Finset R, ∑ v ∈ S, x v ≤ (neighbors r S).card) ↔
      ∃ f : DemandCopy x → L, Function.Injective f ∧ ∀ v, r (f v) v.1 := by
  classical
  constructor
  · intro h
    apply (Fintype.all_card_le_filter_rel_iff_exists_injective
      (fun (v : DemandCopy x) u => r u v.1)).mp
    intro A
    let S : Finset R := A.image Sigma.fst
    have hS : ({u | ∃ v ∈ A, r u v.1} : Finset L) = neighbors r S := by
      ext u
      simp [S]
    let g (v : A) : Σ w : S, Fin (x w) :=
      ⟨⟨v.val.1, Finset.mem_image_of_mem Sigma.fst v.property⟩, v.val.2⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun v : Σ w : S, Fin (x w) => (⟨v.1.val, v.2⟩ : DemandCopy x)) hab
    rw [hS]
    have hc := Fintype.card_le_of_injective g hg
    rw [Fintype.card_coe, card_demandCopies_over] at hc
    exact hc.trans (h S)
  · rintro ⟨f, hf, hrel⟩ S
    let g (v : Σ w : S, Fin (x w)) : neighbors r S :=
      ⟨f ⟨v.1.val, v.2⟩, (mem_neighbors ..).mpr ⟨v.1.val, v.1.property, hrel _⟩⟩
    have hg : Function.Injective g := by
      intro a b hab
      have hh := hf (congrArg Subtype.val hab)
      obtain ⟨⟨a, ha⟩, i⟩ := a
      obtain ⟨⟨b, hb⟩, j⟩ := b
      change (⟨a, i⟩ : DemandCopy x) = ⟨b, j⟩ at hh
      have hab' : a = b := congrArg Sigma.fst hh
      subst b
      have hij : i = j := by simpa using hh
      subst j
      rfl
    have hc := Fintype.card_le_of_injective g hg
    rwa [card_demandCopies_over, Fintype.card_coe] at hc

/-- Each coordinate is bounded by the size of the supply side. -/
instance finiteHallDemands (r : L → R → Prop) : Finite (HallDemands r) := by
  classical
  refine Finite.of_injective (fun (x : HallDemands r) (v : R) =>
    (⟨x.val v, Nat.lt_succ_of_le ?_⟩ : Fin (Fintype.card L + 1))) ?_
  · have h := x.property {v}
    rw [Finset.sum_singleton] at h
    exact h.trans (Finset.card_le_univ _)
  · intro x y h
    exact Subtype.ext (funext fun v => congrArg (fun f => (f v).val) h)

end Matching



section Perturbation

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The integer margins obtained by adding (1 / |R|) per right vertex and rescaling. -/
def perturbedDemand (x : R → ℕ) (v : R) : ℕ :=
  Fintype.card R * x v + 1

/-- The perturbation converts strict Hall bounds into ordinary Hall bounds on unit copies. -/
theorem strictHall_iff_perturbedMatch (r : L → R → Prop) (x : R → ℕ) :
    (∀ S : Finset R, S.Nonempty → ∑ v ∈ S, x v < (neighbors r S).card) ↔
      ∃ f : DemandCopy (perturbedDemand x) → Fin (Fintype.card R) × L,
        Function.Injective f ∧ ∀ v, r (f v).2 v.1 := by
  classical
  let n := Fintype.card R
  let extendedRel (u : Fin n × L) (v : R) := r u.2 v
  change _ ↔ ∃ f : DemandCopy (perturbedDemand x) → Fin n × L,
    Function.Injective f ∧ ∀ v, extendedRel (f v) v.1
  rw [← hallDemands_iff_match]
  have hN (S : Finset R) :
      (neighbors extendedRel S).card = n * (neighbors r S).card := by
    have h : neighbors extendedRel S = Finset.univ ×ˢ neighbors r S := by
      ext u
      simp [extendedRel]
    simp [h, Finset.card_product]
  have hsum (S : Finset R) :
      ∑ v ∈ S, perturbedDemand x v = n * (∑ v ∈ S, x v) + S.card := by
    simp [perturbedDemand, n, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [hN, hsum]
  constructor
  · intro h S
    by_cases hS : S.Nonempty
    · calc
        n * (∑ v ∈ S, x v) + S.card ≤ n * (∑ v ∈ S, x v) + n :=
          Nat.add_le_add_left (Finset.card_le_univ S) _
        _ = n * ((∑ v ∈ S, x v) + 1) := by rw [Nat.mul_succ]
        _ ≤ n * (neighbors r S).card := Nat.mul_le_mul_left n (h S hS)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  · intro h S hS
    by_contra! hbad
    have hmul := Nat.mul_le_mul_left n hbad
    have hcard := Finset.card_pos.mpr hS
    have hperturbed := h S
    omega

end Perturbation



section UniversalVertices

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The extra vertex on each side is adjacent to the entire opposite side. -/
def withUniversalVertices (r : L → R → Prop) : Option L → Option R → Prop
  | some u, some v => r u v
  | _, _ => True

/-- These are the right degree-minus-one vectors specified by strict Hall bounds. -/
def StrictHallDemands (r : L → R → Prop) :=
  {x : R → ℕ // (∑ v, x v) + 1 = Fintype.card L ∧
    ∀ S : Finset R, S.Nonempty → ∑ v ∈ S, x v < (neighbors r S).card}

omit [Fintype R] in
private theorem universal_neighbors_of_notMem (r : L → R → Prop)
    {S : Finset (Option R)} (h : none ∉ S) (hne : S.Nonempty) :
    neighbors (withUniversalVertices r) S = (neighbors r S.eraseNone).insertNone := by
  ext u
  cases u with
  | none => simp [withUniversalVertices, Finset.Nonempty] at hne ⊢; exact hne
  | some u =>
    simp only [mem_neighbors, Finset.some_mem_insertNone]
    constructor
    · rintro ⟨(_ | v), hv, huv⟩
      · exact (h hv).elim
      · exact ⟨v, Finset.mem_eraseNone.mpr hv, huv⟩
    · rintro ⟨v, hv, huv⟩
      exact ⟨some v, Finset.mem_eraseNone.mp hv, huv⟩

omit [Fintype R] in
private theorem sum_eraseNone_of_notMem (x : Option R → ℕ)
    {S : Finset (Option R)} (h : none ∉ S) :
    ∑ v ∈ S.eraseNone, x (some v) = ∑ v ∈ S, x v := by
  classical
  have heq := Finset.map_some_eraseNone S
  rw [Finset.erase_eq_of_notMem h] at heq
  conv_rhs => rw [← heq, Finset.sum_map]
  rfl

/-- Adding one universal vertex on each side converts Hall bounds into strict Hall bounds
of fixed total. The right universal coordinate receives all remaining supply. -/
def hallDemandsEquivStrict (r : L → R → Prop) :
    HallDemands r ≃ StrictHallDemands (withUniversalVertices r) where
  toFun x := ⟨fun v => v.elim (Fintype.card L - ∑ w, x.val w) x.val, by
    classical
    let extX (v : Option R) := v.elim (Fintype.card L - ∑ w, x.val w) x.val
    have htotal : (∑ v, extX v) = Fintype.card L := by
      have h := (x.property Finset.univ).trans (Finset.card_le_univ _)
      rw [univ_option, Finset.sum_insertNone]
      exact Nat.sub_add_cancel h
    change (_ + 1 = Fintype.card (Option L)) ∧
      ∀ S : Finset (Option R), S.Nonempty → ∑ v ∈ S, extX v <
        (neighbors (withUniversalVertices r) S).card
    refine ⟨by rw [htotal, Fintype.card_option], ?_⟩
    intro S hS
    by_cases h : none ∈ S
    · have hN : neighbors (withUniversalVertices r) S = Finset.univ := by
        ext u
        exact ⟨fun _ => Finset.mem_univ _, fun _ =>
          (mem_neighbors ..).mpr ⟨none, h, by cases u <;> trivial⟩⟩
      rw [hN, Finset.card_univ, Fintype.card_option, ← htotal]
      exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp))
    · rw [universal_neighbors_of_notMem r h hS, Finset.card_insertNone,
        ← sum_eraseNone_of_notMem extX h]
      exact Nat.lt_succ_of_le (x.property S.eraseNone)⟩
  invFun x := ⟨fun v => x.val (some v), by
    classical
    intro S
    by_cases hS : S.Nonempty
    · let S' := S.map Function.Embedding.some
      have hnone : none ∉ S' := by simp [S']
      have hS' : S'.Nonempty := hS.map
      have h := x.property.2 S' hS'
      rw [universal_neighbors_of_notMem r hnone hS', Finset.card_insertNone] at h
      simpa [S', Finset.sum_map, Nat.lt_succ_iff] using h
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]⟩
  left_inv _ := rfl
  right_inv x := by
    classical
    apply Subtype.ext
    funext v
    cases v with
    | some v => rfl
    | none =>
      change Fintype.card L - (∑ w, x.val (some w)) = x.val none
      let z : Option R → ℕ := x.val
      have h : (∑ v, z v) + 1 = Fintype.card (Option L) := x.property.1
      change Fintype.card L - (∑ w, z (some w)) = z none
      rw [univ_option, Finset.sum_insertNone, Fintype.card_option] at h
      omega

end UniversalVertices

/-- The published multichain count is the number of strict Hall vectors on the graph
with left copies indexed by the dilation and right copies indexed by the chain length. -/
theorem card_chains_eq_card_strictHallDemands (k l : ℕ) :
    Nat.card (Chains (E := E) k l) =
      Nat.card (StrictHallDemands
        (withUniversalVertices (cloneRel (E := E) (k := k) (l := l)))) :=
  (card_chains_eq_card_hallDemands k l).trans (Nat.card_congr (hallDemandsEquivStrict _))



/-- Reversing the preorder and switching the two parameters transposes the relation. -/
theorem card_dualChains_eq_card_transposeStrictHallDemands (k l : ℕ) :
    Nat.card (Chains (E := Eᵒᵈ) l k) =
      Nat.card (StrictHallDemands
        (fun v u => withUniversalVertices (cloneRel (E := E) (k := k) (l := l)) u v)) := by
  convert card_chains_eq_card_strictHallDemands (E := Eᵒᵈ) l k using 2
  apply congrArg (fun (r : Option (Fin k × E) → Option (Fin l × E) → Prop) =>
    StrictHallDemands r)
  funext v u
  cases v <;> cases u <;> rfl

/-- Under the fixed total, the perturbed demand matching fills every unit of supply. -/
theorem strictHall_exists_balancedMatching {L R : Type*} [Fintype L] [Fintype R]
    (r : L → R → Prop) (x : StrictHallDemands r) :
    ∃ f : DemandCopy (perturbedDemand x.val) ≃ Fin (Fintype.card R) × L,
      ∀ v, r (f v).2 v.1 := by
  obtain ⟨f, hf, hrel⟩ := (strictHall_iff_perturbedMatch r x.val).mp x.property.2
  let d : R → ℕ := x.val
  have htotal : (∑ v, d v) + 1 = Fintype.card L := x.property.1
  have hcard : Fintype.card (DemandCopy (perturbedDemand x.val)) =
      Fintype.card (Fin (Fintype.card R) × L) := by
    change Fintype.card (DemandCopy (perturbedDemand d)) = _
    rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    calc
      _ = ∑ i, perturbedDemand d i := Finset.sum_congr rfl (fun i _ => Fintype.card_fin _)
      _ = _ := by
        simp only [perturbedDemand, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one, ← Nat.mul_succ]
        exact congrArg (Fintype.card R * ·) htotal
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩), hrel⟩



/-- Count the matches on each edge to obtain an integer transportation matrix. -/
theorem strictHall_exists_perturbedTransport {L R : Type*} [Fintype L] [Fintype R]
    (r : L → R → Prop) (x : StrictHallDemands r) :
    ∃ flow : L → R → ℕ,
      (∀ u, ∑ v, flow u v = Fintype.card R) ∧
      (∀ v, ∑ u, flow u v = perturbedDemand x.val v) ∧
      (∀ u v, 0 < flow u v → r u v) := by
  classical
  obtain ⟨matching, hmatch⟩ := strictHall_exists_balancedMatching r x
  let d := perturbedDemand x.val
  let flow (u : L) (v : R) :=
    (Finset.univ.filter (fun j : Fin (d v) => (matching ⟨v, j⟩).2 = u)).card
  refine ⟨flow, ?_, ?_, ?_⟩
  · intro u
    let toSupply : (Σ v : R, {j : Fin (d v) // (matching ⟨v, j⟩).2 = u}) →
        Fin (Fintype.card R) := fun z => (matching ⟨z.1, z.2.val⟩).1
    have hbij : Function.Bijective toSupply := by
      constructor
      · rintro ⟨v, j⟩ ⟨w, i⟩ h
        have hin : (⟨v, j.val⟩ : DemandCopy d) = ⟨w, i.val⟩ :=
          matching.injective (Prod.ext h (j.property.trans i.property.symm))
        have heq : v = w := congrArg Sigma.fst hin
        subst w
        have hej : j.val = i.val := by simpa using hin
        rw [show j = i from Subtype.ext hej]
      · intro i
        let q := matching.symm (i, u)
        have hq : matching q = (i, u) := matching.apply_symm_apply _
        exact ⟨⟨q.1, ⟨q.2, congrArg Prod.snd hq⟩⟩, congrArg Prod.fst hq⟩
    have hc := Fintype.card_congr (Equiv.ofBijective toSupply hbij)
    rw [Fintype.card_sigma, Fintype.card_fin] at hc
    calc
      ∑ v, flow u v =
          ∑ v, Fintype.card {j : Fin (d v) // (matching ⟨v, j⟩).2 = u} :=
        Finset.sum_congr rfl (fun v _ => (Fintype.card_subtype _).symm)
      _ = Fintype.card R := hc
  · intro v
    let supply (j : Fin (d v)) := (matching ⟨v, j⟩).2
    have hm : (↑(Finset.univ : Finset (Fin (d v))) : Set (Fin (d v))).MapsTo
        supply (Finset.univ : Finset L) := fun _ _ => Finset.mem_univ _
    have hs := (Finset.card_eq_sum_card_fiberwise hm).symm
    simpa only [flow, supply, Finset.card_univ, Fintype.card_fin] using hs
  · intro u v hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have heq := (Finset.mem_filter.mp hj).2
    exact heq ▸ hmatch ⟨v, j⟩


end MatrixEhrhartZeta
