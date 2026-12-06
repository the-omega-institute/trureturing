/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/WeightedConvolution
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: none
   digest: A two-weight recurrence counts finite multiplicity configurations by their total edges and vertices. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.WeightedBijection
import Mathlib.Algebra.BigOperators.Fin

namespace AndresRezan
open scoped BigOperators

namespace WeightedConvolution

def edgeSum (weights : List (ℕ × ℕ)) (m : Fin weights.length → ℕ) : ℕ :=
  ∑ i, m i * (weights.get i).1

def vertexSum (weights : List (ℕ × ℕ)) (m : Fin weights.length → ℕ) : ℕ :=
  ∑ i, m i * (weights.get i).2

def Configurations (weights : List (ℕ × ℕ)) (e v : ℕ) :=
  {m : Fin weights.length → ℕ // edgeSum weights m = e ∧ vertexSum weights m = v}

theorem multiplicity_le_edges {weights : List (ℕ × ℕ)} {e : ℕ}
    (hp : ∀ w ∈ weights, 0 < w.1) {m : Fin weights.length → ℕ} (he : edgeSum weights m = e)
    (i : Fin weights.length) : m i ≤ e := by
  have h : m i * (weights.get i).1 ≤ e := by
    rw [← he]
    exact Finset.single_le_sum (f := fun i ↦ m i * (weights.get i).1)
      (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hpos := hp _ (List.get_mem weights i)
  calc
    m i = m i * 1 := (Nat.mul_one _).symm
    _ ≤ m i * (weights.get i).1 := Nat.mul_le_mul_left _ hpos
    _ ≤ e := h

theorem finite_configurations {weights : List (ℕ × ℕ)} (hp : ∀ w ∈ weights, 0 < w.1)
    (e v : ℕ) : Finite (Configurations weights e v) := by
  let f (x : Configurations weights e v) (i : Fin weights.length) : Fin (e + 1) :=
    ⟨x.val i, Nat.lt_succ_of_le (multiplicity_le_edges hp x.property.1 i)⟩
  apply Finite.of_injective f
  intro a b h
  exact Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))

def coefficient : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], e, v => if e = 0 ∧ v = 0 then 1 else 0
  | w :: ws, e, v => ∑ k ∈ Finset.range (e + 1),
      if k * w.1 ≤ e ∧ k * w.2 ≤ v
      then coefficient ws (e - k * w.1) (v - k * w.2)
      else 0

private theorem edgeSum_cons (w : ℕ × ℕ) (ws : List (ℕ × ℕ))
    (m : Fin (w :: ws).length → ℕ) :
    edgeSum (w :: ws) m = m 0 * w.1 + edgeSum ws (Fin.tail m) := by
  simp [edgeSum, Fin.sum_univ_succ, Fin.tail]

private theorem vertexSum_cons (w : ℕ × ℕ) (ws : List (ℕ × ℕ))
    (m : Fin (w :: ws).length → ℕ) :
    vertexSum (w :: ws) m = m 0 * w.2 + vertexSum ws (Fin.tail m) := by
  simp [vertexSum, Fin.sum_univ_succ, Fin.tail]

private theorem sigmaSubtypeExt {I A : Type} {p : I → A → Prop}
    {a b : Σ i, Subtype (p i)} (hi : a.1 = b.1) (ha : a.2.val = b.2.val) : a = b := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext ha)

private theorem sigmaNestedSubtypeExt {I A : Type} {p : I → A → Prop}
    {q : ∀ i, Subtype (p i) → Prop}
    {a b : Σ i, Subtype (q i)} (hi : a.1 = b.1) (ha : a.2.val.val = b.2.val.val) :
    a = b := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext ha))

private def firstCoordinateEquiv (w : ℕ × ℕ) (ws : List (ℕ × ℕ))
    (hp : ∀ x ∈ w :: ws, 0 < x.1) (e v : ℕ) :
    Configurations (w :: ws) e v ≃
      Σ k : Fin (e + 1), {_a : Configurations ws (e - k.val * w.1) (v - k.val * w.2) //
        k.val * w.1 ≤ e ∧ k.val * w.2 ≤ v} where
  toFun x := by
    have he := x.property.1
    have hv := x.property.2
    rw [edgeSum_cons] at he
    rw [vertexSum_cons] at hv
    refine ⟨⟨x.val 0, Nat.lt_succ_of_le (multiplicity_le_edges hp x.property.1 0)⟩,
      ⟨⟨Fin.tail x.val, ?_, ?_⟩, ?_⟩⟩
    · exact Nat.eq_sub_of_add_eq (by simpa only [Nat.add_comm] using he)
    · exact Nat.eq_sub_of_add_eq (by simpa only [Nat.add_comm] using hv)
    · change x.val 0 * w.1 ≤ e ∧ x.val 0 * w.2 ≤ v
      exact ⟨by omega, by omega⟩
  invFun x := by
    refine ⟨Fin.cons x.1.val x.2.val.val, ?_, ?_⟩
    · rw [edgeSum_cons, Fin.cons_zero, Fin.tail_cons, x.2.val.property.1]
      exact Nat.add_sub_of_le x.2.property.1
    · rw [vertexSum_cons, Fin.cons_zero, Fin.tail_cons, x.2.val.property.2]
      exact Nat.add_sub_of_le x.2.property.2
  left_inv x := Subtype.ext (Fin.cons_self_tail x.val)
  right_inv := by
    rintro ⟨k, a⟩
    apply sigmaNestedSubtypeExt
    · apply Fin.ext
      change (Fin.cons (n := ws.length) (α := fun _ ↦ ℕ) k.val a.val.val) 0 = k.val
      simp
    · change Fin.tail (Fin.cons (n := ws.length) (α := fun _ ↦ ℕ) k.val a.val.val) = a.val.val
      simp

theorem coefficient_eq_card (weights : List (ℕ × ℕ)) (hp : ∀ w ∈ weights, 0 < w.1)
    (e v : ℕ) : coefficient weights e v = Nat.card (Configurations weights e v) := by
  classical
  induction weights generalizing e v with
  | nil =>
    by_cases h : e = 0 ∧ v = 0
    · rcases h with ⟨rfl, rfl⟩
      let : Unique (Configurations [] 0 0) :=
        ⟨⟨⟨Fin.elim0, by simp [edgeSum, vertexSum]⟩⟩,
          fun x ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
      simp [coefficient]
    · have hempty : IsEmpty (Configurations [] e v) :=
        ⟨fun x ↦ h ⟨by simpa [edgeSum] using x.property.1.symm,
          by simpa [vertexSum] using x.property.2.symm⟩⟩
      rw [coefficient, ite_eq_right h, Nat.card_eq_zero.mpr (.inl hempty)]
  | cons w ws ih =>
    have hp' : ∀ x ∈ ws, 0 < x.1 := fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)
    rw [Nat.card_congr (firstCoordinateEquiv w ws hp e v)]
    have (k : Fin (e + 1)) : Finite (Configurations ws (e - k.val * w.1) (v - k.val * w.2)) :=
      finite_configurations hp' _ _
    rw [Nat.card_sigma, coefficient, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    split
    next h =>
      rw [ih hp']
      exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ ↦ h)).symm
    next h =>
      let : IsEmpty {_a : Configurations ws (e - k.val * w.1) (v - k.val * w.2) //
          k.val * w.1 ≤ e ∧ k.val * w.2 ≤ v} := ⟨fun a ↦ h a.property⟩
      exact (Nat.card_eq_zero.mpr (.inl inferInstance)).symm

def cumulative (weights : List (ℕ × ℕ)) (e n : ℕ) : ℕ :=
  ∑ v ∈ Finset.range (n + 1), coefficient weights e v

theorem cumulative_eq_card (weights : List (ℕ × ℕ)) (hp : ∀ w ∈ weights, 0 < w.1)
    (e n : ℕ) :
    cumulative weights e n =
      Nat.card {m : Fin weights.length → ℕ // edgeSum weights m = e ∧ vertexSum weights m ≤ n} := by
  classical
  let f : {m : Fin weights.length → ℕ // edgeSum weights m = e ∧ vertexSum weights m ≤ n} ≃
      Σ v : Fin (n + 1), Configurations weights e v :=
    ⟨fun x ↦ ⟨⟨vertexSum weights x.val, Nat.lt_succ_of_le x.property.2⟩,
      ⟨x.val, x.property.1, rfl⟩⟩,
      fun x ↦ ⟨x.2.val, x.2.property.1, x.2.property.2.symm ▸ Nat.le_of_lt_succ x.1.isLt⟩,
      fun _ ↦ rfl, by
        intro x
        apply sigmaSubtypeExt
        · exact Fin.ext x.2.property.2
        · rfl⟩
  rw [Nat.card_congr f]
  have (v : Fin (n + 1)) : Finite (Configurations weights e v) := finite_configurations hp _ _
  rw [Nat.card_sigma, cumulative, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun v _ ↦ coefficient_eq_card weights hp e v


end WeightedConvolution
end AndresRezan
