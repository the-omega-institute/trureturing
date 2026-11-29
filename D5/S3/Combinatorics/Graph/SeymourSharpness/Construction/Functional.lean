/- GID: D5/S3/Combinatorics/Graph/SeymourSharpness/Construction/Functional
   generality: G
   mirror-B: none(waiver:covered-by-seymour-sharpness-family-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rooted distance bounds for balanced functional compositions. -/

module

public import D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Neighborhoods

/-! Omega original.
# A rooted distance bound for balanced functional compositions

The index type is arbitrary. Each nonempty finite fiber carries an asymmetric
relation whose first and exact second neighborhoods have the same cardinality.
Complete cross edges follow a function with no fixed points or two-cycles.
Every globally minimum-outdegree root reaches a Seymour vertex within its
outdegree divided by three, minus its internal outdegree, with natural division
and truncated subtraction. Walks and degrees refer to the actual dependent
composition, including the walk of length zero.

Write n_j for the size of the fiber at the j-th iterate of the root index,
d_j for an internal degree there, and delta for the root's actual degree.
Disjointness of the two internal neighborhoods and the root gives
2 d_j + 1 <= n_j. Balance and the composition degree formulas make badness
at time j equivalent to n_(j+2) < n_(j+1). If every endpoint through time t
is bad, induction gives n_(j+1) + j <= n_1 for j <= t+1. Global minimality
at time t+1 gives delta <= d_(t+1) + n_(t+2). Combining these estimates with
delta = d_0 + n_1 yields 3(t+1+d_0) <= delta. Taking
t = delta/3 - d_0 contradicts natural division, also when subtraction truncates.
Only finite orbit segments are used; neither the index type nor the total
vertex type needs to be finite. The condition on the second iterate already
excludes fixed points, so a separate fixed-point hypothesis is unnecessary.
-/

@[expose] public section

set_option autoImplicit false

namespace Omega.Combinatorics.Graph.SeymourSharpness

universe u v

private theorem neighborhood_capacity {V : Type*} [Finite V]
    (A : V → V → Prop) (hA : ∀ ⦃a b⦄, A a b → ¬ A b a) (a : V) :
    outDegree A a + secondDegree A a + 1 ≤ Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  let P := Finset.univ.filter (A a)
  let Q := Finset.univ.filter (ExactSecond A a)
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro b hb hq
    exact (Finset.mem_filter.mp hq).2.2.1 (Finset.mem_filter.mp hb).2
  have ha : a ∉ P ∪ Q := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, P, Q]
    exact ⟨fun h => hA h h, fun h => h.1 rfl⟩
  have hc := Finset.card_le_card (Finset.subset_univ (insert a (P ∪ Q)))
  rw [Finset.card_insert_of_notMem ha, Finset.card_union_of_disjoint hd] at hc
  simpa [P, Q, outDegree, secondDegree, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.add_assoc] using hc

/-- The functional base is oriented even when its function is not injective. -/
theorem functional_asymm {I : Type u} (σ : I → I)
    (h₂ : ∀ i, σ (σ i) ≠ i) :
    ∀ ⦃i j⦄, j = σ i → ¬ i = σ j := by
  intro i j hij hji
  subst j
  exact h₂ i hji.symm

private theorem functional_second {I : Type u} (σ : I → I)
    (h₂ : ∀ i, σ (σ i) ≠ i) (i j : I) :
    ExactSecond (fun i j => j = σ i) i j ↔ j = σ (σ i) := by
  have h₁ (i : I) : σ i ≠ i := by
    intro h
    apply h₂ i
    rw [h,h]
  constructor
  · rintro ⟨_, _, k, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨h₂ i, h₁ (σ i), σ i, rfl, rfl⟩

/-- Literal degree formulas for a functional composition. -/
theorem functional_degrees {I : Type u} {C : I → Type v}
    [∀ i, Finite (C i)] (σ : I → I)
    (A : (i : I) → C i → C i → Prop)
    (h₂ : ∀ i, σ (σ i) ≠ i)
    (inh : ∀ i, Nonempty (C i)) (i : I) (a : C i) :
    outDegree (composition (fun i j => j = σ i) A) ⟨i,a⟩ =
        outDegree (A i) a + Nat.card (C (σ i)) ∧
    secondDegree (composition (fun i j => j = σ i) A) ⟨i,a⟩ =
        secondDegree (A i) a + Nat.card (C (σ (σ i))) :=
  composition_degrees _ _ (functional_asymm σ h₂) inh i (σ i) (σ (σ i)) a
    (fun _ => Iff.rfl) (functional_second σ h₂ i)

/-- Complete cross edges lift each finite orbit segment to an actual walk. -/
theorem functional_walk_lift {I : Type u} {C : I → Type v}
    (σ : I → I) (A : (i : I) → C i → C i → Prop)
    (inh : ∀ i, Nonempty (C i)) (k : ℕ) (i : I) (a : C i) :
    ∃ b : C ((σ^[k]) i),
      Walk (composition (fun i j => j = σ i) A) k ⟨i,a⟩ ⟨(σ^[k]) i,b⟩ := by
  induction k generalizing i with
  | zero => exact ⟨a, Walk.nil _⟩
  | succ k ih =>
    obtain ⟨b⟩ := inh (σ i)
    obtain ⟨c, hc⟩ := ih (σ i) b
    simpa only [Function.iterate_succ_apply] using
      (show ∃ c : C ((σ^[k]) (σ i)),
        Walk (composition (fun i j => j = σ i) A) (k + 1)
          ⟨i,a⟩ ⟨(σ^[k]) (σ i),c⟩ from ⟨c, Walk.cons (Or.inl rfl) hc⟩)

/-- Every globally minimum root has the root-dependent subtractive radius. -/
theorem functional_minimum_root_bound {I : Type u} {C : I → Type v}
    [∀ i, Finite (C i)] (σ : I → I)
    (A : (i : I) → C i → C i → Prop)
    (h₂ : ∀ i, σ (σ i) ≠ i)
    (inh : ∀ i, Nonempty (C i))
    (hA : ∀ i, ∀ ⦃a b⦄, A i a b → ¬ A i b a)
    (balance : ∀ i a, outDegree (A i) a = secondDegree (A i) a)
    (i : I) (a : C i)
    (hmin : ∀ w, outDegree (composition (fun i j => j = σ i) A) ⟨i,a⟩ ≤
      outDegree (composition (fun i j => j = σ i) A) w) :
    ∃ k w, k ≤ outDegree (composition (fun i j => j = σ i) A) ⟨i,a⟩ / 3 -
        outDegree (A i) a ∧
      Walk (composition (fun i j => j = σ i) A) k ⟨i,a⟩ w ∧
      Good (composition (fun i j => j = σ i) A) w := by
  classical
  let R := composition (fun i j => j = σ i) A
  let δ := outDegree R ⟨i,a⟩
  let d := outDegree (A i) a
  let T := δ / 3 - d
  let n := fun k => Nat.card (C ((σ^[k]) i))
  have hroot : δ = d + n 1 := (functional_degrees σ A h₂ inh i a).1
  by_contra hfail
  have hbad (k : ℕ) (hk : k ≤ T) : n (k + 2) < n (k + 1) := by
    obtain ⟨b, hw⟩ := functional_walk_lift σ A inh k i a
    have hn : ¬ Good R ⟨(σ^[k]) i,b⟩ := by
      intro hg
      exact hfail ⟨k, _, hk, hw, hg⟩
    have hd := functional_degrees σ A h₂ inh ((σ^[k]) i) b
    have hb := balance ((σ^[k]) i) b
    have hiter (k : ℕ) : (σ^[k + 1]) i = σ ((σ^[k]) i) :=
      Function.iterate_succ_apply' σ k i
    change ¬ (_ ≤ _) at hn
    rw [hd.1, hd.2, ← hb] at hn
    change Nat.card (C ((σ^[k + 2]) i)) < Nat.card (C ((σ^[k + 1]) i))
    rw [show k + 2 = (k + 1) + 1 from by omega, hiter (k + 1), hiter k]
    omega
  have hdesc (k : ℕ) (hk : k ≤ T + 1) : n (k + 1) + k ≤ n 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp := ih (by omega)
      have hs := hbad k (by omega)
      change n (k + 2) + (k + 1) ≤ n 1
      omega
  obtain ⟨b⟩ := inh ((σ^[T + 1]) i)
  have hc := neighborhood_capacity (A ((σ^[T + 1]) i)) (hA _) b
  rw [← balance] at hc
  have hm := hmin ⟨(σ^[T + 1]) i,b⟩
  have hd := (functional_degrees σ A h₂ inh ((σ^[T + 1]) i) b).1
  change δ ≤ _ at hm
  rw [hd] at hm
  have hi : σ ((σ^[T + 1]) i) = (σ^[T + 2]) i :=
    (Function.iterate_succ_apply' σ (T + 1) i).symm
  rw [hi] at hm
  change _ + _ + 1 ≤ n (T + 1) at hc
  change δ ≤ _ + n (T + 2) at hm
  have hp := hdesc T (by omega)
  have hq : n (T + 2) + (T + 1) ≤ n 1 := by
    simpa only [Nat.add_assoc] using hdesc (T + 1) (by omega)
  have hobstruction : 3 * (T + 1 + d) ≤ δ := by omega
  dsimp [T] at hobstruction
  omega

end Omega.Combinatorics.Graph.SeymourSharpness
