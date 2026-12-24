/- GID: D5/S3/Combinatorics/SetFamily/SequentialRestriction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SetFamily/SequentialRestriction
   mirror-E: none(waiver:general-structural-theorem)
   anchors: []
   utility: none
   digest: Sequential merging preserves all inputs over gamma-acyclic scopes. -/

/- Source: Atserias--Kolaitis, ICDT 2026, Section 6, DOI 10.4230/LIPIcs.ICDT.2026.16.
   The abstract restriction-system conclusion extends the annotated-relation setting;
   no originality or general weighted-relation realization is asserted. -/

module

public import D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover
import all D5.S3.Combinatorics.SetFamily.WeakGammaCycleCover

/-! Finite sequential preservation for arbitrary scope-indexed types.
The whole next overlap is proved compatible before invoking the conditional merge law.
Only prefixes preceding a merge need connected intersection graphs. -/

public section

namespace D5.S3.Combinatorics.SetFamily.SequentialRestriction

open Set WeakGammaCycleCover

universe u v

/-- A coherent restriction system with a total binary operation preserving compatible inputs.
No separation, terminal empty-scope fiber, or algebraic law for merging is imposed. -/
structure RestrictionSystem (V : Type u) where
  Data : Set V → Type v
  restrict : {A B : Set V} → A ⊆ B → Data B → Data A
  restrict_id : ∀ (A : Set V) (x : Data A), restrict (Subset.refl A) x = x
  restrict_comp : ∀ {A B C : Set V} (hAB : A ⊆ B) (hBC : B ⊆ C) (x : Data C),
    restrict hAB (restrict hBC x) = restrict (hAB.trans hBC) x
  merge : ∀ A B : Set V, Data A → Data B → Data (A ∪ B)
  merge_law : ∀ (A B : Set V) (x : Data A) (y : Data B),
    restrict inter_subset_left x = restrict inter_subset_right y →
      restrict subset_union_left (merge A B x y) = x ∧
      restrict subset_union_right (merge A B x y) = y

variable {V : Type u}

/-- The union of the first `j` scopes. The positive base is definitionally `X 0`. -/
@[expose] def prefixUnion (X : ℕ → Set V) : ℕ → Set V
  | 0 => ∅
  | 1 => X 0
  | j + 2 => prefixUnion X (j + 1) ∪ X (j + 1)

private theorem mem_prefixUnion (X : ℕ → Set V) (j : ℕ) (x : V) :
    x ∈ prefixUnion X j ↔ ∃ i < j, x ∈ X i := by
  induction j using Nat.twoStepInduction with
  | zero => simp [prefixUnion]
  | one => simp [prefixUnion]
  | more j _ ih =>
    rw [prefixUnion, mem_union, ih]
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, by omega, hx⟩
      · exact ⟨j + 1, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases h : i < j + 1
      · exact Or.inl ⟨i, h, hx⟩
      · have : i = j + 1 := by omega
        exact Or.inr (this ▸ hx)

/-- The inclusion of an earlier scope into its prefix union. -/
theorem scope_in_prefix (X : ℕ → Set V) {i j : ℕ} (hij : i < j) :
    X i ⊆ prefixUnion X j := fun x hx => (mem_prefixUnion X j x).mpr ⟨i, hij, hx⟩

/-- Evaluate the first `j` supplied states, with no state chosen outside the finite sequence. -/
@[expose] def evaluate (R : RestrictionSystem.{u, v} V) {n : ℕ} (X : ℕ → Set V)
    (r : ∀ i, i < n → R.Data (X i)) :
    (j : ℕ) → 1 ≤ j → j ≤ n → R.Data (prefixUnion X j)
  | 0, hj, _ => False.elim (by omega)
  | 1, _, hjn => r 0 (by omega)
  | j + 2, _, hjn => R.merge (prefixUnion X (j + 1)) (X (j + 1))
      (evaluate R X r (j + 1) (by omega) (by omega)) (r (j + 1) (by omega))

private noncomputable def prefixScopes (X : ℕ → Set V) (j : ℕ) : Finset (Set V) :=
  (Finset.range j).image X

private theorem mem_prefixScopes (X : ℕ → Set V) (j : ℕ) (A : Set V) :
    A ∈ prefixScopes X j ↔ ∃ i < j, X i = A := by
  classical
  simp [prefixScopes]

private theorem sUnion_prefixScopes (X : ℕ → Set V) (j : ℕ) :
    ⋃₀ (↑(prefixScopes X j) : Set (Set V)) = prefixUnion X j := by
  ext x
  simp only [mem_sUnion, Finset.mem_coe, mem_prefixScopes, mem_prefixUnion]
  constructor
  · rintro ⟨A, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨X i, ⟨i, hi, rfl⟩, hx⟩

private theorem prefix_connected (X : ℕ → Set V) (j : ℕ) (hj : 1 ≤ j)
    (hattach : ∀ t, 1 ≤ t → t < j → (X t ∩ prefixUnion X t).Nonempty) :
    (intersectionGraph (prefixScopes X j)).Connected := by
  classical
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst j
      apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
      refine ⟨⟨X 0, (mem_prefixScopes X 1 _).mpr ⟨0, by omega, rfl⟩⟩, ?_⟩
      intro B
      obtain ⟨i, hi, heq⟩ := (mem_prefixScopes X 1 B.1).mp B.2
      have hi0 : i = 0 := by omega
      have hB : (⟨X 0, (mem_prefixScopes X 1 _).mpr ⟨0, by omega, rfl⟩⟩ :
          prefixScopes X 1) = B := Subtype.ext (by simpa [hi0] using heq)
      rw [hB]
    have hjpos : 1 ≤ j := by omega
    have conn := ih hjpos (fun t ht htj => hattach t ht (by omega))
    obtain ⟨x, hxj, hxu⟩ := hattach j hjpos (by omega)
    obtain ⟨k, hkj, hxk⟩ := (mem_prefixUnion X j x).mp hxu
    let emb : intersectionGraph (prefixScopes X j) →g
        intersectionGraph (prefixScopes X (j + 1)) := {
      toFun := fun A => ⟨A.1, by
        obtain ⟨i, hi, heq⟩ := (mem_prefixScopes X j A.1).mp A.2
        exact (mem_prefixScopes X (j + 1) A.1).mpr ⟨i, by omega, heq⟩⟩
      map_rel' := fun h => h }
    let K : prefixScopes X j := ⟨X k, (mem_prefixScopes X j _).mpr ⟨k, hkj, rfl⟩⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨emb K, ?_⟩
    intro B
    obtain ⟨i, hi, heq⟩ := (mem_prefixScopes X (j + 1) B.1).mp B.2
    by_cases hij : i < j
    · let A : prefixScopes X j := ⟨X i, (mem_prefixScopes X j _).mpr ⟨i, hij, rfl⟩⟩
      have hB : emb A = B := Subtype.ext heq
      rw [← hB]
      exact (conn K A).map emb
    · have hi' : i = j := by omega
      have heq' : X j = B.1 := by simpa [hi'] using heq
      by_cases hKB : (emb K).1 = B.1
      · have : emb K = B := Subtype.ext hKB
        rw [this]
      · exact (show (intersectionGraph (prefixScopes X (j + 1))).Adj (emb K) B from
          ⟨hKB, x, hxk, heq' ▸ hxj⟩).reachable

/-- Every positive prefix preserves every input occurrence, and its entire overlap with
its next operand is compatible. Attachments are needed only before the final operand. -/
theorem sequential_preservation (R : RestrictionSystem.{u, v} V)
    (H : Set (Set V)) (hgamma : ¬ WeakGammaCycle H)
    (n : ℕ) (X : ℕ → Set V)
    (r : ∀ i, i < n → R.Data (X i))
    (hX : ∀ i < n, X i ∈ H)
    (hpair : ∀ (i : ℕ) (hi : i < n) (k : ℕ) (hk : k < n), i < k →
      R.restrict inter_subset_left (r i hi) = R.restrict inter_subset_right (r k hk))
    (hattach : ∀ t, 1 ≤ t → t + 1 < n → (X t ∩ prefixUnion X t).Nonempty) :
    (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (i : ℕ) (hij : i < j),
      R.restrict (scope_in_prefix X hij) (evaluate R X r j hj hjn) =
        r i (lt_of_lt_of_le hij hjn)) ∧
    (∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j < n),
      R.restrict inter_subset_left (evaluate R X r j hj hjn.le) =
        R.restrict inter_subset_right (r j hjn)) := by
  classical
  have cover := (no_weakGammaCycle_iff_finiteConnectedCover H).mp hgamma
  have overlap (j : ℕ) (hj : 1 ≤ j) (hjn : j < n)
      (hp : ∀ (i : ℕ) (hij : i < j),
        R.restrict (scope_in_prefix X hij) (evaluate R X r j hj hjn.le) =
          r i (lt_trans hij hjn)) :
      R.restrict inter_subset_left (evaluate R X r j hj hjn.le) =
        R.restrict inter_subset_right (r j hjn) := by
    have conn := prefix_connected X j hj (fun t ht htj => hattach t ht (by omega))
    have hSH : ∀ A ∈ prefixScopes X j, A ∈ H := by
      intro A hA
      obtain ⟨i, hi, rfl⟩ := (mem_prefixScopes X j A).mp hA
      exact hX i (by omega)
    have hne : (prefixScopes X j).Nonempty :=
      ⟨X 0, (mem_prefixScopes X j _).mpr ⟨0, by omega, rfl⟩⟩
    obtain ⟨B, hB, hsub⟩ := cover _ hSH hne conn (X j) (hX j hjn)
    obtain ⟨k, hkj, rfl⟩ := (mem_prefixScopes X j B).mp hB
    rw [sUnion_prefixScopes] at hsub
    let Y := prefixUnion X j ∩ X j
    have hYk : Y ⊆ X k := fun _ hx => hsub ⟨hx.2, hx.1⟩
    have hYZ : Y ⊆ X k ∩ X j := fun _ hx => ⟨hYk hx, hx.2⟩
    calc
      R.restrict inter_subset_left (evaluate R X r j hj hjn.le) =
          R.restrict hYk (R.restrict (scope_in_prefix X hkj)
            (evaluate R X r j hj hjn.le)) := (R.restrict_comp _ _ _).symm
      _ = R.restrict hYk (r k (lt_trans hkj hjn)) := congrArg _ (hp k hkj)
      _ = R.restrict hYZ (R.restrict inter_subset_left (r k (lt_trans hkj hjn))) :=
        (R.restrict_comp _ _ _).symm
      _ = R.restrict hYZ (R.restrict inter_subset_right (r j hjn)) :=
        congrArg _ (hpair k (lt_trans hkj hjn) j hjn hkj)
      _ = R.restrict inter_subset_right (r j hjn) := R.restrict_comp _ _ _
  have preserved : ∀ (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) (i : ℕ) (hij : i < j),
      R.restrict (scope_in_prefix X hij) (evaluate R X r j hj hjn) =
        r i (lt_of_lt_of_le hij hjn) := by
    intro j
    induction j with
    | zero => intro hj; omega
    | succ j ih =>
      intro hj hjn i hij
      by_cases hj0 : j = 0
      · subst j
        have hi0 : i = 0 := by omega
        subst i
        exact R.restrict_id _ _
      have hjpos : 1 ≤ j := by omega
      have hjlt : j < n := by omega
      have hp := ih hjpos hjlt.le
      have hq := overlap j hjpos hjlt hp
      have hw := R.merge_law (prefixUnion X j) (X j)
        (evaluate R X r j hjpos hjlt.le) (r j hjlt) hq
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      change R.restrict _ (R.merge _ _ _ _) = _
      by_cases hik : i < k + 1
      · calc
          R.restrict _ (R.merge _ _ _ _) =
              R.restrict (scope_in_prefix X hik) (R.restrict subset_union_left
                (R.merge _ _ _ _)) := (R.restrict_comp _ _ _).symm
          _ = R.restrict (scope_in_prefix X hik) (evaluate R X r (k + 1) _ _) :=
            congrArg _ hw.1
          _ = _ := hp i hik
      · have hieq : i = k + 1 := by omega
        subst i
        exact hw.2
  exact ⟨preserved, fun j hj hjn => overlap j hj hjn (preserved j hj hjn.le)⟩

end D5.S3.Combinatorics.SetFamily.SequentialRestriction
