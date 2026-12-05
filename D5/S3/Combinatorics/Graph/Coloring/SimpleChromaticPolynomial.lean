/- GID: D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Symmetric digons recover the ordinary chromatic polynomial. -/

import D5.S3.Combinatorics.Graph.Coloring.DichromaticPartitionExpansion
import D5.S3.Combinatorics.Graph.Domination.AlikhaniGhanbariHenningCliqueGluing
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.FinCases

namespace D5.S3.Combinatorics.Graph.Coloring.SimpleChromaticPolynomial

open DichromaticPartitionExpansion Polynomial

noncomputable section

variable {V : Type*}

private def digons (G : SimpleGraph V) : Digraph V := ⟨G.Adj⟩

private theorem proper_of_acyclic {G : SimpleGraph V} {α : Type*}
    (c : AcyclicColoring (digons G) α) {v w : V} (hvw : G.Adj v w) :
    c.val v ≠ c.val w := by
  intro he
  let f : Fin 2 → V := Fin.cases v (fun _ => w)
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hvw.ne hij).elim
    · exact (hvw.ne hij.symm).elim
    · rfl
  have hm : ∀ i : Fin 2, f i ∈ c.val ⁻¹' {c.val v} := by
    intro i
    fin_cases i
    · rfl
    · exact he.symm
  have ha : ∀ i : Fin 2, (digons G).Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · exact hvw
    · exact hvw.symm
  exact c.property (c.val v) 1 f hf hm ha

private def coloringEquiv (G : SimpleGraph V) (α : Type*) :
    AcyclicColoring (digons G) α ≃ G.Coloring α where
  toFun c := SimpleGraph.Coloring.mk c.val (proper_of_acyclic c)
  invFun c := ⟨c, fun a k f _ hm ha =>
    c.valid (ha 0) ((hm 0 : c (f 0) = a).trans ((hm (0 + 1) : c (f (0 + 1)) = a).symm))⟩
  left_inv c := Subtype.ext rfl
  right_inv c := by ext; rfl

/-- The real chromatic polynomial is the dichromatic polynomial of the digraph
obtained by replacing each edge with both directed arcs. -/
def chromaticPolynomial [Finite V] (G : SimpleGraph V) : ℝ[X] := by
  classical
  letI := Fintype.ofFinite V
  exact dichromaticPolynomial (digons G)

/-- Its evaluations on natural palettes count proper colorings. -/
theorem eval_chromaticPolynomial_nat [Finite V]
    (G : SimpleGraph V) (q : ℕ) :
    (chromaticPolynomial G).eval (q : ℝ) =
      (Nat.card (G.Coloring (Fin q)) : ℝ) := by
  classical
  let := Fintype.ofFinite V
  rw [chromaticPolynomial, eval_dichromaticPolynomial_nat, Nat.card_congr (coloringEquiv G (Fin q))]

open D5.S3.Combinatorics.Graph.Domination.AlikhaniGhanbariHenningCliqueGluing Classical

section Glue

variable {r : ℕ} {V₁ V₂ α : Type*} [DecidableEq V₂]
variable (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
variable (A : Fin r ↪ V₁) (B : Fin r ↪ V₂)

private theorem shared (i : Fin r) : embedRight A B (B i) = Sum.inl (A i) := by
  simp [embedRight, Function.Embedding.right_inv_of_invOfMemRange]

private def paste (c₁ : G₁.Coloring α) (c₂ : G₂.Coloring α)
    (hc : ∀ i, c₁ (A i) = c₂ (B i)) :
    (glue G₁ G₂ A B).Coloring α := by
  let color : (V₁ ⊕ {w : V₂ // w ∉ Set.range B}) → α :=
    Sum.elim c₁ (fun w => c₂ w.val)
  have hr (w : V₂) : color (embedRight A B w) = c₂ w := by
    by_cases hw : w ∈ Set.range B
    · obtain ⟨i, rfl⟩ := hw
      rw [shared A B i]
      exact hc i
    · simp [embedRight, hw, color]
  apply SimpleGraph.Coloring.mk color
  have hforward (p q : V₁ ⊕ {w : V₂ // w ∉ Set.range B})
      (h : (∃ a b, p = .inl a ∧ q = .inl b ∧ G₁.Adj a b) ∨
        (∃ a b, p = embedRight A B a ∧ q = embedRight A B b ∧ G₂.Adj a b)) :
      color p ≠ color q := by
    rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
    · exact c₁.valid hab
    · rw [hr, hr]
      exact c₂.valid hab
  intro p q h
  rw [glue, SimpleGraph.fromRel_adj] at h
  exact h.2.elim (hforward p q) (fun hh => (hforward q p hh).symm)

private def restrictLeft (c : (glue G₁ G₂ A B).Coloring α) : G₁.Coloring α :=
  SimpleGraph.Coloring.mk (fun v => c (.inl v)) fun h =>
    c.valid (by
      rw [glue, SimpleGraph.fromRel_adj]
      exact ⟨fun e => h.ne (Sum.inl.inj e), Or.inl (Or.inl ⟨_, _, rfl, rfl, h⟩)⟩)

private theorem shared_iff (w : V₂) (v : V₁) :
    embedRight A B w = Sum.inl v ↔ ∃ i, w = B i ∧ v = A i := by
  constructor
  · intro h
    by_cases hw : w ∈ Set.range B
    · obtain ⟨i, rfl⟩ := hw
      rw [shared A B] at h
      exact ⟨i, rfl, (Sum.inl.inj h).symm⟩
    · simp [embedRight, hw] at h
  · rintro ⟨i, rfl, rfl⟩
    exact shared A B i

private def leftEmbedding : V₁ ↪ V₁ ⊕ {w : V₂ // w ∉ Set.range B} :=
  ⟨Sum.inl, Sum.inl_injective⟩

private def rightEmbedding : V₂ ↪ V₁ ⊕ {w : V₂ // w ∉ Set.range B} :=
  ⟨embedRight A B, by
    intro v w h
    by_cases hv : v ∈ Set.range B
    · obtain ⟨i, rfl⟩ := hv
      rw [shared A B] at h
      obtain ⟨j, rfl, hj⟩ := (shared_iff A B w (A i)).mp h.symm
      rw [A.injective hj]
    · by_cases hw : w ∈ Set.range B
      · obtain ⟨j, rfl⟩ := hw
        rw [shared A B] at h
        obtain ⟨i, rfl, _⟩ := (shared_iff A B v (A j)).mp h
        exact (hv ⟨i, rfl⟩).elim
      · simpa [embedRight, hv, hw] using h⟩

private def restrictRight (c : (glue G₁ G₂ A B).Coloring α) : G₂.Coloring α :=
  SimpleGraph.Coloring.mk (fun v => c (embedRight A B v)) fun {v w} h =>
    c.valid (by
      rw [glue, SimpleGraph.fromRel_adj]
      exact ⟨fun he => h.ne ((rightEmbedding A B).injective he),
        Or.inl (Or.inr ⟨v, w, rfl, rfl, h⟩)⟩)

private def cliqueColors {V : Type*} {G : SimpleGraph V}
    (E : Fin r ↪ V) (hE : G.IsClique (Set.range E)) (c : G.Coloring α) : Fin r ↪ α :=
  ⟨fun i => c (E i), fun i j h =>
    by_contra fun hne => c.valid (hE ⟨i, rfl⟩ ⟨j, rfl⟩ (E.injective.ne hne)) h⟩

private def compatibleEquiv
    (hA : G₁.IsClique (Set.range A)) (hB : G₂.IsClique (Set.range B)) :
    (glue G₁ G₂ A B).Coloring α ≃
      Σ c₁ : G₁.Coloring α, {c₂ : G₂.Coloring α // cliqueColors B hB c₂ = cliqueColors A hA c₁} where
  toFun c := ⟨restrictLeft G₁ G₂ A B c, restrictRight G₁ G₂ A B c, by
    ext i
    change c (embedRight A B (B i)) = c (.inl (A i))
    rw [shared]⟩
  invFun pair := paste G₁ G₂ A B pair.1 pair.2.val
    (fun i => (congrArg (fun f : Fin r ↪ α => f i) pair.2.property).symm)
  left_inv c := by
    ext v
    cases v with
    | inl v => rfl
    | inr w =>
      change c (embedRight A B w.val) = c (.inr w)
      simp [embedRight, w.property]
  right_inv pair := by
    rcases pair with ⟨c₁, c₂, hc⟩
    suffices restrictRight G₁ G₂ A B (paste G₁ G₂ A B c₁ c₂
      (fun i => (congrArg (fun f : Fin r ↪ α => f i) hc).symm)) = c₂ by
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext this))
    ext w
    by_cases hw : w ∈ Set.range B
    · obtain ⟨i, rfl⟩ := hw
      change Sum.elim c₁ (fun w : {w : V₂ // w ∉ Set.range B} => c₂ w.val)
        (embedRight A B (B i)) = c₂ (B i)
      rw [shared A B]
      exact (congrArg (fun f : Fin r ↪ α => f i) hc).symm
    · change Sum.elim c₁ (fun w : {w : V₂ // w ∉ Set.range B} => c₂ w.val)
        (embedRight A B w) = c₂ w
      simp [embedRight, hw]

private noncomputable def paletteChange (s t : Fin r ↪ α) : Equiv.Perm α :=
  (Equiv.Perm.exists_extending_pair s t s.injective t.injective).choose

private theorem paletteChange_spec (s t : Fin r ↪ α) (i : Fin r) :
    paletteChange s t (s i) = t i :=
  (Equiv.Perm.exists_extending_pair s t s.injective t.injective).choose_spec i

private def recolorFibre (hB : G₂.IsClique (Set.range B)) (s t : Fin r ↪ α) :
    {c : G₂.Coloring α // cliqueColors B hB c = s} ≃
      {c : G₂.Coloring α // cliqueColors B hB c = t} := by
  let P := paletteChange s t
  refine ((G₂.recolorOfEquiv P).subtypeEquiv fun c => ?_)
  constructor
  · intro hc
    ext i
    change P (c (B i)) = t i
    rw [show c (B i) = s i from congrArg (fun f : Fin r ↪ α => f i) hc]
    exact paletteChange_spec s t i
  · intro hc
    ext i
    apply P.injective
    exact (congrArg (fun f : Fin r ↪ α => f i) hc).trans (paletteChange_spec s t i).symm

private def coloringProductEquiv (hA : G₁.IsClique (Set.range A)) (hB : G₂.IsClique (Set.range B)) :
    ((glue G₁ G₂ A B).Coloring α) × (Fin r ↪ α) ≃ G₁.Coloring α × G₂.Coloring α :=
  calc
    _ ≃ (Σ c₁ : G₁.Coloring α, {c₂ : G₂.Coloring α // cliqueColors B hB c₂ = cliqueColors A hA c₁}) ×
        (Fin r ↪ α) := Equiv.prodCongr (compatibleEquiv G₁ G₂ A B hA hB) (Equiv.refl _)
    _ ≃ Σ c₁ : G₁.Coloring α,
        {c₂ : G₂.Coloring α // cliqueColors B hB c₂ = cliqueColors A hA c₁} × (Fin r ↪ α) :=
      Equiv.sigmaProdDistrib _ _
    _ ≃ Σ _ : G₁.Coloring α, Σ t : Fin r ↪ α,
        {c₂ : G₂.Coloring α // cliqueColors B hB c₂ = t} :=
      Equiv.sigmaCongrRight (fun c₁ => (Equiv.prodComm _ _).trans
        ((Equiv.sigmaEquivProd _ _).symm.trans
          (Equiv.sigmaCongrRight fun t => recolorFibre G₂ B hB (cliqueColors A hA c₁) t)))
    _ ≃ Σ _ : G₁.Coloring α, G₂.Coloring α :=
      Equiv.sigmaCongrRight (fun _ => Equiv.sigmaFiberEquiv (cliqueColors B hB))
    _ ≃ _ := Equiv.sigmaEquivProd _ _

/-- The polynomial identity for gluing along two labelled copies of a clique.
The falling factorial counts palette injections on the shared vertices. -/
theorem chromaticPolynomial_glue [Finite V₁] [Finite V₂]
    (hA : G₁.IsClique (Set.range A)) (hB : G₂.IsClique (Set.range B)) :
    chromaticPolynomial (glue G₁ G₂ A B) * descPochhammer ℝ r =
      chromaticPolynomial G₁ * chromaticPolynomial G₂ := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
  rintro _ ⟨q, rfl⟩
  change (chromaticPolynomial (glue G₁ G₂ A B) * descPochhammer ℝ r).eval (q : ℝ) =
    (chromaticPolynomial G₁ * chromaticPolynomial G₂).eval (q : ℝ)
  simp only [eval_mul, eval_chromaticPolynomial_nat, descPochhammer_eval_eq_descFactorial, ← Nat.cast_mul]
  have hcard := Nat.card_congr (coloringProductEquiv (α := Fin q) G₁ G₂ A B hA hB)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin r ↪ Fin q),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin] at hcard
  exact_mod_cast hcard

private theorem glue_eq_sup :
    glue G₁ G₂ A B = G₁.map (leftEmbedding B) ⊔ G₂.map (rightEmbedding A B) := by
  ext u v
  rw [glue, SimpleGraph.fromRel_adj, SimpleGraph.sup_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
      · exact Or.inl (SimpleGraph.map_adj_apply.mpr hab)
      · exact Or.inr (SimpleGraph.map_adj_apply.mpr hab)
    · rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
      · exact Or.inl (SimpleGraph.map_adj_apply.mpr hab.symm)
      · exact Or.inr (SimpleGraph.map_adj_apply.mpr hab.symm)
  · intro h
    refine ⟨h.elim SimpleGraph.Adj.ne SimpleGraph.Adj.ne, Or.inl ?_⟩
    rcases h with h | h
    · obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      exact Or.inl ⟨a, b, ha.symm, hb.symm, hab⟩
    · obtain ⟨a, b, hab, ha, hb⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      exact Or.inr ⟨a, b, ha.symm, hb.symm, hab⟩

private theorem cross_edge_left (hA : G₁.IsClique (Set.range A)) {u v : V₁}
    (h : (G₂.map (rightEmbedding A B)).Adj (.inl u) (.inl v)) : G₁.Adj u v := by
  obtain ⟨a, b, _, hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
  obtain ⟨i, _, hi⟩ := (shared_iff A B a u).mp hu
  obtain ⟨j, _, hj⟩ := (shared_iff A B b v).mp hv
  exact hA ⟨i, hi.symm⟩ ⟨j, hj.symm⟩ (fun he => h.ne (congrArg Sum.inl he))

private theorem cross_edge_right (hB : G₂.IsClique (Set.range B)) {u v : V₂}
    (h : (G₁.map (leftEmbedding B)).Adj (embedRight A B u) (embedRight A B v)) : G₂.Adj u v := by
  obtain ⟨a, b, _, hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
  obtain ⟨i, hi, _⟩ := (shared_iff A B u a).mp hu.symm
  obtain ⟨j, hj, _⟩ := (shared_iff A B v b).mp hv.symm
  exact hB ⟨i, hi.symm⟩ ⟨j, hj.symm⟩ (fun he => h.ne (congrArg (embedRight A B) he))

private theorem cliqueNum_map_le {V W : Type*} [Finite V] (G : SimpleGraph V) (e : V ↪ W)
    {t : Finset W} (ht : (G.map e).IsClique t) (hne : 1 < t.card) :
    t.card ≤ G.cliqueNum := by
  obtain ⟨s, hs, rfl⟩ :=
    (SimpleGraph.isClique_map_finset_iff_of_nontrivial (Finset.one_lt_card_iff_nontrivial.mp hne)).mp ht
  simpa using hs.card_le_cliqueNum

/-- The clique number of a clique gluing is the maximum of the two clique numbers. -/
theorem cliqueNum_glue [Finite V₁] [Finite V₂]
    (hA : G₁.IsClique (Set.range A)) (hB : G₂.IsClique (Set.range B)) :
    (glue G₁ G₂ A B).cliqueNum = max G₁.cliqueNum G₂.cliqueNum := by
  let e₁ : V₁ ↪ V₁ ⊕ {w : V₂ // w ∉ Set.range B} := leftEmbedding B
  let e₂ := rightEmbedding A B
  rw [glue_eq_sup]
  change (G₁.map e₁ ⊔ G₂.map e₂).cliqueNum = _
  apply le_antisymm
  · obtain ⟨t, ht, htc⟩ := (G₁.map e₁ ⊔ G₂.map e₂).exists_isNClique_cliqueNum
    rw [← htc]
    by_cases ht₁ : t.card ≤ 1
    · by_cases hnon : t.Nonempty
      · obtain ⟨v, _⟩ := hnon
        cases v with
        | inl v =>
          have hv : G₁.IsClique (↑({v} : Finset V₁) : Set V₁) := by simp
          exact ht₁.trans ((by simpa using hv.card_le_cliqueNum : 1 ≤ G₁.cliqueNum).trans
            (le_max_left _ _))
        | inr v =>
          have hv : G₂.IsClique (↑({v.val} : Finset V₂) : Set V₂) := by simp
          exact ht₁.trans ((by simpa using hv.card_le_cliqueNum : 1 ≤ G₂.cliqueNum).trans
            (le_max_right _ _))
      · simp [Finset.not_nonempty_iff_eq_empty.mp hnon]
    · by_cases hl : (t : Set _) ⊆ Set.range e₁
      · apply (cliqueNum_map_le G₁ e₁ ?_ (by omega)).trans (le_max_left _ _)
        intro u hu v hv hne
        obtain ⟨a, rfl⟩ := hl hu
        obtain ⟨b, rfl⟩ := hl hv
        rcases ht hu hv hne with h | h
        · exact h
        · exact SimpleGraph.map_adj_apply.mpr (cross_edge_left G₁ G₂ A B hA h)
      · obtain ⟨z, hzt, hz⟩ := Set.not_subset.mp hl
        have hr : (t : Set _) ⊆ Set.range e₂ := by
          intro u hu
          by_cases h : u = z
          · subst u
            cases z with
            | inl v => exact (hz ⟨v, rfl⟩).elim
            | inr w =>
              refine ⟨w.val, ?_⟩
              change embedRight A B w.val = .inr w
              simp [embedRight, w.property]
          · rcases ht hu hzt h with heg | heg
            · obtain ⟨_, w, _, _, hw⟩ := (SimpleGraph.map_adj _ _ _ _).mp heg
              exact (hz ⟨w, hw⟩).elim
            · obtain ⟨w, _, _, hw, _⟩ := (SimpleGraph.map_adj _ _ _ _).mp heg
              exact ⟨w, hw⟩
        apply (cliqueNum_map_le G₂ e₂ ?_ (by omega)).trans (le_max_right _ _)
        intro u hu v hv hne
        obtain ⟨a, rfl⟩ := hr hu
        obtain ⟨b, rfl⟩ := hr hv
        rcases ht hu hv hne with h | h
        · exact SimpleGraph.map_adj_apply.mpr (cross_edge_right G₁ G₂ A B hB h)
        · exact h
  · rw [max_le_iff]
    obtain ⟨s, hs, hsc⟩ := G₁.exists_isNClique_cliqueNum
    obtain ⟨t, ht, htc⟩ := G₂.exists_isNClique_cliqueNum
    constructor
    · rw [← hsc, ← Finset.card_map e₁]
      exact (hs.finsetMap.mono (le_sup_left : G₁.map e₁ ≤ _)).card_le_cliqueNum
    · rw [← htc, ← Finset.card_map e₂]
      exact (ht.finsetMap.mono (le_sup_right : G₂.map e₂ ≤ _)).card_le_cliqueNum

end Glue

end

end D5.S3.Combinatorics.Graph.Coloring.SimpleChromaticPolynomial
