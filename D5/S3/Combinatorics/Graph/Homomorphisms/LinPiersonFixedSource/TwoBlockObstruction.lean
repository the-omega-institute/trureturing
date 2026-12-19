/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/TwoBlockObstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource/TwoBlockObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four two-block quotient types obstruct fixed-source spanning from order ten. -/

module

public import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Two-block obstruction for fixed-source spanning

When the source has no isolates, a quotient on two nonempty fibers has
an edge between the two blocks with zero, one, or two loops, or a loop
on each block. The two-part coordinates therefore lie in a space of
dimension at most four.
-/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource

open PointDeterminingBlowup
open scoped BigOperators

noncomputable section

variable {n : ℕ} {W : Type*} [Finite W]

private def quotient (G : LoopedGraph (Fin n)) (f : Fin n → Bool) : LoopedGraph Bool where
  Adj a b := ∃ x y, f x = a ∧ f y = b ∧ G.Adj x y
  symm := fun {_ _} ⟨x, y, hx, hy, h⟩ ↦ ⟨y, x, hy, hx, G.symm h⟩

private theorem quotient_hasNeighbor {G : LoopedGraph (Fin n)} {f : Fin n → Bool}
    (hf : Function.Surjective f) (hG : ∀ x, ∃ y, G.Adj x y) (a : Bool) :
    ∃ b, (quotient G f).Adj a b := by
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, hy⟩ := hG x
  exact ⟨f y, x, y, rfl, rfl, hy⟩

private inductive TwoBlockType
  | edge | edgeOneLoop | edgeTwoLoops | twoLoops
  deriving DecidableEq

private instance : Fintype TwoBlockType where
  elems := {.edge, .edgeOneLoop, .edgeTwoLoops, .twoLoops}
  complete t := by cases t <;> simp

private def representativeGraph (t : TwoBlockType) : LoopedGraph Bool where
  Adj a b := match t with
    | .edge => a ≠ b
    | .edgeOneLoop => a ≠ b ∨ a = false ∧ b = false
    | .edgeTwoLoops => True
    | .twoLoops => a = b
  symm := fun {_ _} h ↦ by cases t <;> simp_all [and_comm, eq_comm]

private theorem twoBlock_classification (Q : LoopedGraph Bool) (hQ : ∀ a, ∃ b, Q.Adj a b) :
    ∃ t : TwoBlockType, Nonempty (Q.Adj ≃r (representativeGraph t).Adj) := by
  classical
  have build (t : TwoBlockType) (e : Equiv.Perm Bool)
      (h : ∀ (a b : Bool), Q.Adj a b ↔ (representativeGraph t).Adj (e a) (e b)) :
      Nonempty (Q.Adj ≃r (representativeGraph t).Adj) :=
    ⟨{ e with map_rel_iff' := fun {a b} ↦ (h a b).symm }⟩
  have edgeSymm : Q.Adj true false ↔ Q.Adj false true := ⟨fun h ↦ Q.symm h, fun h ↦ Q.symm h⟩
  by_cases h : Q.Adj false true
  · by_cases h₀ : Q.Adj false false <;> by_cases h₁ : Q.Adj true true
    · exact ⟨.edgeTwoLoops, build _ (Equiv.refl _) (by
        intro a b; cases a <;> cases b <;> simp [representativeGraph, edgeSymm, h, h₀, h₁])⟩
    · exact ⟨.edgeOneLoop, build _ (Equiv.refl _) (by
        intro a b; cases a <;> cases b <;> simp [representativeGraph, edgeSymm, h, h₀, h₁])⟩
    · exact ⟨.edgeOneLoop, build _ (Equiv.swap false true) (by
        intro a b; cases a <;> cases b <;> simp [representativeGraph, edgeSymm, h, h₀, h₁])⟩
    · exact ⟨.edge, build _ (Equiv.refl _) (by
        intro a b; cases a <;> cases b <;> simp [representativeGraph, edgeSymm, h, h₀, h₁])⟩
  · have h₀ : Q.Adj false false := by
      obtain ⟨b, hb⟩ := hQ false
      cases b
      · exact hb
      · exact (h hb).elim
    have h₁ : Q.Adj true true := by
      obtain ⟨b, hb⟩ := hQ true
      cases b
      · exact (h (edgeSymm.mp hb)).elim
      · exact hb
    exact ⟨.twoLoops, build _ (Equiv.refl _) (by
      intro a b; cases a <;> cases b <;> simp [representativeGraph, edgeSymm, h, h₀, h₁])⟩

private abbrev InjectiveHom (Q : LoopedGraph Bool) (H : LoopedGraph W) :=
  {j : Hom Q H // Function.Injective j}

private def injectiveHomEquiv {Q Q' : LoopedGraph Bool} (e : Q.Adj ≃r Q'.Adj)
    (H : LoopedGraph W) : InjectiveHom Q H ≃ InjectiveHom Q' H where
  toFun j := ⟨j.val.comp e.symm.toRelEmbedding.toRelHom, j.property.comp e.symm.injective⟩
  invFun j := ⟨j.val.comp e.toRelEmbedding.toRelHom, j.property.comp e.injective⟩
  left_inv j := by ext a; simp
  right_inv j := by ext a; simp

private theorem fiberSizes_comp_embedding {V A B : Type*} [Finite V] (f : V → A)
    (j : A ↪ B) : fiberSizes (j ∘ f) = fiberSizes f := by
  classical
  let e : Set.range f ≃ Set.range (j ∘ f) :=
    Equiv.ofBijective (fun a ↦ ⟨j a.val, by obtain ⟨x, hx⟩ := a.property; exact ⟨x, congrArg j hx⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext (j.injective (congrArg Subtype.val h)), by
        rintro ⟨_, x, rfl⟩
        exact ⟨⟨f x, x, rfl⟩, rfl⟩⟩
  let := Fintype.ofFinite (Set.range f)
  let := Fintype.ofFinite (Set.range (j ∘ f))
  unfold fiberSizes
  rw [← Multiset.map_univ_val_equiv e, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a _
  exact Nat.card_congr (Equiv.subtypeEquivProp (funext fun _ ↦ propext j.injective.eq_iff))

omit [Finite W] in
private theorem card_range_eq_parts (f : Fin n → W) (p : n.Partition)
    (h : fiberSizes f = p.parts) : Nat.card (Set.range f) = p.parts.card := by
  let := Fintype.ofFinite (Set.range f)
  have hc := congrArg Multiset.card h
  rw [fiberSizes, Multiset.card_map, ← Finset.card, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hc
  exact hc

private abbrev Counted (G : LoopedGraph (Fin n)) (H : LoopedGraph W) (p : n.Partition) :=
  {f : Fin n → W // (∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) ∧ fiberSizes f = p.parts}

private abbrev BlockMaps (p : n.Partition) :=
  {g : Fin n → Bool // Function.Surjective g ∧ fiberSizes g = p.parts}

omit [Finite W] in
private theorem labeledHom_ext {G : LoopedGraph (Fin n)} {H : LoopedGraph W}
    {p : n.Partition} {f f' : Counted G H p} {e : Set.range f.val ≃ Bool}
    {e' : Set.range f'.val ≃ Bool} (hf : f = f')
    (he : ∀ b, (e.symm b).val = (e'.symm b).val) :
    (⟨f, e⟩ : Σ f : Counted G H p, Set.range f.val ≃ Bool) = ⟨f', e'⟩ := by
  subst f'
  have he' : e.symm = e'.symm := Equiv.ext fun b ↦ Subtype.ext (he b)
  have : e = e' := congrArg Equiv.symm he'
  rw [this]

omit [Finite W] in
private theorem blockHom_ext {G : LoopedGraph (Fin n)} {H : LoopedGraph W}
    {p : n.Partition} {g g' : BlockMaps p} {j : InjectiveHom (quotient G g.val) H}
    {j' : InjectiveHom (quotient G g'.val) H} (hg : g = g')
    (hj : ∀ b, j.val b = j'.val b) :
    (⟨g, j⟩ : Σ g : BlockMaps p, InjectiveHom (quotient G g.val) H) = ⟨g', j'⟩ := by
  subst g'
  have : j = j' := Subtype.ext (RelHom.ext hj)
  rw [this]

private def labelFibersEquiv (G : LoopedGraph (Fin n)) (H : LoopedGraph W) (p : n.Partition) :
    (Σ f : Counted G H p, Set.range f.val ≃ Bool) ≃
      (Σ g : BlockMaps p, InjectiveHom (quotient G g.val) H) where
  toFun q := by
    obtain ⟨f, e⟩ := q
    let g (x : Fin n) := e ⟨f.val x, x, rfl⟩
    let j : Bool ↪ W := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hj (x : Fin n) : j (g x) = f.val x := by simp [g, j]
    have heq : j ∘ g = f.val := funext hj
    refine ⟨⟨g, ?_, ?_⟩, ⟨⟨j, ?_⟩, j.injective⟩⟩
    · intro b
      obtain ⟨x, hx⟩ := (e.symm b).property
      exact ⟨x, e.eq_symm_apply.mp (Subtype.ext hx)⟩
    · rw [← fiberSizes_comp_embedding g j, heq]
      exact f.property.2
    · rintro a b ⟨x, y, hx, hy, hxy⟩
      rw [← hx, ← hy, hj, hj]
      exact f.property.1 hxy
  invFun q := by
    obtain ⟨g, j⟩ := q
    let f := j.val ∘ g.val
    let d : Bool ≃ Set.range f :=
      Equiv.ofBijective (fun b ↦ ⟨j.val b, by
        obtain ⟨x, hx⟩ := g.property.1 b
        exact ⟨x, congrArg j.val hx⟩⟩)
        ⟨fun _ _ h ↦ j.property (congrArg Subtype.val h), by
          rintro ⟨_, x, rfl⟩
          exact ⟨g.val x, rfl⟩⟩
    exact ⟨⟨f, fun x y h ↦ j.val.map_rel ⟨x, y, rfl, rfl, h⟩,
      (fiberSizes_comp_embedding g.val ⟨j.val, j.property⟩).trans g.property.2⟩, d.symm⟩
  left_inv := by
    rintro ⟨f, e⟩
    apply labeledHom_ext
    · apply Subtype.ext
      funext x
      change (e.symm (e ⟨f.val x, x, rfl⟩)).val = f.val x
      simp
    · intro b
      change (e.symm b).val = (e.symm b).val
      rfl
  right_inv := by
    rintro ⟨g, j⟩
    apply blockHom_ext
    · apply Subtype.ext
      funext x
      apply Equiv.symm_apply_apply
    · intro b
      rfl

private theorem two_mul_row_eq_sum (G : LoopedGraph (Fin n)) (H : LoopedGraph W)
    (p : n.Partition) (hp : p.parts.card = 2) :
    2 * fiberRow G H p = ∑ g : BlockMaps p,
      (Nat.card (InjectiveHom (quotient G g.val) H) : ℚ) := by
  classical
  let := Fintype.ofFinite W
  have hcard (f : Counted G H p) : Nat.card (Set.range f.val ≃ Bool) = 2 := by
    let := Fintype.ofFinite (Set.range f.val)
    have hc : Fintype.card (Set.range f.val) = Fintype.card Bool := by
      rw [← Nat.card_eq_fintype_card, card_range_eq_parts f.val p f.property.2, hp]
      decide
    let e := Fintype.equivOfCardEq hc
    rw [Nat.card_congr (Equiv.equivCongr e (Equiv.refl Bool)), Nat.card_eq_fintype_card]
    decide
  rw [← Nat.cast_sum, ← Nat.card_sigma, ← Nat.card_congr (labelFibersEquiv G H p),
    Nat.card_sigma]
  simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]
  unfold fiberRow
  rw [Nat.card_eq_fintype_card, mul_comm]
  rfl


private def quotientType (G : LoopedGraph (Fin n)) (hG : ∀ x, ∃ y, G.Adj x y)
    (p : n.Partition) (g : BlockMaps p) : TwoBlockType :=
  Classical.choose (twoBlock_classification (quotient G g.val) (quotient_hasNeighbor g.property.1 hG))

omit [Finite W] in
private theorem quotientType_count (G : LoopedGraph (Fin n)) (hG : ∀ x, ∃ y, G.Adj x y)
    (H : LoopedGraph W) (p : n.Partition) (g : BlockMaps p) :
    Nat.card (InjectiveHom (quotient G g.val) H) =
      Nat.card (InjectiveHom (representativeGraph (quotientType G hG p g)) H) := by
  obtain ⟨e⟩ := Classical.choose_spec
    (twoBlock_classification (quotient G g.val) (quotient_hasNeighbor g.property.1 hG))
  exact Nat.card_congr (injectiveHomEquiv e H)

private def twoPart (hn : 10 ≤ n) (i : Fin 5) : n.Partition :=
  Nat.Partition.ofSums n {i.val + 1, n - (i.val + 1)} (by simp; omega)

private theorem twoPart_parts (hn : 10 ≤ n) (i : Fin 5) :
    (twoPart hn i).parts = {i.val + 1, n - (i.val + 1)} := by
  simp [twoPart, Nat.Partition.ofSums, show n - (i.val + 1) ≠ 0 by omega]

private theorem twoPart_injective (hn : 10 ≤ n) : Function.Injective (twoPart hn) := by
  intro i j h
  have hmem : i.val + 1 ∈ (twoPart hn i).parts := by rw [twoPart_parts]; simp
  rw [h, twoPart_parts] at hmem
  change i.val + 1 ∈ ((j.val + 1) ::ₘ {n - (j.val + 1)}) at hmem
  rw [Multiset.mem_cons, Multiset.mem_singleton] at hmem
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem twoPart_card (hn : 10 ≤ n) (i : Fin 5) :
    (twoPart hn i).parts.card = 2 := by
  rw [twoPart_parts]
  rfl

private theorem no_fiberRow_spanning_of_hasNeighbor (G : LoopedGraph (Fin n))
    (hn : 10 ≤ n) (hG : ∀ x, ∃ y, G.Adj x y)
    (H : n.Partition → LoopedGraph (Fin n)) :
    Submodule.span ℚ (Set.range (fun p ↦ fiberRow G (H p))) ≠ ⊤ := by
  classical
  let project : (n.Partition → ℚ) →ₗ[ℚ] (Fin 5 → ℚ) :=
    LinearMap.pi (fun i ↦ LinearMap.proj (twoPart hn i))
  have hsurj : Function.Surjective project :=
    (twoPart_injective hn).surjective_comp_right
  let basisVector (t : TwoBlockType) (i : Fin 5) : ℚ :=
    Nat.card {g : BlockMaps (twoPart hn i) // quotientType G hG (twoPart hn i) g = t}
  let S := Submodule.span ℚ (Set.range basisVector)
  have hrow (p : n.Partition) : project (fiberRow G (H p)) ∈ S := by
    let c (t : TwoBlockType) : ℚ := Nat.card (InjectiveHom (representativeGraph t) (H p))
    have heq : 2 • project (fiberRow G (H p)) = ∑ t : TwoBlockType, c t • basisVector t := by
      ext i
      change 2 * fiberRow G (H p) (twoPart hn i) =
        (∑ t : TwoBlockType, c t • basisVector t) i
      rw [two_mul_row_eq_sum _ _ _ (twoPart_card hn i), Finset.sum_apply]
      simp only [quotientType_count G hG]
      change ∑ g : BlockMaps (twoPart hn i), c (quotientType G hG (twoPart hn i) g) = _
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := quotientType G hG (twoPart hn i)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_congr rfl (g := fun _ ↦ c t)]
      · simp only [Finset.sum_const, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
        rw [mul_comm]
        simp [basisVector, Nat.card_eq_fintype_card, Fintype.card_subtype]
      · intro g hg
        rw [(Finset.mem_filter.mp hg).2]
    have hmem : 2 • project (fiberRow G (H p)) ∈ S := by
      rw [heq]
      exact Submodule.sum_mem _ fun t _ ↦ S.smul_mem (c t) (Submodule.subset_span ⟨t, rfl⟩)
    have hmem' := S.smul_mem (1 / 2 : ℚ) hmem
    change (1 / 2 : ℚ) • ((2 : ℚ) • project (fiberRow G (H p))) ∈ S at hmem'
    simpa [smul_smul] using hmem'
  intro h
  have hle : (Submodule.span ℚ (Set.range (fun p ↦ fiberRow G (H p)))).map project ≤ S := by
    rw [Submodule.map_span, Submodule.span_le, ← Set.range_comp]
    rintro _ ⟨p, rfl⟩
    exact hrow p
  have htop : S = ⊤ := by
    rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj] at hle
    exact top_unique hle
  have hdim := finrank_range_le_card (R := ℚ) basisVector
  change Module.finrank ℚ S ≤ _ at hdim
  rw [htop, finrank_top, Module.finrank_pi] at hdim
  have hcard : Fintype.card TwoBlockType = 4 := by decide
  rw [hcard, Fintype.card_fin] at hdim
  omega

/-- No fixed source can span the degree-n symmetric functions from order ten onward. -/
theorem not_hasSpanningFamily_of_ten_le (G : LoopedGraph (Fin n)) (hn : 10 ≤ n) :
    ¬ HasSpanningFamily G := by
  classical
  by_cases hiso : ∃ v, IsIsolated G v
  · obtain ⟨v, hv⟩ := hiso
    exact not_hasSpanningFamily_of_isolated (by omega) hv
  · intro h
    obtain ⟨H, hH⟩ := (hasSpanningFamily_iff_fiberRow G).mp h
    apply no_fiberRow_spanning_of_hasNeighbor G hn _ H hH
    intro v
    by_contra! hv
    exact hiso ⟨v, hv⟩

end

end D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
