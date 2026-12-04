/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full homomorphism fibers recover block sizes at minimum image size. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.SetTheory.Cardinal.Finite

/-! In a blowup of a point-determining graph, vertices in different blocks have
different open neighborhoods, provided every block is inhabited. A full
homomorphism preserves and reflects adjacency, so its nonempty fibers refine
the blocks. At minimum image size, its fibers give back the block size multiset.
An induced embedding realizes that multiset by collapsing each block to its
base vertex. -/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup

variable {X I W : Type*} {G : SimpleGraph I} {H : SimpleGraph W}

/-- The pullback along the block projection replaces each base vertex by an independent set. -/
abbrev blowup (G : SimpleGraph I) (m : I → ℕ) : SimpleGraph (Σ i, Fin (m i)) :=
  G.comap Sigma.fst

/-- Each image point contributes its full preimage cardinality once. -/
noncomputable def fiberSizes [Finite X] (f : X → W) : Multiset ℕ :=
  letI := Fintype.ofFinite (Set.range f)
  Finset.univ.val.map fun w : Set.range f => Nat.card {x : X // f x = w.val}

/-- A full homomorphism out of a surjective pullback of a point-determining graph
can identify vertices only within a block. -/
theorem eq_block_of_image_eq {p : X → I} (hp : Function.Surjective p)
    (hG : Function.Injective G.neighborSet) {f : X → W}
    (hfull : H.comap f = G.comap p) {x y : X} (hxy : f x = f y) :
    p x = p y := by
  apply hG
  ext i
  obtain ⟨z, rfl⟩ := hp i
  change (G.comap p).Adj x z ↔ (G.comap p).Adj y z
  rw [← hfull, SimpleGraph.comap_adj, SimpleGraph.comap_adj, hxy]

private theorem fst_surjective {m : I → ℕ} (hm : ∀ i, 0 < m i) :
    Function.Surjective (Sigma.fst : (Σ i, Fin (m i)) → I) :=
  fun i => ⟨⟨i, ⟨0, hm i⟩⟩, rfl⟩

private def fstFiberEquiv (m : I → ℕ) (i : I) :
    {x : (Σ j, Fin (m j)) // x.1 = i} ≃ Fin (m i) where
  toFun x := x.property ▸ x.val.2
  invFun j := ⟨⟨i, j⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨j, k⟩, (rfl : j = i)⟩
    rfl
  right_inv _ := rfl

private theorem fiberSizes_eq_of_equiv [Finite I] {m : I → ℕ}
    {f : (Σ i, Fin (m i)) → W} (e : Set.range f ≃ I)
    (he : ∀ x, e (Set.rangeFactorization f x) = x.1) :
    fiberSizes f = (letI := Fintype.ofFinite I; Finset.univ.val.map m) := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite (Set.range f)
  have hcard (w : Set.range f) :
      Nat.card {x : (Σ i, Fin (m i)) // f x = w.val} = m (e w) := by
    have hf (x : (Σ i, Fin (m i))) : f x = w.val ↔ x.1 = e w := by
      rw [← he x, e.injective.eq_iff, Set.rangeFactorization_eq_iff]
    exact Nat.card_eq_of_equiv_fin ((Equiv.subtypeEquivRight hf).trans (fstFiberEquiv m (e w)))
  change Finset.univ.val.map _ = Finset.univ.val.map m
  calc
    _ = Finset.univ.val.map (fun w => m (e w)) :=
      Multiset.map_congr rfl fun w _ => hcard w
    _ = Finset.univ.val.map m := by
      change Finset.univ.val.map (m ∘ e) = _
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The number of used target vertices is at least the number of nonempty
blocks. At equality the nonempty fiber sizes are exactly the prescribed multiset. -/
theorem blowup_fiberSizes [Finite I] {m : I → ℕ} (hm : ∀ i, 0 < m i)
    (hG : Function.Injective G.neighborSet) {f : (Σ i, Fin (m i)) → W}
    (hfull : H.comap f = blowup G m) :
    Nat.card I ≤ Nat.card (Set.range f) ∧
      (Nat.card (Set.range f) = Nat.card I →
        fiberSizes f = (letI := Fintype.ofFinite I; Finset.univ.val.map m)) := by
  let block : Set.range f → I := fun w => (Set.rangeSplitting f w).1
  have hblock (x : (Σ i, Fin (m i))) : block (Set.rangeFactorization f x) = x.1 := by
    apply eq_block_of_image_eq (fst_surjective hm) hG hfull
    exact congrArg Subtype.val (Set.leftInverse_rangeSplitting f (Set.rangeFactorization f x))
  have hsurj : Function.Surjective block := by
    intro i
    exact ⟨Set.rangeFactorization f ⟨i, ⟨0, hm i⟩⟩, hblock _⟩
  refine ⟨Nat.card_le_card_of_surjective block hsurj, fun h => ?_⟩
  let e := Equiv.ofBijective block ((Nat.bijective_iff_surjective_and_card block).2 ⟨hsurj, h⟩)
  exact fiberSizes_eq_of_equiv e hblock

/-- The count of full homomorphisms with the prescribed fiber multiset is
positive whenever the base embeds in the finite target as an induced subgraph. -/
theorem blowup_fiberSizes_pos [Finite I] [Finite W] {m : I → ℕ}
    (hm : ∀ i, 0 < m i) (embed : G ↪g H) :
    0 < Nat.card {f : (Σ i, Fin (m i)) → W //
      H.comap f = blowup G m ∧
        fiberSizes f = (letI := Fintype.ofFinite I; Finset.univ.val.map m)} := by
  let f : (Σ i, Fin (m i)) → W := embed ∘ Sigma.fst
  have hfull : H.comap f = blowup G m := by
    change H.comap (embed ∘ Sigma.fst) = G.comap Sigma.fst
    rw [← SimpleGraph.comap_comap, embed.comap_eq]
  let toImage (i : I) : Set.range f := ⟨embed i, ⟨⟨i, ⟨0, hm i⟩⟩, rfl⟩⟩
  have hinj : Function.Injective toImage :=
    fun _ _ h => embed.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective toImage := by
    rintro ⟨_, ⟨⟨i, j⟩, rfl⟩⟩
    exact ⟨i, Subtype.ext rfl⟩
  let e := Equiv.ofBijective toImage ⟨hinj, hsurj⟩
  have he (x : (Σ i, Fin (m i))) : e.symm (Set.rangeFactorization f x) = x.1 :=
    e.symm_apply_eq.mpr (Subtype.ext rfl)
  exact Nat.card_pos_iff.mpr
    ⟨⟨⟨f, hfull, fiberSizes_eq_of_equiv e.symm he⟩⟩, inferInstance⟩

end D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup
