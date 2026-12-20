/- GID: D5/S3/Combinatorics/Graph/HoffmanLondon/HomCounts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HoffmanLondon/HomCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Sum]
   utility: none
   digest: Homomorphism counts for disjoint sums, disjoint copies and independent blowups. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.SetTheory.Cardinal.Finite

/-! The target summand and copy index of a homomorphism from a connected graph
are constant along walks. The copy choices in an independent blowup instead
vary freely at every source vertex. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HoffmanLondon

open SimpleGraph

variable {U V W X : Type*}

/-- The cardinality of the type of graph homomorphisms. -/
noncomputable def homCount (G : SimpleGraph U) (H : SimpleGraph V) : ℕ :=
  Nat.card (G →g H)

/-- Mutually disjoint copies of a graph indexed by `X`. -/
def copies (H : SimpleGraph V) (X : Type*) : SimpleGraph (X × V) where
  Adj u v := u.1 = v.1 ∧ H.Adj u.2 v.2
  symm.symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl := fun _ h => H.loopless.irrefl _ h.2

/-- Each edge lifts to all pairs of copies of its two endpoints. -/
def blowup (H : SimpleGraph V) (X : Type*) : SimpleGraph (V × X) :=
  H.comap Prod.fst

private theorem constant_of_adj {G : SimpleGraph U} (hG : G.Connected) {f : U → X}
    (hf : ∀ ⦃a b⦄, G.Adj a b → f a = f b) (u v : U) : f u = f v := by
  obtain ⟨p⟩ := hG.preconnected u v
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (hf hab).trans ih

private def intoSum (G : SimpleGraph U) (H : SimpleGraph V) (K : SimpleGraph W) :
    ((G →g H) ⊕ (G →g K)) → (G →g H ⊕g K)
  | .inl f => Embedding.sumInl.toHom.comp f
  | .inr f => Embedding.sumInr.toHom.comp f

/-- The homomorphisms into a disjoint sum partition by target summand. -/
theorem homCount_sum [Finite U] [Finite V] [Finite W] {G : SimpleGraph U}
    (hG : G.Connected) (H : SimpleGraph V) (K : SimpleGraph W) :
    homCount G (H ⊕g K) = homCount G H + homCount G K := by
  obtain ⟨root⟩ := hG.nonempty
  have hinj : Function.Injective (intoSum G H K) := by
    intro f g e
    have ep (u : U) := DFunLike.congr_fun e u
    rcases f with f | f <;> rcases g with g | g
    · exact congrArg Sum.inl (RelHom.ext (fun u => Sum.inl.inj (ep u)))
    · cases ep root
    · cases ep root
    · exact congrArg Sum.inr (RelHom.ext (fun u => Sum.inr.inj (ep u)))
  have hsurj : Function.Surjective (intoSum G H K) := by
    intro f
    have htag (u : U) : (f u).isLeft = (f root).isLeft :=
      constant_of_adj hG (f := fun x => (f x).isLeft) (fun {a b} hab => by
        have h := f.map_adj hab
        cases ha : f a <;> cases hb : f b <;> simp_all) u root
    cases hr : f root with
    | inl vr =>
      let g : U → V := fun u => (f u).elim id (fun _ => vr)
      have h (u : U) : f u = .inl (g u) := by
        specialize htag u
        cases hu : f u <;> simp_all [g]
      let φ : G →g H := ⟨g, fun {a b} hab => by
        have e := f.map_adj hab
        rw [h a, h b] at e
        exact sum_adj_inl.mp e⟩
      exact ⟨.inl φ, RelHom.ext (fun u => (h u).symm)⟩
    | inr wr =>
      let g : U → W := fun u => (f u).elim (fun _ => wr) id
      have h (u : U) : f u = .inr (g u) := by
        specialize htag u
        cases hu : f u <;> simp_all [g]
      let φ : G →g K := ⟨g, fun {a b} hab => by
        have e := f.map_adj hab
        rw [h a, h b] at e
        exact sum_adj_inr.mp e⟩
      exact ⟨.inr φ, RelHom.ext (fun u => (h u).symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)).symm.trans Nat.card_sum

/-- A nonempty connected source maps to a single indexed copy. -/
theorem homCount_copies [Finite U] [Finite V] {G : SimpleGraph U}
    (hG : G.Connected) (H : SimpleGraph V) (X : Type*) :
    homCount G (copies H X) = Nat.card X * homCount G H := by
  obtain ⟨root⟩ := hG.nonempty
  let equiv : (G →g copies H X) ≃ X × (G →g H) :=
    { toFun := fun f => ((f root).1, ⟨fun u => (f u).2, fun h => (f.map_adj h).2⟩)
      invFun := fun q => ⟨fun u => (q.1, q.2 u), fun h => ⟨rfl, q.2.map_adj h⟩⟩
      left_inv := fun f => RelHom.ext (fun u =>
        Prod.ext (constant_of_adj hG (f := fun v => (f v).1)
          (fun {_ _} h => (f.map_adj h).1) root u) rfl)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr equiv).trans (Nat.card_prod _ _)

/-- Lifting to an independent blowup chooses a copy independently at every vertex. -/
theorem homCount_blowup [Finite U] (G : SimpleGraph U) (H : SimpleGraph V) (X : Type*) :
    homCount G (blowup H X) = Nat.card X ^ Nat.card U * homCount G H := by
  let equiv : (G →g blowup H X) ≃ (U → X) × (G →g H) :=
    { toFun := fun f => (fun u => (f u).2, ⟨fun u => (f u).1, fun h => f.map_adj h⟩)
      invFun := fun q => ⟨fun u => (q.2 u, q.1 u), fun h => q.2.map_adj h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [homCount, Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, homCount]

/-- Forgetting adjacency gives an injection into all vertex maps. -/
theorem homCount_le [Finite U] [Finite V] (G : SimpleGraph U) (H : SimpleGraph V) :
    homCount G H ≤ Nat.card V ^ Nat.card U := by
  rw [← Nat.card_fun]
  exact Nat.card_le_card_of_injective (fun f : G →g H => (f : U → V))
    DFunLike.coe_injective

end D5.S3.Combinatorics.Graph.HoffmanLondon
