/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact adjacent-vertex-distinguishing total palette for odd complete products. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.OddDirectProductPalette
import D5.S3.Combinatorics.Graph.EdgeColouring.K3DirectProduct.Palette

/-! The native palette and the adjacent-degree obstruction give the exact threshold. -/

namespace OddCompleteProduct

open SimpleGraph OddLexCycle Finset

/-- The direct product of the two complete graphs, on their finite vertex labels. -/
def completeProduct (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

instance (m n : ℕ) : DecidableRel (completeProduct m n).Adj :=
  fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1 ∧ x.2 ≠ y.2))

private theorem product_degree {m n : ℕ} (x : Fin m × Fin n) :
    (completeProduct m n).degree x = (m - 1) * (n - 1) := by
  have neighbors : (completeProduct m n).neighborFinset x =
      (univ.erase x.1) ×ˢ (univ.erase x.2) := by
    ext y
    rw [mem_neighborFinset]
    simp [completeProduct, ne_comm]
  rw [← card_neighborFinset_eq_degree, neighbors]
  simp [Finset.card_erase_of_mem (Finset.mem_univ _)]

private theorem avd_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (h : AVDColorable H k) : AVDColorable G k := by
  obtain ⟨c, hc⟩ := h
  let C : Total G (Fin k) :=
    { vertex := Coloring.mk (fun x => c.vertex (e x))
        (fun h => c.vertex.valid (e.map_rel_iff.mpr h))
      edge := Coloring.mk (fun a => c.edge (e.lineGraph a)) (fun h =>
        c.edge.valid (e.lineGraph.map_rel_iff.mpr h))
      incident := fun h => c.incident (e.map_rel_iff.mpr h) }
  have hcolors (x : V) : C.colors x = c.colors (e x) := by
    ext a
    constructor
    · rintro ⟨_ | ⟨y, hy⟩, ha⟩
      · exact ⟨none, ha⟩
      · exact ⟨some ⟨e y, e.map_rel_iff.mpr hy⟩, ha⟩
    · rintro ⟨_ | ⟨y, hy⟩, ha⟩
      · exact ⟨none, ha⟩
      · obtain ⟨z, rfl⟩ := e.surjective y
        exact ⟨some ⟨z, e.map_rel_iff.mp hy⟩, ha⟩
  refine ⟨C, fun {x y} h he => hc (e.map_rel_iff.mpr h) ?_⟩
  exact (hcolors x).symm.trans (he.trans (hcolors y))

private theorem singleton_palette {m n k : ℕ} (hm : Odd m) (hn : Odd n)
    (hs : m = 1 ∨ n = 1) : AVDColorable (completeProduct m n) k ↔ 1 ≤ k := by
  constructor
  · rintro ⟨c, _⟩
    have hm₀ := hm.pos
    have hn₀ := hn.pos
    have hp := (c.vertex (⟨0, hm₀⟩, ⟨0, hn₀⟩)).isLt
    omega
  · intro hk
    have noEdge (x y : Fin m × Fin n) : ¬ (completeProduct m n).Adj x y := by
      rcases hs with rfl | rfl
      · exact fun h => h.1 (Subsingleton.elim _ _)
      · exact fun h => h.2 (Subsingleton.elim _ _)
    let G := completeProduct m n
    let a : Fin k := ⟨0, by omega⟩
    let v : G.Coloring (Fin k) := Coloring.mk (fun _ => a) (fun h => (noEdge _ _ h).elim)
    refine ⟨Total.ofNeighbors G v (fun _ _ => a) (fun _ _ => rfl) ?_ ?_, ?_⟩
    · intro x y hy
      exact (noEdge x y hy).elim
    · exact fun {x y} h => (noEdge x y h).elim
    · exact fun {x y} h => (noEdge x y h).elim

private theorem large_palette {m n : ℕ} (hm : Odd m) (hm₃ : 3 ≤ m) (hn : Odd n) (hn₅ : 5 ≤ n) :
    AVDColorable (completeProduct m n) ((m - 1) * (n - 1) + 2) := by
  obtain ⟨r, hr⟩ := hm
  have he : m = 2 * r + 1 := by omega
  subst m
  let _ : NeZero r := ⟨by omega⟩
  let _ : NeZero n := ⟨by omega⟩
  let _ : Fact (1 < n) := ⟨by omega⟩
  let i : Fin r := ⟨0, NeZero.pos r⟩
  let e : completeProduct (2 * r + 1) n ≃g OddDirectProductFactors.directProduct r n :=
    { toEquiv := (OddDirectProductFactors.row i).prodCongr (ZMod.finEquiv n).toEquiv
      map_rel_iff' := by
        intro x y
        change (OddDirectProductFactors.row i x.1 ≠ OddDirectProductFactors.row i y.1 ∧
          ZMod.finEquiv n x.2 ≠ ZMod.finEquiv n y.2) ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2
        simp only [ne_eq, (OddDirectProductFactors.row i).injective.eq_iff,
          (ZMod.finEquiv n).injective.eq_iff] }
  simpa only [Nat.add_sub_cancel] using
    avd_of_iso e (OddDirectProductFactors.avd_odd_product_large hn₅ hn)

private theorem nonsingleton_upper {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hm₃ : 3 ≤ m) (hn₃ : 3 ≤ n) :
    AVDColorable (completeProduct m n) ((m - 1) * (n - 1) + 2) := by
  by_cases hn₅ : 5 ≤ n
  · exact large_palette hm hm₃ hn hn₅
  by_cases hm₅ : 5 ≤ m
  · let e : completeProduct m n ≃g completeProduct n m :=
      { toEquiv := Equiv.prodComm _ _
        map_rel_iff' := fun {x y} =>
          (and_comm : (x.2 ≠ y.2 ∧ x.1 ≠ y.1) ↔ x.1 ≠ y.1 ∧ x.2 ≠ y.2) }
    simpa only [Nat.mul_comm (n - 1)] using avd_of_iso e (large_palette hn hn₃ hm hm₅)
  have hm' := Nat.odd_iff.mp hm
  have hn' := Nat.odd_iff.mp hn
  obtain rfl : m = 3 := by omega
  obtain rfl : n = 3 := by omega
  let e : completeProduct 3 3 ≃g K3DirectProduct.directProduct 3 :=
    { toEquiv := (Equiv.refl (Fin 3)).prodCongr (ZMod.finEquiv 3).toEquiv
      map_rel_iff' := by
        intro x y
        change (x.1 ≠ y.1 ∧ ZMod.finEquiv 3 x.2 ≠ ZMod.finEquiv 3 y.2) ↔
          x.1 ≠ y.1 ∧ x.2 ≠ y.2
        simp only [ne_eq, (ZMod.finEquiv 3).injective.eq_iff] }
  exact avd_of_iso e K3DirectProduct.avd_three

/-- The sharp palette threshold for the direct product of two odd complete graphs.
The product is edgeless when either factor has one vertex. In every other case the
threshold is the common vertex degree plus two. -/
theorem avd_odd_complete_product_iff {m n k : ℕ} (hm : Odd m) (hn : Odd n) :
    AVDColorable (completeProduct m n) k ↔
      (if m = 1 ∨ n = 1 then 1 else (m - 1) * (n - 1) + 2) ≤ k := by
  split_ifs with hs
  · exact singleton_palette hm hn hs
  have hm' := Nat.odd_iff.mp hm
  have hn' := Nat.odd_iff.mp hn
  have hm₃ : 3 ≤ m := by omega
  have hn₃ : 3 ≤ n := by omega
  constructor
  · intro hc
    let x : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let y : Fin m × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have hxy : (completeProduct m n).Adj x y :=
      ⟨fun h => Nat.zero_ne_one (congrArg Fin.val h), fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩
    simpa only [product_degree] using avd_adjacent_degree_lower_bound hxy
      ((product_degree x).trans (product_degree y).symm) hc
  · exact fun hk => avdColorable_mono hk (nonsingleton_upper hm hn hm₃ hn₃)

end OddCompleteProduct
