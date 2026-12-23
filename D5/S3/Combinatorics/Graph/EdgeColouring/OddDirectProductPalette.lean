/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductPalette
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductPalette
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Assemble the base, shared and private colors into an AVD total palette. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.ResidualPrivateColors
import D5.S3.Combinatorics.Graph.EdgeColouring.SharedCutColor
import D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle.ProductColoring

/-! The three edge-color classes extend the base vertex coloring to a total coloring. -/

namespace OddDirectProductFactors

open SimpleGraph OddLexCycle

variable {r n : ℕ} [NeZero r] [NeZero n] [Fact (1 < n)]

private abbrev Residual (r n : ℕ) := Fin r × ColumnPermutation.Offset n

private abbrev Palette (r n : ℕ) :=
  ZMod (2 * r + 1) ⊕ Option (Residual r n × Bool)

private def rowIndex : Walecki.Row r ≃ ZMod (2 * r + 1) :=
  (row ⟨0, NeZero.pos r⟩).symm.trans (ZMod.finEquiv _).toEquiv

omit [NeZero r] in
private theorem double_injective :
    Function.Injective (fun a : ZMod (2 * r + 1) => a + a) := by
  have h : Odd (2 * r + 1) := ⟨r, rfl⟩
  have hinj : Function.Injective (fun a : ZMod (2 * r + 1) => 2 * a) :=
    (ZMod.unitOfCoprime 2 h.coprime_two_left).mulLeft.injective
  simpa only [two_mul] using hinj

omit [NeZero n] in
private theorem base_neighbor_unique (ho : Odd n) (w : ColumnPermutation.Witness n)
    {x y z : Vertex r n} (hy : (factorGraph ho w none).Adj x y)
    (hz : (factorGraph ho w none).Adj x z) (hrow : y.1 = z.1) : y = z := by
  have hxy := ((factorGraph_le ho w none) hy).1
  obtain ⟨c, _, hc⟩ := base_existsUnique_neighbor ho w x y.1 hxy
  have hy' : (factorGraph ho w none).Adj x (y.1, y.2) := hy
  have hz' : (factorGraph ho w none).Adj x (y.1, z.2) := by rw [hrow]; exact hz
  exact Prod.ext hrow ((hc _ hy').trans (hc _ hz').symm)

private theorem palette_exists (hn : 5 ≤ n) (ho : Odd n) :
    ∃ c : Total (directProduct r n) (Palette r n), c.AVD := by
  classical
  let G := directProduct r n
  let w := columnWitness hn ho
  let tag (e : Sym2 (Vertex r n)) : Factor r n :=
    if he : e ∈ G.edgeSet then (edge_existsUnique_factor ho w ⟨e,he⟩).choose else none
  have tag_spec {e : Sym2 (Vertex r n)} (he : e ∈ G.edgeSet) (t : Factor r n) :
      tag e = t ↔ e ∈ (factorGraph ho w t).edgeSet := by
    unfold tag
    rw [dite_eq_left he]
    have hs := (edge_existsUnique_factor ho w ⟨e,he⟩).choose_spec
    exact ⟨fun h => h ▸ hs.1, fun h => (hs.2 _ h).symm⟩
  have colors (t : Residual r n) := residual_private_colors hn ho t.1 t.2
  choose priv hpriv using colors
  let cut : (directProduct r n).Subgraph := sharedCuts hn ho
  let f (x y : Vertex r n) : Palette r n :=
    if s(x,y) ∈ cut.edgeSet then .inr none
    else match tag s(x,y) with
      | none => .inl (rowIndex x.1 + rowIndex y.1)
      | some t => .inr (some (t, priv t s(x,y)))
  have fsymm (x y : Vertex r n) : f x y = f y x := by
    unfold f
    rw [Sym2.eq_swap (a := y), add_comm (rowIndex y.1)]
  have fcut (x y : Vertex r n) : f x y = .inr none ↔ cut.Adj x y := by
    change _ ↔ s(x,y) ∈ cut.edgeSet
    unfold f
    split_ifs with h
    · exact iff_of_true rfl h
    · cases tag s(x,y) <;> simp [h]
  have fbase {x y : Vertex r n} (h : G.Adj x y) (a : ZMod (2 * r + 1)) :
      f x y = .inl a ↔ (factorGraph ho w none).Adj x y ∧ rowIndex x.1 + rowIndex y.1 = a := by
    change _ ↔ s(x,y) ∈ (factorGraph ho w none).edgeSet ∧ _
    rw [← tag_spec h]
    unfold f
    split_ifs with hc
    · have hb : tag s(x,y) ≠ none := fun htag =>
        Set.disjoint_left.mp (sharedCuts_disjoint_base hn ho) hc ((tag_spec h _).mp htag)
      simp [hb]
    · cases tag s(x,y) <;> simp
  have fprivate {x y : Vertex r n} (h : G.Adj x y) (t : Residual r n) (b : Bool) :
      f x y = .inr (some (t, b)) ↔ s(x,y) ∈ uncutEdges hn ho t.1 t.2 ∧ priv t s(x,y) = b := by
    change _ ↔ (s(x,y) ∈ (factorGraph ho w (some t)).edgeSet ∧
      s(x,y) ∉ (cutMatching hn ho t.1).edgeSet) ∧ _
    have hmem : (s(x,y) ∈ (factorGraph ho w (some t)).edgeSet ∧
        s(x,y) ∉ (cutMatching hn ho t.1).edgeSet) ↔
        tag s(x,y) = some t ∧ s(x,y) ∉ cut.edgeSet := by
      rw [tag_spec h]
      exact and_congr_right (fun he => not_congr (sharedCuts_residual_iff hn ho t.1 t.2 _ he).symm)
    rw [hmem]
    unfold f
    split_ifs with hc
    · simp [hc]
    · cases tag s(x,y) with
      | none => simp
      | some u =>
        simp only [hc, not_false_eq_true, and_true, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨rfl, h⟩ => ⟨rfl, h⟩, fun ⟨rfl, h⟩ => ⟨rfl, h⟩⟩
  let v : G.Coloring (Palette r n) := Coloring.mk
    (fun x => .inl (rowIndex x.1 + rowIndex x.1)) (by
      intro x y h he
      exact h.1 (rowIndex.injective (double_injective (Sum.inl.inj he))))
  have finj (x : Vertex r n) : Set.InjOn (f x) (G.neighborSet x) := by
    intro y hy z hz he
    change G.Adj x y at hy
    change G.Adj x z at hz
    cases hcolor : f x y with
    | inl a =>
      obtain ⟨hby, hy'⟩ := (fbase hy a).mp hcolor
      obtain ⟨hbz, hz'⟩ := (fbase hz a).mp (he.symm.trans hcolor)
      exact base_neighbor_unique ho w hby hbz
        (rowIndex.injective (add_left_cancel (hy'.trans hz'.symm)))
    | inr c =>
      cases c with
      | none =>
        have hcy := (fcut x y).mp hcolor
        have hcz := (fcut x z).mp (he.symm.trans hcolor)
        have hrow : x.1 ≠ none := fun hr => ((sharedCuts_coverage hn ho x).2.mpr hr) ⟨y, hcy⟩
        obtain ⟨a, _, ha⟩ := (sharedCuts_coverage hn ho x).1.mpr hrow
        exact (ha _ hcy).trans (ha _ hcz).symm
      | some u =>
        obtain ⟨t, b⟩ := u
        obtain ⟨hpy, hby⟩ := (fprivate hy t b).mp hcolor
        obtain ⟨hpz, hbz⟩ := (fprivate hz t b).mp (he.symm.trans hcolor)
        exact (hpriv t).1 x y z b hpy hpz hby hbz
  have finc {x y : Vertex r n} (h : G.Adj x y) : v x ≠ f x y := by
    intro he
    have ha := ((fbase h (rowIndex x.1 + rowIndex x.1)).mp he.symm).2
    exact h.1 (rowIndex.injective (add_left_cancel ha).symm)
  let C := Total.ofNeighbors G v f fsymm finj finc
  have support (x : Vertex r n) : C.colors x = insert (v x) (f x '' G.neighborSet x) :=
    Total.colors_ofNeighbors G v f fsymm finj finc x
  have missingCut (x : Vertex r n) : (Sum.inr none : Palette r n) ∉ C.colors x ↔ x.1 = none := by
    rw [support]
    change ¬ ((Sum.inr none : Palette r n) = v x ∨
      ∃ y, G.Adj x y ∧ f x y = .inr none) ↔ _
    rw [or_iff_right (by simp [v, Coloring.mk])]
    have he : (∃ y, G.Adj x y ∧ f x y = .inr none) ↔ ∃ y, cut.Adj x y := by
      simp only [fcut]
      exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, cut.adj_sub hy, hy⟩⟩
    rw [he]
    exact (sharedCuts_coverage hn ho x).2
  have missingPrivate (x : Vertex r n) (t : Residual r n) (b : Bool) :
      (Sum.inr (some (t,b)) : Palette r n) ∉ C.colors x ↔ privateOmitted hn ho t.1 t.2 x b := by
    rw [support]
    change ¬ ((Sum.inr (some (t,b)) : Palette r n) = v x ∨
      ∃ y, G.Adj x y ∧ f x y = .inr (some (t,b))) ↔ _
    rw [or_iff_right (by simp [v, Coloring.mk])]
    have he : (∃ y, G.Adj x y ∧ f x y = .inr (some (t,b))) ↔
        ∃ y, s(x,y) ∈ uncutEdges hn ho t.1 t.2 ∧ priv t s(x,y) = b := by
      exact ⟨fun ⟨y, hy, hy'⟩ => ⟨y, (fprivate hy t b).mp hy'⟩, fun ⟨y, hy⟩ => by
        have ha : G.Adj x y := (factorGraph_le ho w (some t)) hy.1.1
        exact ⟨y, ha, (fprivate ha t b).mpr hy⟩⟩
    rw [he]
    exact (hpriv t).2 x b
  refine ⟨C, ?_⟩
  intro x y hxy he
  by_cases hx : x.1 = none
  · exact hxy.1 (hx.trans ((missingCut y).mp (he ▸ (missingCut x).mpr hx)).symm)
  · obtain ⟨z, hz, _⟩ := (sharedCuts_coverage hn ho x).1.mpr hx
    have ha : G.Adj x z := cut.adj_sub hz
    cases ht : tag s(x,z) with
    | none => exact (Set.disjoint_left.mp (sharedCuts_disjoint_base hn ho) hz
        ((tag_spec ha _).mp ht)).elim
    | some t =>
      have hf := (tag_spec ha _).mp ht
      have hlocal := (sharedCuts_residual_iff hn ho t.1 t.2 _ hf).mp hz
      change (cutMatching hn ho t.1).Adj x z at hlocal
      have hsame (b : Bool) (hp : privateOmitted hn ho t.1 t.2 x b) : False := by
        have hpy := (missingPrivate y t b).mp (he ▸ (missingPrivate x t b).mpr hp)
        obtain ⟨_, _, h₁⟩ := hp
        obtain ⟨_, _, h₂⟩ := hpy
        have hxrow : x.1 = if b then row t.1 0 else row t.1 1 := by
          cases b <;> simpa using congrArg Prod.fst h₁
        have hyrow : y.1 = if b then row t.1 0 else row t.1 1 := by
          cases b <;> simpa using congrArg Prod.fst h₂
        exact hxy.1 (hxrow.trans hyrow.symm)
      rcases hlocal with ⟨hx, hz, hc⟩ | ⟨hz, hx, hc⟩
      · refine hsame true ⟨x.2, ?_, Prod.ext hx rfl⟩
        rwa [show cutEdge ho t.1 x.2 = s(x,z) from
          Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext hx.symm rfl, Prod.ext hz.symm hc.symm⟩)]
      · refine hsame false ⟨z.2, ?_, Prod.ext hx hc⟩
        rwa [show cutEdge ho t.1 z.2 = s(x,z) from
          Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext hz.symm rfl, Prod.ext hx.symm hc.symm⟩)]

private theorem palette_card :
    Fintype.card (Palette r n) = 2 * r * (n - 1) + 2 := by
  classical
  let S : Finset (ZMod n) := {0, 1}ᶜ
  let e : ColumnPermutation.Offset n ≃ ↥S := Equiv.subtypeEquivRight (by
    intro d
    simp [S])
  have hc : Fintype.card (ColumnPermutation.Offset n) = n - 2 := by
    rw [Fintype.card_congr e, Fintype.card_coe]
    change ({0, 1}ᶜ : Finset (ZMod n)).card = n - 2
    rw [Finset.card_compl, ZMod.card, Finset.card_pair (zero_ne_one : (0 : ZMod n) ≠ 1)]
  simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, ZMod.card,
    Fintype.card_fin, Fintype.card_bool, hc]
  have hn : 1 < n := Fact.out
  rw [show n - 1 = (n - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
  ring

/-- For an odd column order at least five, the native odd complete product has an
adjacent-vertex-distinguishing total coloring with two more colors than its degree. -/
theorem avd_odd_product_large (hn : 5 ≤ n) (ho : Odd n) :
    AVDColorable (directProduct r n) (2 * r * (n - 1) + 2) := by
  classical
  obtain ⟨c, hc⟩ := palette_exists (r := r) hn ho
  let f := (Fintype.equivFinOfCardEq (palette_card (r := r) (n := n))).toEmbedding
  exact ⟨c.recolor f, c.recolor_avd f hc⟩

end OddDirectProductFactors
