/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographCotreeSwap
   generality: I
   mirror-B: none(waiver:covered-by-laplacian-cospectrality-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonisomorphism and Laplacian preservation for cotree substitutions. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
import D5.S3.Combinatorics.SpectralGraph.Cographs.CographLaplacianSubstitution

/-!
# Nonisomorphism after replacing one child of a cotree node

A graph isomorphism matches the components of the graph at a union cut
and of its complement at a join cut. A replacement that changes one
child's isomorphism class lowers the multiplicity of the old class by one.

This is the step from a changed child to its parent for issue #35187.
-/

compile_only_with_mathlib

namespace D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

open SimpleGraph

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

def cutGraphIso (φ : G ≃g H) (join : Bool) :
    cutGraph G join ≃g cutGraph H join := by
  cases join
  · exact φ
  · exact ⟨φ.toEquiv, by
      intro u v
      change (φ u ≠ φ v ∧ ¬H.Adj (φ u) (φ v)) ↔ (u ≠ v ∧ ¬G.Adj u v)
      rw [φ.injective.ne_iff, φ.map_adj_iff]⟩

/-- Matching cut components inherit an isomorphism of the ambient induced
graphs, including at joins where the cut itself uses the complement. -/
private def cutChildIso (φ : G ≃g H) (join : Bool)
    (C : (cutGraph G join).ConnectedComponent) :
    G.induce C.supp ≃g H.induce ((cutGraphIso φ join).connectedComponentEquiv C).supp where
  toEquiv := ConnectedComponent.isoEquivSupp (cutGraphIso φ join) C
  map_rel_iff' := by
    intro u v
    cases join <;> exact φ.map_adj_iff

/-- At a common union or join cut, replacing one child by a nonisomorphic
graph changes the parent isomorphism class. The equivalence of cut components
tracks the replacement and matches every unchanged child up to isomorphism.
It need not agree with the permutation induced by an ambient isomorphism. -/
theorem not_iso_of_cut_child_swap [Finite V] [Finite W] (join : Bool)
    (replacement : (cutGraph G join).ConnectedComponent ≃
      (cutGraph H join).ConnectedComponent)
    (changed : (cutGraph G join).ConnectedComponent)
    (hchanged : ¬Nonempty (G.induce changed.supp ≃g H.induce (replacement changed).supp))
    (hothers : ∀ C, C ≠ changed →
      Nonempty (G.induce C.supp ≃g H.induce (replacement C).supp)) :
    ¬Nonempty (G ≃g H) := by
  classical
  let Source := (cutGraph G join).ConnectedComponent
  let Target := (cutGraph H join).ConnectedComponent
  let : Fintype Source := Fintype.ofFinite _
  let : Fintype Target := Fintype.ofFinite _
  let old := G.induce changed.supp
  let weight {X : Type} (K : SimpleGraph X) : ℕ := if Nonempty (old ≃g K) then 1 else 0
  have weight_eq {X Y : Type} {K : SimpleGraph X} {L : SimpleGraph Y} (e : K ≃g L) :
      weight K = weight L := by
    have h : Nonempty (old ≃g K) ↔ Nonempty (old ≃g L) :=
      ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩
    simp only [weight, h]
  let a (C : Source) := weight (G.induce C.supp)
  let b (D : Target) := weight (H.induce D.supp)
  rintro ⟨φ⟩
  have hiso : ∑ C : Source, a C = ∑ D : Target, b D :=
    Fintype.sum_equiv (cutGraphIso φ join).connectedComponentEquiv a b
      (fun C => weight_eq (cutChildIso φ join C))
  have hreindex : ∑ C : Source, b (replacement C) = ∑ D : Target, b D :=
    Fintype.sum_equiv replacement _ _ (fun _ => rfl)
  have hsum : ∑ C : Source, a C = ∑ C : Source, b (replacement C) :=
    hiso.trans hreindex.symm
  have hrest : ∑ C ∈ (Finset.univ : Finset Source).erase changed, a C =
      ∑ C ∈ (Finset.univ : Finset Source).erase changed, b (replacement C) := by
    apply Finset.sum_congr rfl
    intro C hC
    obtain ⟨e⟩ := hothers C (Finset.mem_erase.mp hC).1
    exact weight_eq e
  have ha : a changed = 1 := ite_eq_left ⟨Iso.refl⟩
  have hb : b (replacement changed) = 0 := ite_eq_right hchanged
  have hsplit :
      (∑ C ∈ (Finset.univ : Finset Source).erase changed, a C) + a changed =
        (∑ C ∈ (Finset.univ : Finset Source).erase changed, b (replacement C)) +
          b (replacement changed) :=
    (Finset.sum_erase_add _ a (Finset.mem_univ changed)).trans
      (hsum.trans (Finset.sum_erase_add _ (fun C => b (replacement C))
        (Finset.mem_univ changed)).symm)
  rw [hrest, ha, hb] at hsplit
  omega

private theorem cut_reachable_iff_of_induced_child_swap {H : SimpleGraph V} (join : Bool)
    (changed : (cutGraph G join).ConnectedComponent)
    (houtside : ∀ u v, u ∉ changed.supp ∨ v ∉ changed.supp → (G.Adj u v ↔ H.Adj u v))
    (hconnected : ((cutGraph H join).induce changed.supp).Connected) (u v : V) :
    (cutGraph G join).Reachable u v ↔ (cutGraph H join).Reachable u v := by
  have hcut (u v : V) (h : u ∉ changed.supp ∨ v ∉ changed.supp) :
      (cutGraph G join).Adj u v ↔ (cutGraph H join).Adj u v := by
    have hAdj := houtside u v h
    cases join
    · exact hAdj
    · change (u ≠ v ∧ ¬G.Adj u v) ↔ (u ≠ v ∧ ¬H.Adj u v)
      rw [hAdj]
  let A := cutGraph G join
  let B := cutGraph H join
  have transfer {K L : SimpleGraph V} (hedge : ∀ u v, K.Adj u v → L.Reachable u v)
      {u v : V} (h : K.Reachable u v) : L.Reachable u v := by
    have walk := (K.reachable_iff_reflTransGen u v).mp h
    clear h
    induction walk with
    | refl => exact .rfl
    | tail _ edge ih => exact ih.trans (hedge _ _ edge)
  change A.Reachable u v ↔ B.Reachable u v
  refine ⟨transfer (K := A) (L := B) ?_, transfer (K := B) (L := A) ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ changed.supp
    · have hy := (changed.mem_supp_congr_adj hxy).mp hx
      exact (hconnected.preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
        (Embedding.induce changed.supp).toHom
    · exact ((hcut x y (.inl hx)).mp hxy).reachable
  · intro x y hxy
    by_cases h : x ∉ changed.supp ∨ y ∉ changed.supp
    · exact ((hcut x y h).mpr hxy).reachable
    · push Not at h
      exact ConnectedComponent.exact (h.1.trans h.2.symm)

/-- A replacement on the same vertex set preserves the canonical cut
partition if it changes edges only inside the selected child and the new
child is connected in the cut graph. In particular, at a join the required
connectivity is in the complement of the replacement. -/
theorem not_iso_of_induced_child_swap [Finite V] {H : SimpleGraph V} (join : Bool)
    (changed : (cutGraph G join).ConnectedComponent)
    (houtside : ∀ u v, u ∉ changed.supp ∨ v ∉ changed.supp → (G.Adj u v ↔ H.Adj u v))
    (hconnected : ((cutGraph H join).induce changed.supp).Connected)
    (hchanged : ¬Nonempty (G.induce changed.supp ≃g H.induce changed.supp)) :
    ¬Nonempty (G ≃g H) := by
  let A := cutGraph G join
  let B := cutGraph H join
  have hreach := cut_reachable_iff_of_induced_child_swap join changed houtside hconnected
  let replacement : A.ConnectedComponent ≃ B.ConnectedComponent := Quot.congrRight hreach
  have hsupp (C : A.ConnectedComponent) : (replacement C).supp = C.supp := by
    induction C using ConnectedComponent.ind with
    | h c =>
      ext v
      change B.connectedComponentMk v = B.connectedComponentMk c ↔
        A.connectedComponentMk v = A.connectedComponentMk c
      simpa only [ConnectedComponent.eq] using (hreach v c).symm
  apply not_iso_of_cut_child_swap join replacement changed
  · rw [hsupp changed]
    exact hchanged
  · intro C hC
    rw [hsupp C]
    have hsame : G.induce C.supp = H.induce C.supp := by
      ext u v
      exact houtside u v (.inl fun hu => hC (C.eq_of_common_vertex u.property hu))
    rw [hsame]
    exact ⟨Iso.refl⟩

noncomputable section

open Classical in
def lapCharpoly [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  (G.lapMatrix ℤ).charpoly

theorem lapCharpoly_eq [Fintype V] (G : SimpleGraph V) [decEq : DecidableEq V]
    [decAdj : DecidableRel G.Adj] : lapCharpoly G = (G.lapMatrix ℤ).charpoly := by
  cases Subsingleton.elim decEq (Classical.decEq V)
  cases Subsingleton.elim decAdj (fun u v => Classical.propDecidable (G.Adj u v))
  rfl

open Classical in
theorem lap_charpoly_iso [Fintype V] [Fintype W] (e : G ≃g H) :
    lapCharpoly G = lapCharpoly H := by
  unfold lapCharpoly
  let R := Matrix.reindexAlgEquiv ℤ ℤ e.toEquiv
  have hdegree : R (G.degMatrix ℤ) = H.degMatrix ℤ := by
    change (Matrix.diagonal (fun v => (G.degree v : ℤ))).submatrix e.toEquiv.symm e.toEquiv.symm =
      Matrix.diagonal (fun v => (H.degree v : ℤ))
    rw [Matrix.submatrix_diagonal_equiv]
    congr 1
    funext v
    exact congrArg (fun d : ℕ => (d : ℤ)) (e.symm.degree_eq v)
  have hlap : R (G.lapMatrix ℤ) = H.lapMatrix ℤ := by
    simp only [lapMatrix, map_sub, hdegree, show R (G.adjMatrix ℤ) = H.adjMatrix ℤ
      from e.reindex_adjMatrix ℤ]
  rw [← hlap]
  exact (Matrix.charpoly_reindex e.toEquiv _).symm

/-- A disjoint sum of two graphs excluding induced four-vertex paths also excludes them. -/
theorem p4Free_sum {L : SimpleGraph V} {R : SimpleGraph W}
    (hL : L.IsP4Free) (hR : R.IsP4Free) : (L ⊕g R).IsP4Free := by
  intro a b c d hab hbc hcd hac had hbd
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all only [sum_adj, not_false_eq_true]
  · exact hL _ _ _ _ hab hbc hcd hac had hbd
  · exact hR _ _ _ _ hab hbc hcd hac had hbd

private theorem p4Free_cut (join : Bool) (h : G.IsP4Free) : (cutGraph G join).IsP4Free := by
  cases join
  · exact h
  · exact h.compl

private def assemble (join : Bool) (L : SimpleGraph V) (R : SimpleGraph W) :
    SimpleGraph (V ⊕ W) :=
  cutGraph (cutGraph L join ⊕g cutGraph R join) join

open Classical in
private def splitIso (join : Bool) (S : Set V)
    (hcross : ∀ (u : S) (v : (Sᶜ : Set V)), G.Adj u v ↔ join = true) :
    assemble join (G.induce S) (G.induce Sᶜ) ≃g G where
  toEquiv := Equiv.Set.sumCompl S
  map_rel_iff' := by
    have hSame (u v : V) : G.Adj u v ↔ u ≠ v ∧ (u ≠ v → G.Adj u v) :=
      ⟨fun h => ⟨h.ne, fun _ => h⟩, fun ⟨h, ha⟩ => ha h⟩
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        cases join
        · rfl
        · simpa [assemble, cutGraph, compl_adj, ← Subtype.coe_inj] using hSame u v
      | inr v =>
        rw [Equiv.Set.sumCompl_apply_inl, Equiv.Set.sumCompl_apply_inr, hcross]
        cases join <;> simp [assemble, cutGraph]
    | inr u =>
      cases v with
      | inl v =>
        rw [Equiv.Set.sumCompl_apply_inr, Equiv.Set.sumCompl_apply_inl, G.adj_comm, hcross]
        cases join <;> simp [assemble, cutGraph]
      | inr v =>
        cases join
        · rfl
        · simpa [assemble, cutGraph, compl_adj, ← Subtype.coe_inj] using hSame u v

open Classical in
private def replaceInduced (G : SimpleGraph V) (S : Set V) (L : SimpleGraph S) :
    SimpleGraph V where
  Adj u v := if h : u ∈ S ∧ v ∈ S then L.Adj ⟨u, h.1⟩ ⟨v, h.2⟩ else G.Adj u v
  symm.symm u v := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [hu, hv, false_and, and_false, and_self, dite_false, dite_true]
    all_goals exact Adj.symm
  loopless.irrefl u := by
    by_cases hu : u ∈ S <;> simp [hu]

private theorem replaceInduced_adj_outside (S : Set V) (L : SimpleGraph S)
    {u v : V} (h : u ∉ S ∨ v ∉ S) :
    G.Adj u v ↔ (replaceInduced G S L).Adj u v := by
  rcases h with h | h <;> simp [replaceInduced, h]

private theorem replaceInduced_induce (S : Set V) (L : SimpleGraph S) :
    (replaceInduced G S L).induce S = L := by
  ext u v
  simp [replaceInduced, u.property, v.property]

private theorem replaceInduced_induce_compl (S : Set V) (L : SimpleGraph S) :
    (replaceInduced G S L).induce Sᶜ = G.induce Sᶜ := by
  ext u v
  exact (replaceInduced_adj_outside S L (.inl u.property)).symm

open Classical in
private theorem assemble_lap_charpoly_eq [Fintype V] [Fintype W]
    {L L' : SimpleGraph V} (R : SimpleGraph W) (join : Bool)
    (h : lapCharpoly L = lapCharpoly L') :
    lapCharpoly (assemble join L R) = lapCharpoly (assemble join L' R) := by
  cases join
  · have hL := lapMatrix_charpoly_sum L R
    have hL' := lapMatrix_charpoly_sum L' R
    simp only [← lapCharpoly_eq] at hL hL'
    exact hL.trans ((congrArg (· * lapCharpoly R) h).trans hL'.symm)
  · have h' := lapMatrix_charpoly_join_eq (G := L) (G' := L') (H := R) (H' := R)
    simp only [← lapCharpoly_eq] at h'
    exact h' h trivial

private theorem connectivity_of_preserved_cut
    {K : SimpleGraph V} (join : Bool) (arity : Nontrivial (cutGraph G join).ConnectedComponent)
    (hreach : ∀ u v, (cutGraph G join).Reachable u v ↔ (cutGraph K join).Reachable u v) :
    (G.Connected ↔ K.Connected) ∧ (Gᶜ.Connected ↔ Kᶜ.Connected) := by
  obtain ⟨C, D, hCD⟩ := arity.exists_pair_ne
  obtain ⟨u, hu⟩ := C.nonempty_supp
  obtain ⟨v, hv⟩ := D.nonempty_supp
  let : Nonempty V := ⟨u⟩
  have hG : ¬(cutGraph G join).Connected := fun h =>
    hCD (hu.symm.trans ((ConnectedComponent.sound (h.preconnected u v)).trans hv))
  have hK : ¬(cutGraph K join).Connected := by
    intro h
    have huv := ConnectedComponent.sound ((hreach u v).mpr (h.preconnected u v))
    exact hCD (hu.symm.trans (huv.trans hv))
  cases join
  · exact ⟨iff_of_false hG hK, iff_of_true (G.connected_or_connected_compl.resolve_left hG)
      (K.connected_or_connected_compl.resolve_left hK)⟩
  · exact ⟨iff_of_true (G.connected_or_connected_compl.resolve_right hG)
      (K.connected_or_connected_compl.resolve_right hK), iff_of_false hG hK⟩

open Classical in
private theorem replace_child_step [Fintype V] (join : Bool)
    (arity : Nontrivial (cutGraph G join).ConnectedComponent)
    (C : (cutGraph G join).ConnectedComponent) (L : SimpleGraph C.supp)
    (hG : G.IsP4Free) (hL : L.IsP4Free)
    (hconn : (cutGraph L join).Connected)
    (hiso : ¬Nonempty (G.induce C.supp ≃g L))
    (hpoly : lapCharpoly (G.induce C.supp) = lapCharpoly L) :
    let K := replaceInduced G C.supp L
    K.IsP4Free ∧ ¬Nonempty (G ≃g K) ∧
    lapCharpoly G = lapCharpoly K ∧
    (G.Connected ↔ K.Connected) ∧ (Gᶜ.Connected ↔ Kᶜ.Connected) := by
  let K := replaceInduced G C.supp L
  have houtside {u v : V} := replaceInduced_adj_outside (G := G) C.supp L (u := u) (v := v)
  have hinduce : K.induce C.supp = L := replaceInduced_induce C.supp L
  have hcut : ((cutGraph K join).induce C.supp).Connected := by
    cases join
    · exact hinduce ▸ hconn
    · change (Kᶜ.induce C.supp).Connected
      rw [← compl_induce_eq_induce_compl, hinduce]
      exact hconn
  have hcross (u : C.supp) (v : (C.suppᶜ : Set V)) : G.Adj u v ↔ join = true :=
    Cotree.adj_iff_join_of_component_ne join (fun h => v.property (h.symm.trans u.property))
  let eG := splitIso join C.supp hcross
  let eK := splitIso (G := K) join C.supp
    (fun u v => (houtside (.inr v.property)).symm.trans (hcross u v))
  have hR : K.induce C.suppᶜ = G.induce C.suppᶜ := replaceInduced_induce_compl C.supp L
  have hchanged : ¬Nonempty (G.induce C.supp ≃g K.induce C.supp) := by
    rw [hinduce]
    exact hiso
  refine ⟨?_, not_iso_of_induced_child_swap join C (fun _ _ => houtside) hcut hchanged,
    ?_, connectivity_of_preserved_cut join arity
      (cut_reachable_iff_of_induced_child_swap join C (fun _ _ => houtside) hcut)⟩
  · have hp : (assemble join (K.induce C.supp) (K.induce C.suppᶜ)).IsP4Free := by
      rw [hinduce, hR]
      exact p4Free_cut join (p4Free_sum (p4Free_cut join hL) (p4Free_cut join (hG.induce _)))
    intro a b c d hab hbc hcd hac had hbd
    exact hp (eK.symm a) (eK.symm b) (eK.symm c) (eK.symm d)
      (eK.symm.map_adj_iff.mpr hab) (eK.symm.map_adj_iff.mpr hbc)
      (eK.symm.map_adj_iff.mpr hcd) (fun h => hac (eK.symm.map_adj_iff.mp h))
      (fun h => had (eK.symm.map_adj_iff.mp h)) (fun h => hbd (eK.symm.map_adj_iff.mp h))
  · calc
      _ = lapCharpoly (assemble join (G.induce C.supp) (G.induce C.suppᶜ)) :=
        (lap_charpoly_iso eG).symm
      _ = lapCharpoly (assemble join (K.induce C.supp) (K.induce C.suppᶜ)) := by
        rw [hinduce, hR]
        exact assemble_lap_charpoly_eq _ join hpoly
      _ = _ := lap_charpoly_iso eK

/-- A whole-subtree occurrence of a marked graph in a canonical cotree.
At a union root the marked graph is used directly. At a join root its
complement is used. The embedding records the chosen vertex labeling and the
inclusions into each successive ancestor. -/
inductive Occurrence {P : Type} (A : SimpleGraph P) (sign : Bool) :
    {V : Type} → {G : SimpleGraph V} → {kind : Option Bool} →
      Cotree G kind → (P ↪ V) → Prop
  | here {V : Type} {G : SimpleGraph V} (t : Cotree G (some sign))
      (e : cutGraph A sign ≃g G) : Occurrence A sign t e.toEquiv.toEmbedding
  | descend {V : Type} {G : SimpleGraph V} {join : Bool}
      {arity : Nontrivial (cutGraph G join).ConnectedComponent}
      {kind : (cutGraph G join).ConnectedComponent → Option Bool}
      {alternates : ∀ C, kind C ≠ some join}
      {child : ∀ C, Cotree (G.induce C.supp) (kind C)}
      (C : (cutGraph G join).ConnectedComponent) {e : P ↪ C.supp}
      (h : @Occurrence P A sign C.supp (G.induce C.supp) (kind C) (child C) e) :
      @Occurrence P A sign V G (some join) (Cotree.node join arity kind alternates child)
        (e.trans (Function.Embedding.subtype (· ∈ C.supp)))

open Classical in
private theorem mate_induction {P : Type} [Fintype P] [Nonempty P] {A B : SimpleGraph P}
    (hB : B.IsP4Free) (hAd : ¬ A.Connected) (hBd : ¬ B.Connected)
    (hAB : ¬Nonempty (A ≃g B)) (hABpoly : lapCharpoly A = lapCharpoly B)
    {sign : Bool} {kind : Option Bool} {t : Cotree G kind} {e : P ↪ V}
    (hAt : Occurrence A sign t e) :
    ∀ [Fintype V], G.IsP4Free →
      ∃ K : SimpleGraph V,
        K.IsP4Free ∧ ¬Nonempty (G ≃g K) ∧
        lapCharpoly G = lapCharpoly K ∧
        (G.Connected ↔ K.Connected) ∧ (Gᶜ.Connected ↔ Kᶜ.Connected) ∧
        K.comap e = cutGraph B sign ∧
        (∀ u v, u ∉ Set.range e ∨ v ∉ Set.range e → (G.Adj u v ↔ K.Adj u v)) := by
  induction hAt with
  | @here V G t e =>
    intro instV _
    let K := (cutGraph B sign).comap e.toEquiv.symm
    let f : cutGraph B sign ≃g K := (Iso.comap e.toEquiv.symm _).symm
    have hne : ¬Nonempty (cutGraph A sign ≃g cutGraph B sign) := by
      rintro ⟨g⟩
      cases sign
      · exact hAB ⟨g⟩
      · exact hAB ⟨by simpa [cutGraph] using cutGraphIso g true⟩
    have hpoly : lapCharpoly (cutGraph A sign) = lapCharpoly (cutGraph B sign) := by
      cases sign
      · exact hABpoly
      · have h' := lapMatrix_charpoly_compl_eq (G := A) (G' := B)
        simp only [← lapCharpoly_eq] at h'
        exact h' hABpoly
    have hconn : A.Connected ↔ B.Connected := iff_of_false hAd hBd
    have hcompl : Aᶜ.Connected ↔ Bᶜ.Connected :=
      iff_of_true (A.connected_or_connected_compl.resolve_left hAd)
        (B.connected_or_connected_compl.resolve_left hBd)
    have hstatus : ((cutGraph A sign).Connected ↔ (cutGraph B sign).Connected) ∧
        ((cutGraph A sign)ᶜ.Connected ↔ (cutGraph B sign)ᶜ.Connected) := by
      cases sign
      · exact ⟨hconn, hcompl⟩
      · simpa [cutGraph] using And.intro hcompl hconn
    refine ⟨K, (p4Free_cut sign hB).comap e.toEquiv.symm,
      fun ⟨g⟩ => hne ⟨e.trans (g.trans f.symm)⟩,
      (lap_charpoly_iso e).symm.trans (hpoly.trans (lap_charpoly_iso f)),
      e.connected_iff.symm.trans (hstatus.1.trans f.connected_iff),
      (cutGraphIso e true).connected_iff.symm.trans
        (hstatus.2.trans (cutGraphIso f true).connected_iff), ?_, ?_⟩
    · ext u v
      change (cutGraph B sign).Adj (e.toEquiv.symm (e.toEquiv u))
        (e.toEquiv.symm (e.toEquiv v)) ↔ _
      rw [e.toEquiv.symm_apply_apply, e.toEquiv.symm_apply_apply]
    · intro u v huv
      exact (huv.elim (fun hu => hu (e.toEquiv.surjective u))
        (fun hv => hv (e.toEquiv.surjective v))).elim
  | @descend V G join arity kind alternates child C e hSub ih =>
    intro instV hG
    obtain ⟨L, hL, hne, hpoly, hconn, hcompl, hrealize, hlocal⟩ := ih (hG.induce C.supp)
    let K := replaceInduced G C.supp L
    have hcut : (cutGraph L join).Connected := by
      cases join
      · exact hconn.mp C.connected_toSimpleGraph
      · apply hcompl.mp
        rw [compl_induce_eq_induce_compl]
        exact C.connected_toSimpleGraph
    obtain ⟨hp, hni, hlap, hc, hcc⟩ :=
      replace_child_step join arity C L hG hL hcut hne hpoly
    have hinduce : K.induce C.supp = L := replaceInduced_induce C.supp L
    refine ⟨K, hp, hni, hlap, hc, hcc, ?_, ?_⟩
    · change (K.induce C.supp).comap e = _
      rw [hinduce, hrealize]
    · intro u v huv
      by_cases h : u ∈ C.supp ∧ v ∈ C.supp
      · let u' : C.supp := ⟨u, h.1⟩
        let v' : C.supp := ⟨v, h.2⟩
        have hlift (w : C.supp) (hw : (w : V) ∉
            Set.range (e.trans (Function.Embedding.subtype (· ∈ C.supp)))) :
            w ∉ Set.range e := by
          rintro ⟨x, hx⟩
          exact hw ⟨x, congrArg Subtype.val hx⟩
        have hlocal' := hlocal u' v' (huv.imp (hlift u') (hlift v'))
        change (G.induce C.supp).Adj u' v' ↔ (K.induce C.supp).Adj u' v'
        rwa [hinduce]
      · exact replaceInduced_adj_outside C.supp L (not_and_or.mp h)

open Classical in
/-- Replacing a chosen occurrence of a disconnected cograph or its
complement by the matching member of a Laplacian-cospectral pair gives a
nonisomorphic cograph on the same carrier. The chosen embedding realizes the
replacement exactly, and every pair meeting its exterior retains adjacency.
Both graph and complement connectivity are preserved. -/
theorem exists_mate_of_occurrence {P : Type} [Fintype P] [Nonempty P] {A B : SimpleGraph P}
    (hB : B.IsP4Free) (hAd : ¬ A.Connected) (hBd : ¬ B.Connected)
    (hAB : ¬Nonempty (A ≃g B)) (hABpoly : (A.lapMatrix ℤ).charpoly = (B.lapMatrix ℤ).charpoly)
    {sign : Bool} {kind : Option Bool} {t : Cotree G kind} {e : P ↪ V}
    (hAt : Occurrence A sign t e) :
    ∀ [Fintype V], G.IsP4Free →
      ∃ K : SimpleGraph V,
        K.IsP4Free ∧ ¬Nonempty (G ≃g K) ∧
        (G.lapMatrix ℤ).charpoly = (K.lapMatrix ℤ).charpoly ∧
        (G.Connected ↔ K.Connected) ∧ (Gᶜ.Connected ↔ Kᶜ.Connected) ∧
        K.comap e = cutGraph B sign ∧
        (∀ u v, u ∉ Set.range e ∨ v ∉ Set.range e → (G.Adj u v ↔ K.Adj u v)) := by
  intro instV hG
  have hpoly : lapCharpoly A = lapCharpoly B := by
    simpa only [← lapCharpoly_eq] using hABpoly
  simpa only [lapCharpoly_eq] using mate_induction hB hAd hBd hAB hpoly hAt hG

end

end D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree
