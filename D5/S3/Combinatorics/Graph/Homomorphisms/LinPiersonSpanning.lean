/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact pullbacks give spanning, and Burnside bounds the exceptional class proportion. -/

module

public import D5.S3.Combinatorics.Graph.Homomorphisms.PointDeterminingBlowup
public import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning.BurnsideBounds
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Sym.Card
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Spanning for Lin–Pierson's H-chromatic symmetric functions

Shao Yuan Lin and Laura Pierson ask in Question 4.2.10 whether, for almost
all isomorphism classes of simple targets of order n, the H-chromatic
symmetric functions of sources of order n span in degree n
([arXiv:2511.08665v1](https://arxiv.org/abs/2511.08665v1)). The functions
are due to Nancy Mae Eagles, Angele M. Foley, Alice Huang, Elene Karangozishvili,
and Annan Yu ([H-chromatic symmetric functions](https://doi.org/10.37236/10011)).

For a target of order m in degree n ≤ m, each ordinary monomial coefficient
of partition type λ equals the corresponding homomorphism fiber count times
(m − ℓ(λ))! and the product of the factorials of the positive part
multiplicities. These factors are nonzero, so the two coordinate systems give
the same spanning criterion. The labeling sum is homogeneous of degree n and
invariant under permuting the variables, since each term uses one variable per
source vertex and the sum uses every bijective labeling. When m ≥ n, every
degree-n partition fits in the m variables, so a coefficient for one monomial
per partition gives the degree-n symmetric-function coordinates.

Exact pullback counts generate the same row span by inversion over labeled
source graphs. David P. Sumner's deletion theorem
([Point determination in graphs](https://doi.org/10.1016/0012-365X(73)90109-X))
provides the induced bases for the blowups that give triangular exact
pullback rows. Counting false-twin classes bounds the number of nonspanning
targets in every order. The Burnside support estimate gives convergence of the
spanning proportion to one, an asymptotic upper bound on the failure
proportion, and an explicit bound from order 25.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- At most one new column is needed when adding a row to a separated family.
The new row can agree on the old columns with at most one old row. -/
private theorem exists_small_neighborhood_separator (hG : Function.Injective G.neighborSet)
    (rows : Finset V) :
    ∃ cols : Finset V, cols.card ≤ rows.card - 1 ∧
      ∀ ⦃x y⦄, x ∈ rows → y ∈ rows →
        (∀ z ∈ cols, G.Adj x z ↔ G.Adj y z) → x = y := by
  classical
  induction rows using Finset.induction_on with
  | empty =>
    exact ⟨∅, Nat.zero_le _, fun {_ _} hx => (Finset.notMem_empty _ hx).elim⟩
  | @insert a rows ha ih =>
    obtain ⟨cols, hcard, hsep⟩ := ih
    have extend (larger : Finset V) (hle : cols ⊆ larger)
        (hnew : ∀ y ∈ rows, (∀ z ∈ larger, G.Adj a z ↔ G.Adj y z) → a = y) :
        ∀ ⦃x y⦄, x ∈ insert a rows → y ∈ insert a rows →
          (∀ z ∈ larger, G.Adj x z ↔ G.Adj y z) → x = y := by
      intro x y hx hy heq
      rcases Finset.mem_insert.mp hx with h | hx
      · subst x
        rcases Finset.mem_insert.mp hy with h | hy
        · exact h.symm
        · exact hnew y hy heq
      · rcases Finset.mem_insert.mp hy with h | hy
        · subst y
          exact (hnew x hx fun z hz => (heq z hz).symm).symm
        · exact hsep hx hy fun z hz => heq z (hle hz)
    by_cases hagree : ∃ y ∈ rows, ∀ z ∈ cols, G.Adj a z ↔ G.Adj y z
    · obtain ⟨b, hb, hab⟩ := hagree
      have hab_ne : a ≠ b := fun h => ha (h ▸ hb)
      have hdiff : ∃ z, ¬ (G.Adj a z ↔ G.Adj b z) := by
        by_contra! heq
        exact hab_ne (hG (Set.ext heq))
      obtain ⟨z, hz⟩ := hdiff
      refine ⟨insert z cols, ?_, extend _ (Finset.subset_insert _ _) ?_⟩
      · have hpos := Finset.card_pos.mpr ⟨b, hb⟩
        have hnew := Finset.card_insert_le z cols
        rw [Finset.card_insert_of_notMem ha]
        omega
      · intro y hy heq
        have hyb : y = b :=
          hsep hy hb fun w hw => (heq w (Finset.mem_insert_of_mem hw)).symm.trans (hab w hw)
        subst y
        exact (hz (heq z (Finset.mem_insert_self _ _))).elim
    · refine ⟨cols, ?_, extend cols (fun _ hx => hx) ?_⟩
      · rw [Finset.card_insert_of_notMem ha]
        omega
      · intro y hy heq
        exact (hagree ⟨y, hy, heq⟩).elim

/-- Sumner's deletion theorem for finite point-determining simple graphs. -/
theorem exists_delete_vertex_neighborSet_injective [Finite V] [Nonempty V]
    (hG : Function.Injective G.neighborSet) :
    ∃ v : V, Function.Injective (G.induce {w : V | w ≠ v}).neighborSet := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨cols, hcard, hsep⟩ := exists_small_neighborhood_separator hG Finset.univ
  have hpos : 0 < (Finset.univ : Finset V).card := Finset.card_pos.mpr Finset.univ_nonempty
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show cols.card < (Finset.univ : Finset V).card by omega)
  refine ⟨v, fun x y heq => Subtype.ext (hsep (Finset.mem_univ _) (Finset.mem_univ _) ?_)⟩
  intro z hz
  have hzv : z ≠ v := fun h => hv (h ▸ hz)
  exact Set.ext_iff.mp heq ⟨z, hzv⟩

/-- Every positive order up to the order of a finite point-determining simple
graph occurs among its induced point-determining subgraphs. -/
theorem exists_induce_card_neighborSet_injective [Finite V]
    (hG : Function.Injective G.neighborSet) {k : ℕ} (hk : 0 < k) (hkV : k ≤ Nat.card V) :
    ∃ s : Finset V, s.card = k ∧ Function.Injective (G.induce (s : Set V)).neighborSet := by
  classical
  let := Fintype.ofFinite V
  have find_subset (s : Finset V) : k ≤ s.card →
      Function.Injective (G.induce (s : Set V)).neighborSet →
      ∃ t : Finset V, t ⊆ s ∧ t.card = k ∧
        Function.Injective (G.induce (t : Set V)).neighborSet := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hks hs
      by_cases heq : s.card = k
      · exact ⟨s, Finset.Subset.refl _, heq, hs⟩
      have hpos : 0 < s.card := hk.trans_le hks
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      let : Nonempty (↑(s : Set V)) := ⟨⟨x, hx⟩⟩
      obtain ⟨v, hv⟩ := exists_delete_vertex_neighborSet_injective hs
      have herase : Function.Injective (G.induce (s.erase v.val : Set V)).neighborSet := by
        intro a b hab
        have ha := Finset.mem_erase.mp a.property
        have hb := Finset.mem_erase.mp b.property
        let a' : {w : (s : Set V) | w ≠ v} :=
          ⟨⟨a.val, ha.2⟩, fun h => ha.1 (congrArg Subtype.val h)⟩
        let b' : {w : (s : Set V) | w ≠ v} :=
          ⟨⟨b.val, hb.2⟩, fun h => hb.1 (congrArg Subtype.val h)⟩
        have hab' : a' = b' := hv (Set.ext fun z => by
          have hz : z.val.val ∈ s.erase v.val :=
            Finset.mem_erase.mpr ⟨fun h => z.property (Subtype.ext h), z.val.property⟩
          exact Set.ext_iff.mp hab ⟨z.val.val, hz⟩)
        exact Subtype.ext (congrArg (fun w => w.val.val) hab')
      have hkerase : k ≤ (s.erase v.val).card := by
        have hcard := Finset.card_erase_add_one v.property
        omega
      obtain ⟨t, hts, ht, hinj⟩ :=
        ih _ (Finset.erase_ssubset v.property) hkerase herase
      exact ⟨t, hts.trans (Finset.erase_subset _ _), ht, hinj⟩
  have huniv : Function.Injective (G.induce (↑(Finset.univ : Finset V) : Set V)).neighborSet := by
    intro x y heq
    exact Subtype.ext (hG (Set.ext fun z =>
      Set.ext_iff.mp heq ⟨z, Finset.mem_univ z⟩))
  obtain ⟨s, _, hcard, hsep⟩ := find_subset Finset.univ (by simpa using hkV) huniv
  exact ⟨s, hcard, hsep⟩


end SimpleGraph

namespace D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning

open PointDeterminingBlowup LinPiersonClone
open scoped BigOperators

variable {V W : Type*} [Finite V] {n : ℕ}

/-- Homomorphism fiber counts in the scaled monomial coordinates of the paper. -/
noncomputable def homRow (H : SimpleGraph W) (G : SimpleGraph V) (n : ℕ) :
    n.Partition → ℚ :=
  fun p ↦ Nat.card {f : V → W // G ≤ H.comap f ∧ fiberSizes f = p.parts}

/-- The entries count functions whose pullback is exactly the specified graph. -/
noncomputable def fullRow (H : SimpleGraph W) (G : SimpleGraph V) (n : ℕ) :
    n.Partition → ℚ :=
  fun p ↦ Nat.card {f : V → W // H.comap f = G ∧ fiberSizes f = p.parts}

private theorem homRow_sum_fullRow [Finite W] (H : SimpleGraph W) (G : SimpleGraph V) (n : ℕ) :
    let := Fintype.ofFinite (SimpleGraph V)
    haveI := Classical.propDecidable
    homRow H G n = ∑ F : SimpleGraph V, if G ≤ F then fullRow H F n else 0 := by
  classical
  let := Fintype.ofFinite (SimpleGraph V)
  ext p
  simp only [Finset.sum_apply, homRow]
  let pullback : {f : V → W // G ≤ H.comap f ∧ fiberSizes f = p.parts} → SimpleGraph V :=
    fun f ↦ H.comap f.val
  let e (F : SimpleGraph V) (h : G ≤ F) :
      {f // pullback f = F} ≃ {f : V → W // H.comap f = F ∧ fiberSizes f = p.parts} :=
    { toFun := fun f ↦ ⟨f.val.val, f.property, f.val.property.2⟩
      invFun := fun f ↦ ⟨⟨f.val, f.property.1.symm ▸ h, f.property.2⟩, f.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv pullback), Nat.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : G ≤ F
  · rw [ite_eq_left h, Nat.card_congr (e F h), fullRow]
  · have : IsEmpty {f // pullback f = F} :=
      ⟨fun f ↦ h (f.property ▸ f.val.property.1)⟩
    rw [ite_eq_right h, Nat.card_eq_zero.mpr (Or.inl inferInstance), Nat.cast_zero]
    rfl

/-- Ordinary and exact pullback counts have the same span on the entire
labeled source domain, for every finite target. -/
theorem span_homRow_eq_span_fullRow [Finite W] (H : SimpleGraph W) (n : ℕ) :
    Submodule.span ℚ (Set.range (fun G : SimpleGraph V ↦ homRow H G n)) =
      Submodule.span ℚ (Set.range (fun G : SimpleGraph V ↦ fullRow H G n)) := by
  classical
  let := Fintype.ofFinite (SimpleGraph V)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨G, rfl⟩
    change homRow H G n ∈ _
    rw [homRow_sum_fullRow]
    apply Submodule.sum_mem
    intro F _
    split_ifs
    · exact Submodule.subset_span ⟨F, rfl⟩
    · exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨G, rfl⟩
    induction G using WellFoundedGT.induction with
    | ind G ih =>
      let higher := ∑ F : SimpleGraph V, if G < F then fullRow H F n else 0
      have hsum : homRow H G n = fullRow H G n + higher := by
        rw [homRow_sum_fullRow]
        unfold higher
        have split (F : SimpleGraph V) :
            (if G ≤ F then fullRow H F n else 0) =
              (if F = G then fullRow H G n else 0) +
                (if G < F then fullRow H F n else 0) := by
          by_cases h : F = G
          · subst F
            simp
          · simp [h, Ne.symm h, lt_iff_le_and_ne]
        simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hhigher : higher ∈ Submodule.span ℚ
          (Set.range (fun F : SimpleGraph V ↦ homRow H F n)) := by
        apply Submodule.sum_mem
        intro F _
        split_ifs with h
        · exact ih F h
        · exact Submodule.zero_mem _
      have hrow : homRow H G n ∈ Submodule.span ℚ
          (Set.range (fun F : SimpleGraph V ↦ homRow H F n)) :=
        Submodule.subset_span ⟨G, rfl⟩
      have hdiff := Submodule.sub_mem _ hrow hhigher
      change fullRow H G n ∈ Submodule.span ℚ (Set.range (fun F : SimpleGraph V ↦ homRow H F n))
      rw [hsum, add_sub_cancel_right] at hdiff
      exact hdiff

private theorem fiberSizes_card (f : V → W) :
    (fiberSizes f).card = Nat.card (Set.range f) := by
  let := Fintype.ofFinite (Set.range f)
  unfold fiberSizes
  rw [Multiset.card_map]
  change (Finset.univ : Finset (Set.range f)).card = _
  rw [Finset.card_univ, Nat.card_eq_fintype_card]

private theorem fiberSizes_relabel {V' W' : Type*} [Finite V'] (e : V ≃ V') (d : W ≃ W')
    (f : V → W) : fiberSizes (d ∘ f ∘ e.symm) = fiberSizes f := by
  let g : V' → W' := d ∘ f ∘ e.symm
  let imageEquiv : Set.range f ≃ Set.range g :=
    { toFun := fun w ↦ ⟨d w.val, by
        obtain ⟨x, hx⟩ := w.property
        exact ⟨e x, by simp [g, hx]⟩⟩
      invFun := fun w ↦ ⟨d.symm w.val, by
        obtain ⟨x, hx⟩ := w.property
        exact ⟨e.symm x, by simp [g, ← hx]⟩⟩
      left_inv := fun w ↦ Subtype.ext (d.symm_apply_apply w.val)
      right_inv := fun w ↦ Subtype.ext (d.apply_symm_apply w.val) }
  let := Fintype.ofFinite (Set.range f)
  let := Fintype.ofFinite (Set.range g)
  have h (w : Set.range f) :
      Nat.card {x // g x = (imageEquiv w).val} = Nat.card {x // f x = w.val} :=
    Nat.card_congr (e.symm.subtypeEquiv fun x ↦ d.injective.eq_iff)
  change Finset.univ.val.map (fun w : Set.range g => Nat.card {x // g x = w.val}) = _
  rw [← Multiset.map_univ_val_equiv imageEquiv, Multiset.map_map]
  exact Multiset.map_congr rfl fun w _ ↦ h w

private theorem homRow_target_iso {W' : Type*} [Finite W'] {H : SimpleGraph W}
    {H' : SimpleGraph W'} (e : H ≃g H') (G : SimpleGraph V) (n : ℕ) :
    homRow H G n = homRow H' G n := by
  ext p
  unfold homRow
  congr 1
  exact Nat.card_congr
    ((Equiv.refl V).arrowCongr e.toEquiv |>.subtypeEquiv fun f ↦ by
      have hsize := fiberSizes_relabel (Equiv.refl V) e.toEquiv f
      have hcomap : H'.comap (e ∘ f) = H.comap f := by
        rw [← SimpleGraph.comap_comap]
        exact congrArg (SimpleGraph.comap f) (SimpleGraph.Embedding.comap_eq e.toRelEmbedding)
      change (_ ∧ _) ↔ G ≤ H'.comap (e ∘ f) ∧ fiberSizes (e ∘ f) = p.parts
      change fiberSizes (e ∘ f) = fiberSizes f at hsize
      rw [hcomap, hsize])

private theorem fullRow_source_relabel {V' : Type*} [Finite V'] (e : V' ≃ V)
    (H : SimpleGraph W) (G : SimpleGraph V) (n : ℕ) :
    fullRow H (G.comap e) n = fullRow H G n := by
  ext p
  unfold fullRow
  congr 1
  symm
  exact Nat.card_congr
    (e.symm.arrowCongr (Equiv.refl W) |>.subtypeEquiv fun f ↦ by
      have hsize := fiberSizes_relabel e.symm (Equiv.refl W) f
      have hcomap : (H.comap f).comap e = G.comap e ↔ H.comap f = G := by
        constructor
        · intro h
          ext x y
          obtain ⟨x, rfl⟩ := e.surjective x
          obtain ⟨y, rfl⟩ := e.surjective y
          exact Iff.of_eq (congrFun₂ (congrArg SimpleGraph.Adj h) x y)
        · exact congrArg (SimpleGraph.comap e)
      change (_ ∧ _) ↔ H.comap (f ∘ e) = G.comap e ∧ fiberSizes (f ∘ e) = p.parts
      rw [← SimpleGraph.comap_comap, hcomap]
      change fiberSizes (f ∘ e) = fiberSizes f at hsize
      rw [hsize])

/-- Spanning in the partition coordinates for all sources of order n. -/
def Spans (H : SimpleGraph W) (n : ℕ) : Prop :=
  Submodule.span ℚ (Set.range (fun G : SimpleGraph (Fin n) ↦ homRow H G n)) = ⊤

private theorem parts_card_le (p : n.Partition) : p.parts.card ≤ n := by
  obtain ⟨c, rfl⟩ := Nat.Partition.ofComposition_surj p
  exact c.length_le

/-- For each partition there is an actual labeled source with positive exact
count in that column and zeros at every other column of no greater length. -/
private theorem exists_triangularRow [Finite W] (H : SimpleGraph W)
    (hH : Function.Injective H.neighborSet) (hn : n ≤ Nat.card W) (p : n.Partition) :
    ∃ G : SimpleGraph (Fin n), 0 < fullRow H G n p ∧
      ∀ q : n.Partition, q.parts.card ≤ p.parts.card → q ≠ p → fullRow H G n q = 0 := by
  classical
  obtain ⟨c, rfl⟩ := Nat.Partition.ofComposition_surj p
  let p := Nat.Partition.ofComposition n c
  have hlen : p.parts.card = c.length := rfl
  have hs : ∃ s : Finset W, s.card = c.length ∧
      Function.Injective (H.induce (s : Set W)).neighborSet := by
    by_cases hc : 0 < c.length
    · exact SimpleGraph.exists_induce_card_neighborSet_injective hH hc
        (hlen ▸ (parts_card_le p).trans hn)
    · refine ⟨∅, by simpa using Nat.eq_zero_of_not_pos hc |>.symm, ?_⟩
      intro x
      exact (Finset.notMem_empty x.val x.property).elim
  obtain ⟨s, hs, hpd⟩ := hs
  let e : (s : Set W) ≃ Fin c.length := s.equivFin.trans (finCongr hs)
  let m := c.blocksFun ∘ e
  have hm (i) : 0 < m i := c.blocks_pos (c.blocksFun_mem_blocks (e i))
  have hparts : (letI := Fintype.ofFinite (s : Set W); Finset.univ.val.map m) =
      p.parts := by
    let := Fintype.ofFinite (s : Set W)
    change Finset.univ.val.map (c.blocksFun ∘ e) = (c.blocks : Multiset ℕ)
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Finset.val_univ_fin,
      Multiset.map_coe, ← List.ofFn_eq_map, Composition.ofFn_blocksFun]
  let B := blowup (H.induce (s : Set W)) m
  have hcard : Nat.card (Σ i, Fin (m i)) = n := by
    let := Fintype.ofFinite (s : Set W)
    rw [Nat.card_sigma]
    simp only [Nat.card_fin]
    exact (Fintype.sum_equiv e _ c.blocksFun (fun _ ↦ rfl)).trans c.sum_blocksFun
  let := Fintype.ofFinite (Σ i, Fin (m i))
  let label : Fin n ≃ (Σ i, Fin (m i)) :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)).symm
  refine ⟨B.comap label, ?_, ?_⟩
  · rw [fullRow_source_relabel, fullRow]
    change 0 < (Nat.card {f : (Σ i, Fin (m i)) → W //
      H.comap f = B ∧ fiberSizes f = p.parts} : ℚ)
    rw [← hparts]
    exact_mod_cast blowup_fiberSizes_pos hm (SimpleGraph.Embedding.induce (G := H) (s : Set W))
  · intro q hq hne
    rw [fullRow_source_relabel, fullRow]
    have hempty : IsEmpty {f : (Σ i, Fin (m i)) → W //
        H.comap f = B ∧ fiberSizes f = q.parts} := ⟨fun ⟨f, hf, hprofile⟩ ↦ by
      obtain ⟨hlower, hsame⟩ := blowup_fiberSizes hm hpd hf
      have hrange := (fiberSizes_card f).symm.trans (congrArg Multiset.card hprofile)
      have hbase : Nat.card (s : Set W) = p.parts.card := by
        rw [Nat.card_congr e, Nat.card_fin, hlen]
      have heq := (hrange.trans_le (hq.trans_eq hbase.symm)).antisymm hlower
      exact hne (Nat.Partition.ext (hprofile.symm.trans ((hsame heq).trans hparts)))⟩
    exact_mod_cast Nat.card_eq_zero.mpr (Or.inl hempty)

/-- Every finite point-determining target spans in degree at most its order.
All source graphs in that degree are available, including the empty graph in degree zero. -/
theorem spans_of_neighborSet_injective [Finite W] (H : SimpleGraph W)
    (hH : Function.Injective H.neighborSet) (hn : n ≤ Nat.card W) : Spans H n := by
  classical
  unfold Spans
  rw [span_homRow_eq_span_fullRow]
  let S := Submodule.span ℚ (Set.range (fun G : SimpleGraph (Fin n) ↦ fullRow H G n))
  change S = ⊤
  have coordinate (p : n.Partition) : Pi.single p (1 : ℚ) ∈ S := by
    induction hd : n - p.parts.card using Nat.strong_induction_on generalizing p with
    | h k ih =>
      obtain ⟨G, hdiag, hzero⟩ := exists_triangularRow H hH hn p
      let row := fullRow H G n
      have hrow : row ∈ S := Submodule.subset_span ⟨G, rfl⟩
      have htail : (∑ q ∈ Finset.univ.filter (fun q : n.Partition ↦ p.parts.card < q.parts.card),
          Pi.single q (row q)) ∈ S := by
        apply Submodule.sum_mem
        intro q hq
        have hlt := (Finset.mem_filter.mp hq).2
        have hp := parts_card_le p
        have hq := parts_card_le q
        have hqmem := ih (n - q.parts.card) (by omega) q rfl
        convert S.smul_mem (row q) hqmem using 1
        ext r
        by_cases hr : r = q <;> simp [hr]
      have hsplit : row = Pi.single p (row p) +
          ∑ q ∈ Finset.univ.filter (fun q : n.Partition ↦ p.parts.card < q.parts.card),
            Pi.single q (row q) := by
        ext q
        rw [Pi.add_apply, Finset.sum_apply]
        by_cases hgt : p.parts.card < q.parts.card
        · have hne : q ≠ p := fun h ↦ (lt_irrefl _) (h ▸ hgt)
          rw [Finset.sum_eq_single_of_mem q (by simp [hgt])
            (fun r _ hr ↦ Pi.single_eq_of_ne (Ne.symm hr) _)]
          simp [Pi.single_eq_of_ne hne]
        · have hsum : (∑ r ∈ Finset.univ.filter
              (fun r : n.Partition ↦ p.parts.card < r.parts.card), Pi.single r (row r) q) = 0 :=
            Finset.sum_eq_zero fun r hr ↦ Pi.single_eq_of_ne
              (fun (h : q = r) ↦ hgt (by simpa only [h] using (Finset.mem_filter.mp hr).2)) _
          rw [hsum, add_zero]
          by_cases heq : q = p
          · subst q
            simp
          · rw [Pi.single_eq_of_ne heq]
            exact hzero q (Nat.le_of_not_gt hgt) heq
      have hsingle : Pi.single p (row p) ∈ S := by
        have h := S.sub_mem hrow htail
        nth_rw 1 [hsplit] at h
        rw [add_sub_cancel_right] at h
        exact h
      convert S.smul_mem (row p)⁻¹ hsingle using 1
      ext q
      have hne : row p ≠ 0 := ne_of_gt hdiag
      by_cases h : q = p <;> simp [h, hne]
  apply top_unique
  intro f _
  rw [← Finset.univ_sum_single f]
  apply Submodule.sum_mem
  intro p _
  convert S.smul_mem (f p) (coordinate p) using 1
  ext q
  by_cases h : q = p <;> simp [h]

noncomputable section Coefficients

open Finset

private def fiberExponent (f : Fin n → W) (w : W) : ℕ :=
  Nat.card {v : Fin n // f v = w}

private def exponentMultiset {A : Type*} [Fintype A] (a : A → ℕ) : Multiset ℕ :=
  Finset.univ.val.map a

private theorem count_exponentMultiset {A : Type*} [Fintype A] (a : A → ℕ) (j : ℕ) :
    (exponentMultiset a).count j = Nat.card {x : A // a x = j} := by
  classical
  rw [exponentMultiset, Multiset.count_map, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp [eq_comm]

private theorem fiberSizes_eq_positive_exponents [Fintype W] (f : Fin n → W) :
    fiberSizes f = (exponentMultiset (fiberExponent f)).filter (0 < ·) := by
  classical
  have hpos (w : W) : 0 < fiberExponent f w ↔ w ∈ Set.range f := by
    rw [fiberExponent, Nat.card_pos_iff]
    exact ⟨fun h => let ⟨⟨v, hv⟩⟩ := h.1; ⟨v, hv⟩,
      fun ⟨v, hv⟩ => ⟨⟨⟨v, hv⟩⟩, inferInstance⟩⟩
  rw [exponentMultiset, Multiset.filter_map]
  have hs : (Finset.univ : Finset W).filter (fun w => 0 < fiberExponent f w) =
      Finset.univ.filter (fun w => w ∈ Set.range f) := by
    ext w
    simp [hpos]
  change _ = ((Finset.univ.filter (fun w => 0 < fiberExponent f w)).val).map _
  rw [hs]
  let _ := Fintype.ofFinite (Set.range f)
  change (Finset.univ : Finset (Set.range f)).val.map
      (Subtype.restrict _ (fiberExponent f)) = _
  exact Finset.univ_val_map_subtype_restrict (fiberExponent f) (· ∈ Set.range f)

private def paddedParts (m : ℕ) (p : n.Partition) : Multiset ℕ :=
  Multiset.replicate (m - p.parts.card) 0 + p.parts

private theorem exponentMultiset_card {A : Type*} [Fintype A] (a : A → ℕ) :
    (exponentMultiset a).card = Fintype.card A := by
  rw [exponentMultiset, Multiset.card_map]
  exact Finset.card_univ

private theorem eq_paddedParts_iff {s : Multiset ℕ} {m : ℕ} {p : n.Partition}
    (hs : s.card = m) :
    s = paddedParts m p ↔ s.filter (0 < ·) = p.parts := by
  have hparts : p.parts.filter (0 < ·) = p.parts :=
    Multiset.filter_eq_self.mpr fun _ h => p.parts_pos h
  constructor
  · intro h
    rw [h, paddedParts, Multiset.filter_add, hparts]
    rw [Multiset.filter_eq_nil.mpr (fun _ hj => by
      rw [Multiset.eq_of_mem_replicate hj]
      exact Nat.lt_irrefl _), zero_add]
  · intro h
    let zeros := s.filter (fun j => ¬ 0 < j)
    have hsplit : p.parts + zeros = s := h ▸ Multiset.filter_add_not (0 < ·) s
    have hc := congrArg Multiset.card hsplit
    rw [Multiset.card_add, hs] at hc
    have hzcard : zeros.card = m - p.parts.card := by omega
    have hz : zeros = Multiset.replicate zeros.card 0 := by
      apply Multiset.eq_replicate_card.mpr
      intro j hj
      exact Nat.eq_zero_of_not_pos (Multiset.mem_filter.mp hj).2
    rw [← hsplit, add_comm, hz, hzcard, paddedParts]

/-- A representative monomial of the partition type, padded by unused labels. -/
@[no_expose] def partitionExponent (m : ℕ) (hm : n ≤ m) (p : n.Partition) : Fin m → ℕ :=
  let l := (paddedParts m p).toList
  have hc : l.length = m := by
    rw [Multiset.length_toList, paddedParts, Multiset.card_add, Multiset.card_replicate]
    exact Nat.sub_add_cancel ((parts_card_le p).trans hm)
  fun i => l.get (i.cast hc.symm)

private theorem exponentMultiset_partitionExponent (m : ℕ) (hm : n ≤ m) (p : n.Partition) :
    exponentMultiset (partitionExponent m hm p) = paddedParts m p := by
  let l := (paddedParts m p).toList
  have hc : l.length = m := by
    rw [Multiset.length_toList, paddedParts, Multiset.card_add, Multiset.card_replicate]
    exact Nat.sub_add_cancel ((parts_card_le p).trans hm)
  change Finset.univ.val.map (l.get ∘ (finCongr hc.symm)) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Finset.val_univ_fin,
    Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get]
  exact Multiset.coe_toList _

private theorem exponentMultiset_fiberExponent_iff [Fintype W] (f : Fin n → W)
    (p : n.Partition) :
    exponentMultiset (fiberExponent f) = paddedParts (Fintype.card W) p ↔
      fiberSizes f = p.parts := by
  rw [eq_paddedParts_iff (exponentMultiset_card _), fiberSizes_eq_positive_exponents]

private abbrev exponentLabelings {A B : Type*} (a : A → ℕ) (b : B → ℕ) :=
  {e : A ≃ B // ∀ x, b (e x) = a x}

private theorem exponentMultiset_eq_of_labeling {A B : Type*} [Fintype A] [Fintype B]
    {a : A → ℕ} {b : B → ℕ} (e : exponentLabelings a b) :
    exponentMultiset a = exponentMultiset b := by
  have h : a = b ∘ e.val := funext fun x => (e.property x).symm
  rw [exponentMultiset, exponentMultiset, h, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- The number of labelings that give a fixed monomial from a homomorphism
of the given fiber type. The zero exponents account for unused target labels. -/
def monomialScale (m : ℕ) (p : n.Partition) : ℚ :=
  ((m - p.parts.card).factorial : ℚ) *
    ∏ j ∈ p.parts.toFinset, ((p.parts.count j).factorial : ℚ)

private theorem monomialScale_ne_zero (m : ℕ) (p : n.Partition) :
    monomialScale m p ≠ 0 := by
  unfold monomialScale
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast Nat.factorial_ne_zero _)

private theorem card_labelings [Fintype W] (f : Fin n → W) (p : n.Partition)
    (hm : n ≤ Fintype.card W) (hf : fiberSizes f = p.parts) :
    (Nat.card (exponentLabelings (fiberExponent f) (partitionExponent _ hm p)) : ℚ) =
      monomialScale (Fintype.card W) p := by
  classical
  let m := Fintype.card W
  let a := fiberExponent f
  let b := partitionExponent m hm p
  have hb : exponentMultiset b = paddedParts m p := exponentMultiset_partitionExponent m hm p
  have hab : exponentMultiset a = exponentMultiset b :=
    ((exponentMultiset_fiberExponent_iff f p).mpr hf).trans hb.symm
  have hcard (j : ℕ) : Nat.card {x // a x = j} = Nat.card {y // b y = j} := by
    rw [← count_exponentMultiset, ← count_exponentMultiset, hab]
  let e : W ≃ Fin m := Equiv.ofFiberEquiv fun j =>
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard j)
  have he (x : W) : b (e x) = a x := Equiv.ofFiberEquiv_map _ x
  let labelEquiv : exponentLabelings a b ≃ {g : Equiv.Perm (Fin m) // b ∘ g = b} :=
    { toFun := fun l => ⟨e.symm.trans l.val, funext fun y =>
        (l.property (e.symm y)).trans ((he (e.symm y)).symm.trans (by simp))⟩
      invFun := fun g => ⟨e.trans g.val, fun x => (congrFun g.property (e x)).trans (he x)⟩
      left_inv := fun l => Subtype.ext (Equiv.ext fun x => by simp)
      right_inv := fun g => Subtype.ext (Equiv.ext fun y => by simp) }
  change (Nat.card (exponentLabelings a b) : ℚ) = _
  rw [Nat.card_congr labelEquiv, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card']
  simp only [Nat.cast_prod]
  have hcount (j : ℕ) : Fintype.card {y // b y = j} = (paddedParts m p).count j := by
    rw [← Nat.card_eq_fintype_card, ← count_exponentMultiset, hb]
  simp only [hcount]
  have hsupport : Finset.univ.image b ⊆ insert 0 p.parts.toFinset := by
    intro j hj
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
    have hy : b y ∈ exponentMultiset b := Multiset.mem_map.mpr ⟨y, by simp, rfl⟩
    rw [hb, paddedParts, Multiset.mem_add] at hy
    exact hy.elim (fun h => (Multiset.eq_of_mem_replicate h) ▸ Finset.mem_insert_self _ _)
      (fun h => Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h))
  have hprod : (∏ j ∈ Finset.univ.image b, (((paddedParts m p).count j).factorial : ℚ)) =
      ∏ j ∈ insert 0 p.parts.toFinset, (((paddedParts m p).count j).factorial : ℚ) := by
    apply Finset.prod_subset hsupport
    intro j _ hj
    have hn : j ∉ exponentMultiset b := by
      intro h
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h
      exact hj (Finset.mem_image_of_mem b (Finset.mem_univ y))
    rw [← hb, Multiset.count_eq_zero_of_notMem hn, Nat.factorial_zero, Nat.cast_one]
  have hnot : 0 ∉ p.parts := fun hj => (Nat.lt_irrefl 0) (p.parts_pos hj)
  rw [hprod, Finset.prod_insert (fun hj => hnot (Multiset.mem_toFinset.mp hj))]
  unfold monomialScale
  rw [paddedParts, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero_of_notMem hnot, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hj0 : j ≠ 0 := (p.parts_pos (Multiset.mem_toFinset.mp hj)).ne'
  simp [Multiset.count_add, Multiset.count_replicate, Ne.symm hj0]

private def monomialRow [Fintype W] (H : SimpleGraph W) (hm : n ≤ Fintype.card W)
    (G : SimpleGraph (Fin n)) (p : n.Partition) : ℚ :=
  Nat.card (Σ f : G →g H,
    {e : W ≃ Fin (Fintype.card W) //
      ∀ w, partitionExponent _ hm p (e w) = fiberExponent (f : Fin n → W) w})

private theorem monomialRow_eq_scale_mul_homRow [Fintype W] (H : SimpleGraph W)
    (hm : n ≤ Fintype.card W) (G : SimpleGraph (Fin n)) (p : n.Partition) :
    monomialRow H hm G p = monomialScale (Fintype.card W) p * homRow H G n p := by
  classical
  let Counted := {f : Fin n → W // G ≤ H.comap f ∧ fiberSizes f = p.parts}
  let L (f : Fin n → W) := exponentLabelings (fiberExponent f) (partitionExponent _ hm p)
  let pairs : (Σ f : G →g H, L (f : Fin n → W)) ≃ (Σ f : Counted, L f.val) :=
    { toFun := fun ⟨f, e⟩ => ⟨⟨f, fun _ _ h => f.map_rel h,
        (exponentMultiset_fiberExponent_iff (f : Fin n → W) p).mp
          ((exponentMultiset_eq_of_labeling e).trans
            (exponentMultiset_partitionExponent _ hm p))⟩, e⟩
      invFun := fun ⟨f, e⟩ => ⟨⟨f.val, fun h => f.property.1 h⟩, e⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  change (Nat.card (Σ f : G →g H, L (f : Fin n → W)) : ℚ) = _
  let _ := Fintype.ofFinite Counted
  rw [Nat.card_congr pairs, Nat.card_sigma, Nat.cast_sum]
  have hlabel (f : Counted) : (Nat.card (L f.val) : ℚ) =
      monomialScale (Fintype.card W) p := card_labelings f.val p hm f.property.2
  simp only [hlabel]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card Counted : ℚ) * monomialScale (Fintype.card W) p =
    monomialScale (Fintype.card W) p * (Nat.card Counted : ℚ)
  rw [Nat.card_eq_fintype_card, mul_comm]


open MvPolynomial in
/-- The paper's finite-variable labeling sum, with the variables indexed by
`Fin (Fintype.card W)`. -/
def hChromatic [Fintype W] (H : SimpleGraph W) (G : SimpleGraph (Fin n)) :
    MvPolynomial (Fin (Fintype.card W)) ℚ := by
  classical
  let _ := Fintype.ofFinite (G →g H)
  exact ∑ f : G →g H, ∑ e : W ≃ Fin (Fintype.card W), ∏ v : Fin n, X (e (f v))

open MvPolynomial in
private theorem coeff_labelingTerm [Fintype W] (f : Fin n → W)
    (e : W ≃ Fin (Fintype.card W)) (a : Fin (Fintype.card W) → ℕ) :
    (∏ v : Fin n, X (R := ℚ) (e (f v))).coeff (Finsupp.equivFunOnFinite.symm a) =
      if ∀ w, a (e w) = fiberExponent f w then 1 else 0 := by
  classical
  let label := e ∘ f
  change (∏ v : Fin n, X (R := ℚ) (label v)).coeff _ = _
  have hcard (i : Fin (Fintype.card W)) :
      (Finset.univ.filter fun v => label v = i).card = fiberExponent f (e.symm i) := by
    rw [fiberExponent, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact e.eq_symm_apply.symm
  have hprod : ∏ v : Fin n, X (R := ℚ) (label v) =
      ∏ i : Fin (Fintype.card W), X i ^ fiberExponent f (e.symm i) := by
    rw [Finset.prod_comp]
    simp only [hcard]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [← hcard, Finset.card_eq_zero.mpr, pow_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hi (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
  rw [hprod, MvPolynomial.coeff_prod_X_pow]
  have hmatch :
      Finsupp.equivFunOnFinite.symm a =
        Finsupp.indicator Finset.univ (fun i _ => fiberExponent f (e.symm i)) ↔
      ∀ w, a (e w) = fiberExponent f w := by
    simp only [DFunLike.ext_iff, Finsupp.coe_equivFunOnFinite_symm, Finsupp.indicator_apply,
      Finset.mem_univ, dite_eq_left]
    exact ⟨fun h w => by simpa using h (e w), fun h i => by simpa using h (e.symm i)⟩
  simp only [hmatch]

private theorem coeff_hChromatic [Fintype W] (H : SimpleGraph W)
    (hm : n ≤ Fintype.card W) (G : SimpleGraph (Fin n)) (p : n.Partition) :
    (hChromatic H G).coeff
        (Finsupp.equivFunOnFinite.symm (partitionExponent _ hm p)) = monomialRow H hm G p := by
  classical
  let _ := Fintype.ofFinite (G →g H)
  unfold hChromatic monomialRow
  simp only [MvPolynomial.coeff_sum, coeff_labelingTerm, Finset.sum_boole]
  rw [Nat.card_sigma, Nat.cast_sum]
  exact Finset.sum_congr rfl fun f _ => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- A coefficient of the original labeling sum is the homomorphism fiber count
times the factorials for the unused labels and the equal positive exponents. -/
theorem coeff_hChromatic_eq_scale_mul_homRow [Fintype W] (H : SimpleGraph W)
    (hm : n ≤ Fintype.card W) (G : SimpleGraph (Fin n)) (p : n.Partition) :
    (hChromatic H G).coeff (Finsupp.equivFunOnFinite.symm (partitionExponent _ hm p)) =
      monomialScale (Fintype.card W) p * homRow H G n p :=
  (coeff_hChromatic H hm G p).trans (monomialRow_eq_scale_mul_homRow H hm G p)

/-- The coefficient rows of the labeling sum span all degree-n partition coordinates. -/
def CoefficientSpans [Fintype W] (H : SimpleGraph W) (hm : n ≤ Fintype.card W) : Prop :=
  Submodule.span ℚ (Set.range (fun (G : SimpleGraph (Fin n)) (p : n.Partition) ↦
    (hChromatic H G).coeff (Finsupp.equivFunOnFinite.symm (partitionExponent _ hm p)))) = ⊤

/-- The original monomial coefficients and the scaled homomorphism counts
give equivalent spanning criteria. -/
theorem coefficientSpans_iff_spans [Fintype W] (H : SimpleGraph W)
    (hm : n ≤ Fintype.card W) : CoefficientSpans H hm ↔ Spans H n := by
  let scale : (n.Partition → ℚ) ≃ₗ[ℚ] (n.Partition → ℚ) :=
    LinearEquiv.piCongrRight fun p ↦
      LinearEquiv.smulOfNeZero ℚ ℚ (monomialScale (Fintype.card W) p)
        (monomialScale_ne_zero (Fintype.card W) p)
  have hrows : Set.range (fun (G : SimpleGraph (Fin n)) (p : n.Partition) ↦
      (hChromatic H G).coeff (Finsupp.equivFunOnFinite.symm (partitionExponent _ hm p))) =
      scale.toLinearMap '' Set.range (fun G : SimpleGraph (Fin n) ↦ homRow H G n) := by
    simp only [coeff_hChromatic_eq_scale_mul_homRow, ← Set.range_comp]
    rfl
  unfold CoefficientSpans Spans
  rw [hrows, ← Submodule.map_span, Submodule.map_eq_top_iff]

/-- The coefficients of the original labeling sum span in each degree at
most the order of a point-determining target. -/
theorem coeff_hChromatic_span_eq_top [Fintype W] (H : SimpleGraph W)
    (hH : Function.Injective H.neighborSet) (hm : n ≤ Fintype.card W) :
    CoefficientSpans H hm :=
  (coefficientSpans_iff_spans H hm).mpr
    (spans_of_neighborSet_injective H hH (Nat.card_eq_fintype_card.trans_ge hm))

end Coefficients

/-- Spanning is invariant under target isomorphism and so defines a property
of unlabeled target graphs. -/
def ClassSpans (n : ℕ) : GraphClass n → Prop :=
  Quotient.lift (s := graphIsoSetoid n)
    (fun H ↦ CoefficientSpans H (Fintype.card_fin n).ge) (by
    intro H H' h
    obtain ⟨e⟩ := h
    apply propext
    rw [coefficientSpans_iff_spans, coefficientSpans_iff_spans]
    unfold Spans
    simp_rw [homRow_target_iso e])

/-- The isomorphism-class criterion agrees on every representative with the
spanning criterion expressed by actual coefficients of the labeling sum. -/
theorem classSpans_mk_iff_coefficientSpans (H : SimpleGraph (Fin n)) :
    ClassSpans n (Quotient.mk (graphIsoSetoid n) H) ↔
      CoefficientSpans H (Fintype.card_fin n).ge :=
  Iff.rfl

private theorem classSpans_of_no_falseTwins (n : ℕ) (g : GraphClass n)
    (h : ¬ ClassHasFalseTwins g) : ClassSpans n g := by
  induction g using Quotient.inductionOn with
  | _ H =>
    change ¬ HasFalseTwins H at h
    apply (classSpans_mk_iff_coefficientSpans H).mpr
    apply coeff_hChromatic_span_eq_top H _ (Fintype.card_fin n).ge
    intro x y hxy
    by_contra hne
    exact h ⟨x, y, hne, Set.ext_iff.mp hxy⟩

/-- Among unlabeled targets, at most (n−1) times the number of targets of
order n−1 fail to span. This holds for every order, including zero and one. -/
theorem nonspanningClass_card_le (n : ℕ) :
    Nat.card {g : GraphClass n // ¬ ClassSpans n g} ≤ (n - 1) * graphCount (n - 1) :=
  exceptionalClass_card_le ClassSpans classSpans_of_no_falseTwins n

/-- The failure proportion is bounded at every order by the adjacent-order
graph-count ratio and by one. -/
theorem one_sub_spanningProportion_bounds (n : ℕ) :
    0 ≤ 1 - classProportion (ClassSpans n) ∧
      1 - classProportion (ClassSpans n) ≤
        min 1 (((n - 1 : ℕ) * graphCount (n - 1) : ℕ) / (graphCount n : ℝ)) := by
  have hcompl :
      1 - classProportion (ClassSpans n) =
        classProportion (fun g : GraphClass n ↦ ¬ ClassSpans n g) :=
    sub_eq_of_eq_add ((classProportion_add_compl (ClassSpans n)).symm.trans (add_comm _ _))
  rw [hcompl]
  have hnonneg (P : GraphClass n → Prop) : 0 ≤ classProportion P :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hnonneg _, le_min ?_ ?_⟩
  · rw [← classProportion_add_compl (ClassSpans n)]
    exact le_add_of_nonneg_left (hnonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast nonspanningClass_card_le n

open Filter Topology

/-- The proportion in Lin–Pierson's Question 4.2.10 tends to one. -/
theorem spanningProportion_tendsto_one :
    Tendsto (fun n ↦ classProportion (ClassSpans n)) atTop (𝓝 1) :=
  successProportion_tendsto_one ClassSpans classSpans_of_no_falseTwins
    normalizedGraphCount_tendsto_one

/-- The failure proportion is bounded by the leading term times a factor tending to one. -/
theorem spanningFailure_asymptotic_upper :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, 1 - classProportion (ClassSpans n) ≤
        c n * ((n : ℝ) * (n - 1 : ℕ) * (1 / 2 : ℝ) ^ (n - 1)) := by
  obtain ⟨c, hc, hEq⟩ := predecessorGraphCount_ratio_isEquivalent.exists_eq_mul
  refine ⟨c, hc, ?_⟩
  filter_upwards [hEq] with n hn
  have h := (one_sub_spanningProportion_bounds n).2.trans (min_le_right _ _)
  push_cast at h
  exact h.trans_eq hn

/-- The published explicit bound for the unlabeled failure proportion. -/
theorem one_sub_spanningProportion_le (n : ℕ) (hn : 25 ≤ n) :
    1 - classProportion (ClassSpans n) ≤ 4 * (n : ℝ) * (n - 1 : ℕ) * (1 / 2 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have h := (one_sub_spanningProportion_bounds (m + 1)).2.trans (min_le_right _ _)
  have h' := adjacentGraphCount_ratio_le m (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_mul] at h
  refine h.trans (h'.trans_eq ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

end D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
