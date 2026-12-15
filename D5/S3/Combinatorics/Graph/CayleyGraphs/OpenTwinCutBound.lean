/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/OpenTwinCutBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rigidity of regular hosts at the cut bound for vertex-deleted blow-ups. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree
import D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.Abel

/-!
Fokam Souop and Bitjoka, *Rigidity and complexity of signed states in minimum abelian
Cayley hosts*, arXiv:2612.18350v1, Theorem 3.1 and Section 6.
-/

namespace CayleyOpenTwins

open SimpleGraph Finset
open scoped Classical Pointwise
open D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors (blowUp)

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The graph obtained by deleting the marked vertex. -/
abbrev delete (Y : SimpleGraph V) (x : V) := Y.induce {v : V | v ≠ x}

private theorem degree_blowUp (G : SimpleGraph V) (q : ℕ) (v : V × Fin q) :
    (blowUp G q).degree v = G.degree v.1 * q := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let e : (blowUp G q).neighborSet v ≃ G.neighborSet v.1 × Fin q :=
    Equiv.prodSubtypeFstEquivSubtypeProd
  simpa using Fintype.card_congr e

private def deletedEmbedding (Y : SimpleGraph V) (x : V) (q : ℕ) :
    blowUp (delete Y x) q ↪g blowUp Y q :=
  SimpleGraph.Embedding.comap
    ((Function.Embedding.subtype (· ≠ x)).prodMap (Function.Embedding.refl (Fin q)))
    (blowUp Y q)

omit [Fintype W] in
private theorem mem_image (G : SimpleGraph V) (H : SimpleGraph W) (f : G ↪g H)
    (w : W) : w ∈ (univ : Finset V).map f.toEmbedding ↔ w ∈ Set.range f := by
  simp [Set.mem_range]

private theorem boundary_saturated_iff {H : SimpleGraph W} {d : ℕ}
    (hH : H.IsRegularOfDegree d) (s : Finset W) :
    (CayleyGridDegree.boundaryDarts H s).card = sᶜ.card * d ↔
      ∀ ⦃u v⦄, u ∉ s → v ∉ s → ¬ H.Adj u v := by
  let flip : H.Dart ↪ H.Dart := ⟨Dart.symm, Dart.symm_involutive.injective⟩
  let crossing := (CayleyGridDegree.boundaryDarts H s).map flip
  let outside := univ.filter fun e : H.Dart => e.fst ∈ sᶜ
  have hc (e : H.Dart) : e ∈ crossing ↔ e.fst ∉ s ∧ e.snd ∈ s := by
    constructor
    · intro he
      obtain ⟨a, ha, rfl⟩ := mem_map.mp he
      have hm := (mem_filter.mp ha).2
      exact ⟨hm.2, hm.1⟩
    · intro he
      exact mem_map.mpr ⟨e.symm, mem_filter.mpr ⟨mem_univ _, he.2, he.1⟩,
        e.symm_symm⟩
  have ho (e : H.Dart) : e ∈ outside ↔ e.fst ∉ s := by simp [outside]
  have hsub : crossing ⊆ outside := fun e he => (ho e).2 ((hc e).1 he).1
  have hcard : outside.card = sᶜ.card * d := CayleyGridDegree.card_darts_fst_mem hH sᶜ
  rw [← hcard, ← card_map (f := flip)]
  change crossing.card = outside.card ↔ _
  have heq : crossing.card = outside.card ↔ crossing = outside :=
    ⟨fun h => eq_of_subset_of_card_le hsub h.ge, congrArg Finset.card⟩
  rw [heq]
  constructor
  · intro h u v hu hv huv
    let e : H.Dart := ⟨(u, v), huv⟩
    exact hv ((hc e).1 (h ▸ (ho e).2 hu)).2
  · intro h
    apply Subset.antisymm hsub
    intro e he
    refine (hc e).2 ⟨(ho e).1 he, ?_⟩
    by_contra hn
    exact h ((ho e).1 he) hn e.adj

private theorem max_degree_forces_host_degree (Y : SimpleGraph V) (H : SimpleGraph W)
    (x : V) {k q d : ℕ} (hq : 0 < q)
    (hmax : (delete Y x).maxDegree = k) (hn : Nonempty ↑({v : V | v ≠ x} : Set V))
    (hH : H.IsRegularOfDegree d) (f : blowUp (delete Y x) q ↪g H) :
    k * q ≤ d := by
  have : Nonempty (↑({v : V | v ≠ x} : Set V)) := hn
  obtain ⟨v, hv⟩ := (delete Y x).exists_maximal_degree_vertex
  let w : ↑({v : V | v ≠ x} : Set V) × Fin q := (v, ⟨0, hq⟩)
  have hle : (blowUp (delete Y x) q).degree w ≤ H.degree (f w) := f.toCopy.degree_le w
  rw [degree_blowUp, hH.degree_eq] at hle
  change (delete Y x).degree v * q ≤ d at hle
  rwa [← hv, hmax] at hle

private theorem cut_bound_data (Y : SimpleGraph V) (H : SimpleGraph W) (x : V)
    {k q d : ℕ} (hq : 0 < q) (hk : 0 < k) (hY : Y.IsRegularOfDegree k)
    (hmax : (delete Y x).maxDegree = k) (hX : (delete Y x).Connected)
    (hH : H.IsRegularOfDegree d) (horder : Fintype.card W = Fintype.card V * q)
    (f : blowUp (delete Y x) q ↪g H) :
    d = k * q ∧ (∀ ⦃u v⦄, u ∉ Set.range f → v ∉ Set.range f → ¬ H.Adj u v) := by
  let : DecidableEq (V × Fin q) := fun a b => Classical.propDecidable (a = b)
  let B := blowUp Y q
  let i := deletedEmbedding Y x q
  let s := (univ : Finset (↑({v : V | v ≠ x} : Set V) × Fin q)).map f.toEmbedding
  let s₀ := (univ : Finset (↑({v : V | v ≠ x} : Set V) × Fin q)).map i.toEmbedding
  have hi (w : V × Fin q) : w ∈ s₀ ↔ w.1 ≠ x := by
    rw [mem_image]
    constructor
    · rintro ⟨v, rfl⟩
      exact v.1.property
    · intro h
      exact ⟨(⟨w.1, h⟩, w.2), rfl⟩
  have hq₀ : s₀ᶜ.card = q := by
    rw [show s₀ᶜ = univ.map ⟨fun a : Fin q => (x, a), fun _ _ h => congrArg Prod.snd h⟩ by
      ext w
      simp only [mem_compl, hi, not_ne_iff, mem_map, mem_univ, true_and]
      exact ⟨fun hw => ⟨w.2, Prod.ext hw.symm rfl⟩,
        fun ⟨_, hw⟩ => (congrArg Prod.fst hw).symm⟩]
    simp
  have hsplit : Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q) + q = Fintype.card V * q := by
    have hh := card_add_card_compl s₀
    rw [hq₀, Fintype.card_prod, Fintype.card_fin] at hh
    simpa only [s₀, card_map, card_univ] using hh
  have hqs : sᶜ.card = q := by
    rw [card_compl, card_map, card_univ, horder, ← hsplit, Nat.add_sub_cancel_left]
  have hB : B.IsRegularOfDegree (k * q) := fun w => by
    rw [degree_blowUp, hY.degree_eq]
  have hsaturated := (boundary_saturated_iff hB s₀).mpr (by
    intro u v hu hv
    have hu' : u.1 = x := not_ne_iff.mp (mt (hi u).mpr hu)
    have hv' : v.1 = x := not_ne_iff.mp (mt (hi v).mpr hv)
    change ¬ Y.Adj u.1 v.1
    simp [hu', hv'])
  obtain ⟨hc₀, _⟩ := CayleyGridDegree.regular_boundary_count i hB
  obtain ⟨hc, hcap⟩ := CayleyGridDegree.regular_boundary_count f hH
  change (CayleyGridDegree.boundaryDarts B s₀).card + _ = Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q) * (k * q) at hc₀
  change (CayleyGridDegree.boundaryDarts H s).card + _ = Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q) * d at hc
  change (CayleyGridDegree.boundaryDarts H s).card ≤ (Fintype.card W - Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q)) * d at hcap
  have hsource : q * (k * q) + Fintype.card (blowUp (delete Y x) q).Dart =
      Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q) * (k * q) := by calc
        _ = (CayleyGridDegree.boundaryDarts B s₀).card + _ :=
          congrArg (fun n => n + _) ((congrArg (· * (k * q)) hq₀.symm).trans hsaturated.symm)
        _ = _ := hc₀
  rw [horder, ← hsplit, Nat.add_sub_cancel_left] at hcap
  have hn : Nonempty ↑({v : V | v ≠ x} : Set V) := hX.nonempty
  obtain ⟨v, hv⟩ := (delete Y x).exists_maximal_degree_vertex
  have hkcard : k < Fintype.card ↑({v : V | v ≠ x} : Set V) := by
    simpa only [← hv, hmax] using (delete Y x).degree_lt_card_verts v
  have hlarge : q < Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right (show 1 < Fintype.card ↑({v : V | v ≠ x} : Set V) by omega) hq
  have hdle := max_degree_forces_host_degree Y H x hq hmax hn hH f
  have hd : d = k * q := by
    by_contra hne
    have hdpos : 0 < d - k * q := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right hlarge hdpos
    have hs : k * q + (d - k * q) = d := by omega
    have hu := congrArg (Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q) * ·) hs
    have hq' := congrArg (q * ·) hs
    simp only [Nat.mul_add] at hu hq'
    omega
  refine ⟨hd, ?_⟩
  have heq : (CayleyGridDegree.boundaryDarts H s).card = sᶜ.card * d := by
    rw [hd] at hc
    rw [hqs, hd]
    omega
  intro u v hu hv
  exact (boundary_saturated_iff hH s).mp heq ((mem_image _ _ f u).not.mpr hu)
    ((mem_image _ _ f v).not.mpr hv)

private noncomputable def splitDeleted (x : V) (q : ℕ) :
    (↑({v : V | v ≠ x} : Set V) × Fin q) ⊕ Fin q ≃ V × Fin q := by
  let single : {v : V // ¬ v ≠ x} ≃ PUnit.{1} :=
    (Equiv.subtypeEquivRight fun _ => not_ne_iff).trans (Equiv.Set.singleton x)
  calc
    _ ≃ ({v : V // v ≠ x} × Fin q) ⊕ ({v : V // ¬ v ≠ x} × Fin q) :=
      Equiv.sumCongr (Equiv.refl _)
        ((Equiv.punitProd _).symm.trans (single.symm.prodCongr (Equiv.refl _)))
    _ ≃ ({v : V // v ≠ x} ⊕ {v : V // ¬ v ≠ x}) × Fin q :=
      (Equiv.sumProdDistrib _ _ _).symm
    _ ≃ V × Fin q := (Equiv.sumCompl (· ≠ x)).prodCongr (Equiv.refl _)

/-- At the cut bound the induced copy extends to a graph isomorphism from the
whole blow-up, with the complement supplying the deleted vertex's fibre. -/
theorem completion_at_cut_bound (Y : SimpleGraph V) (H : SimpleGraph W) (x : V)
    {k q d : ℕ} (hq : 0 < q) (hk : 0 < k) (hY : Y.IsRegularOfDegree k)
    (hmax : (delete Y x).maxDegree = k) (hX : (delete Y x).Connected)
    (hH : H.IsRegularOfDegree d) (horder : Fintype.card W = Fintype.card V * q)
    (f : blowUp (delete Y x) q ↪g H) :
    ∃ e : blowUp Y q ≃g H, ∀ v : ↑({v : V | v ≠ x} : Set V) × Fin q, e (v.1.val, v.2) = f v := by
  obtain ⟨hd, hIndependent⟩ := cut_bound_data Y H x hq hk hY hmax hX hH horder f
  let U := ↑({v : V | v ≠ x} : Set V) × Fin q
  let R : Set W := Set.range f
  let e₀ := splitDeleted x q
  let e₁ : U ⊕ (Rᶜ : Set W) ≃ W :=
    (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans (Equiv.Set.sumCompl R)
  have hc : Fintype.card (Rᶜ : Set W) = Fintype.card (Fin q) := by
    have h₀ := Fintype.card_congr e₀
    have h₁ := Fintype.card_congr e₁
    rw [Fintype.card_sum] at h₀ h₁
    rw [horder] at h₁
    have hproduct : Fintype.card (V × Fin q) = Fintype.card V * q := by simp
    rw [hproduct, Fintype.card_fin] at h₀
    change Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q) + q = _ at h₀
    have h₁' : Fintype.card (↑({v : V | v ≠ x} : Set V) × Fin q) +
        Fintype.card (Rᶜ : Set W) = Fintype.card V * q := by exact h₁
    rw [Fintype.card_fin]
    exact Nat.add_left_cancel (h₁'.trans h₀.symm)
  let g := Fintype.equivOfCardEq hc.symm
  let e : V × Fin q ≃ W := e₀.symm.trans ((Equiv.sumCongr (Equiv.refl U) g).trans e₁)
  have hin (v : U) : e (v.1.val, v.2) = f v := by
    change e (e₀ (.inl v)) = f v
    simp [e, e₁]
  have hout (i : Fin q) : e (x, i) ∉ R := by
    change e (e₀ (.inr i)) ∉ R
    have hgi : (g i).val ∉ R := (g i).property
    simpa [e, e₁] using hgi
  let B := blowUp Y q
  let C := H.comap e
  have hCard (v : V × Fin q) : (B.neighborFinset v).card = (C.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, degree_blowUp, hY.degree_eq,
      ← card_neighborSet_eq_degree]
    let n : C.neighborSet v ≃ H.neighborSet (e v) := e.subtypeEquiv (fun _ => Iff.rfl)
    rw [Fintype.card_congr n, card_neighborSet_eq_degree, hH.degree_eq, hd]
  have hBoth (v w : V × Fin q) (hv : v.1 ≠ x) (hw : w.1 ≠ x) :
      C.Adj v w ↔ B.Adj v w := by
    change H.Adj (e (v.1, v.2)) (e (w.1, w.2)) ↔ Y.Adj v.1 w.1
    rw [hin (⟨v.1, hv⟩, v.2), hin (⟨w.1, hw⟩, w.2)]
    exact f.map_adj_iff
  have hRows (v : V × Fin q) (hv : v.1 ≠ x) : C.neighborFinset v = B.neighborFinset v := by
    by_cases ha : Y.Adj v.1 x
    · refine eq_of_subset_of_card_le (fun w hw => ?_) (hCard v).le
      rw [mem_neighborFinset] at hw ⊢
      by_cases hwx : w.1 = x
      · change Y.Adj v.1 w.1
        rwa [hwx]
      · exact (hBoth v w hv hwx).mp hw
    · symm
      refine eq_of_subset_of_card_le (fun w hw => ?_) (hCard v).ge
      rw [mem_neighborFinset] at hw ⊢
      have hwx : w.1 ≠ x := fun h => ha (show Y.Adj v.1 x from h ▸ hw)
      exact (hBoth v w hv hwx).mpr hw
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, hin⟩
  intro v w
  change C.Adj v w ↔ B.Adj v w
  by_cases hv : v.1 = x
  · by_cases hw : w.1 = x
    · have hCv : e v ∉ R := by
        exact (Prod.ext hv rfl : v = (x, v.2)) ▸ hout v.2
      have hCw : e w ∉ R := by
        exact (Prod.ext hw rfl : w = (x, w.2)) ▸ hout w.2
      exact iff_of_false (hIndependent hCv hCw) (by change ¬Y.Adj v.1 w.1; simp [hv, hw])
    · rw [C.adj_comm, B.adj_comm, ← mem_neighborFinset, hRows w hw, mem_neighborFinset]
  · rw [← mem_neighborFinset, hRows v hv, mem_neighborFinset]

section TwinQuotient

omit [Fintype V] [Fintype W]

variable {A : Type*} [AddCommGroup A]

/-- Vertices represent the same class exactly when their open neighborhoods agree. -/
def twinSetoid (Y : SimpleGraph V) : Setoid V := Setoid.ker Y.neighborSet

private theorem adj_congr_neighbors {Y : SimpleGraph V} {a a' b b' : V}
    (ha : Y.neighborSet a = Y.neighborSet a') (hb : Y.neighborSet b = Y.neighborSet b') :
    Y.Adj a b ↔ Y.Adj a' b' := by
  change b ∈ Y.neighborSet a ↔ b' ∈ Y.neighborSet a'
  rw [ha]
  change Y.Adj a' b ↔ Y.Adj a' b'
  rw [Y.adj_comm (u := a') (v := b), Y.adj_comm (u := a') (v := b')]
  change a' ∈ Y.neighborSet b ↔ a' ∈ Y.neighborSet b'
  rw [hb]

/-- The simple graph on classes of identical open neighborhoods. -/
def twinQuotient (Y : SimpleGraph V) : SimpleGraph (Quotient (twinSetoid Y)) where
  Adj := Quotient.lift₂ Y.Adj (fun _ _ _ _ ha hb => propext (adj_congr_neighbors ha hb))
  symm := ⟨by
    intro a b
    induction a, b using Quotient.inductionOn₂
    exact fun h : Y.Adj _ _ => h.symm⟩
  loopless := ⟨by
    intro a
    induction a using Quotient.inductionOn
    exact Y.irrefl⟩

/-- The image of the connection set in the quotient by its translation stabilizer. -/
def quotientConnection (S : Set A) : Set (A ⧸ AddAction.stabilizer A S) :=
  QuotientAddGroup.mk' (AddAction.stabilizer A S) '' S

private theorem saturated_connection (S : Set A) :
    (QuotientAddGroup.mk' (AddAction.stabilizer A S)) ⁻¹' quotientConnection S = S := by
  exact (QuotientAddGroup.preimage_image_coe (AddAction.stabilizer A S) S).trans
    (AddAction.stabilizer_add_self S)

private theorem admissible_pullback {B : Type*} [AddCommGroup B]
    (π : A →+ B) (T : Set B) (hzero : 0 ∉ T) (hneg : ∀ b ∈ T, -b ∈ T)
    (a b : A) : (addCayley (π ⁻¹' T)).Adj a b ↔ (addCayley T).Adj (π a) (π b) := by
  rw [CayleySquare.cayley_adj_iff _ (by simpa) (by
      intro y hy
      simpa using hneg (π y) hy),
    CayleySquare.cayley_adj_iff T hzero hneg]
  change π (b - a) ∈ T ↔ π b - π a ∈ T
  rw [map_sub]

private theorem quotient_admissible {S : Set A} (hzero : 0 ∉ S)
    (hneg : ∀ a ∈ S, -a ∈ S) :
    0 ∉ quotientConnection S ∧ ∀ t ∈ quotientConnection S, -t ∈ quotientConnection S := by
  let π := QuotientAddGroup.mk' (AddAction.stabilizer A S)
  constructor
  · intro h
    apply hzero
    rw [← saturated_connection S]
    simpa only [Set.mem_preimage, map_zero] using h
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨-s, hneg s hs, map_neg π s⟩

private theorem quotient_adj_iff {S : Set A} (hzero : 0 ∉ S)
    (hneg : ∀ a ∈ S, -a ∈ S) (a b : A) :
    (addCayley (quotientConnection S)).Adj
        (QuotientAddGroup.mk' (AddAction.stabilizer A S) a)
        (QuotientAddGroup.mk' (AddAction.stabilizer A S) b) ↔ (addCayley S).Adj a b := by
  obtain ⟨hz, hn⟩ := quotient_admissible hzero hneg
  have h := admissible_pullback (QuotientAddGroup.mk' (AddAction.stabilizer A S))
    (quotientConnection S) hz hn a b
  rw [saturated_connection S] at h
  exact h.symm

private theorem cayley_twins_iff {S : Set A} (hzero : 0 ∉ S)
    (hneg : ∀ a ∈ S, -a ∈ S) (a b : A) :
    (addCayley S).neighborSet a = (addCayley S).neighborSet b ↔
      QuotientAddGroup.mk' (AddAction.stabilizer A S) a =
        QuotientAddGroup.mk' (AddAction.stabilizer A S) b := by
  change _ ↔ (a : A ⧸ AddAction.stabilizer A S) = b
  rw [QuotientAddGroup.eq_iff_sub_mem, AddAction.mem_stabilizer_set]
  change _ ↔ ∀ c, (a - b) + c ∈ S ↔ c ∈ S
  constructor
  · intro h c
    have hh := Set.ext_iff.mp h (c + a)
    change (addCayley S).Adj a (c + a) ↔ (addCayley S).Adj b (c + a) at hh
    rw [CayleySquare.cayley_adj_iff S hzero hneg,
      CayleySquare.cayley_adj_iff S hzero hneg] at hh
    simpa [add_sub_assoc, add_comm c (a - b)] using hh.symm
  · intro h
    ext c
    change (addCayley S).Adj a c ↔ (addCayley S).Adj b c
    rw [CayleySquare.cayley_adj_iff S hzero hneg,
      CayleySquare.cayley_adj_iff S hzero hneg]
    simpa [show (a - b) + (c - a) = c - b by abel] using (h (c - a)).symm

private theorem blowUp_twins_iff {Y : SimpleGraph V} {q : ℕ} (hq : 0 < q)
    (a b : V × Fin q) :
    (blowUp Y q).neighborSet a = (blowUp Y q).neighborSet b ↔
      Y.neighborSet a.1 = Y.neighborSet b.1 := by
  constructor
  · intro h
    ext w
    exact Set.ext_iff.mp h (w, ⟨0, hq⟩)
  · intro h
    ext w
    exact Set.ext_iff.mp h w.1

private theorem iso_twins_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (a b : V) : H.neighborSet (e a) = H.neighborSet (e b) ↔
      G.neighborSet a = G.neighborSet b := by
  constructor
  · intro h
    ext w
    change G.Adj a w ↔ G.Adj b w
    rw [← e.map_adj_iff, ← e.map_adj_iff]
    exact Set.ext_iff.mp h (e w)
  · intro h
    rw [← e.image_neighborSet, ← e.image_neighborSet, h]

/-- The size of the open-twin class of a vertex. -/
noncomputable def twinClassSize (Y : SimpleGraph V) (v : V) : ℕ :=
  Nat.card {w // Y.neighborSet w = Y.neighborSet v}

private theorem quotient_iso {B : Type*} {Y : SimpleGraph V} {Q : SimpleGraph B}
    (p : V → B) (hp : Function.Surjective p)
    (hker : ∀ a b, p a = p b ↔ Y.neighborSet a = Y.neighborSet b)
    (hadj : ∀ a b, Q.Adj (p a) (p b) ↔ Y.Adj a b) :
    Nonempty (twinQuotient Y ≃g Q) := by
  let e : Quotient (twinSetoid Y) ≃ B :=
    (Quotient.congrRight (fun a b => (hker a b).symm)).trans
      (Setoid.quotientKerEquivOfSurjective p hp)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  induction a, b using Quotient.inductionOn₂
  exact hadj _ _

private noncomputable def quotientFiber (K : AddSubgroup A) (b : A ⧸ K) :
    {a : A // QuotientAddGroup.mk' K a = b} ≃ K :=
  (AddMonoidHom.fiberEquivKerOfSurjective (QuotientAddGroup.mk'_surjective K) b).trans
    (Set.equivOfEq (congrArg (fun L : AddSubgroup A => (L : Set A)) (QuotientAddGroup.ker_mk' K)))

private theorem completed_necessity [Finite V] [Finite A] {Y : SimpleGraph V} {q : ℕ} (hq : 0 < q)
    {S : Set A} (hzero : 0 ∉ S) (hneg : ∀ a ∈ S, -a ∈ S)
    (e : blowUp Y q ≃g addCayley S) :
    (∃ t, (∀ v, twinClassSize Y v = t) ∧ Nat.card (AddAction.stabilizer A S) = t * q) ∧
      Nonempty (twinQuotient Y ≃g addCayley (quotientConnection S)) := by
  let K := AddAction.stabilizer A S
  let π := QuotientAddGroup.mk' K
  let i : Fin q := ⟨0, hq⟩
  let p (v : V) := π (e (v, i))
  have hker (a b : V × Fin q) :
      π (e a) = π (e b) ↔ Y.neighborSet a.1 = Y.neighborSet b.1 :=
    (cayley_twins_iff hzero hneg _ _).symm.trans
      ((iso_twins_iff e a b).trans (blowUp_twins_iff hq a b))
  have hp (a : V × Fin q) : p a.1 = π (e a) := (hker (a.1, i) a).mpr rfl
  have hsurj : Function.Surjective p := by
    intro b
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K b
    exact ⟨(e.symm a).1, (hp (e.symm a)).trans (congrArg π (e.apply_symm_apply a))⟩
  refine ⟨?_, quotient_iso p hsurj (fun a b => hker (a, i) (b, i)) ?_⟩
  · let n := Nat.card K
    have hc (v : V) : twinClassSize Y v * q = n := by
      let t : {w // Y.neighborSet w = Y.neighborSet v} × Fin q ≃
          {w : V × Fin q // p w.1 = p v} :=
        (Equiv.prodCongr ((Equiv.refl V).subtypeEquiv (fun w => (hker (w, i) (v, i)).symm))
          (Equiv.refl (Fin q))).trans
          (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun w => p w = p v)).symm
      let j : {w : V × Fin q // p w.1 = p v} ≃ {a : A // π a = p v} :=
        e.toEquiv.subtypeEquiv (fun w => (hp w).symm ▸ Iff.rfl)
      simpa [Nat.card_prod, twinClassSize, n] using
        Nat.card_congr (t.trans (j.trans (quotientFiber K (p v))))
    by_cases hV : Nonempty V
    · let v := Classical.choice hV
      exact ⟨twinClassSize Y v, fun w => Nat.eq_of_mul_eq_mul_right hq ((hc w).trans (hc v).symm),
        (hc v).symm⟩
    · exact False.elim (hV ⟨(e.symm 0).1⟩)
  · intro a b
    exact (quotient_adj_iff hzero hneg _ _).trans e.map_adj_iff

omit [AddCommGroup A] in
private theorem completed_of_uniform_fibers [Finite V] [Finite A]
    {B : Type*} {Y : SimpleGraph V} {T : SimpleGraph B} {H : SimpleGraph A}
    {t q : ℕ} (hsize : ∀ v, twinClassSize Y v = t)
    (eQ : twinQuotient Y ≃g T) (π : A → B)
    (hfiber : ∀ b, Nat.card {a // π a = b} = t * q)
    (hadj : ∀ a b, H.Adj a b ↔ T.Adj (π a) (π b)) :
    Nonempty (blowUp Y q ≃g H) := by
  let p (v : V) := eQ (Quotient.mk (twinSetoid Y) v)
  have hp : Function.Surjective p := fun b => by
    obtain ⟨z, rfl⟩ := eQ.surjective b
    induction z using Quotient.inductionOn with
    | _ v => exact ⟨v, rfl⟩
  have hker (w v : V) : p w = p v ↔ Y.neighborSet w = Y.neighborSet v :=
    ⟨fun h => Quotient.exact (eQ.injective h), fun h => congrArg eQ (Quotient.sound h)⟩
  let p' (w : V × Fin q) := p w.1
  have hcards (b : B) : Nat.card {w // p' w = b} = Nat.card {a // π a = b} := by
    obtain ⟨v, rfl⟩ := hp b
    let c : {w // p w = p v} ≃ {w // Y.neighborSet w = Y.neighborSet v} :=
      (Equiv.refl V).subtypeEquiv (fun w => hker w v)
    let e : {w // p' w = p v} ≃ {w // p w = p v} × Fin q :=
      Equiv.prodSubtypeFstEquivSubtypeProd (p := fun w => p w = p v)
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr c]
    change twinClassSize Y v * Nat.card (Fin q) = _
    rw [Nat.card_fin, hsize v, hfiber]
  classical
  let ef (b : B) : {w // p' w = b} ≃ {a // π a = b} := by
    letI := Fintype.ofFinite {w // p' w = b}
    letI := Fintype.ofFinite {a // π a = b}
    exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcards b)
  let e := Equiv.ofFiberEquiv ef
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  rw [hadj, Equiv.ofFiberEquiv_map ef a, Equiv.ofFiberEquiv_map ef b]
  exact eQ.map_adj_iff

set_option maxHeartbeats 1000000 in
/-- At order `q * |V(Y)|`, induced containment is equivalent to the coset
criterion for the specified group and connection set. -/
theorem fixed_group_criterion [Fintype V] [Fintype A] (Y : SimpleGraph V) (x : V)
    {k q : ℕ} (hq : 0 < q) (hk : 0 < k)
    (_hYconnected : Y.Connected) (hXconnected : (delete Y x).Connected)
    (hY : Y.IsRegularOfDegree k) (hmax : (delete Y x).maxDegree = k)
    (S : Set A) (hzero : 0 ∉ S) (hneg : ∀ a ∈ S, -a ∈ S)
    (horder : Fintype.card A = Fintype.card V * q) :
    Nonempty (blowUp (delete Y x) q ↪g addCayley S) ↔
      (∃ t, (∀ v, twinClassSize Y v = t) ∧ Nat.card (AddAction.stabilizer A S) = t * q) ∧
        Nonempty (twinQuotient Y ≃g addCayley (quotientConnection S)) ∧
        (QuotientAddGroup.mk' (AddAction.stabilizer A S)) ⁻¹' quotientConnection S = S := by
  constructor
  · rintro ⟨f⟩
    let : DecidableRel (addCayley S).Adj := fun a b => Classical.propDecidable _
    have hreg : (addCayley S).IsRegularOfDegree S.toFinset.card := by
      have h := CayleyGridDegree.cayley_regular S.toFinset
        (by simpa only [Set.mem_toFinset] using hzero)
        (by simpa only [Set.mem_toFinset] using hneg)
      have heq : (S.toFinset : Set A) = S := Set.coe_toFinset S
      intro a
      rw [← ncard_neighborSet]
      have ha := h.degree_eq a
      rw [← ncard_neighborSet] at ha
      exact (congrArg (fun T : Set A => ((addCayley T).neighborSet a).ncard) heq.symm).trans ha
    obtain ⟨e, _⟩ := completion_at_cut_bound (q := q) (d := S.toFinset.card)
      Y (addCayley S) x hq hk hY hmax hXconnected hreg horder f
    obtain ⟨hs, eQ⟩ := completed_necessity hq hzero hneg e
    exact ⟨hs, eQ, saturated_connection S⟩
  · rintro ⟨⟨t, hs, hK⟩, ⟨eQ⟩, _⟩
    let K := AddAction.stabilizer A S
    let π := QuotientAddGroup.mk' K
    have hfiber (b : A ⧸ K) : Nat.card {a // π a = b} = t * q :=
      (Nat.card_congr (quotientFiber K b)).trans hK
    obtain ⟨e⟩ := completed_of_uniform_fibers hs eQ π hfiber
      (fun a b => (quotient_adj_iff hzero hneg a b).symm)
    exact ⟨(deletedEmbedding Y x q).trans e.toEmbedding⟩

universe u

set_option maxHeartbeats 1000000 in
/-- Some finite abelian host attains the cut bound exactly when the open-twin
classes have equal size and their quotient has a finite abelian Cayley presentation. -/
theorem exists_host_iff [Fintype V] (Y : SimpleGraph V) (x : V)
    {k q : ℕ} (hq : 0 < q) (hk : 0 < k)
    (hYconnected : Y.Connected) (hXconnected : (delete Y x).Connected)
    (hY : Y.IsRegularOfDegree k) (hmax : (delete Y x).maxDegree = k) :
    (∃ (A : Type u) (_ : AddCommGroup A) (_ : Fintype A) (S : Set A),
      0 ∉ S ∧ (∀ a ∈ S, -a ∈ S) ∧ Fintype.card A = Fintype.card V * q ∧
        Nonempty (blowUp (delete Y x) q ↪g addCayley S)) ↔
      (∃ t, (∀ v, twinClassSize Y v = t) ∧
        ∃ (B : Type u) (_ : AddCommGroup B) (_ : Fintype B) (T : Set B),
          0 ∉ T ∧ (∀ b ∈ T, -b ∈ T) ∧ Nonempty (twinQuotient Y ≃g addCayley T)) := by
  constructor
  · rintro ⟨A, _, _, S, hzero, hneg, horder, f⟩
    obtain ⟨⟨t, hs, _⟩, e, _⟩ :=
      (fixed_group_criterion Y x hq hk hYconnected hXconnected hY hmax S hzero hneg horder).mp f
    obtain ⟨hz, hn⟩ := quotient_admissible hzero hneg
    exact ⟨t, hs, A ⧸ AddAction.stabilizer A S, inferInstance, Fintype.ofFinite _,
      quotientConnection S, hz, hn, e⟩
  · rintro ⟨t, hs, B, _, _, T, hzero, hneg, ⟨eQ⟩⟩
    have ht : 0 < t := by
      rw [← hs x]
      have : Nonempty {w // Y.neighborSet w = Y.neighborSet x} := ⟨⟨x, rfl⟩⟩
      exact Nat.card_pos
    have : NeZero (t * q) := ⟨Nat.ne_of_gt (Nat.mul_pos ht hq)⟩
    let A := B × ZMod (t * q)
    let π : A →+ B := AddMonoidHom.fst _ _
    let S : Set A := π ⁻¹' T
    have hfiber (b : B) : Nat.card {a // π a = b} = t * q := by
      let single : {x : B // x = b} ≃ PUnit.{1} := Equiv.Set.singleton b
      let e : {a // π a = b} ≃ ZMod (t * q) :=
        Equiv.prodSubtypeFstEquivSubtypeProd.trans
          ((single.prodCongr (Equiv.refl _)).trans (Equiv.punitProd _))
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
    obtain ⟨e⟩ := completed_of_uniform_fibers hs eQ π hfiber
      (admissible_pullback π T hzero hneg)
    refine ⟨A, inferInstance, inferInstance, S, ?_, ?_, ?_,
      ⟨(deletedEmbedding Y x q).trans e.toEmbedding⟩⟩
    · simpa [S] using hzero
    · intro a ha
      change π a ∈ T at ha
      change π (-a) ∈ T
      rw [map_neg π]
      exact hneg (π a) ha
    · exact (Fintype.card_congr e.toEquiv).symm.trans (by simp)

end TwinQuotient



end CayleyOpenTwins
