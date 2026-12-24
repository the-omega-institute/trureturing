/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/Representation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A field-size bound for representing all phylogenetic maximizers. -/

import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Specialization
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.HahnResidue
import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.ValuedElimination
import Mathlib.SetTheory.Cardinal.Finite

section

set_option autoImplicit false

open Finset
open scoped HahnSeries

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

variable {F Γ : Type*} [Field F] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem map_rootMinor {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) (s : Finset (Fin n)) :
    rootMinor (M.map f) s = f (rootMinor M s) :=
  (f.map_det _).symm

private theorem orderTop_minor_of_image {n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) F⟦Γ⟧) (u : Fin k ↪ Fin n)
    (s : Finset (Fin n)) (hu : univ.map u = s) :
    ((M.submatrix (Fin.castLE hk) u).det).orderTop =
      (rootMinor M s).orderTop := by
  classical
  have hs : s.card = k := by simp [← hu]
  subst k
  let q := s.orderIsoOfFin rfl
  let ue : Fin s.card ≃ s := Equiv.ofBijective (fun i =>
    ⟨u i, Eq.mp (congrArg (fun a => u i ∈ a) hu) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩)
    ⟨fun _ _ h => u.injective (congrArg Subtype.val h), fun j => by
      have hj := Eq.mpr (congrArg (fun a => j.val ∈ a) hu) j.property
      obtain ⟨i, _, hi⟩ := mem_map.mp hj
      exact ⟨i, Subtype.ext hi⟩⟩
  let perm := ue.trans q.toEquiv.symm
  have hperm (i : Fin s.card) : columns s (perm i) = u i := by
    change (q (q.symm (ue i))).val = _
    rw [q.apply_symm_apply]
    rfl
  let N := M.submatrix (prefixRows s) (columns s)
  have hmatrix : M.submatrix (Fin.castLE hk) u = N.submatrix id perm := by
    apply Matrix.ext
    intro i j
    change M (Fin.castLE hk i) (u j) = M (prefixRows s i) (columns s (perm j))
    rw [hperm j]
    rfl
  rw [hmatrix, Matrix.det_permute']
  change (_ * N.det).orderTop = N.det.orderTop
  rcases Int.units_eq_one_or (Equiv.Perm.sign perm) with h | h
  · simp [h]
  · simp [h, HahnSeries.orderTop_neg]

private theorem orderTop_minor_of_embedding {n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) F⟦Γ⟧) (u : Fin k ↪ Fin n) :
    ((M.submatrix (Fin.castLE hk) u).det).orderTop =
      (rootMinor M (univ.map u)).orderTop :=
  orderTop_minor_of_image hk M u _ rfl

noncomputable def minExponent (t : Tree Γ) (k : ℕ) (hk : k ≤ t.size) : Γ :=
  let sets := (univ : Finset (Fin t.size)).powersetCard k
  let hh : sets.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  (sets.image t.exponent).min' (hh.image _)

omit [IsOrderedAddMonoid Γ] in
private theorem minExponent_spec (t : Tree Γ) (k : ℕ) (hk : k ≤ t.size) :
    (∃ s : Finset (Fin t.size), s.card = k ∧ t.exponent s = minExponent t k hk) ∧
    ∀ s : Finset (Fin t.size), s.card = k → minExponent t k hk ≤ t.exponent s := by
  classical
  constructor
  · obtain ⟨s, hs, he⟩ := mem_image.mp (min'_mem _ _ :
      minExponent t k hk ∈ ((univ : Finset (Fin t.size)).powersetCard k).image t.exponent)
    exact ⟨s, (mem_powersetCard.mp hs).2, he⟩
  · intro s hs
    exact min'_le _ _ (mem_image.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, rfl⟩)

omit [IsOrderedAddMonoid Γ] in
private theorem is_min_iff (t : Tree Γ) (s : Finset (Fin t.size)) :
    (∀ a : Finset (Fin t.size), a.card = s.card → t.exponent s ≤ t.exponent a) ↔
      t.exponent s = minExponent t s.card (by simpa using s.card_le_univ) := by
  have ⟨⟨a, ha, he⟩, hlo⟩ := minExponent_spec t s.card (by simpa using s.card_le_univ)
  exact ⟨fun h => le_antisymm (he ▸ h a ha) (hlo s rfl), fun h a ha => h ▸ hlo a ha⟩

theorem exists_normalized_root_minors (t : Tree Γ) (hc : t.Concave)
    (hF : ((2 ^ t.size : ℕ) : ℕ∞) ≤ ENat.card F) :
    ∃ (x : t.Vars → F)
      (B : Matrix (Fin t.size) (Fin t.size) (D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.v (F := F) (Γ := Γ)).valuationSubring),
      ∀ s : Finset (Fin t.size),
        (rootMinor (((t.matrix F).map (specialize t x)).map D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.toHahn) s).orderTop =
          (t.exponent s : WithTop Γ) ∧
        (rootMinor (B.map (D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.v (F := F) (Γ := Γ)).valuationSubring.toSubring.subtype)
          s).orderTop =
          ((t.exponent s - minExponent t s.card (by simpa using s.card_le_univ) : Γ) : WithTop Γ) ∧
        (rootMinor (B.map D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue) s ≠ 0 ↔
          t.exponent s = minExponent t s.card (by simpa using s.card_le_univ)) := by
  classical
  have hgrid : Nonempty (Fin (2 ^ t.size) ↪ F) := by
    cases finite_or_infinite F with
    | inl h =>
      let := Fintype.ofFinite F
      rw [ENat.card_eq_coe_fintype_card] at hF
      exact Function.Embedding.nonempty_of_card_le
        (by simpa using (ENat.natCast_le_natCast.mp hF))
    | inr h => exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding F)⟩
  obtain ⟨x, hx⟩ := exists_specialization t hc hgrid.some
  let M₀ := (t.matrix F).map (specialize t x)
  let M := M₀.map D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.toHahn
  have horder (s : Finset (Fin t.size)) :
      (rootMinor M s).orderTop = (t.exponent s : WithTop Γ) := by
    rw [show rootMinor M s = _ from map_rootMinor D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.toHahn M₀ s]
    exact D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.orderTop_toHahn _ _ (hx s).1 (hx s).2
  have hdet : M.det ≠ 0 := by
    let e : Fin t.size ↪ Fin t.size := Function.Embedding.refl _
    have hfull : M.det.orderTop = (t.exponent (univ.map e) : WithTop Γ) :=
      (orderTop_minor_of_embedding le_rfl M e).trans (horder _)
    intro hz
    simp [hz] at hfull
  let v := D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.v (F := F) (Γ := Γ)
  obtain ⟨L, B, p, hL, hd, hB, hp, hz⟩ := D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Valuation.exists_echelon v M hdet
  have hres (s : Finset (Fin t.size)) :
      rootMinor (B.map D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue) s ≠ 0 ↔
        t.exponent s = minExponent t s.card (by simpa using s.card_le_univ) := by
    let hk : s.card ≤ t.size := by simpa using s.card_le_univ
    have hr := D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Valuation.reduced_prefix_minor_iff_of_echelon v D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue
      D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue_eq_zero_iff M L B hL hd hB p hp hz hk (columns s).toEmbedding
    change rootMinor (B.map D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue) s ≠ 0 ↔ _ at hr
    rw [hr, ← is_min_iff]
    have hv (u : Fin s.card ↪ Fin t.size) :
        v ((M.submatrix (Fin.castLE hk) u).det) ≤ v (rootMinor M s) ↔
        t.exponent s ≤ t.exponent (univ.map u) := by
      rw [D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.v_le_iff, orderTop_minor_of_embedding, horder, horder, WithTop.coe_le_coe]
    constructor
    · intro h a ha
      let u := a.orderEmbOfFin ha
      simpa only [u, map_orderEmbOfFin_univ] using (hv u.toEmbedding).mp (h u.toEmbedding)
    · intro h u
      exact (hv u).mpr (h _ (by simp))
  let shift (k : ℕ) : Γ :=
    if hk : k ≤ t.size then (L.submatrix (Fin.castLE hk) (Fin.castLE hk)).det.order else 0
  let ι := v.valuationSubring.toSubring.subtype
  have hshift (s : Finset (Fin t.size)) :
      (rootMinor (B.map ι) s).orderTop = ((shift s.card + t.exponent s : Γ) : WithTop Γ) := by
    let hk : s.card ≤ t.size := by simpa using s.card_le_univ
    let Lk := L.submatrix (Fin.castLE hk) (Fin.castLE hk)
    have hfactor : rootMinor (B.map ι) s = Lk.det * rootMinor M s := by
      rw [hB]
      change ((L * M).submatrix (Fin.castLE hk) (columns s)).det =
        Lk.det * (M.submatrix (Fin.castLE hk) (columns s)).det
      rw [← Matrix.det_mul]
      exact congrArg Matrix.det (D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Valuation.prefix_mul hk L M hL (columns s))
    have hLk : Lk.IsLowerTriangular := by
      intro i j hij
      exact hL hij
    have hLdet : Lk.det ≠ 0 := hLk.det_ne_zero_iff.mpr fun i => hd (Fin.castLE hk i)
    have hLorder : Lk.det.orderTop = (shift s.card : WithTop Γ) := by
      rw [show shift s.card = Lk.det.order from dite_eq_left hk]
      exact (HahnSeries.order_eq_orderTop_of_ne_zero hLdet).symm
    rw [hfactor, HahnSeries.orderTop_mul, hLorder, horder, WithTop.coe_add]
  refine ⟨x, B, fun s => ⟨horder s, ?_, hres s⟩⟩
  let hk : s.card ≤ t.size := by simpa using s.card_le_univ
  obtain ⟨⟨a, ha, he⟩, _⟩ := minExponent_spec t s.card hk
  have hmin (k : ℕ) (hak : a.card = k) (hk' : k ≤ t.size) :
      minExponent t a.card (by simpa using a.card_le_univ) = minExponent t k hk' := by
    subst k
    rfl
  have hExt : rootMinor (B.map D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue) a ≠ 0 :=
    (hres a).mpr (he.trans (hmin s.card ha hk).symm)
  have hzero : (rootMinor (B.map ι) a).orderTop = 0 := by
    have hunit := (D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Valuation.reduced_det_ne_zero_iff v D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue
      D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue_eq_zero_iff (B.submatrix (prefixRows a) (columns a))).mp hExt
    change v (ι (rootMinor B a)) = 1 at hunit
    rw [map_rootMinor]
    exact hunit
  have hsum : shift s.card + minExponent t s.card hk = 0 := by
    apply WithTop.coe_eq_coe.mp
    simpa only [ha, he, WithTop.coe_zero] using (hshift a).symm.trans hzero
  rw [hshift s, show shift s.card = -minExponent t s.card hk from eq_neg_of_add_eq_zero_left hsum]
  simp [sub_eq_add_neg, add_comm]

/-- A single matrix over the given field represents every cardinality-wise
maximizer of the original phylogenetic score. -/
theorem result (t : Tree Γ) (hc : t.Concave)
    (hF : ((2 ^ t.size : ℕ) : ℕ∞) ≤ ENat.card F) :
    ∃ A : Matrix (Fin t.size) (Fin t.size) F,
      ∀ s : Finset (Fin t.size), rootMinor A s ≠ 0 ↔
        ∀ a : Finset (Fin t.size), a.card = s.card → t.score a ≤ t.score s := by
  obtain ⟨_, B, hB⟩ := exists_normalized_root_minors t hc hF
  refine ⟨B.map D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.Hahn.residue, fun s => ?_⟩
  rw [(hB s).2.2, ← is_min_iff]
  constructor <;> intro h a ha <;> specialize h a ha
  · rw [Tree.exponent_eq_score_empty_sub_score, Tree.exponent_eq_score_empty_sub_score] at h
    exact (sub_le_sub_iff_left _).mp h
  · rw [Tree.exponent_eq_score_empty_sub_score, Tree.exponent_eq_score_empty_sub_score]
    exact sub_le_sub_left h _

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid

end
