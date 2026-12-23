/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeMixing
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/FivePrimeMixing
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential]
   utility: none
   digest: Finite uniform mixing laws at modulus five times a prime at least thirteen. -/

import D5.S3.Fourier.WeightedPhaseRelationLattice
import D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations
import D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseLaw
import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedOrbitMixing

/-! Uniform average mixing of the native path at modulus five times a prime. -/

open Set
open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeMixing

open PrimePowerRelations PositiveOrbitTransfer FivePrimePhaseRelations

private theorem card_pathIndex (n : ℕ) : Fintype.card (PathIndex n) = n / 2 := by
  simp [PathIndex, Fintype.card_coe, Nat.card_Icc]

private noncomputable def pathRows (p : ℕ) : Fin (p / 2) ≃ PathIndex p :=
  (Fintype.equivFinOfCardEq (card_pathIndex p)).symm

private noncomputable def pathColumns : Fin 2 ≃ PathIndex 5 := pathRows 5

private noncomputable def intersection {p : ℕ} (hp : p.Prime) (hpodd : Odd p) (hp5 : p ≠ 5)
    (a : Fin (p / 2)) (j : Fin 2) :
    Fin 2 ≃ {i : PathIndex (5 * p) //
      foldedResidue p i.val = (pathRows p a).val ∧
        foldedResidue 5 i.val = (pathColumns j).val} := by
  classical
  apply (Fintype.equivFinOfCardEq ?_).symm
  rw [Fintype.card_subtype]
  exact (FivePrimeRelations.block_cardinalities hp hpodd hp5
    (pathRows p a) (pathColumns j)).2.2

private noncomputable def slotIndex {p : ℕ} (hp : p.Prime) (hpodd : Odd p) (hp5 : p ≠ 5) :
    Slot (p / 2) → PathIndex (5 * p)
  | .inl a => FivePrimeRelations.rowPivot hp hp5 (pathRows p a)
  | .inr (.inl j) => FivePrimeRelations.columnPivot hp hp5 (pathColumns j)
  | .inr (.inr (a, j, k)) => (intersection hp hpodd hp5 a j k).val

private theorem slotIndex_residues {p : ℕ} (hp : p.Prime) (hpodd : Odd p) (hp5 : p ≠ 5)
    (x : Slot (p / 2)) :
    let i := slotIndex hp hpodd hp5 x
    (foldedResidue p i.val, foldedResidue 5 i.val) =
      match x with
      | .inl a => ((pathRows p a).val, 0)
      | .inr (.inl j) => (0, (pathColumns j).val)
      | .inr (.inr (a, j, _)) => ((pathRows p a).val, (pathColumns j).val) := by
  rcases x with a | (j | ⟨a, j, k⟩)
  · have h := (FivePrimeRelations.private_pivots hp hp5).1 (pathRows p a) _ |>.mp rfl
    exact Prod.ext h.2 h.1
  · have h := (FivePrimeRelations.private_pivots hp hp5).2 (pathColumns j) _ |>.mp rfl
    exact Prod.ext h.2 h.1
  · exact Prod.ext (intersection hp hpodd hp5 a j k).property.1
      (intersection hp hpodd hp5 a j k).property.2

private theorem pathIndex_ne_zero {n : ℕ} (i : PathIndex n) : i.val ≠ 0 :=
  Nat.ne_of_gt (Finset.mem_Icc.mp i.property).1

private theorem slotIndex_injective {p : ℕ} (hp : p.Prime) (hpodd : Odd p) (hp5 : p ≠ 5) :
    Function.Injective (slotIndex hp hpodd hp5) := by
  intro x y h
  have hpair := (slotIndex_residues hp hpodd hp5 x).symm.trans
    ((congrArg (fun i : PathIndex (5 * p) =>
      (foldedResidue p i.val, foldedResidue 5 i.val)) h).trans
      (slotIndex_residues hp hpodd hp5 y))
  have hr (a a' : Fin (p / 2)) (h : (pathRows p a).val = (pathRows p a').val) : a = a' :=
    (pathRows p).injective (Subtype.ext h)
  have hc (j j' : Fin 2) (h : (pathColumns j).val = (pathColumns j').val) : j = j' :=
    pathColumns.injective (Subtype.ext h)
  rcases x with a | (j | ⟨a, j, k⟩) <;> rcases y with a' | (j' | ⟨a', j', k'⟩)
  · rw [hr _ _ (congrArg Prod.fst hpair)]
  · exact (pathIndex_ne_zero (pathRows p a) (congrArg Prod.fst hpair)).elim
  · exact (pathIndex_ne_zero (pathColumns j') (congrArg Prod.snd hpair).symm).elim
  · exact (pathIndex_ne_zero (pathRows p a') (congrArg Prod.fst hpair).symm).elim
  · rw [hc _ _ (congrArg Prod.snd hpair)]
  · exact (pathIndex_ne_zero (pathRows p a') (congrArg Prod.fst hpair).symm).elim
  · exact (pathIndex_ne_zero (pathColumns j) (congrArg Prod.snd hpair)).elim
  · exact (pathIndex_ne_zero (pathRows p a) (congrArg Prod.fst hpair)).elim
  · have ha := hr _ _ (congrArg Prod.fst hpair)
    have hj := hc _ _ (congrArg Prod.snd hpair)
    subst a'
    subst j'
    have hk := (intersection hp hpodd hp5 a j).injective (Subtype.ext h)
    rw [hk]

private noncomputable def nativeSlots {p : ℕ} (hp : p.Prime) (hpodd : Odd p) (hp5 : p ≠ 5) :
    Slot (p / 2) ≃ PathIndex (5 * p) :=
  Equiv.ofBijective _ ⟨slotIndex_injective hp hpodd hp5, by
    by_contra h
    have hlt := Fintype.card_lt_of_injective_not_surjective _ (slotIndex_injective hp hpodd hp5) h
    obtain ⟨d, hd⟩ := hpodd
    simp only [card_pathIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hlt
    omega⟩

private theorem mem_rowImage {p : ℕ} (hp : p.Prime) (hpodd : Odd p) (hp5 : p ≠ 5)
    (a : Fin (p / 2)) (x : Slot (p / 2)) :
    x ∈ range (rowSlots a) ↔
      foldedResidue p (nativeSlots hp hpodd hp5 x).val = (pathRows p a).val := by
  have h := congrArg Prod.fst (slotIndex_residues hp hpodd hp5 x)
  change foldedResidue p (slotIndex hp hpodd hp5 x).val = _ at h
  change _ ↔ foldedResidue p (slotIndex hp hpodd hp5 x).val = _
  rw [h]
  have ha (a' : Fin (p / 2)) : (pathRows p a').val = (pathRows p a).val ↔ a' = a :=
    ⟨fun he => (pathRows p).injective (Subtype.ext he), fun he => by rw [he]⟩
  rcases x with a' | (j | ⟨a', j, k⟩)
  · change _ ↔ (pathRows p a').val = (pathRows p a).val
    rw [ha]
    constructor
    · rintro ⟨(⟨⟩ | ⟨j, k⟩), h⟩ <;> cases h
      rfl
    · rintro rfl
      exact ⟨Sum.inl (), rfl⟩
  · change _ ↔ 0 = (pathRows p a).val
    constructor
    · rintro ⟨(⟨⟩ | ⟨j', k⟩), h⟩ <;> cases h
    · exact fun he => (pathIndex_ne_zero (pathRows p a) he.symm).elim
  · change _ ↔ (pathRows p a').val = (pathRows p a).val
    rw [ha]
    constructor
    · rintro ⟨(⟨⟩ | ⟨j', k'⟩), h⟩ <;> cases h
      rfl
    · rintro rfl
      exact ⟨Sum.inr (j, k), rfl⟩

private theorem mem_colImage {p : ℕ} (hp : p.Prime) (hpodd : Odd p) (hp5 : p ≠ 5)
    (j : Fin 2) (x : Slot (p / 2)) :
    x ∈ range (colSlots j) ↔
      foldedResidue 5 (nativeSlots hp hpodd hp5 x).val = (pathColumns j).val := by
  have h := congrArg Prod.snd (slotIndex_residues hp hpodd hp5 x)
  change foldedResidue 5 (slotIndex hp hpodd hp5 x).val = _ at h
  change _ ↔ foldedResidue 5 (slotIndex hp hpodd hp5 x).val = _
  rw [h]
  have hj (j' : Fin 2) : (pathColumns j').val = (pathColumns j).val ↔ j' = j :=
    ⟨fun he => pathColumns.injective (Subtype.ext he), fun he => by rw [he]⟩
  rcases x with a | (j' | ⟨a, j', k⟩)
  · change _ ↔ 0 = (pathColumns j).val
    constructor
    · rintro ⟨(⟨⟩ | ⟨a', k⟩), h⟩ <;> cases h
    · exact fun he => (pathIndex_ne_zero (pathColumns j) he.symm).elim
  · change _ ↔ (pathColumns j').val = (pathColumns j).val
    rw [hj]
    constructor
    · rintro ⟨(⟨⟩ | ⟨a, k⟩), h⟩ <;> cases h
      rfl
    · rintro rfl
      exact ⟨Sum.inl (), rfl⟩
  · change _ ↔ (pathColumns j').val = (pathColumns j).val
    rw [hj]
    constructor
    · rintro ⟨(⟨⟩ | ⟨a', k'⟩), h⟩ <;> cases h
      rfl
    · rintro rfl
      exact ⟨Sum.inr (a, k), rfl⟩

private theorem prod_native_block {I S P G : Type*} [Fintype I] [Fintype P] [CommMonoid G]
    {e : S ≃ P} (embedding : I ↪ S) {block : P → Prop} [DecidablePred block]
    (hblock : ∀ x, x ∈ range embedding ↔ block (e x)) (z : S → G) :
    (∏ i ∈ Finset.univ.filter block, z (e.symm i)) = ∏ u, z (embedding u) := by
  symm
  apply Finset.prod_nbij (fun u => e (embedding u))
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hblock _).mp ⟨u, rfl⟩⟩
  · exact (e.injective.comp embedding.injective).injOn
  · intro i hi
    have hb := (Finset.mem_filter.mp hi).2
    have hs : e.symm i ∈ range embedding := (hblock _).mpr (by simpa using hb)
    obtain ⟨u, hu⟩ := hs
    exact ⟨u, Finset.mem_univ _, (congrArg e hu).trans (e.apply_symm_apply i)⟩
  · intro u _
    rw [e.symm_apply_apply]

private theorem block_character_eq_one {I B : Type*} [Fintype I] [Fintype B]
    (z : I → Circle) (residue : I → ℕ) (index : B → ℕ) (weight : B → ℤ)
    (hblock : ∀ b, (∏ i ∈ Finset.univ.filter (fun i => residue i = index b), z i) = 1) :
    (∏ i, z i ^ (∑ b, if index b = residue i then weight b else 0)) = 1 := by
  classical
  have hexp (x : Circle) (f : B → ℤ) (s : Finset B) :
      x ^ (∑ b ∈ s, f b) = ∏ b ∈ s, x ^ f b := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih => rw [Finset.sum_insert hb, zpow_add, ih, Finset.prod_insert hb]
  simp_rw [hexp]
  rw [Finset.prod_comm]
  apply Finset.prod_eq_one
  intro b _
  rw [← one_zpow (weight b), ← hblock b, ← Finset.prod_zpow, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : residue i = index b
  · simp [hi]
  · simp [hi, Ne.symm hi]

private theorem mem_closure_of_blocks {p : ℕ} (hp : p.Prime) (hpodd : Odd p) (hp5 : p ≠ 5)
    (z : PathIndex (5 * p) → Circle)
    (hrow : ∀ r : PathIndex p,
      (∏ i ∈ Finset.univ.filter (fun i : PathIndex (5 * p) => foldedResidue p i.val = r.val),
        z i) = 1)
    (hcol : ∀ s : PathIndex 5,
      (∏ i ∈ Finset.univ.filter (fun i : PathIndex (5 * p) => foldedResidue 5 i.val = s.val),
        z i) = 1) :
    z ∈ closure (phaseOrbit (5 * p) '' Ioi 0) := by
  have hc := D5.S3.Fourier.WeightedPhaseRelationLattice.closure_real_phase_orbit (frequency (5 * p))
  change z ∈ closure
    ((fun (t : ℝ) (i : PathIndex (5 * p)) => Circle.exp (frequency (5 * p) i * t)) '' Ioi 0)
  rw [(hc.2 0).2, hc.1]
  intro c hc
  obtain ⟨w, hw, _⟩ := (FivePrimeRelations.sum_frequencies_eq_zero_iff hp hpodd hp5 c).mp hc
  simp_rw [hw, zpow_add]
  rw [Finset.prod_mul_distrib, block_character_eq_one z _ Subtype.val w.1 hrow,
    block_character_eq_one z _ Subtype.val w.2 hcol, mul_one]

/-- Every prime at least thirteen gives a finite positive uniform mixing law
for the native path with one fewer vertex than five times that prime. -/
theorem five_prime {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    let q := 5 * p
    let N := q - 1
    ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ (N / 2) ^ 2 + 1 ∧
      Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  intro q N
  have hpodd := hp.odd_of_ne_two (by omega)
  have hp5 : p ≠ 5 := by omega
  have hqodd : Odd q := (by decide : Odd 5).mul hpodd
  have hdenom : (2 : ℝ) * ((5 * (p / 2) + 2 : ℕ) : ℝ) = (N : ℝ) := by
    have h : 2 * (5 * (p / 2) + 2) = N := by
      obtain ⟨d, hd⟩ := hpodd
      dsimp [N, q]
      omega
    exact_mod_cast h
  obtain ⟨hstretch, k, w, z, hw, hmass, hunit, _, hrow, hcol, hdiff, hsum⟩ :=
    FivePrimePhaseLaw.finite_five_prime_stretched_phase_law (b := p / 2) (by omega)
  let e := nativeSlots hp hpodd hp5
  let Z (a : Fin k) (i : PathIndex q) : Circle :=
    ⟨z a (e.symm i), mem_sphere_zero_iff_norm.mpr (hunit a (e.symm i))⟩
  apply StretchedOrbitMixing.mixing_of_stretched_phase_moments hqodd w Z
    (FivePrimePhaseMoments.stretch ((5 * (p / 2) + 2 : ℕ) : ℝ))
    ((by norm_num : (1 : ℝ) < 36 / 31).trans hstretch) hw hmass
  · intro a
    apply mem_closure_of_blocks hp hpodd hp5
    · intro r
      obtain ⟨r, rfl⟩ := (pathRows p).surjective r
      apply Circle.coe_injective
      change Circle.coeHom (∏ i ∈ Finset.univ.filter
        (fun i : PathIndex q => foldedResidue p i.val = (pathRows p r).val), Z a i) = 1
      rw [map_prod]
      exact (prod_native_block (rowSlots r) (mem_rowImage hp hpodd hp5 r) (z a)).trans (hrow a r)
    · intro s
      obtain ⟨s, rfl⟩ := pathColumns.surjective s
      apply Circle.coe_injective
      change Circle.coeHom (∏ i ∈ Finset.univ.filter
        (fun i : PathIndex q => foldedResidue 5 i.val = (pathColumns s).val), Z a i) = 1
      rw [map_prod]
      exact (prod_native_block (colSlots s) (mem_colImage hp hpodd hp5 s) (z a)).trans (hcol a s)
  · intro i j hij
    rw [← hdenom]
    exact hdiff (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
  · intro i j
    exact hsum (e.symm i) (e.symm j)

end D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeMixing
