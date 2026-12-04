/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveStability
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cap twenty-four forces ambient stability of rank-four majority rounding. -/

import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveSlices
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFourPartition

section

open Finset Module
open scoped BigOperators Classical

set_option maxHeartbeats 1500000

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy
open TwentyFourToTwentySeven (splitLast_last card_filter_coset)

attribute [local instance] LowResidues.CappedAxes.submoduleFintype

variable {n : ℕ} {f : Fin 4 → Ambient n} {a : Ambient n}

local notation "H4" => Submodule.span F (Set.range f)
local notation "g" => (Fin.snoc f a : Fin 5 → Ambient n)
local notation "H5" => Submodule.span F (Set.range g)
local notation "W5" => Exists.choose (Submodule.exists_isCompl H5)

private def splitLastLinear : Ambient 5 ≃ₗ[F] Ambient 4 × F where
  toAddEquiv := splitLast 4
  map_smul' _ _ := rfl

private noncomputable def orbitBasis (hf : LinearIndependent F f) (ha : a ∉ H4) :
    H5 ≃ₗ[F] Ambient 4 × F :=
  (Basis.span (hf.finSnoc ha)).equivFun.trans splitLastLinear

/-- The first component is a rank-five orbit in the five given directions.
The second component indexes its parallel cosets. -/
private noncomputable def orbitCoordinates (hf : LinearIndependent F f) (ha : a ∉ H4) :
    Ambient n ≃ₗ[F] (Ambient 4 × F) × ↥W5 :=
  (coordinates H5).trans (LinearEquiv.prodCongr (orbitBasis hf ha) (LinearEquiv.refl F ↥W5))

private theorem span_basis_axis {k : ℕ} {v : Fin k → Ambient n} (hv : LinearIndependent F v)
    (i : Fin k) : (Basis.span hv).equivFun (basisDirection v i) = coordinateAxis i := by
  have h : Basis.span hv i = basisDirection v i := Subtype.ext (Basis.coe_span_apply hv i)
  rw [← h]
  change (Basis.span hv).equivFun (Basis.span hv i) = Pi.single i 1
  rw [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_eq_pi_single]

private theorem orbitCoordinates_basis (hf : LinearIndependent F f) (ha : a ∉ H4) (j : Fin 5) :
    orbitCoordinates hf ha (g j) = (splitLast 4 (coordinateAxis j), 0) := by
  change (LinearEquiv.prodCongr (orbitBasis hf ha) (LinearEquiv.refl F ↥W5))
    (coordinates H5 (g j)) = _
  rw [horizontal_of_mem H5 (g j) (basisDirection g j).property]
  change (splitLast 4 ((Basis.span (hf.finSnoc ha)).equivFun (basisDirection g j)), 0) = _
  rw [span_basis_axis]

private theorem orbitCoordinates_horizontal (hf : LinearIndependent F f) (ha : a ∉ H4) (i : Fin 4) :
    orbitCoordinates hf ha (f i) = ((coordinateAxis i, 0), 0) := by
  have h := orbitCoordinates_basis hf ha i.castSucc
  rw [Fin.snoc_castSucc, splitLast_castSucc] at h
  exact h

private theorem orbitCoordinates_transverse (hf : LinearIndependent F f) (ha : a ∉ H4) :
    orbitCoordinates hf ha a = ((0, 1), 0) := by
  have h := orbitCoordinates_basis hf ha (Fin.last 4)
  rw [Fin.snoc_last, splitLast_last] at h
  exact h

private theorem orbitCoordinates_on_horizontal (hf : LinearIndependent F f) (ha : a ∉ H4)
    (p : H4) :
    orbitCoordinates hf ha p.val = (((Basis.span hf).equivFun p, 0), 0) := by
  let e := orbitCoordinates hf ha
  let left : H4 →ₗ[F] (Ambient 4 × F) × ↥W5 := e.toLinearMap.comp (H4).subtype
  let right : H4 →ₗ[F] (Ambient 4 × F) × ↥W5 :=
    (LinearMap.inl F (Ambient 4 × F) ↥W5).comp
      ((LinearMap.inl F (Ambient 4) F).comp (Basis.span hf).equivFun.toLinearMap)
  have h : left = right := by
    apply (Basis.span hf).ext
    intro i
    change e ((Basis.span hf i : H4) : Ambient n) = (((Basis.span hf).equivFun (Basis.span hf i), 0), 0)
    rw [Basis.coe_span_apply, orbitCoordinates_horizontal, Basis.equivFun_apply, Basis.repr_self, Finsupp.single_eq_pi_single]
    rfl
  exact LinearMap.congr_fun h p

private theorem mem_horizontal_iff (hf : LinearIndependent F f) (ha : a ∉ H4) (y : Ambient n) :
    y ∈ H4 ↔ (orbitCoordinates hf ha y).1.2 = 0 ∧ (orbitCoordinates hf ha y).2 = 0 := by
  let e := orbitCoordinates hf ha
  constructor
  · intro hy
    have h := orbitCoordinates_on_horizontal hf ha ⟨y, hy⟩
    exact ⟨congrArg (fun p => p.1.2) h, congrArg Prod.snd h⟩
  · intro ⟨hy₁, hy₂⟩
    let p : H4 := (Basis.span hf).equivFun.symm (e y).1.1
    have h : e p.val = e y := by
      rw [orbitCoordinates_on_horizontal, LinearEquiv.apply_symm_apply]
      exact Prod.ext (Prod.ext rfl hy₁.symm) hy₂.symm
    exact e.injective h ▸ p.property

/-- The complement coordinate indexes precisely the cosets of the five shifts. -/
private noncomputable def orbitProduct (B : Finset (Ambient n)) (hf : LinearIndependent F f)
    (ha : a ∉ H4) (x : Ambient n) : Finset (Ambient 4 × F) :=
  productFiber (orbitCoordinates hf ha).toAddEquiv B (orbitCoordinates hf ha x).2

private theorem orbitProduct_losses (B : Finset (Ambient n)) (hf : LinearIndependent F f)
    (ha : a ∉ H4) (x : Ambient n) :
    let T := orbitProduct B hf ha x
    (∀ i : Fin 4, T.card - shiftCount T (coordinateAxis i, 0) ≤
      B.card - shiftCount B (f i)) ∧
    T.card - shiftCount T (0, 1) ≤ B.card - shiftCount B a := by
  let e := (orbitCoordinates hf ha).toAddEquiv
  let w := (orbitCoordinates hf ha x).2
  have restrict (v : Ambient n) (d : Ambient 4 × F) (hv : e v = (d, 0)) :
      (productFiber e B w).card - shiftCount (productFiber e B w) d ≤ B.card - shiftCount B v := by
    rw [card_eq_sum_productFibers e B, shiftCount_eq_sum_productFibers e B v d hv,
      ← sum_tsub_distrib _ (fun u _ => shiftCount_le_card (productFiber e B u) d)]
    exact single_le_sum (fun u _ => Nat.zero_le ((productFiber e B u).card -
      shiftCount (productFiber e B u) d)) (mem_univ w)
  exact ⟨fun i => restrict (f i) _ (orbitCoordinates_horizontal hf ha i),
    restrict a _ (orbitCoordinates_transverse hf ha)⟩

/-- The aligned section through a point contains exactly the occupied points of its
horizontal coset, expressed in the horizontal basis. -/
private theorem orbitProduct_section_card (B : Finset (Ambient n)) (hf : LinearIndependent F f)
    (ha : a ∉ H4) (x y : Ambient n)
    (hy : (orbitCoordinates hf ha y).2 = (orbitCoordinates hf ha x).2) :
    (productSections (orbitProduct B hf ha x) (orbitCoordinates hf ha y).1.2).card =
      (B.filter fun z => z - y ∈ H4).card := by
  let E := orbitCoordinates hf ha
  let s := (E y).1.2
  let w := (E x).2
  have hcoset (z : Ambient n) :
      z - y ∈ H4 ↔ (E z).1.2 = s ∧ (E z).2 = w := by
    rw [mem_horizontal_iff hf ha, map_sub, Prod.fst_sub, Prod.snd_sub, Prod.snd_sub,
      sub_eq_zero, sub_eq_zero, hy]
  let j : Ambient 4 ↪ Ambient n :=
    ⟨fun p => E.symm ((p, s), w), fun _ _ h => congrArg (fun q => q.1.1) (E.symm.injective h)⟩
  have hj : (productSections (orbitProduct B hf ha x) (s : Fin 3)).map j =
      B.filter fun z => z - y ∈ H4 := by
    ext z
    rw [mem_map, mem_filter, hcoset]
    have hcast : (((s : Fin 3).val : ℕ) : F) = s := ZMod.natCast_zmod_val s
    have hs (p : Ambient 4) :
        p ∈ productSections (orbitProduct B hf ha x) (s : Fin 3) ↔ j p ∈ B := by
      simp only [productSections, orbitProduct, mem_productFiber, AddEquiv.refl_symm,
        AddEquiv.refl_apply]
      change E.symm ((p, (s.val : F)), w) ∈ B ↔ E.symm ((p, s), w) ∈ B
      rw [hcast]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(hs p).mp hp, ?_⟩
      change (E (E.symm ((p, s), w))).1.2 = s ∧ (E (E.symm ((p, s), w))).2 = w
      rw [E.apply_symm_apply]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hz, hzs, hzw⟩
      have hp : j (E z).1.1 = z := by
        change E.symm (((E z).1.1, s), w) = z
        rw [← hzs, ← hzw]
        exact E.symm_apply_apply z
      exact ⟨(E z).1.1, (hs _).mpr (hp.symm ▸ hz), hp⟩
  rw [← hj, card_map]

private theorem mem_majorityRound_iff_orbitSection (B : Finset (Ambient n))
    (hf : LinearIndependent F f) (ha : a ∉ H4) (x y : Ambient n)
    (hy : (orbitCoordinates hf ha y).2 = (orbitCoordinates hf ha x).2) :
    y ∈ majorityRound H4 B ↔
      40 < (productSections (orbitProduct B hf ha x) (orbitCoordinates hf ha y).1.2).card := by
  rw [orbitProduct_section_card B hf ha x y hy,
    mem_majorityRound_iff_fiber B f y, card_filter_coset B f y]
  have hcard : Fintype.card H4 = 81 := by
    rw [Fintype.card_congr (Basis.span hf).equivFun.toEquiv]
    simp
  rw [hcard]
  omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end

section

open Finset
open scoped BigOperators

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven.FiberOccupancy

variable {n : ℕ}

/-- The occupancy of the three points above a fixed horizontal coordinate. -/
private def transverseLineOccupancy (T : Sections n) (x : Ambient n) : ℕ :=
  ∑ s, if x ∈ T s then 1 else 0

/-- A transverse line contributes one exactly when it has both an occupied and an empty point. -/
private theorem transverseLoss_eq_nonconstant (T : Sections n) :
    transverseLoss T = (univ.filter fun x => 0 < transverseLineOccupancy T x ∧ transverseLineOccupancy T x < 3).card := by
  classical
  have card_as_sum (S : Finset (Ambient n)) :
      S.card = ∑ x : Ambient n, if x ∈ S then (1 : ℕ) else 0 := by
    simp
  have hpoint (x : Ambient n) :
      transverseLineOccupancy T x =
        ((if x ∈ T 0 ∩ T 1 then 1 else 0) + (if x ∈ T 1 ∩ T 2 then 1 else 0) +
          (if x ∈ T 2 ∩ T 0 then 1 else 0)) +
        (if 0 < transverseLineOccupancy T x ∧ transverseLineOccupancy T x < 3 then 1 else 0) := by
    by_cases h0 : x ∈ T 0 <;> by_cases h1 : x ∈ T 1 <;> by_cases h2 : x ∈ T 2 <;>
      simp only [transverseLineOccupancy, Fin.sum_univ_three, mem_inter, h0, h1, h2, ite_true, ite_false,
        and_true, and_false] <;> decide
  have hsum := sum_congr (s₁ := (univ : Finset (Ambient n))) rfl (fun x _ => hpoint x)
  rw [transverseLoss, cyclicOverlap, Fin.sum_univ_three]
  rw [card_as_sum (T 0), card_as_sum (T 1), card_as_sum (T 2),
    card_as_sum (T 0 ∩ T 1), card_as_sum (T 1 ∩ T 2), card_as_sum (T 2 ∩ T 0)]
  change (∑ x : Ambient n, ∑ s, if x ∈ T s then (1 : ℕ) else 0) = _ at hsum
  simp only [transverseLineOccupancy, Fin.sum_univ_three, sum_add_distrib] at hsum
  have hcard := card_as_sum (univ.filter fun x => 0 < transverseLineOccupancy T x ∧ transverseLineOccupancy T x < 3)
  simp only [mem_filter, mem_univ, true_and, transverseLineOccupancy, Fin.sum_univ_three] at hcard
  simp only [transverseLineOccupancy, Fin.sum_univ_three]
  omega

private theorem transverseLoss_perm (T : Sections n) (e : Equiv.Perm (Fin 3)) :
    transverseLoss (T ∘ e) = transverseLoss T := by
  have h (x : Ambient n) : transverseLineOccupancy (T ∘ e) x = transverseLineOccupancy T x :=
    Equiv.sum_comp e (fun s => if x ∈ T s then 1 else 0)
  simp only [transverseLoss_eq_nonconstant, h]

private def productOfSections (T : Sections n) : Finset (Ambient n × F) :=
  univ.filter fun p => p.1 ∈ T p.2

set_option maxHeartbeats 1500000 in
@[simp] private theorem productSections_productOfSections (T : Sections n) :
    productSections (productOfSections T) = T := by
  funext s
  ext x
  have hs : (((s.val : F) : Fin 3)) = s :=
    Fin.ext (ZMod.val_natCast_of_lt s.isLt)
  have h (p : Ambient n) (z : F) : p ∈ productFiber (AddEquiv.refl _) (productOfSections T) z ↔
      p ∈ T z := by
    rw [mem_productFiber]
    change (p, z) ∈ productOfSections T ↔ _
    simp only [productOfSections, mem_filter, mem_univ, true_and]
  exact (h x (s.val : F)).trans (by rw [hs])

@[simp] theorem productSections_compl (B : Finset (Ambient n × F)) (s : Fin 3) :
    productSections Bᶜ s = (productSections B s)ᶜ := by
  ext x
  simp [productSections]

private theorem card_section_le (S : Finset (Ambient 4)) : S.card ≤ 81 := by
  simpa using S.card_le_univ

/-- The complement choice makes a mixed triple have exactly one majority section. -/
private theorem orient_mixed (B : Finset (Ambient 4 × F))
    (hmixed : ∃ s t, 40 < (productSections B s).card ∧ (productSections B t).card ≤ 40) :
    ∃ C : Finset (Ambient 4 × F), (C = B ∨ C = Bᶜ) ∧
      ∃ s : Fin 3, 40 < (productSections C s).card ∧
        ∀ t, t ≠ s → (productSections C t).card ≤ 40 := by
  classical
  obtain ⟨s, t, hs, ht⟩ := hmixed
  by_cases h : ∀ r, r ≠ s → (productSections B r).card ≤ 40
  · exact ⟨B, Or.inl rfl, s, hs, h⟩
  · push Not at h
    obtain ⟨r, hrs, hr⟩ := h
    refine ⟨Bᶜ, Or.inr rfl, t, ?_, ?_⟩
    · rw [productSections_compl, card_compl]
      change 40 < 81 - (productSections B t).card
      omega
    · intro q hqt
      have hq : q = s ∨ q = r := by
        have hts : t ≠ s := by rintro rfl; omega
        have htr : t ≠ r := by rintro rfl; omega
        fin_cases q <;> fin_cases s <;> fin_cases t <;> fin_cases r <;> simp_all
      rw [productSections_compl, card_compl]
      change 81 - (productSections B q).card ≤ 40
      rcases hq with rfl | rfl <;> omega

/-- Complement and relabel an aligned mixed orbit, retaining each of its five losses. -/
private theorem normalize_mixed_product (B : Finset (Ambient 4 × F))
    (hmixed : ∃ s t, 40 < (productSections B s).card ∧ (productSections B t).card ≤ 40) :
    ∃ (C : Finset (Ambient 4 × F)) (e : Equiv.Perm (Fin 3)) (m u v : ℕ),
      (productSections C = productSections B ∘ e ∨
        productSections C = productSections Bᶜ ∘ e) ∧
      m ≤ 40 ∧ u ≤ v ∧ v ≤ 40 ∧
      (productSections C 0).card = 81 - m ∧
      (productSections C 1).card = u ∧ (productSections C 2).card = v ∧
      (∀ i : Fin 4, C.card - shiftCount C (coordinateAxis i, 0) =
        B.card - shiftCount B (coordinateAxis i, 0)) ∧
      C.card - shiftCount C (0, 1) = B.card - shiftCount B (0, 1) ∧
      81 - m - u ≤ C.card - shiftCount C (0, 1) := by
  classical
  obtain ⟨D, hD, s, hlarge, hsmall⟩ := orient_mixed B hmixed
  let e₀ := Equiv.swap (0 : Fin 3) s
  have h₀ : e₀ 0 = s := Equiv.swap_apply_left _ _
  let e₁ : Equiv.Perm (Fin 3) :=
    if (productSections D (e₀ 1)).card ≤ (productSections D (e₀ 2)).card then
      Equiv.refl _ else Equiv.swap 1 2
  let e := e₁.trans e₀
  have he0 : e 0 = s := by
    change e₀ (e₁ 0) = _
    have he₁ : e₁ 0 = 0 := by
      dsimp [e₁]
      split
      · rfl
      · exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    rw [he₁, h₀]
  let T := productSections D ∘ e
  have hsize : (T 0).card = (productSections D s).card := by simp [T, he0]
  have hsort : (T 1).card ≤ (T 2).card := by
    change (productSections D (e₀ (e₁ 1))).card ≤ (productSections D (e₀ (e₁ 2))).card
    dsimp [e₁]
    split
    · assumption
    · simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using Nat.le_of_not_ge (by assumption :
        ¬ (productSections D (e₀ 1)).card ≤ (productSections D (e₀ 2)).card)
  have hv : (T 2).card ≤ 40 := hsmall _ (fun h => by
    rw [← he0] at h
    exact (by decide : (2 : Fin 3) ≠ 0) (e.injective h))
  let C := productOfSections T
  have hC : productSections C = T := productSections_productOfSections T
  have hmax := card_section_le (T 0)
  let m := 81 - (T 0).card
  have hm : m ≤ 40 := by dsimp [m]; omega
  have hm' : (T 0).card = 81 - m := by dsimp [m]; omega
  refine ⟨C, e, m, (T 1).card, (T 2).card, ?_, hm, hsort, hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hC]
    rcases hD with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hC, hm']
  · rw [hC]
  · rw [hC]
  · intro i
    rw [← sum_axisLoss_productSections C, hC]
    change (∑ s, axisLoss (productSections D (e s)) i) = _
    rw [Equiv.sum_comp e (fun s => axisLoss (productSections D s) i),
      sum_axisLoss_productSections]
    rcases hD with rfl | rfl
    · rfl
    · exact Twenty.loss_compl_general _ _
  · rw [← transverseLoss_productSections C, hC, transverseLoss_perm, transverseLoss_productSections]
    rcases hD with rfl | rfl
    · rfl
    · exact Twenty.loss_compl_general _ _
  · rw [← transverseLoss_productSections C, hC, ← hm']
    have h := sectionRange_le_transverseLoss T
    dsimp [MixedMass.spread] at h
    omega

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end

section

open Finset
open scoped BigOperators

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy

variable {n : ℕ} {f : Fin 4 → Ambient n} {a : Ambient n}

local notation "H" => Submodule.span F (Set.range f)

/-- A discrepancy of majority rounding across the transverse shift makes its
actual rank-five orbit mixed. -/
private theorem orbitProduct_mixed_of_majority_change (B : Finset (Ambient n))
    (hf : LinearIndependent F f) (ha : a ∉ H) (x : Ambient n)
    (hmixed : ¬ (a + x ∈ majorityRound H B ↔ x ∈ majorityRound H B)) :
    ∃ s t, 40 < (productSections (orbitProduct B hf ha x) s).card ∧
      (productSections (orbitProduct B hf ha x) t).card ≤ 40 := by
  have hstay : (orbitCoordinates hf ha (a + x)).2 = (orbitCoordinates hf ha x).2 := by
    rw [map_add, orbitCoordinates_transverse, Prod.snd_add, zero_add]
  rw [mem_majorityRound_iff_orbitSection B hf ha x (a + x) hstay,
    mem_majorityRound_iff_orbitSection B hf ha x x rfl] at hmixed
  let s : Fin 3 := (orbitCoordinates hf ha (a + x)).1.2
  let t : Fin 3 := (orbitCoordinates hf ha x).1.2
  let T := productSections (orbitProduct B hf ha x)
  change ¬ (40 < (T s).card ↔ 40 < (T t).card) at hmixed
  by_cases hs : 40 < (T s).card
  · exact ⟨s, t, hs, Nat.le_of_not_gt (fun ht => hmixed (iff_of_true hs ht))⟩
  · exact ⟨t, s, Nat.lt_of_not_ge (fun ht => hmixed
      (iff_of_false hs (Nat.not_lt_of_ge ht))), Nat.le_of_not_gt hs⟩

/-- A failure of ambient majority stability produces the exact exceptional
downsets after normalization and simultaneous coordinate compression. -/
private theorem ambient_mixed_orbit_only_pattern (B : Finset (Ambient n))
    (hf : LinearIndependent F f) (ha : a ∉ H) (x : Ambient n)
    (hcap : ∀ i, B.card - shiftCount B (f i) ≤ 24)
    (htrans : B.card - shiftCount B a ≤ 24)
    (hmixed : ¬ (a + x ∈ majorityRound H B ↔ x ∈ majorityRound H B)) :
    ∃ (C : Finset (Ambient 4 × F)) (e : Equiv.Perm (Fin 3)) (steps : List (Fin 4)),
      let P := orbitProduct B hf ha x
      let T := productSections C
      let U := steps.foldl compressSections T
      (T = productSections P ∘ e ∨ T = productSections Pᶜ ∘ e) ∧
      (∀ i : Fin 4, C.card - shiftCount C (coordinateAxis i, 0) ≤ 24) ∧
      C.card - shiftCount C (0, 1) ≤ 24 ∧
      (∀ s, CoordinateDownset (U s)) ∧
      (∀ s, (U s).card = (T s).card) ∧
      ((U 0).card, (U 1).card, (U 2).card) = (42, 18, 18) ∧
      lossTotals U = (39, 27, 27) ∧
      MixedMass.isExceptional (lossVector U 0, lossVector U 1, lossVector U 2, lossVector U 3) =
        true := by
  obtain ⟨C, e, m, u, v, hsections, hm, huv, hv, h0, h1, h2, haxes, htrans', _⟩ :=
    normalize_mixed_product _ (orbitProduct_mixed_of_majority_change B hf ha x hmixed)
  obtain ⟨hlocal, hlocal'⟩ := orbitProduct_losses B hf ha x
  have hC (i : Fin 4) : C.card - shiftCount C (coordinateAxis i, 0) ≤ 24 :=
    (haxes i).trans_le ((hlocal i).trans (hcap i))
  have hC' : C.card - shiftCount C (0, 1) ≤ 24 :=
    htrans'.trans_le (hlocal'.trans htrans)
  obtain ⟨steps, hdown, hcard, hsizes, htotals, hexceptional⟩ :=
    compressed_only_pattern_of_product C hm huv hv h0 h1 h2 hC hC'
  refine ⟨C, e, steps, hsections, hC, hC', hdown, hcard, ?_, htotals, hexceptional⟩
  rw [hcard 0, hcard 1, hcard 2, h0, h1, h2]
  exact hsizes

/-- The exact remaining aligned obstruction suffices for ambient majority
stability for every shift of loss at most 24. -/
private theorem majority_stable_of_no_exceptional_downsets (B : Finset (Ambient n))
    (hf : LinearIndependent F f)
    (hcap : ∀ i, B.card - shiftCount B (f i) ≤ 24)
    (htrans : B.card - shiftCount B a ≤ 24)
    (hno : ∀ U : Sections 4, (∀ s, CoordinateDownset (U s)) →
      ((U 0).card, (U 1).card, (U 2).card) = (42, 18, 18) →
      lossTotals U = (39, 27, 27) →
      MixedMass.isExceptional (lossVector U 0, lossVector U 1, lossVector U 2, lossVector U 3) =
        true → False) :
    ∀ x, a + x ∈ majorityRound H B ↔ x ∈ majorityRound H B := by
  classical
  by_cases ha : a ∈ H
  · exact majority_stable H B a ha
  · intro x
    by_contra hmixed
    obtain ⟨C, _, steps, _, _, _, hdown, _, hsizes, htotals, hexceptional⟩ :=
      ambient_mixed_orbit_only_pattern B hf ha x hcap htrans hmixed
    exact hno (steps.foldl compressSections (productSections C)) hdown hsizes htotals hexceptional

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end

section

open Finset

set_option autoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

open TwentyFourToTwentySeven TwentyFourToTwentySeven.FiberOccupancy

/-- Rank-four majority rounding is stable along every ambient shift of loss at
most 24 when each of the four rounding directions has loss at most 24. -/
theorem majority_stable_of_cap24 {n : ℕ} {f : Fin 4 → Ambient n} {a : Ambient n}
    (B : Finset (Ambient n)) (hf : LinearIndependent F f)
    (hcap : ∀ i, B.card - shiftCount B (f i) ≤ 24)
    (htrans : B.card - shiftCount B a ≤ 24) :
    ∀ x, a + x ∈ majorityRound (Submodule.span F (Set.range f)) B ↔
      x ∈ majorityRound (Submodule.span F (Set.range f)) B :=
  majority_stable_of_no_exceptional_downsets B hf hcap htrans exceptional_downsets_impossible

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Residue25

end
