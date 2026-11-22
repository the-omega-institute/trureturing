/- GID: D5/S3/VertexAlgebra/Modules/RankOne/RankOneSource
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/RankOneSource
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Standard rank-one coordinate sources. -/

import D5.S3.VertexAlgebra.Modules.RankOne.RankOneTwistedParity
import D5.S3.VertexAlgebra.Modules.Zhu.ModuleOneModeTopSpan
import D5.S3.VertexAlgebra.Energy.LatticeCoefficientEnergy
import D5.S3.VertexAlgebra.Sectors.LatticeSectorBorcherds

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.RankOneTwistedTopDetection

open LatticeGeneratingFieldLocality LatticeAllStateField LatticeInvolution
open LatticePositiveEnergy LatticeSectorIntertwiner LatticeAllStateReconstruction
open RankOneTwistedParity IntertwinerZhuTop MvPolynomial
open scoped VertexOperator DirectSum BigOperators

noncomputable section

variable {D : LatticeData} {i : Fin D.rank}

private def Supported (i : Fin D.rank) (d : Exponent D) : Prop :=
  ∀ x ∈ d.support, x.1 = i

private theorem supported_sub {d u : Exponent D} (h : Supported i d) :
    Supported i (d - u) := fun x hx => h x (Finsupp.support_tsub hx)

private def coordinateSpace (i : Fin D.rank) : Submodule ℂ (Oscillator D) where
  carrier := {p | ∀ d, ¬ Supported i d → p.coeff d = 0}
  zero_mem' := by simp
  add_mem' hp hq := by
    intro d hd
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp d hd, hq d hd, add_zero]
  smul_mem' c p hp := by
    intro d hd
    rw [MvPolynomial.coeff_smul, hp d hd, smul_zero]

private theorem monomial_coordinate {d : Exponent D} (hd : Supported i d) (c : ℂ) :
    monomial d c ∈ coordinateSpace i := by
  intro u hu
  rw [coeff_monomial]
  split_ifs with he
  · exact False.elim (hu (he ▸ hd))
  · rfl

private theorem word_coordinate (w : List ℕ) : coordinateWord D i w ∈ coordinateSpace i := by
  classical
  have hw : ∃ d : Exponent D, Supported i d ∧ coordinateWord D i w = monomial d 1 := by
    induction w with
    | nil => exact ⟨0, by simp [Supported], by simp [coordinateWord]⟩
    | cons n w ih =>
      obtain ⟨d, hd, hw⟩ := ih
      refine ⟨Finsupp.single (i,n) 1 + d, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
        · simpa using congrArg Prod.fst (Finsupp.support_single_subset h |> Finset.mem_singleton.mp)
        · exact hd x h
      · change X (i,n) * coordinateWord D i w = _
        rw [hw, X, monomial_mul_monomial, one_mul]
  obtain ⟨d, hd, hw⟩ := hw
  rw [hw]
  exact monomial_coordinate hd 1

private theorem even_monomial {d : Exponent D} (hd : Supported i d)
    (he : (occurrences D d).length % 2 = 0) :
    Finsupp.single (0 : Charge D) (monomial d (1 : ℂ)) ∈ evenHeisenberg D i := by
  let w := (occurrences D d).map Prod.snd
  have hw : ∀ x ∈ occurrences D d, x.1 = i := by
    intro x hx
    exact hd x ((Finsupp.mem_toMultiset _ _).mp (by simpa [occurrences] using hx))
  have hlist : w.map (fun n => (i,n)) = occurrences D d := by
    rw [List.map_map]
    calc
      _ = (occurrences D d).map id := by
        apply List.map_congr_left
        intro x hx
        exact Prod.ext (hw x hx).symm rfl
      _ = _ := List.map_id _
  apply Submodule.subset_span
  refine ⟨w, by simpa [w] using he, ?_⟩
  congr 1
  rw [← occurrences_product D d, ← hlist]
  simp [coordinateWord, List.map_map, Function.comp_def]

private def evenGenerators (D : LatticeData) (i : Fin D.rank) : Set (Carrier D) :=
  {v | ∃ d : Exponent D, Supported i d ∧ (occurrences D d).length % 2 = 0 ∧
    v = Finsupp.single 0 (monomial d 1)}

private theorem evenGenerators_le (D : LatticeData) (i : Fin D.rank) :
    Submodule.span ℂ (evenGenerators D i) ≤ evenHeisenberg D i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨d, hd, he, rfl⟩
  exact even_monomial hd he

private theorem even_single_mem_span {p : Oscillator D} (hp : p ∈ coordinateSpace i)
    (hf : Finsupp.single (0 : Charge D) p ∈ fixedSpace D) :
    Finsupp.single (0 : Charge D) p ∈ Submodule.span ℂ (evenGenerators D i) := by
  classical
  have hσ : sigma D p = p := by
    have h := (mem_fixedSpace D _).mp hf
    change thetaLinear D (Finsupp.single 0 p) = Finsupp.single 0 p at h
    rw [theta_single, neg_zero] at h
    exact Finsupp.single_injective _ h
  have term (d : Exponent D) (hd : d ∈ p.support) :
      Finsupp.single (0 : Charge D) (monomial d (p.coeff d)) ∈
        Submodule.span ℂ (evenGenerators D i) := by
    have hk : Supported i d := by
      by_contra h
      exact (mem_support_iff.mp hd) (hp d h)
    have hs : (-1 : ℂ) ^ (occurrences D d).length * p.coeff d = p.coeff d := by
      have h := congrArg (fun q : Oscillator D => q.coeff d) hσ
      conv_lhs at h => rw [p.as_sum]
      simp only [map_sum, coeff_sum] at h
      have hmon (b : Exponent D) :
          sigma D (monomial b (p.coeff b)) =
            ((-1 : ℂ) ^ (occurrences D b).length * p.coeff b) • monomial b 1 := by
        have hc : monomial b (p.coeff b) = p.coeff b • monomial b 1 := by
          rw [smul_monomial, smul_eq_mul, mul_one]
        rw [hc, sigma_smul, sigma_monomial, smul_smul, mul_comm]
      simp_rw [hmon, coeff_smul, coeff_monomial, smul_eq_mul] at h
      simpa [Finset.sum_ite_eq', hd] using h
    have he : (occurrences D d).length % 2 = 0 := by
      have heq := (mul_eq_mul_right_iff.mp (hs.trans (one_mul _).symm)).resolve_right
        (mem_support_iff.mp hd)
      rw [neg_one_pow_eq_pow_mod_two] at heq
      by_contra hn
      rw [show (occurrences D d).length % 2 = 1 by omega, pow_one] at heq
      norm_num at heq
    have h := (Submodule.span ℂ (evenGenerators D i)).smul_mem (p.coeff d)
      (Submodule.subset_span (show Finsupp.single 0 (monomial d 1) ∈ evenGenerators D i from
        ⟨d, hk, he, rfl⟩))
    have heq : p.coeff d • Finsupp.single (0 : Charge D) (monomial d 1) =
        Finsupp.single 0 (monomial d (p.coeff d)) := by
      change p.coeff d • (Finsupp.lsingle 0 : Oscillator D →ₗ[ℂ] Carrier D) (monomial d 1) = _
      rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
      rfl
    rw [heq] at h
    exact h
  nth_rw 1 [p.as_sum]
  change (Finsupp.lsingle (0 : Charge D) : Oscillator D →ₗ[ℂ] Carrier D)
    (∑ d ∈ p.support, monomial d (p.coeff d)) ∈ _
  rw [map_sum]
  exact (Submodule.span ℂ (evenGenerators D i)).sum_mem term

private theorem even_coordinate {s : Carrier D} (hs : s ∈ evenHeisenberg D i) :
    s ∈ (coordinateSpace i).map (Finsupp.lsingle (0 : Charge D)) := by
  refine Submodule.span_le.mpr ?_ hs
  rintro _ ⟨w, _, rfl⟩
  exact Submodule.mem_map.mpr ⟨_, word_coordinate w, rfl⟩

open private wordMap wordCoeff wordCoeff_cons from
  D5.S3.VertexAlgebra.Sewing.CanonicalOccupationRow
open private canonical_coefficient_expansion from
  D5.S3.VertexAlgebra.Sewing.CanonicalOccupation
open CanonicalOccupationSewing (b)

private theorem zero_word_off_coordinate (w : List (Index D))
    (hw : ∀ x ∈ w, x.1 = i) (m : ℤ) (d e : Exponent D)
    (hd : Supported i d) (he : ¬ Supported i e) :
    wordCoeff D 0 0 w m e d = 0 := by
  induction w generalizing m d e with
  | nil =>
    have hne : e ≠ d := fun h => he (h ▸ hd)
    simp only [wordCoeff, wordMap, wordField, actual_zero, LinearMap.comp_apply,
      Finsupp.lsingle_apply, zero_add, FieldNormalProduct.identityField,
      VertexOperator.ncoeff_of_coeff]
    split_ifs <;> simp [b, coeff_monomial, Ne.symm hne]
  | cons x w ih =>
    have hx := hw x (List.mem_cons_self ..)
    have ht : ∀ y ∈ w, y.1 = i := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    rw [wordCoeff_cons]
    have hc : ∀ j : ℕ, ¬ Supported i (e - Finsupp.single (x.1, j + x.2) 1) := by
      intro j hj
      apply he
      intro y hy
      by_cases h : y = (x.1, j + x.2)
      · exact (congrArg Prod.fst h).trans hx
      · apply hj y
        rw [Finsupp.mem_support_iff, Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, tsub_zero]
        exact Finsupp.mem_support_iff.mp hy
    have hfirst : (∑ j ∈ Finset.range (CanonicalOccupationSewing.level D e),
        ((j + x.2).choose x.2 : ℂ) *
          if (x.1, j + x.2) ∈ e.support then
            wordCoeff D 0 0 w (m + j) (e - Finsupp.single (x.1, j + x.2) 1) d
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [ih ht (m + j) d _ hd (hc j)]
    rw [hfirst, zero_add]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs <;> simp [ih ht (m - j - 1) d e hd he,
      fun y : Fin D.rank => ih ht (m - j - 1) (d - Finsupp.single (y, j - x.2 - 1) 1)
        e (supported_sub hd) he]

/-- The actual lattice state coefficients close on the even words of a single coordinate. -/
theorem source_closed {a b' : Carrier D} (ha : a ∈ evenHeisenberg D i)
    (hb : b' ∈ evenHeisenberg D i) (n : ℤ) : mu D a n b' ∈ evenHeisenberg D i := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp (even_coordinate ha)
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp (even_coordinate hb)
  have h := single_action D 0 p q n
  change Finsupp.single (0 : Charge D) (action D 0 p n q) = mu D _ n _ at h
  change mu D (Finsupp.single 0 p) n (Finsupp.single 0 q) ∈ _
  rw [← h]
  apply evenGenerators_le D i
  apply even_single_mem_span
  · intro e he
    change (canonical D 0 0 p n q).coeff e = 0
    rw [canonical_coefficient_expansion]
    apply Finset.sum_eq_zero
    intro u hu
    apply Finset.sum_eq_zero
    intro d hd
    have hu' : Supported i u := by
      by_contra hn
      exact (mem_support_iff.mp hu) (hp u hn)
    have hd' : Supported i d := by
      by_contra hn
      exact (mem_support_iff.mp hd) (hq d hn)
    rw [zero_word_off_coordinate _ (fun x hx => hu' x
      ((Finsupp.mem_toMultiset _ _).mp (by simpa [occurrences] using hx))) n d e hd' he,
      mul_zero]
  · rw [h]
    exact fixed_mode_closed D _ _ ((mem_fixedSpace D _).mpr (evenHeisenberg_fixed D i _ ha))
      ((mem_fixedSpace D _).mpr (evenHeisenberg_fixed D i _ hb)) n

def sourceModes (D : LatticeData) (i : Fin D.rank) :
    Modes (evenHeisenberg D i) (evenHeisenberg D i) (evenHeisenberg D i) :=
  fun n => LinearMap.mk₂ ℂ
    (fun a b => ⟨mu D a.val n b.val, source_closed a.property b.property n⟩)
    (fun a b u => Subtype.ext (by simp [mu, map_add]))
    (fun c a b => Subtype.ext (by simp [mu, map_smul]))
    (fun a b u => Subtype.ext (by simp [mu, map_add]))
    (fun c a b => Subtype.ext (by simp [mu, map_smul]))

def sourceIntoFixed (D : LatticeData) (i : Fin D.rank) :
    evenHeisenberg D i →ₗ[ℂ] FixedCarrier D :=
  (evenHeisenberg D i).subtype.codRestrict (fixedSpace D) fun a =>
    (mem_fixedSpace D _).mpr (evenHeisenberg_fixed D i _ a.property)

theorem sourceIntoFixed_mode (n : ℤ) (s t : evenHeisenberg D i) :
    sourceIntoFixed D i (sourceModes D i n s t) =
      fixedMode D (sourceIntoFixed D i s) n (sourceIntoFixed D i t) := rfl

/-- The vacuum in the literal even Heisenberg carrier. -/
def sourceVacuum (D : LatticeData) (i : Fin D.rank) : evenHeisenberg D i :=
  ⟨vacuum D, Submodule.subset_span ⟨[], rfl, rfl⟩⟩

def sourceGrade (D : LatticeData) (i : Fin D.rank) (n : ℤ) :
    Submodule ℂ (evenHeisenberg D i) :=
  (grade D n).comap (evenHeisenberg D i).subtype

/-- A submodule generated by vectors homogeneous in an independent family inherits
the internal direct sum of its intersections with that family. -/
theorem internal_comap_of_span {M : Type*} [AddCommGroup M] [Module ℂ M]
    (G : ℤ → Submodule ℂ M) (hG : iSupIndep G) (P : Submodule ℂ M)
    (gen : Set M) (hspan : Submodule.span ℂ gen = P)
    (hgrade : ∀ x ∈ gen, ∃ n : ℤ, x ∈ G n) :
    DirectSum.IsInternal (fun n => (G n).comap P.subtype) := by
  classical
  let Q := fun n => (G n).comap P.subtype
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · let E : Submodule ℂ P ≃o Set.Iic P := P.mapIic
    suffices h : iSupIndep (E ∘ Q) from (iSupIndep_map_orderIso_iff E).mp h
    apply iSupIndep.of_coe_Iic_comp
    apply hG.mono
    intro n
    change (Q n).map P.subtype ≤ G n
    rw [Submodule.map_comap_subtype]
    exact inf_le_right
  · apply top_unique
    intro x _
    have hx : x.val ∈ Submodule.span ℂ gen := hspan.symm ▸ x.property
    have hle : Submodule.span ℂ gen ≤ (⨆ n, Q n).map P.subtype := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨n, hn⟩ := hgrade v hv
      have hp : v ∈ P := hspan ▸ Submodule.subset_span hv
      exact Submodule.mem_map.mpr ⟨⟨v, hp⟩, le_iSup Q n hn, rfl⟩
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp (hle hx)
    exact (Subtype.ext he : v = x) ▸ hv

theorem sourceGrade_internal (D : LatticeData) (i : Fin D.rank) :
    DirectSum.IsInternal (sourceGrade D i) := by
  classical
  apply internal_comap_of_span (grade D) (grades_independent D) _
    (evenGenerators D i)
  · apply le_antisymm (evenGenerators_le D i)
    intro s hs
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp (even_coordinate hs)
    exact even_single_mem_span hp
      ((mem_fixedSpace D _).mpr (evenHeisenberg_fixed D i _ hs))
  · rintro _ ⟨d, _, _, rfl⟩
    refine ⟨energy D (0, d), ?_⟩
    rw [grade_eq_span]
    exact Submodule.subset_span ⟨(0,d), rfl, (carrierBasis_apply D (0,d))⟩

noncomputable instance (D : LatticeData) (i : Fin D.rank) :
    DirectSum.Decomposition (sourceGrade D i) :=
  (sourceGrade_internal D i).chooseDecomposition

theorem sourceModes_shift (D : LatticeData) (i : Fin D.rank) :
    Shifts (sourceModes D i) (sourceGrade D i) (sourceGrade D i) (sourceGrade D i) := by
  intro d b n s t hs ht
  exact LatticeCoefficientEnergy.actual_mode_grade D d b n s.val t.val hs ht

theorem sourceGrade_nonnegative (D : LatticeData) (i : Fin D.rank) :
    Nonnegative (M := evenHeisenberg D i) (sourceGrade D i) := by
  intro n hn
  apply eq_bot_iff.mpr
  intro s hs
  have hgrade : s.val ∈ grade D n := hs
  obtain ⟨p, _, hp⟩ := Submodule.mem_map.mp (even_coordinate s.property)
  change Finsupp.single 0 p = s.val at hp
  rw [← hp, mem_grade_iff] at hgrade
  rw [Submodule.mem_bot]
  apply Subtype.ext
  rw [← hp]
  suffices p = 0 by simp [this]
  ext d
  have hz := hgrade (0,d) (by simp [energy]; omega)
  simpa using hz

theorem sourceVacuum_mem_grade_zero (D : LatticeData) (i : Fin D.rank) :
    sourceVacuum D i ∈ sourceGrade D i 0 := by
  change vacuum D ∈ grade D 0
  rw [grade_eq_span]
  exact Submodule.subset_span ⟨(0,0), by simp [energy, oscillatorEnergy],
    by simp [vacuum]⟩

theorem sourceGrade_zero_eq_line (D : LatticeData) (i : Fin D.rank) :
    sourceGrade D i 0 = ℂ ∙ sourceVacuum D i := by
  apply le_antisymm
  · intro s hs
    have hgrade : s.val ∈ grade D 0 := hs
    obtain ⟨p, _, hp⟩ := Submodule.mem_map.mp (even_coordinate s.property)
    change Finsupp.single 0 p = s.val at hp
    rw [← hp, mem_grade_iff] at hgrade
    refine Submodule.mem_span_singleton.mpr ⟨p.coeff 0, Subtype.ext ?_⟩
    change p.coeff 0 • vacuum D = s.val
    have hpol : (p.coeff 0 : ℂ) • (1 : Oscillator D) = p := by
      ext d
      by_cases hd : d = 0
      · simp [hd]
      · have hpos : 0 < oscillatorEnergy d := by
          obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hd
          exact (Nat.succ_pos x.2).trans_le
            (Finsupp.le_weight_of_ne_zero' (fun x : Index D => x.2 + 1)
              (Finsupp.mem_support_iff.mp hx))
        have hz := hgrade (0,d) (by simp [energy]; omega)
        have hz' : p.coeff d = 0 := by simpa using hz
        simp [coeff_one, Ne.symm hd, hz']
    rw [← hp]
    change p.coeff 0 • (Finsupp.lsingle 0 : Oscillator D →ₗ[ℂ] Carrier D) 1 = _
    rw [← map_smul, hpol]
    rfl
  · apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact hx.symm ▸ sourceVacuum_mem_grade_zero D i

theorem sourceGrade_zero_ne_bot (D : LatticeData) (i : Fin D.rank) :
    sourceGrade D i 0 ≠ ⊥ := by
  apply (sourceGrade D i 0).ne_bot_iff.mpr
  exact ⟨sourceVacuum D i, sourceVacuum_mem_grade_zero D i,
    fun h => vacuum_nonzero D (congrArg Subtype.val h)⟩

#print axioms source_closed
#print axioms sourceGrade_internal
#print axioms sourceModes_shift
#print axioms sourceGrade_zero_eq_line
#print axioms sourceGrade_zero_ne_bot

end
end D5.S3.VertexAlgebra.RankOneTwistedTopDetection
