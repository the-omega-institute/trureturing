/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.claim; result=D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.result; claim=D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne.claim
   digest: The counterexample to the almost simple full-index conjecture. -/
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaAlmostSimple
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaIrreducibleCubic
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaSplitSpectrum

/-! The counterexample to the almost simple full-index conjecture. -/

set_option autoImplicit false

namespace Camina

/-- A group is almost simple when it embeds in the automorphism group of a
nonabelian simple group and its image contains the inner automorphisms. -/
def IsAlmostSimple (G : Type) [Group G] : Prop :=
  ∃ (S : Type) (_ : Group S), IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
    ∃ f : G →* MulAut S, Function.Injective f ∧ MulAut.conj.range ≤ f.range

/-- Conjecture 1 of *Groups of full index revisited*, arXiv:2612.02896v1, §4. -/
def claim : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsAlmostSimple G →
    FullIndex G ∨
      (¬ IsSimpleGroup G ∧ QuasiCentralPrime G 2 ∧
        ∀ p, QuasiCentralPrime G p → p = 2)

namespace Counterexample

open Polynomial SemidirectProduct

/-- A cubic over a field is irreducible exactly when it has no field root. -/
private theorem irreducible_iff_no_root_of_natDegree_eq_three
    {K : Type*} [Field K] (p : Polynomial K) (hdegree : p.natDegree = 3) :
    Irreducible p ↔ ¬ (∃ x : K, p.IsRoot x) := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hdegree
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by simp [hdegree]) (by simp [hdegree]),
    Multiset.eq_zero_iff_forall_notMem, not_exists]
  simp only [mem_roots hp]

/-- Over a field, a cubic polynomial has a root or is irreducible. -/
private theorem exists_root_or_irreducible_of_natDegree_eq_three
    {K : Type*} [Field K] (p : Polynomial K) (hdegree : p.natDegree = 3) :
    (∃ x : K, p.IsRoot x) ∨ Irreducible p := by
  classical
  by_cases hroot : ∃ x : K, p.IsRoot x
  · exact Or.inl hroot
  · exact Or.inr ((irreducible_iff_no_root_of_natDegree_eq_three p hdegree).mpr hroot)

private theorem base_centralizers_divisible : BaseCentralizersDivisible := by
  apply base_centralizers_divisible_of_cases
  intro x
  obtain ⟨a, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective x
  let p := (a : Matrix (Fin 3) (Fin 3) Field64).charpoly
  have hdegree : p.natDegree = 3 := by simp [p]
  rcases exists_root_or_irreducible_of_natDegree_eq_three p hdegree with hroot | hirr
  · exact split_spectrum_base_case a hroot
  · exact Or.inl (extension_projective_unit_card.2.trans
      (dvd_card_projective_centralizer_of_irreducible_charpoly a hirr))

theorem candidate_isAlmostSimple : IsAlmostSimple Candidate := by
  obtain ⟨hsimple, hnoncomm, f, hf, hinner⟩ := almostSimpleWithPSL
  refine ⟨pslImage, inferInstance, hsimple, hnoncomm, f, hf, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact ⟨(s : Candidate), DFunLike.congr_fun hinner s⟩

theorem candidate_center_eq_bot : Subgroup.center Candidate = ⊥ := by
  refine (Subgroup.center Candidate).eq_bot_iff_forall.mpr ?_
  intro g hg
  apply pslImage_conj_injective
  apply DFunLike.ext
  intro s
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply, one_mul, inv_one, mul_one]
  rw [← Subgroup.mem_center_iff.mp hg (s : Candidate), mul_inv_cancel_right]

theorem candidate_not_simple : ¬ IsSimpleGroup Candidate := by
  intro hsimple
  have hproper : pslImage ≠ ⊤ := by
    intro htop
    have : Nontrivial FieldFactor := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [card_fieldFactor]
      decide)
    obtain ⟨s, hs⟩ := exists_ne (1 : FieldFactor)
    have hmem : (inr s : Candidate) ∈ pslImage := htop ▸ Subgroup.mem_top _
    obtain ⟨x, hx⟩ := hmem
    exact hs (by simpa [pslEmbedding] using (congrArg SemidirectProduct.right hx).symm)
  exact hproper ((Subgroup.Normal.eq_bot_or_eq_top pslImage).resolve_left
    pslImage_isLeast_nontrivial_normal.1.2)

/-- The explicit counterexample with its socle and exact finite-group invariants. -/
theorem candidate_counterexample :
    Finite Candidate ∧
    IsAlmostSimple Candidate ∧
    (¬ (FullIndex Candidate ∨
      (¬ IsSimpleGroup Candidate ∧ QuasiCentralPrime Candidate 2 ∧
        ∀ p, QuasiCentralPrime Candidate p → p = 2))) ∧
    Subgroup.center Candidate = ⊥ ∧
    ¬ IsSimpleGroup Candidate ∧
    IsLeast {S : Subgroup Candidate | S.Normal ∧ S ≠ ⊥} pslImage ∧
    Nat.card Candidate = 844215551262720 ∧
    Nat.card (Subgroup.centralizer ({(inl jordanProjective : Candidate)} : Set Candidate)) =
      12288 ∧
    Nat.card (Subgroup.centralizer ({singer} : Set Candidate)) = 4161 ∧
    (∀ x : Candidate, 3 ∣ Nat.card (Subgroup.centralizer ({x} : Set Candidate))) ∧
    centralizerGcd Candidate = 3 ∧
    classSizeLcm Candidate = Nat.card Candidate / 3 ∧
    classSizeLcm Candidate = 281405183754240 ∧
    ∀ p, QuasiCentralPrime Candidate p ↔ p = 3 := by
  obtain ⟨hgcd, hlcm, hprimes⟩ := exact_invariants_of_base base_centralizers_divisible
  exact ⟨inferInstance, candidate_isAlmostSimple,
    not_conjecture_alternative_of_base base_centralizers_divisible, candidate_center_eq_bot,
    candidate_not_simple, pslImage_isLeast_nontrivial_normal, card_candidate,
    card_centralizer_jordan_exact, card_centralizer_singer_exact,
    all_centralizers_divisible_of_base base_centralizers_divisible, hgcd,
    classSizeLcm_eq_card_div_centralizerGcd.trans (congrArg (Nat.card Candidate / ·) hgcd),
    hlcm, hprimes⟩

end Counterexample

theorem result : ¬ claim := by
  intro hconjecture
  obtain ⟨hfinite, halmost, hfailure, _⟩ := Counterexample.candidate_counterexample
  exact hfailure (@hconjecture Counterexample.Candidate inferInstance hfinite halmost)

end Camina
