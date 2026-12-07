/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple
   generality: I
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaAlmostSimple
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The faithful action on the simple socle in the semilinear group. -/
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaCandidate
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaPSLSimplicity
import D5.S3.FiniteGroups.CaminaFullIndex.CaminaSemilinear

/-! The faithful action on the simple socle in the semilinear group. -/

set_option autoImplicit false

noncomputable section

namespace Camina

open scoped commutatorElement

/-- If conjugation on a simple normal subgroup is faithful, every nontrivial
normal subgroup of the ambient group contains it. -/
private theorem le_normal_of_injective_conjNormal {G : Type*} [Group G]
    {S : Subgroup G} [S.Normal] [IsSimpleGroup S]
    (hfaithful : Function.Injective (MulAut.conjNormal (H := S)))
    (N : Subgroup G) [N.Normal] (hN : N ≠ ⊥) : S ≤ N := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (N.comap S.subtype) with hbot | htop
  · exfalso
    apply hN
    refine N.eq_bot_iff_forall.mpr fun g hg ↦ hfaithful ?_
    apply DFunLike.ext
    intro s
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply, one_mul, inv_one, mul_one]
    have hc : ⁅g, (s : G)⁆ ∈ N ⊓ S :=
      Subgroup.commutator_le_inf N S <| Subgroup.commutator_mem_commutator hg s.property
    have hcbot : (⟨⁅g, (s : G)⁆, hc.2⟩ : S) ∈ (⊥ : Subgroup S) :=
      hbot ▸ (show (⟨⁅g, (s : G)⁆, hc.2⟩ : S) ∈ N.comap S.subtype from hc.1)
    exact mul_inv_eq_one.mp (congrArg Subtype.val (Subgroup.mem_bot.mp hcbot) :
      g * (s : G) * g⁻¹ * (s : G)⁻¹ = 1)
  · intro s hs
    have hm : (⟨s, hs⟩ : S) ∈ N.comap S.subtype := htop ▸ Subgroup.mem_top _
    exact hm

namespace Counterexample

open Matrix SemidirectProduct
open scoped MatrixGroups

private abbrev fieldEquiv (a : FieldFactor) : Field64 ≃+* Field64 :=
  a.val.toRingEquiv

private theorem conj_inl (g : Candidate) (x : Projective) :
    g * inl x * g⁻¹ = inl (g.left * fieldAction g.right x * g.left⁻¹) := by
  apply SemidirectProduct.ext <;> simp

instance pslImage_normal : pslImage.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ g
    obtain ⟨y, hy⟩ := pgl_conj_field_preserves_psl g.left (fieldEquiv g.right) x
    exact ⟨y, (congrArg inl hy).trans
      (conj_inl g (ProjectiveSpecialLinearGroup.toPGL x)).symm⟩

private def pslImageEquiv : PSL ≃* pslImage :=
  MonoidHom.ofInjective pslEmbedding_injective

private theorem dimension_ge_three : 3 ≤ Fintype.card (Fin 3) := by simp

instance pslImage_simple : IsSimpleGroup pslImage :=
  pslImageEquiv.isSimpleGroup_congr.mp (psl_simple dimension_ge_three)

private theorem pslImage_noncommutative : ¬ IsMulCommutative pslImage := by
  have : Group.IsPerfect PSL := ⟨psl_commutator_eq_top dimension_ge_three⟩
  have hperfect := Group.IsPerfect.ofSurjective (f := pslImageEquiv.toMonoidHom)
    pslImageEquiv.surjective
  intro hcomm
  exact bot_ne_top ((commutator_eq_bot_iff pslImage).mpr hcomm |>.symm.trans
    hperfect.commutator_eq_top)

/-- The candidate acts faithfully on the embedded PSL by conjugation. -/
theorem pslImage_conj_injective :
    Function.Injective (MulAut.conjNormal (H := pslImage)) := by
  apply (injective_iff_map_eq_one (MulAut.conjNormal (H := pslImage))).mpr
  intro g hg
  have hcentral (x : PSL) :
      g.left * pglAut (fieldEquiv g.right) (ProjectiveSpecialLinearGroup.toPGL x) *
          g.left⁻¹ = ProjectiveSpecialLinearGroup.toPGL x := by
    have hx := congrArg (fun f : MulAut pslImage ↦
      (f ⟨pslEmbedding x, ⟨x, rfl⟩⟩ : Candidate).left) hg
    change (g * inl (ProjectiveSpecialLinearGroup.toPGL x) * g⁻¹).left =
      ProjectiveSpecialLinearGroup.toPGL x at hx
    rw [conj_inl] at hx
    exact hx
  have htrace : (Fintype.card (Fin 3) : Field64) ≠ 0 := by
    have hd : ¬ 2 ∣ Fintype.card (Fin 3) := by decide
    exact (CharP.cast_eq_zero_iff Field64 2 (Fintype.card (Fin 3))).not.mpr hd
  obtain ⟨hgLeft, hgField⟩ :=
    pgl_eq_one_and_field_eq_one_of_centralizes_psl htrace g.left (fieldEquiv g.right)
      hcentral
  have hgRight : g.right = 1 := by
    apply Subtype.ext
    ext b
    exact DFunLike.congr_fun hgField b
  exact SemidirectProduct.ext hgLeft hgRight

/-- The inclusion of PSL is a simple nonabelian normal subgroup whose conjugation
representation is faithful and restricts to inner automorphisms. -/
theorem almostSimpleWithPSL : AlmostSimpleWithPSL := by
  refine ⟨pslImage_simple, pslImage_noncommutative, MulAut.conjNormal, pslImage_conj_injective, ?_⟩
  ext s : 1
  exact MulAut.conjNormal_val

/-- The embedded PSL is the unique minimal nontrivial normal subgroup. In
particular it is the socle of the candidate. -/
theorem pslImage_isLeast_nontrivial_normal :
    IsLeast {N : Subgroup Candidate | N.Normal ∧ N ≠ ⊥} pslImage where
  left := ⟨pslImage_normal, (Subgroup.nontrivial_iff_ne_bot pslImage).mp inferInstance⟩
  right _ hN := by
    have : Subgroup.Normal _ := hN.1
    exact le_normal_of_injective_conjNormal pslImage_conj_injective _ hN.2

end Counterexample
end Camina
