/- GID: D5/S3/Algebra/CommutativeAlgebra/ArtinianLocalSocle
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/ArtinianLocalSocle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A commutative Artinian local ring is self-injective exactly when its socle is simple. -/

module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.LeftExact
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Length

/-! The simple-socle criterion for self-injectivity of a commutative Artinian local ring. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle

open LinearMap

set_option autoImplicit false

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The form of the socle hypothesis used in the polynomial coefficient ideal argument. -/
private abbrev SocleGenerated (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ h : R, h ≠ 0 → (∀ a ∈ IsLocalRing.maximalIdeal R, a * h = 0) →
    ∀ z : R, (∀ a ∈ IsLocalRing.maximalIdeal R, a * z = 0) → ∃ b : R, b * h = z

private theorem length_hom_eq_add (R : Type*) [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (N : Submodule R M) :
    Module.length R (M →ₗ[R] R) =
      Module.length R ((M ⧸ N) →ₗ[R] R) +
        Module.length R (range (lcomp R R N.subtype)) := by
  let descend := lcomp R R N.mkQ
  let restrict := lcomp R R N.subtype
  have hq := N.mkQ_surjective
  have hexact : Function.Exact descend restrict :=
    exact_lcomp_of_exact_of_surjective R (exact_subtype_mkQ N) hq
  exact Module.length_eq_add_of_exact descend restrict.rangeRestrict
    (lcomp_injective_of_surjective N.mkQ hq) restrict.surjective_rangeRestrict
    (exact_iff.mpr ((ker_rangeRestrict restrict).trans (exact_iff.mp hexact)))

private theorem length_hom_simple_le (hsocle : SocleGenerated R)
    {L : Type*} [AddCommGroup L] [Module R L] [IsSimpleModule R L] :
    Module.length R (L →ₗ[R] R) ≤ 1 := by
  have : Nontrivial L := IsSimpleModule.nontrivial R L
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  let eval := applyₗ (R := R) (M₂ := R) x
  have heval : Function.Injective eval := by
    intro f g hfg
    ext y
    obtain ⟨r, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective R hx y
    change f x = g x at hfg
    change f (r • x) = g (r • x)
    rw [map_smul, map_smul, hfg]
  have hann (z : range eval) (a : R) (ha : a ∈ IsLocalRing.maximalIdeal R) :
      a * (z : R) = 0 := by
    obtain ⟨f, hf⟩ := z.property
    have hker : ker (toSpanSingleton R L x) = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (IsSimpleModule.ker_toSpanSingleton_isMaximal R hx)
    have hax : a • x = 0 := mem_ker.mp (hker ▸ ha)
    change f x = (z : R) at hf
    rw [← hf, ← smul_eq_mul, ← map_smul, hax, map_zero]
  have heq := (LinearEquiv.ofBijective eval.rangeRestrict
    ⟨fun _ _ h => heval (congrArg Subtype.val h), eval.surjective_rangeRestrict⟩).length_eq
  rw [heq]
  rcases subsingleton_or_nontrivial (range eval) with h | h
  · simp
  · have : IsSimpleModule R (range eval) :=
      isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨h, fun y hy z => by
        have hy' : (y : R) ≠ 0 := fun hz => hy (Subtype.ext hz)
        obtain ⟨b, hb⟩ := hsocle y hy' (hann y) z (hann z)
        exact ⟨b, Subtype.ext hb⟩⟩
    rw [Module.length_eq_one]

private theorem length_hom_le (hsocle : SocleGenerated R)
    {M : Type*} [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    Module.length R (M →ₗ[R] R) ≤ Module.length R M := by
  induction hM with
  | @of_subsingleton M _ _ trivialModule =>
    have : Subsingleton M := trivialModule
    have : Subsingleton (M →ₗ[R] R) := ⟨fun f g => LinearMap.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    simp
  | @of_simple_quotient M _ _ N _ _ ih =>
    rw [length_hom_eq_add R N,
      Module.length_eq_add_of_exact N.subtype N.mkQ N.subtype_injective N.mkQ_surjective
        (exact_subtype_mkQ N), Module.length_eq_one (R := R) (M := M ⧸ N),
      add_comm (Module.length R N)]
    exact add_le_add (length_hom_simple_le hsocle)
      ((Module.length_le_of_injective _ (Submodule.subtype_injective _)).trans ih)

private theorem baer_of_socle_generated [IsArtinianRing R] (hsocle : SocleGenerated R) :
    Module.Baer R R := by
  rw [Module.Baer.iff_surjective]
  intro I
  let restrict := lcomp R R I.subtype
  have hI : Module.length R (I →ₗ[R] R) ≤ Module.length R I :=
    length_hom_le hsocle (Module.length_ne_top_iff.mp Module.length_ne_top)
  have hQ : Module.length R ((R ⧸ I) →ₗ[R] R) ≤ Module.length R (R ⧸ I) :=
    length_hom_le hsocle (Module.length_ne_top_iff.mp Module.length_ne_top)
  have hlen : Module.length R (R ⧸ I) + Module.length R I ≤
      Module.length R (R ⧸ I) + Module.length R (range restrict) := calc
    _ = Module.length R R := by
      rw [Module.length_eq_add_of_exact I.subtype I.mkQ I.subtype_injective I.mkQ_surjective
        (exact_subtype_mkQ I), add_comm]
    _ = Module.length R ((R ⧸ I) →ₗ[R] R) + Module.length R (range restrict) :=
      (ringLmapEquivSelf R R R).length_eq.symm.trans (length_hom_eq_add R I)
    _ ≤ _ := add_le_add_left hQ _
  have hrange : Module.length R I ≤ Module.length R (range restrict) :=
    (ENat.add_le_add_iff_left Module.length_ne_top).mp hlen
  have hfinite : IsFiniteLength R (I →ₗ[R] R) :=
    Module.length_ne_top_iff.mp (hI.trans_lt Module.length_ne_top.lt_top).ne
  have ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfinite
  apply range_eq_top.mp
  by_contra hproper
  exact ((Submodule.length_lt hproper).trans_le (hI.trans hrange)).false

private theorem socle_generated_of_injective (hinj : Module.Injective R R) :
    SocleGenerated R := by
  intro h hne _ z hz
  let mulH := toSpanSingleton R R h
  let mulZ := toSpanSingleton R R z
  have hker : (ker mulH : Ideal R) ≤ IsLocalRing.maximalIdeal R := by
    apply IsLocalRing.le_maximalIdeal
    intro htop
    have hone : (1 : R) ∈ ker mulH := htop.symm ▸ Submodule.mem_top
    exact hne (by simpa [mulH] using mem_ker.mp hone)
  have hle : ker mulH ≤ ker mulZ :=
    fun a ha => mem_ker.mpr (hz a (hker ha))
  let send := (ker mulH).liftQ mulZ hle ∘ₗ mulH.quotKerEquivRange.symm.toLinearMap
  obtain ⟨extend, hextend⟩ := hinj.out (range mulH).subtype
    (Submodule.subtype_injective _) send
  have heval := hextend (mulH.quotKerEquivRange (Submodule.Quotient.mk (1 : R)))
  have hhval : extend h = z := by
    simpa only [send, Submodule.coe_subtype, comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, quotKerEquivRange_apply_mk,
      Submodule.liftQ_apply, mulH, mulZ, toSpanSingleton_apply_one] using heval
  refine ⟨extend 1, ?_⟩
  rw [← hhval]
  simpa [smul_eq_mul, mul_comm h (extend 1)] using (extend.map_smul h (1 : R)).symm

/-- A commutative Artinian local ring is self-injective if and only if each nonzero
element killed by its maximal ideal generates all elements killed by that ideal. -/
theorem injective_iff_socle_generated [IsArtinianRing R] :
    Module.Injective R R ↔
      ∀ h : R, h ≠ 0 → (∀ a ∈ IsLocalRing.maximalIdeal R, a * h = 0) →
        ∀ z : R, (∀ a ∈ IsLocalRing.maximalIdeal R, a * z = 0) → ∃ b : R, b * h = z :=
  ⟨socle_generated_of_injective, fun h => (baer_of_socle_generated h).injective⟩

end D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle
