/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaProjective
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar quotients and the induced action of field automorphisms. -/
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Scalar quotients and the induced action of field automorphisms. -/

set_option autoImplicit false

/-! Scalar quotients and conjugacy in the projective general linear group. -/

namespace Camina

open scoped MatrixGroups
open Matrix (GeneralLinearGroup ProjGenLinGroup)
open Matrix.ProjGenLinGroup

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The scalar quotient gives an automorphism for each entrywise ring automorphism. -/
def pglAut (e : R ≃+* R) : MulAut (PGL(ι, R)) where
  toFun := map e.toRingHom
  invFun := map e.symm.toRingHom
  left_inv x := by
    change ((map e.symm.toRingHom).comp (map e.toRingHom)) x = x
    rw [← map_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id R by ext; simp,
      map_id, MonoidHom.id_apply]
  right_inv x := by
    change ((map e.toRingHom).comp (map e.symm.toRingHom)) x = x
    rw [← map_comp, show e.toRingHom.comp e.symm.toRingHom = RingHom.id R by ext; simp,
      map_id, MonoidHom.id_apply]
  map_mul' := (map e.toRingHom).map_mul

@[simp] theorem pglAut_mk (e : R ≃+* R) (g : GL ι R) :
    pglAut e (mk g) = mk (GeneralLinearGroup.map e.toRingHom g) :=
  map_mk _ _

/-- Entrywise ring automorphisms act on the projective matrices. -/
def pglAction (ι R : Type*) [Fintype ι] [DecidableEq ι] [CommRing R] :
    (R ≃+* R) →* MulAut (PGL(ι, R)) where
  toFun := pglAut
  map_one' := by
    ext x
    change map (RingHom.id R) x = x
    rw [map_id, MonoidHom.id_apply]
  map_mul' e f := by
    ext x
    change map (e.toRingHom.comp f.toRingHom) x =
      ((map e.toRingHom).comp (map f.toRingHom)) x
    rw [map_comp]

/-- Projective conjugacy is linear conjugacy after multiplication by a scalar unit. -/
theorem pgl_isConj_mk_iff (a b : GL ι R) :
    IsConj (mk a) (mk b) ↔
      ∃ g : GL ι R, ∃ u : Rˣ, b * GeneralLinearGroup.scalar ι u = g * a * g⁻¹ := by
  rw [isConj_iff]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := mk_surjective q
    have h : mk b = mk (g * a * g⁻¹) := by simpa only [map_mul, map_inv] using hq.symm
    obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp h
    exact ⟨g, u, hu⟩
  · rintro ⟨g, u, hu⟩
    refine ⟨mk g, ?_⟩
    simpa only [map_mul, map_inv] using (mk_eq_mk_iff.mpr ⟨u, hu⟩).symm

/-- A linear representative centralizes a projective element exactly when
its two multiplication orders differ by a scalar unit. -/
private theorem pgl_mem_centralizer_mk_iff (a b : GL ι R) :
    mk b ∈ Subgroup.centralizer ({mk a} : Set (PGL(ι, R))) ↔
      ∃ u : Rˣ, a * b * GeneralLinearGroup.scalar ι u = b * a := by
  rw [Subgroup.mem_centralizer_singleton_iff, eq_comm, ← map_mul, ← map_mul, mk_eq_mk_iff]

/-- A linear subgroup containing the scalar units loses precisely those units
under projection to the projective group. -/
theorem card_scalar_mul_card_pgl_image [Nonempty ι] (H : Subgroup (GL ι R))
    (hH : (GeneralLinearGroup.scalar ι : Rˣ →* GL ι R).range ≤ H) :
    Nat.card Rˣ * Nat.card (H.map (mk : GL ι R →* PGL(ι, R))) = Nat.card H := by
  let f := (mk : GL ι R →* PGL(ι, R)).subgroupMap H
  have hk : f.ker = ((GeneralLinearGroup.scalar ι : Rˣ →* GL ι R).range).subgroupOf H := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← Subtype.coe_inj]
    change mk x.1 = 1 ↔ x.1 ∈ (GeneralLinearGroup.scalar ι : Rˣ →* GL ι R).range
    rw [mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  have hinj : Function.Injective (GeneralLinearGroup.scalar ι : Rˣ →* GL ι R) := by
    intro u v huv
    obtain ⟨i⟩ := ‹Nonempty ι›
    apply Units.ext
    have h := congrArg (fun a : GL ι R => (a : Matrix ι ι R) i i) huv
    simpa [Matrix.scalar_apply] using h
  have hcard := Subgroup.card_ker_mul_card_of_surjective (mk.subgroupMap_surjective H)
  change Nat.card f.ker * _ = _ at hcard
  have hscalar : Nat.card Rˣ =
      Nat.card ((GeneralLinearGroup.scalar ι : Rˣ →* GL ι R).range) :=
    Nat.card_congr (Equiv.ofInjective _ hinj)
  rwa [hk, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv, ← hscalar] at hcard

/-- The projective order of a linear element is prime when its corresponding
power is scalar and the element itself is outside the scalars. -/
theorem orderOf_pgl_mk_eq_prime (b : GL ι R) {p : ℕ} (hp : Nat.Prime p)
    (hpow : ∃ u : Rˣ, GeneralLinearGroup.scalar ι u = b ^ p)
    (hnonscalar : ∀ u : Rˣ, GeneralLinearGroup.scalar ι u ≠ b) :
    orderOf (mk b) = p := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  apply orderOf_eq_prime
  · obtain ⟨u, hu⟩ := hpow
    rw [← map_pow, ← hu, mk_scalar]
  · intro hb
    have hc : b ∈ Subgroup.center (GL ι R) := mk_eq_one.mp hb
    rw [GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨u, hu⟩ := hc
    exact hnonscalar u hu

/-- Over a domain, a matrix of nonzero trace cannot be conjugate to a
nontrivial scalar multiple of itself. -/
theorem scalar_twist_eq_one_of_trace_ne_zero [IsDomain R] (a b : GL ι R) (u : Rˣ)
    (htrace : Matrix.trace (a : Matrix ι ι R) ≠ 0)
    (h : a * b * GeneralLinearGroup.scalar ι u = b * a) : u = 1 := by
  have hcenter : GeneralLinearGroup.scalar ι u ∈ Subgroup.center (GL ι R) := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨u, rfl⟩
  have hconj : a * GeneralLinearGroup.scalar ι u = b * a * b⁻¹ := by
    apply eq_mul_inv_iff_mul_eq.mpr
    simpa only [mul_assoc, Subgroup.mem_center_iff.mp hcenter b] using h
  have ht := congrArg (fun g : GL ι R => Matrix.trace (g : Matrix ι ι R)) hconj
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.trace_units_conj] at ht
  rw [Matrix.scalar_apply, ← Matrix.op_smul_eq_mul_diagonal, Matrix.trace_smul] at ht
  change Matrix.trace (a : Matrix ι ι R) * (u : R) = Matrix.trace (a : Matrix ι ι R) at ht
  apply Units.ext
  exact (mul_right_inj' htrace).mp (ht.trans (mul_one _).symm)

/-- If every scalar twist in a projective centralizer equation is trivial,
the projective centralizer is the image of the linear centralizer. -/
private theorem pgl_centralizer_eq_map_of_scalar_trivial (a : GL ι R)
    (h : ∀ (b : GL ι R) (u : Rˣ),
      a * b * GeneralLinearGroup.scalar ι u = b * a → u = 1) :
    Subgroup.centralizer ({mk a} : Set (PGL(ι, R))) =
      (Subgroup.centralizer ({a} : Set (GL ι R))).map mk := by
  ext q
  obtain ⟨b, rfl⟩ := mk_surjective q
  constructor
  · intro hb
    obtain ⟨u, hu⟩ := (pgl_mem_centralizer_mk_iff a b).mp hb
    rw [h b u hu, map_one, mul_one] at hu
    exact Subgroup.mem_map_of_mem mk (Subgroup.mem_centralizer_singleton_iff.mpr hu.symm)
  · intro hq
    obtain ⟨g, hg, heq⟩ := Subgroup.mem_map.mp hq
    rw [← heq]
    exact (pgl_mem_centralizer_mk_iff a g).mpr
      ⟨1, by simpa using (Subgroup.mem_centralizer_singleton_iff.mp hg).symm⟩

theorem card_scalar_mul_card_pgl_centralizer [Nonempty ι] (a : GL ι R)
    (h : ∀ (b : GL ι R) (u : Rˣ),
      a * b * GeneralLinearGroup.scalar ι u = b * a → u = 1) :
    Nat.card Rˣ * Nat.card (Subgroup.centralizer ({mk a} : Set (PGL(ι, R)))) =
      Nat.card (Subgroup.centralizer ({a} : Set (GL ι R))) := by
  rw [pgl_centralizer_eq_map_of_scalar_trivial a h]
  apply card_scalar_mul_card_pgl_image
  rw [← GeneralLinearGroup.center_eq_range_scalar]
  exact Subgroup.center_le_centralizer _

end Camina
