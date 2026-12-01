/- GID: D5/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/NormalSubgroupOrders/ResidueAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An order-q scalar action on the field of degree ord_q(p) is irreducible. -/

import D5.S3.FiniteGroups.NormalSubgroupOrders.MatrixLift
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace D5.S3.FiniteGroups.NormalSubgroupOrders

open Matrix MonoidHom

set_option autoImplicit false

private theorem scalar_generates {p q f : ℕ} [Fact p.Prime] [Fact q.Prime] (hf : f ≠ 0)
    (hord : orderOf (p : ZMod q) = f) (a : GaloisField p f) (ha : orderOf a = q) :
    Algebra.adjoin (ZMod p) {a} = ⊤ := by
  let E := GaloisField p f
  let K := IntermediateField.adjoin (ZMod p) ({a} : Set E)
  let : Finite K := Finite.of_injective (fun x : K => (x : E)) Subtype.val_injective
  let aK : K := ⟨a, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have haK : orderOf aK = q := by
    rw [← orderOf_injective K.subtype.toMonoidHom K.subtype_injective aK]
    exact ha
  have hK : Nat.card K = p ^ Module.finrank (ZMod p) K := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have an : aK ≠ 0 := by
    rintro h
    have hpow : aK ^ q = 1 := by rw [← haK, pow_orderOf_eq_one]
    rw [h, zero_pow (Fact.out : q.Prime).ne_zero] at hpow
    exact zero_ne_one hpow
  let u := Units.mk0 aK an
  have hu : orderOf u = q := (orderOf_units (y := u)).symm.trans haK
  have hdiv := orderOf_dvd_natCard (x := u)
  rw [hu, Nat.card_units, hK] at hdiv
  have he : (p : ZMod q) ^ Module.finrank (ZMod p) K = 1 := by
    have hd := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
    rw [Nat.cast_sub (Nat.one_le_of_lt (pow_pos (Fact.out : p.Prime).pos _)),
      Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hd
    exact hd
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [hord] at hd
  have hpos : 0 < Module.finrank (ZMod p) K := Module.finrank_pos
  have hle : Module.finrank (ZMod p) K ≤ f :=
    K.toSubalgebra.toSubmodule.finrank_le.trans_eq (GaloisField.finrank p hf)
  have hfin : Module.finrank (ZMod p) K = f :=
    le_antisymm hle (Nat.le_of_dvd hpos hd)
  have htop : K = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top', GaloisField.finrank p hf, hfin]
  rw [← IntermediateField.adjoin_toSubalgebra]
  change K.toSubalgebra = ⊤
  rw [htop]
  rfl

private theorem scalar_irreducible {p q f : ℕ} [Fact p.Prime] [Fact q.Prime] (hf : f ≠ 0)
    (hord : orderOf (p : ZMod q) = f) (a : GaloisField p f) (ha : orderOf a = q)
    (B : AddSubgroup (GaloisField p f))
    (hB : ∀ x ∈ B, a * x ∈ B) : B = ⊥ ∨ B = ⊤ := by
  by_cases hb : B = ⊥
  · exact Or.inl hb
  · right
    obtain ⟨x, hx, hn⟩ : ∃ x ∈ B, x ≠ 0 := by
      by_contra! h
      exact hb (bot_unique (fun y hy => AddSubgroup.mem_bot.mpr (h y hy)))
    let S := B.toZModSubmodule p
    have hclosure (z : GaloisField p f) : ∀ w ∈ B, z * w ∈ B := by
      have hz : z ∈ Algebra.adjoin (ZMod p) ({a} : Set (GaloisField p f)) := by
        rw [scalar_generates hf hord a ha]
        trivial
      induction hz using Algebra.adjoin_induction with
      | mem y hy =>
        intro w hw
        rw [Set.mem_singleton_iff.mp hy]
        exact hB w hw
      | algebraMap c =>
        intro w hw
        rw [← Algebra.smul_def]
        exact S.smul_mem c hw
      | add y z _ _ hy hz => intro w hw; rw [add_mul]; exact B.add_mem (hy w hw) (hz w hw)
      | mul y z _ _ hy hz => intro w hw; rw [mul_assoc]; exact hy _ (hz w hw)
    apply top_unique
    intro y _
    simpa [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hn] using hclosure (y / x) x hx

private def matrixAut {n f : ℕ} :
    GL (Fin f) (ZMod n) →* MulAut (Multiplicative (Vectors n f)) :=
  { toFun := fun A => (GeneralLinearGroup.toLin A).toLinearEquiv.toAddEquiv.toMultiplicative
    map_one' := by
      apply MulEquiv.ext
      intro x
      change (1 : Matrix (Fin f) (Fin f) (ZMod n)) *ᵥ x.toAdd = x.toAdd
      exact Matrix.one_mulVec _
    map_mul' A B := by
      apply MulEquiv.ext
      intro x
      change (A.val * B.val) *ᵥ x.toAdd = A.val *ᵥ (B.val *ᵥ x.toAdd)
      exact (Matrix.mulVec_mulVec _ _ _).symm }

private theorem matrixAut_injective {n f : ℕ} :
    Function.Injective (matrixAut (n := n) (f := f)) := by
  intro A B h
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  exact congrArg (fun g : MulAut (Multiplicative (Vectors n f)) => (g v).toAdd) h

private theorem fixed_point_free_of_unit_sub_one {n f : ℕ} (T : GL (Fin f) (ZMod n))
    (h : IsUnit (T.val - 1)) : FixedPointFree (matrixAut T) := by
  intro v hv
  change T.val *ᵥ v.toAdd = v.toAdd at hv
  have hzero : (T.val - 1) *ᵥ v.toAdd = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self]
  obtain ⟨T', hT'⟩ := h
  have hzero' : T'.val *ᵥ v.toAdd = 0 := hT' ▸ hzero
  change v.toAdd = (0 : Vectors n f)
  simpa [GeneralLinearGroup.toLin_apply] using
    (GeneralLinearGroup.toLin T').toLinearEquiv.injective
      (show (GeneralLinearGroup.toLin T').toLinearEquiv v.toAdd =
        (GeneralLinearGroup.toLin T').toLinearEquiv 0 from by
          change T'.val *ᵥ v.toAdd = T'.val *ᵥ 0
          rw [hzero', Matrix.mulVec_zero])

/-- The order-q action over the full prime-power ring exists at the minimal residue degree. -/
theorem exists_layer_action {p q k f : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hk : 0 < k) (hord : orderOf (p : ZMod q) = f) :
    Nonempty (LayerAction p q k f hk) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hf : f ≠ 0 := by
    rw [← hord]
    intro h
    have hd : q ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp
      (orderOf_eq_zero_iff_eq_zero.mp h)
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
  let E := GaloisField p f
  have hd : q ∣ p ^ f - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_of_lt (pow_pos hp.pos _)), Nat.cast_pow, Nat.cast_one,
      ← hord, pow_orderOf_eq_one, sub_self]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Eˣ) q (by
    rw [Nat.card_units, GaloisField.card p f hf]
    exact hd)
  let basis := Module.finBasisOfFinrankEq (ZMod p) E (GaloisField.finrank p hf)
  let phi : Eˣ →* GL (Fin f) (ZMod p) := Units.map (Algebra.leftMulMatrix basis).toMonoidHom
  have phi_inj : Function.Injective phi := Units.map_injective (Algebra.leftMulMatrix_injective basis)
  let A := phi u
  have hA : orderOf A = q := (orderOf_injective phi phi_inj u).trans hu
  obtain ⟨T, e, hT, he, hred⟩ := lift_prime_order (p := p) hk hq hpq A hA
  let a : E := ↑(u ^ e)
  have ha : orderOf a = q := orderOf_units.trans ((Nat.Coprime.orderOf_pow
    (hu.symm ▸ he.symm)).trans hu)
  have ha1 : a ≠ 1 := by
    intro h
    rw [h, orderOf_one] at ha
    exact hq.ne_one ha.symm
  let C := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)
  have hred' : T.val.map C = (Algebra.leftMulMatrix basis) a := by
    change (reduceGL hk T).val = (Algebra.leftMulMatrix basis) a
    rw [hred, ← map_pow]
    rfl
  let residue := ((Algebra.leftMulMatrix basis) a).mulVecLin.toAddMonoidHom
  refine ⟨⟨matrixAut T, residue, ?_, ?_, (orderOf_injective matrixAut matrixAut_injective T).trans hT, ?_⟩⟩
  · intro x
    funext i
    change C ((T.val *ᵥ x.toAdd) i) = ((Algebra.leftMulMatrix basis a) *ᵥ (C ∘ x.toAdd)) i
    rw [RingHom.map_mulVec, hred']
  · intro B hB
    let D := B.comap basis.equivFun.toAddEquiv.toAddMonoidHom
    have hD (x : E) (hx : x ∈ D) : a * x ∈ D := by
      change basis.equivFun (a * x) ∈ B
      have h := hB (basis.equivFun x) hx
      change (Algebra.leftMulMatrix basis a *ᵥ basis.equivFun x) ∈ B at h
      change (Algebra.leftMulMatrix basis a *ᵥ (basis.repr x : Fin f → ZMod p)) ∈ B at h
      rw [Algebra.leftMulMatrix_mulVec_repr] at h
      exact h
    rcases scalar_irreducible hf hord a ha D hD with h | h
    · left
      apply bot_unique
      intro v hv
      have hx : basis.equivFun.symm v ∈ D := by
        change basis.equivFun (basis.equivFun.symm v) ∈ B
        rwa [LinearEquiv.apply_symm_apply]
      rw [h, AddSubgroup.mem_bot] at hx
      exact AddSubgroup.mem_bot.mpr (by rw [← basis.equivFun.apply_symm_apply v, hx, map_zero])
    · right
      apply top_unique
      intro v _
      have hx : basis.equivFun.symm v ∈ D := h ▸ AddSubgroup.mem_top _
      change basis.equivFun (basis.equivFun.symm v) ∈ B at hx
      rwa [LinearEquiv.apply_symm_apply] at hx
  · apply fixed_point_free_of_unit_sub_one T
    let := ZMod.isLocalHom_castHom_pow (n := p) hk.ne'
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_of_map_unit C
    rw [RingHom.map_det]
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    have heq : (T.val - 1).map C = (Algebra.leftMulMatrix basis) (a - 1) := by
      change C.mapMatrix (T.val - 1) = _
      rw [map_sub, map_one, map_sub, map_one]
      exact congrArg (fun M : Matrix (Fin f) (Fin f) (ZMod p) => M - 1) hred'
    change IsUnit ((T.val - 1).map C)
    rw [heq]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha1)).map (Algebra.leftMulMatrix basis)

end D5.S3.FiniteGroups.NormalSubgroupOrders
