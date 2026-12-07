/- GID: D5/S3/LinearAlgebra/FiniteWitnessSocle
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/FiniteWitnessSocle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Annihilating ideals classify quotient witnesses. -/

import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

open IsLocalRing Module

namespace D5.S3.LinearAlgebra.FiniteWitnessSocle

variable {K ι : Type*} [Field K] {A : ι → Type*}
  [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)] [∀ i, IsLocalRing (A i)]

/-- The local socle in the product regular module, supported in the single factor `i`.
The regular module is the section module of an invertible sheaf after local trivialization. -/
noncomputable def factorSocle (i : ι) : Submodule K (∀ j, A j) := by
  classical
  let S : Submodule K (A i) :=
    { carrier := {x | ∀ a ∈ maximalIdeal (A i), a * x = 0}
      zero_mem' := fun a _ => mul_zero a
      add_mem' := fun hx hy a ha => by rw [mul_add, hx a ha, hy a ha, add_zero]
      smul_mem' := fun c x hx a ha => by rw [mul_smul_comm, hx a ha, smul_zero] }
  exact S.map (LinearMap.single K (fun j => A j) i)

private theorem exists_local_socle {R : Type*} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧ ∀ a ∈ maximalIdeal R, a * x = 0 := by
  classical
  let m := maximalIdeal R
  have hn : ∃ n : ℕ, m ^ n * I = ⊥ := by
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
    rw [jacobson_eq_maximalIdeal _ bot_ne_top, Ideal.zero_eq_bot] at hn
    exact ⟨n, by rw [show m ^ n = ⊥ from hn, Ideal.bot_mul]⟩
  have hp := Nat.find_spec hn
  cases h : Nat.find hn with
  | zero =>
    rw [h, pow_zero, one_mul] at hp
    exact (hI hp).elim
  | succ n =>
    have hnonzero : m ^ n * I ≠ ⊥ := fun hz =>
      Nat.find_min' hn hz |>.not_gt (by rw [h]; exact Nat.lt_succ_self n)
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hnonzero
    refine ⟨x, Ideal.mul_le_right hx, hx0, fun a ha => ?_⟩
    have hax := Ideal.mul_mem_mul ha hx
    rw [← mul_assoc, ← pow_succ', ← h, hp] at hax
    exact hax

private theorem ideal_captures_factorSocle [∀ i, FiniteDimensional K (A i)]
    (I : Ideal (∀ i, A i)) (hI : I ≠ ⊥) :
    ∃ i, I.restrictScalars K ⊓ factorSocle (K := K) (A := A) i ≠ ⊥ := by
  classical
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hI
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy0 (funext h)
  let ev := Pi.evalRingHom A i
  have hev : Function.Surjective ev := fun x => ⟨Pi.single i x, Pi.single_eq_same i x⟩
  let J := I.map ev
  have hJ : J ≠ ⊥ := fun h =>
    hi (show y i ∈ (⊥ : Ideal (A i)) from h ▸ Ideal.mem_map_of_mem ev hy)
  let : IsArtinianRing (A i) := isArtinian_of_tower K inferInstance
  obtain ⟨x, hx, hx0, hs⟩ := exists_local_socle J hJ
  obtain ⟨z, hz, hzx⟩ := (Ideal.mem_map_iff_of_surjective ev hev).mp hx
  apply Exists.intro i
  apply (Submodule.ne_bot_iff _).mpr
  refine ⟨Pi.single i x, ⟨?_, ?_⟩, fun h => hx0 ?_⟩
  · change Pi.single i x ∈ I
    have hmem := I.mul_mem_left (Pi.single i 1) hz
    convert hmem using 1
    ext j
    by_cases e : j = i
    · subst j
      simpa [ev] using hzx.symm
    · simp [Pi.single_eq_of_ne e]
  · exact ⟨x, hs, rfl⟩
  · simpa using congrFun h i

private theorem restrict_surjective_iff {M : Type*} [AddCommGroup M] [Module K M]
    (E : Submodule K (Module.Dual K M)) (S : Submodule K M) [FiniteDimensional K S] :
    Function.Surjective (S.dualRestrict.comp E.subtype) ↔
      ∀ x ∈ S, (∀ f ∈ E, (f : Module.Dual K M) x = 0) → x = 0 := by
  let r : E →ₗ[K] S →ₗ[K] K := S.dualRestrict.comp E.subtype
  have hdual : Function.Surjective r ↔ Function.Injective r.flip :=
    (@LinearMap.flip_injective_iff₂ K E S _ _ _ _ _ r _).symm
  refine hdual.trans ?_
  rw [← LinearMap.ker_eq_bot (f := r.flip), Submodule.eq_bot_iff]
  constructor
  · intro h x hx hE
    have hxker : (⟨x, hx⟩ : S) ∈ LinearMap.ker r.flip :=
      LinearMap.mem_ker.mpr (LinearMap.ext fun f => hE f f.property)
    exact congrArg Subtype.val (h _ hxker)
  · intro h x hx
    apply Subtype.ext
    exact h x x.property fun f hf =>
      LinearMap.congr_fun (LinearMap.mem_ker.mp hx) ⟨f, hf⟩

/-- Surjectivity onto each supported socle dual suffices for ideal-quotient minimality. -/
theorem no_proper_quotient_of_socle_surjective [∀ i, FiniteDimensional K (A i)]
    (E : Submodule K (Module.Dual K (∀ i, A i)))
    (hsoc : ∀ i, Function.Surjective ((factorSocle (A := A) i).dualRestrict.comp E.subtype)) :
    ∀ I : Ideal (∀ i, A i), E ≤ (I.restrictScalars K).dualAnnihilator → I = ⊥ := by
  intro I hE
  by_contra hI
  obtain ⟨i, hi⟩ := ideal_captures_factorSocle (K := K) I hI
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hi
  have : FiniteDimensional K (factorSocle (K := K) (A := A) i) := by
    unfold factorSocle
    infer_instance
  exact hx0 ((restrict_surjective_iff E (factorSocle (A := A) i)).mp
    (hsoc i) x hx.2 fun f hf => (Submodule.mem_dualAnnihilator _).mp (hE hf) x hx.1)

/-- A plane of functionals descends to no proper ideal quotient exactly when its dual
restriction is surjective on each individual supported local socle. -/
theorem no_proper_quotient_iff [∀ i, FiniteDimensional K (A i)]
    (hres : ∀ i, Function.Surjective (algebraMap K (ResidueField (A i))))
    (E : Submodule K (Module.Dual K (∀ i, A i))) :
    (∀ I : Ideal (∀ i, A i), E ≤ (I.restrictScalars K).dualAnnihilator → I = ⊥) ↔
      ∀ i, Function.Surjective ((factorSocle (A := A) i).dualRestrict.comp E.subtype) := by
  classical
  let (i : ι) : FiniteDimensional K (factorSocle (K := K) (A := A) i) := by
    unfold factorSocle
    infer_instance
  constructor
  · intro h
    simp only [restrict_surjective_iff]
    intro i y hy hyE
    obtain ⟨x, hx, rfl⟩ := hy
    change ∀ a ∈ maximalIdeal (A i), a * x = 0 at hx
    let I : Ideal (∀ j, A j) := Ideal.span {Pi.single i x}
    have hzero : I = ⊥ := h I (by
      intro f hf
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro w hw
      obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp (show w ∈ I from hw)
      obtain ⟨c, hc⟩ := hres i (residue (A i) (z i))
      have hmem : z i - algebraMap K (A i) c ∈ maximalIdeal (A i) := by
        apply (residue_eq_zero_iff _).mp
        rw [map_sub, sub_eq_zero]
        calc
          residue (A i) (z i) = algebraMap K (ResidueField (A i)) c := hc.symm
          _ = residue (A i) (algebraMap K (A i) c) := by
            simpa only [ResidueField.algebraMap_eq] using
              IsScalarTower.algebraMap_apply K (A i) (ResidueField (A i)) c
      have hprod : z * Pi.single i x = c • Pi.single i x := by
        ext j
        by_cases e : j = i
        · subst j
          have hh := hx _ hmem
          rw [sub_mul, sub_eq_zero] at hh
          simpa [Algebra.smul_def] using hh
        · simp [Pi.single_eq_of_ne e]
      have hfx : f (Pi.single i x) = 0 := hyE f hf
      rw [hprod, map_smul, hfx, smul_zero])
    have hz : Pi.single i x ∈ (⊥ : Ideal (∀ j, A j)) :=
      hzero ▸ Ideal.mem_span_singleton_self _
    exact hz
  · exact no_proper_quotient_of_socle_surjective E

section QuotientSpan

variable {B V : Type*} [CommRing B] [Algebra K B] [AddCommGroup V] [Module K V]

/-- The annihilator of the inverse image of the ideal under `s`. For a common
finite scheme this is the vector span of the quotient witness. -/
def quotientSpan (s : V →ₗ[K] B) (I : Ideal B) : Submodule K (Module.Dual K V) :=
  ((I.restrictScalars K).comap s).dualAnnihilator

/-- The quotient span of the sum of two ideals is the intersection of their
quotient spans when `s` is surjective. -/
theorem quotientSpan_sup_eq_inf (s : V →ₗ[K] B) (hs : Function.Surjective s)
    (I J : Ideal B) :
    quotientSpan s (I ⊔ J) = quotientSpan s I ⊓ quotientSpan s J := by
  let P := I.restrictScalars K
  let Q := J.restrictScalars K
  have hcomap : (P ⊔ Q).comap s = P.comap s ⊔ Q.comap s := by
    apply Submodule.toAddSubgroup_injective
    calc
      ((P ⊔ Q).comap s).toAddSubgroup =
          AddSubgroup.comap s.toAddMonoidHom (P.toAddSubgroup ⊔ Q.toAddSubgroup) :=
        congrArg (AddSubgroup.comap s.toAddMonoidHom) (Submodule.sup_toAddSubgroup P Q)
      _ = (P.comap s).toAddSubgroup ⊔ (Q.comap s).toAddSubgroup :=
        (AddSubgroup.comap_sup_eq s.toAddMonoidHom _ _ hs).symm
      _ = (P.comap s ⊔ Q.comap s).toAddSubgroup :=
        (Submodule.sup_toAddSubgroup (P.comap s) (Q.comap s)).symm
  change (((I ⊔ J : Ideal B).restrictScalars K).comap s).dualAnnihilator =
    (P.comap s).dualAnnihilator ⊓ (Q.comap s).dualAnnihilator
  rw [Submodule.restrictScalars_sup, hcomap, Submodule.dualAnnihilator_sup_eq]

variable {W : Type*} [CommRing W] [Algebra K W]

private theorem carries_iff_annihilates_image
    (s : V →ₗ[K] B) (hs : Function.Surjective s)
    (q : B →ₐ[K] W) (hq : Function.Surjective q)
    (E : Submodule K (Module.Dual K W)) (J : Ideal B) :
    E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s J ↔
      E ≤ ((J.map q.toRingHom).restrictScalars K).dualAnnihilator := by
  constructor
  · intro h f hf
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro w hw
    obtain ⟨b, hb, rfl⟩ := (Ideal.mem_map_iff_of_surjective q.toRingHom hq).mp
      (show w ∈ J.map q.toRingHom from hw)
    obtain ⟨v, rfl⟩ := hs b
    exact (Submodule.mem_dualAnnihilator _).mp (h ⟨f, hf, rfl⟩) v hb
  · intro h
    rintro _ ⟨f, hf, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun v hv =>
      (Submodule.mem_dualAnnihilator _).mp (h hf) (q (s v))
        (Ideal.mem_map_of_mem q.toRingHom (show s v ∈ J from hv))

/-- The absence of a nonzero ideal annihilated by `E` characterizes uniform
containment of competing ideals in the witness kernel. -/
theorem finite_witness_span_iff_le
    (s : V →ₗ[K] B) (hs : Function.Surjective s)
    (q : B →ₐ[K] W) (hq : Function.Surjective q)
    (E : Submodule K (Module.Dual K W)) :
    (∀ L : Ideal W, E ≤ (L.restrictScalars K).dualAnnihilator → L = ⊥) ↔
      (∀ J : Ideal B, E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s J ↔
        J ≤ RingHom.ker q.toRingHom) := by
  constructor
  · intro h J
    let I := RingHom.ker q.toRingHom
    have hkernel : E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s I := by
      rintro _ ⟨f, _, rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mpr fun v hv => by
        change f (q (s v)) = 0
        rw [show q (s v) = 0 from hv, map_zero]
    constructor
    · intro hspan
      have hinter : E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s (I ⊔ J) := by
        rw [quotientSpan_sup_eq_inf s hs]
        exact le_inf hkernel hspan
      have hmap : (I ⊔ J).map q.toRingHom = ⊥ :=
        h _ ((carries_iff_annihilates_image s hs q hq E (I ⊔ J)).mp hinter)
      exact le_sup_right.trans (Ideal.map_le_iff_le_comap.mp hmap.le)
    · intro hJI
      exact hkernel.trans (Submodule.dualAnnihilator_anti fun _ hv => hJI hv)
  · intro h L hE
    let J := L.comap q.toRingHom
    have hmap : J.map q.toRingHom = L := Ideal.map_comap_of_surjective q.toRingHom hq L
    have hJ : J ≤ RingHom.ker q.toRingHom := (h J).mp
      ((carries_iff_annihilates_image s hs q hq E J).mpr (hmap.symm ▸ hE))
    exact le_antisymm (hmap ▸ (Ideal.map_le_iff_le_comap.mpr hJ)) bot_le

private theorem quotient_finrank_anti [FiniteDimensional K B] {J I : Ideal B}
    (h : J ≤ I) :
    finrank K (B ⧸ I.restrictScalars K) ≤ finrank K (B ⧸ J.restrictScalars K) := by
  have hdim := Submodule.finrank_mono (show J.restrictScalars K ≤ I.restrictScalars K from h)
  have hI := (I.restrictScalars K).finrank_quotient_add_finrank
  have hJ := (J.restrictScalars K).finrank_quotient_add_finrank
  omega

/-- For finite-dimensional `B`, the same ideal condition characterizes uniform
equality of a competitor with the witness kernel by span and quotient dimension. -/
theorem finite_witness_unique [FiniteDimensional K B]
    (s : V →ₗ[K] B) (hs : Function.Surjective s)
    (q : B →ₐ[K] W) (hq : Function.Surjective q)
    (E : Submodule K (Module.Dual K W)) :
    (∀ L : Ideal W, E ≤ (L.restrictScalars K).dualAnnihilator → L = ⊥) ↔
      (∀ J : Ideal B, J = RingHom.ker q.toRingHom ↔
        E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s J ∧
          finrank K (B ⧸ J.restrictScalars K) ≤
            finrank K (B ⧸ (RingHom.ker q.toRingHom).restrictScalars K)) := by
  let I := RingHom.ker q.toRingHom
  constructor
  · intro h J
    have criterion := (finite_witness_span_iff_le s hs q hq E).mp h J
    constructor
    · intro heq
      exact ⟨criterion.mpr heq.le, by rw [heq]⟩
    · rintro ⟨hspan, hlen⟩
      have hJI : J ≤ I := criterion.mp hspan
      have hdim : finrank K (I.restrictScalars K) ≤ finrank K (J.restrictScalars K) := by
        have hI := (I.restrictScalars K).finrank_quotient_add_finrank
        have hJ := (J.restrictScalars K).finrank_quotient_add_finrank
        change finrank K (B ⧸ J.restrictScalars K) ≤ finrank K (B ⧸ I.restrictScalars K) at hlen
        omega
      have heq := Submodule.eq_of_le_of_finrank_le
        (show J.restrictScalars K ≤ I.restrictScalars K from hJI) hdim
      exact SetLike.ext fun x =>
        show x ∈ J.restrictScalars K ↔ x ∈ I.restrictScalars K from by rw [heq]
  · intro h L hE
    let J := L.comap q.toRingHom
    have hmap : J.map q.toRingHom = L := Ideal.map_comap_of_surjective q.toRingHom hq L
    have hIJ : I ≤ J := fun b hb => show q b ∈ L from by
      rw [show q b = 0 from hb]
      exact L.zero_mem
    have heq : J = I := (h J).mpr
      ⟨(carries_iff_annihilates_image s hs q hq E J).mpr (hmap.symm ▸ hE),
        quotient_finrank_anti hIJ⟩
    exact le_antisymm (hmap ▸ (Ideal.map_le_iff_le_comap.mpr heq.le)) bot_le

end QuotientSpan

end D5.S3.LinearAlgebra.FiniteWitnessSocle
