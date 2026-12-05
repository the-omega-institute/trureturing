/- GID: D5/S3/LinearAlgebra/FiniteWitnessSocle
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/FiniteWitnessSocle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local socle restrictions detect minimal finite witnesses. -/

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
private theorem no_proper_quotient_of_socle_surjective [∀ i, FiniteDimensional K (A i)]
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

/-- The vector span in the dual of the space of linear forms. The quotient by `I`
is the finite witness, and `s` gives restriction to the common finite scheme. -/
def quotientSpan (s : V →ₗ[K] B) (I : Ideal B) : Submodule K (Module.Dual K V) :=
  ((I.restrictScalars K).comap s).dualAnnihilator

/-- The scheme intersection is given by the sum of the ideals. Surjectivity on the
common finite scheme yields the intersection law for its two vector spans. -/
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

/-- Under the separate socle tests, a competing quotient carries the transported plane
exactly when its ideal is contained in the witness kernel. -/
theorem finite_witness_span_iff_le [FiniteDimensional K B]
    (s : V →ₗ[K] B) (hs : Function.Surjective s)
    (q : B →ₐ[K] (∀ i, A i)) (hq : Function.Surjective q)
    (E : Submodule K (Module.Dual K (∀ i, A i))) (J : Ideal B)
    (hsoc : ∀ i, Function.Surjective ((factorSocle (A := A) i).dualRestrict.comp E.subtype)) :
    E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s J ↔
      J ≤ RingHom.ker q.toRingHom := by
  let : ∀ i, FiniteDimensional K (A i) := fun i =>
    FiniteDimensional.of_surjective
      ((LinearMap.proj (R := K) (φ := A) i).comp q.toLinearMap)
      ((LinearMap.proj_surjective (R := K) (φ := A) i).comp hq)
  let I := RingHom.ker q.toRingHom
  have hR : E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s I := by
    rintro _ ⟨f, _, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun v hv => by
      change f (q (s v)) = 0
      rw [show q (s v) = 0 from hv, map_zero]
  constructor
  · intro hspan
    have hD : E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s (I ⊔ J) := by
      rw [quotientSpan_sup_eq_inf s hs]
      exact le_inf hR hspan
    have hmap : (I ⊔ J).map q.toRingHom = ⊥ := by
      apply no_proper_quotient_of_socle_surjective E hsoc
      intro f hf
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro x hx
      obtain ⟨b, hb, hbx⟩ := (Ideal.mem_map_iff_of_surjective q.toRingHom hq).mp hx
      obtain ⟨v, hv⟩ := hs b
      have ha := (Submodule.mem_dualAnnihilator _).mp (hD ⟨f, hf, rfl⟩) v
      have hmem : v ∈ (((I ⊔ J : Ideal B).restrictScalars K).comap s) :=
        show s v ∈ I ⊔ J from hv.symm ▸ hb
      have hz := ha hmem
      change f (q (s v)) = 0 at hz
      rwa [hv, show q b = x from hbx] at hz
    exact le_sup_right.trans (Ideal.map_le_iff_le_comap.mp hmap.le)
  · intro hJI
    exact hR.trans (Submodule.dualAnnihilator_anti fun _ hv => hJI hv)

/-- A competitor is the same witness exactly when it carries the transported plane
and its quotient dimension is at most that of the witness. -/
theorem finite_witness_unique [FiniteDimensional K B]
    (s : V →ₗ[K] B) (hs : Function.Surjective s)
    (q : B →ₐ[K] (∀ i, A i)) (hq : Function.Surjective q)
    (E : Submodule K (Module.Dual K (∀ i, A i))) (J : Ideal B)
    (hsoc : ∀ i, Function.Surjective ((factorSocle (A := A) i).dualRestrict.comp E.subtype)) :
    J = RingHom.ker q.toRingHom ↔
      E.map (q.toLinearMap.comp s).dualMap ≤ quotientSpan s J ∧
        finrank K (B ⧸ J.restrictScalars K) ≤
          finrank K (B ⧸ (RingHom.ker q.toRingHom).restrictScalars K) := by
  let I := RingHom.ker q.toRingHom
  have hcriterion := finite_witness_span_iff_le s hs q hq E J hsoc
  constructor
  · intro heq
    exact ⟨hcriterion.mpr heq.le, by rw [heq]⟩
  · rintro ⟨hspan, hlen⟩
    have hle : J ≤ I := hcriterion.mp hspan
    have hdim : finrank K (I.restrictScalars K) ≤ finrank K (J.restrictScalars K) := by
      have hI := (I.restrictScalars K).finrank_quotient_add_finrank
      have hJ := (J.restrictScalars K).finrank_quotient_add_finrank
      change finrank K (B ⧸ J.restrictScalars K) ≤ finrank K (B ⧸ I.restrictScalars K) at hlen
      omega
    have heq := Submodule.eq_of_le_of_finrank_le
      (show J.restrictScalars K ≤ I.restrictScalars K from hle) hdim
    exact SetLike.ext fun x =>
      show x ∈ J.restrictScalars K ↔ x ∈ I.restrictScalars K from by rw [heq]

end QuotientSpan

end D5.S3.LinearAlgebra.FiniteWitnessSocle
