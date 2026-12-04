/- GID: D5/S3/Factorization/DaoSubadditivity/FullIdeals
   generality: G
   mirror-B: none(waiver:explained-by-dao-number-subadditivity-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full ideals and their eventual tails in dimension two. -/

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Full ideals in two-dimensional regular local rings -/

namespace DaoSubadditivity

open Ideal
open scoped BigOperators

variable {R : Type*} [CommRing R]

private def FullAt (m I : Ideal R) (x : R) : Prop :=
  I.colon ({x} : Set R) = I.colon (m : Set R)

private def MFullAt (m I : Ideal R) (x : R) : Prop :=
  (I * m).colon ({x} : Set R) = I

private def WeaklyFull (m I : Ideal R) : Prop :=
  (I * m).colon (m : Set R) = I

private theorem mFullAt_implies_weaklyFull {m I : Ideal R} {x : R}
    (hx : x ∈ m) (h : MFullAt m I x) : WeaklyFull m I := by
  apply le_antisymm
  · calc
      (I * m).colon (m : Set R) ≤ (I * m).colon ({x} : Set R) :=
        Submodule.colon_mono le_rfl (Set.singleton_subset_iff.mpr hx)
      _ = I := h
  · intro a ha
    exact Submodule.mem_colon.mpr fun b hb => Ideal.mul_mem_mul ha hb

private theorem mFullAt_implies_fullAt {m I : Ideal R} {x : R}
    (hx : x ∈ m) (h : MFullAt m I x) : FullAt m I x := by
  apply le_antisymm
  · intro a ha
    apply Submodule.mem_colon.mpr
    intro b hb
    rw [← h]
    apply Submodule.mem_colon_singleton.mpr
    have hax : a * x ∈ I := Submodule.mem_colon_singleton.mp ha
    simpa only [smul_eq_mul, mul_right_comm] using Ideal.mul_mem_mul hax hb
  · exact Submodule.colon_mono le_rfl (Set.singleton_subset_iff.mpr hx)

private theorem fullAt_implies_mFullAt [IsDomain R] {m I : Ideal R} {x y : R}
    (hm : m = span {x} + span {y}) (hx_ne : x ≠ 0) (hx : (span {x} : Ideal R).IsPrime)
    (hy : y ∉ (span {x} : Ideal R)) (h : FullAt m I x) : MFullAt m I x := by
  have hxm : x ∈ m := hm ▸ mem_sup_left (mem_span_singleton_self x)
  have hym : y ∈ m := hm ▸ mem_sup_right (mem_span_singleton_self y)
  apply le_antisymm
  · intro a ha
    have hax : a * x ∈ I * m := Submodule.mem_colon_singleton.mp ha
    rw [hm, mul_add, mul_comm I (span {x}), mul_comm I (span {y})] at hax
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hax
    obtain ⟨i, hi, rfl⟩ := mem_span_singleton_mul.mp hb
    obtain ⟨j, hj, rfl⟩ := mem_span_singleton_mul.mp hc
    have hjx : j ∈ (span {x} : Ideal R) := by
      have hmem : y * j ∈ (span {x} : Ideal R) := by
        rw [show y * j = x * (a - i) by rw [mul_sub, mul_comm x a, ← hbc, add_sub_cancel_left]]
        exact Ideal.mul_mem_right _ _ (mem_span_singleton_self x)
      exact (hx.mem_or_mem hmem).resolve_left hy
    obtain ⟨t, ht⟩ := mem_span_singleton'.mp hjx
    have htI : t ∈ I.colon ({x} : Set R) :=
      Submodule.mem_colon_singleton.mpr (by simpa only [smul_eq_mul, ht] using hj)
    rw [h] at htI
    have hty : t * y ∈ I := Submodule.mem_colon.mp htI y hym
    have : i + t * y = a := by
      apply mul_left_cancel₀ hx_ne
      rw [mul_add, ← mul_assoc, mul_comm x t, ht, mul_comm j y, hbc, mul_comm]
    exact this ▸ Ideal.add_mem _ hi hty
  · intro a ha
    exact Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_mul ha hxm)

private theorem exists_quotient_generator {x : R} (I : Ideal R)
    (hI : ¬ I ≤ span {x})
    (hprincipal : (I.map (Ideal.Quotient.mk (span {x}))).IsPrincipal) :
    ∃ f ∈ I, f ∉ (span {x} : Ideal R) ∧
      I = span {f} + span {x} * I.colon ({x} : Set R) := by
  let X : Ideal R := span {x}
  let q := Ideal.Quotient.mk X
  obtain ⟨z, hz⟩ := hprincipal.principal
  change I.map q = span {z} at hz
  obtain ⟨f, hf, hqf⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
    (hz.symm ▸ mem_span_singleton_self z)
  have hfX : f ∉ X := by
    intro hfx
    apply hI
    have hz0 : z = 0 := hqf ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hfx
    rw [hz0, Ideal.span_singleton_eq_bot.mpr rfl] at hz
    intro a ha
    have hqa := Ideal.mem_map_of_mem q ha
    rw [hz] at hqa
    exact Ideal.Quotient.eq_zero_iff_mem.mp ((Submodule.mem_bot _).mp hqa)
  refine ⟨f, hf, hfX, le_antisymm ?_ ?_⟩
  · intro a ha
    have hmem : a ∈ span {f} ⊔ X := by
      apply (Ideal.mem_quotient_iff_mem_sup (I := X) (J := span {f})).mp
      rw [Ideal.map_span, Set.image_singleton, hqf, ← hz]
      exact Ideal.mem_map_of_mem q ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hmem
    have hbI := ((span_singleton_le_iff_mem I).mpr hf) hb
    have hcI : c ∈ I := by simpa using I.sub_mem ha hbI
    obtain ⟨t, ht⟩ := mem_span_singleton'.mp hc
    have htI : t ∈ I.colon ({x} : Set R) :=
      Submodule.mem_colon_singleton.mpr (by simpa only [smul_eq_mul, ht] using hcI)
    exact Submodule.mem_sup.mpr
      ⟨b, hb, c, mem_span_singleton_mul.mpr ⟨t, htI, (mul_comm x t).trans ht⟩, rfl⟩
  · apply sup_le ((span_singleton_le_iff_mem I).mpr hf)
    intro a ha
    obtain ⟨t, ht, rfl⟩ := mem_span_singleton_mul.mp ha
    simpa only [smul_eq_mul, mul_comm t x] using Submodule.mem_colon_singleton.mp ht

/-- The fixed-parameter part of Swanson–Huneke Theorem 14.1.10.
Only the principal images in the quotient and primality of the parameter are used. -/
private theorem fullAt_mul [IsDomain R] {m I J : Ideal R} {x : R}
    (hxm : x ∈ m) (hx : (span {x} : Ideal R).IsPrime) (hx0 : x ≠ 0)
    (hI : ¬ I ≤ span {x}) (hJ : ¬ J ≤ span {x})
    (hIp : (I.map (Ideal.Quotient.mk (span {x}))).IsPrincipal)
    (hJp : (J.map (Ideal.Quotient.mk (span {x}))).IsPrincipal)
    (hIfull : FullAt m I x) (hJfull : FullAt m J x) :
    FullAt m (I * J) x := by
  obtain ⟨f, hfI, hfX, hIdecomp⟩ := exists_quotient_generator I hI hIp
  obtain ⟨g, hgJ, hgX, hJdecomp⟩ := exists_quotient_generator J hJ hJp
  let X : Ideal R := span {x}
  let C := I.colon ({x} : Set R)
  let D := J.colon ({x} : Set R)
  let T := span {f} * D + C * span {g} + X * (C * D)
  have hproduct : I * J = span {f * g} + X * T := by
    conv_lhs =>
      rw [hIdecomp, hJdecomp]
    change (span {f} + X * C) * (span {g} + X * D) = span {f * g} + X * T
    rw [← span_singleton_mul_span_singleton]
    dsimp only [T]
    ring
  have hCm : C * m ≤ I := by
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change a ∈ I.colon ({x} : Set R) at ha
    rw [hIfull] at ha
    exact Submodule.mem_colon.mp ha b hb
  have hDm : D * m ≤ J := by
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change a ∈ J.colon ({x} : Set R) at ha
    rw [hJfull] at ha
    exact Submodule.mem_colon.mp ha b hb
  have hXC : X * C ≤ I := by
    rw [mul_comm]
    exact (Ideal.mul_mono le_rfl ((span_singleton_le_iff_mem m).mpr hxm)).trans hCm
  have hTm : T * m ≤ I * J := by
    dsimp only [T]
    rw [add_mul, add_mul]
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [mul_assoc]
      exact Ideal.mul_mono ((span_singleton_le_iff_mem I).mpr hfI) hDm
    · rw [mul_right_comm C (span {g}) m]
      exact Ideal.mul_mono hCm ((span_singleton_le_iff_mem J).mpr hgJ)
    · rw [← mul_assoc X C D, mul_assoc (X * C) D m]
      exact Ideal.mul_mono hXC hDm
  apply le_antisymm
  · intro a ha
    have hax : a * x ∈ I * J := Submodule.mem_colon_singleton.mp ha
    rw [hproduct] at hax
    obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hax
    obtain ⟨t, ht, rfl⟩ := mem_span_singleton_mul.mp hc
    obtain ⟨u, rfl⟩ := mem_span_singleton'.mp hb
    have hbX : u * (f * g) ∈ X := by
      have h : u * (f * g) = x * (a - t) := by
        rw [mul_sub, mul_comm x a, ← hbc, add_sub_cancel_right]
      rw [h]
      exact Ideal.mul_mem_right _ _ (mem_span_singleton_self x)
    have huX : u ∈ X := (hx.mem_or_mem hbX).resolve_right fun hfg =>
      (hx.mem_or_mem hfg).elim hfX hgX
    obtain ⟨v, hv⟩ := mem_span_singleton'.mp huX
    have ha' : v * (f * g) + t = a := by
      apply mul_left_cancel₀ hx0
      rw [mul_add, ← mul_assoc, mul_comm x v, hv, hbc, mul_comm]
    apply Submodule.mem_colon.mpr
    intro b hb
    have hvfg : v * (f * g) ∈ I * J := Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hfI hgJ)
    rw [← ha', smul_eq_mul, add_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hvfg)
      (hTm (Ideal.mul_mem_mul ht hb))
  · exact Submodule.colon_mono le_rfl (Set.singleton_subset_iff.mpr hxm)

def Tail (m : Ideal R) (P : Ideal R → Prop) (I : Ideal R) (a : ℕ) : Prop :=
  ∀ k ≥ a, P (I * m ^ k)

section Generic

open IsLocalRing

variable [IsLocalRing R]

/-- A property holds for a general element of the maximal ideal if it holds for
every lift of a point on some nonempty basic Zariski open in cotangent coordinates. -/
def ForGeneral (e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R))
    (P : R → Prop) : Prop :=
  ∃ p : MvPolynomial (Fin 2) (ResidueField R), p ≠ 0 ∧
    ∀ x : maximalIdeal R, MvPolynomial.eval (e ((maximalIdeal R).toCotangent x)) p ≠ 0 →
      P (x : R)

theorem ForGeneral.mono {e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R)}
    {P Q : R → Prop} (h : ForGeneral e P) (himp : ∀ x ∈ maximalIdeal R, P x → Q x) :
    ForGeneral e Q := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun x hx => himp x x.property (h x hx)⟩

theorem ForGeneral.and {e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R)}
    {P Q : R → Prop} (hP : ForGeneral e P) (hQ : ForGeneral e Q) :
    ForGeneral e (fun x => P x ∧ Q x) := by
  obtain ⟨p, hp, hP⟩ := hP
  obtain ⟨q, hq, hQ⟩ := hQ
  refine ⟨p * q, mul_ne_zero hp hq, fun x hx => ?_⟩
  rw [map_mul] at hx
  exact ⟨hP x (left_ne_zero_of_mul hx), hQ x (right_ne_zero_of_mul hx)⟩

private theorem ForGeneral.exists_member [Infinite (ResidueField R)]
    {e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R)}
    {P : R → Prop} (h : ForGeneral e P) : ∃ x ∈ maximalIdeal R, P x := by
  obtain ⟨p, hp, h⟩ := h
  have heval : ∃ v : Fin 2 → ResidueField R, MvPolynomial.eval v p ≠ 0 := by
    by_contra! hzero
    exact hp (MvPolynomial.funext fun v => by simp [hzero v])
  obtain ⟨v, hv⟩ := heval
  obtain ⟨x, hx⟩ := (maximalIdeal R).toCotangent_surjective (e.symm v)
  exact ⟨x, x.property, h x (by simpa only [hx, e.apply_symm_apply] using hv)⟩

theorem forGeneral_parameter
    (e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R)) :
    ForGeneral e (fun x => x ∉ (maximalIdeal R) ^ 2) := by
  refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero _, fun x hx hzero => ?_⟩
  have hcot : (maximalIdeal R).toCotangent x = 0 :=
    ((maximalIdeal R).toCotangent_eq_zero x).mpr hzero
  exact hx (by simp [hcot])

variable (e : CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R))

private def Full (I : Ideal R) : Prop := ForGeneral e (FullAt (maximalIdeal R) I)
def MFull (I : Ideal R) : Prop := ForGeneral e (MFullAt (maximalIdeal R) I)

/-- The regular-parameter facts used in Proposition 14.1.6 and Theorem 14.1.10. -/
def ParameterQuotients : Prop :=
  ∀ x ∈ maximalIdeal R, x ∉ (maximalIdeal R) ^ 2 →
    (span {x} : Ideal R).IsPrime ∧
    IsPrincipalIdealRing (R ⧸ (span {x} : Ideal R)) ∧
    ∃ y : R, y ∉ (span {x} : Ideal R) ∧ maximalIdeal R = span {x} + span {y}

private theorem mFull_iff_full [IsDomain R] (hparams : ParameterQuotients (R := R)) (I : Ideal R) :
    MFull e I ↔ Full e I := by
  refine ⟨fun h => ForGeneral.mono h (fun _ hx => mFullAt_implies_fullAt hx), ?_⟩
  intro h
  refine ((forGeneral_parameter e).and h).mono (fun x hxm ⟨hx, hfull⟩ => ?_)
  obtain ⟨hprime, _, y, hy, hm⟩ := hparams x hxm hx
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ Ideal.zero_mem _)
  exact fullAt_implies_mFullAt hm hx0 hprime hy hfull

private theorem full_mul [IsDomain R] (hparams : ParameterQuotients (R := R))
    {I J : Ideal R} (hI : I.radical = maximalIdeal R) (hJ : J.radical = maximalIdeal R)
    (hIfull : Full e I) (hJfull : Full e J) : Full e (I * J) := by
  refine ((forGeneral_parameter e).and (hIfull.and hJfull)).mono
    (fun x hxm ⟨hx, hIfull, hJfull⟩ => ?_)
  obtain ⟨hprime, hprincipal, y, hy, hm⟩ := hparams x hxm hx
  let := hprincipal
  have hnotle : ∀ K : Ideal R, K.radical = maximalIdeal R → ¬ K ≤ span {x} := by
    intro K hK hle
    have hmle : maximalIdeal R ≤ span {x} := hK ▸ hprime.radical_le_iff.mpr hle
    exact hy (hmle (hm ▸ mem_sup_right (mem_span_singleton_self y)))
  have hx0 : x ≠ 0 := fun hz => hx (hz ▸ Ideal.zero_mem _)
  exact fullAt_mul hxm hprime hx0 (hnotle I hI) (hnotle J hJ)
    inferInstance inferInstance hIfull hJfull


variable [IsDomain R]

theorem mFull_mul (hparams : ParameterQuotients (R := R))
    {I J : Ideal R} (hI : I.radical = maximalIdeal R) (hJ : J.radical = maximalIdeal R)
    (hIfull : MFull e I) (hJfull : MFull e J) : MFull e (I * J) :=
  (mFull_iff_full e hparams _).mpr (full_mul e hparams hI hJ
    ((mFull_iff_full e hparams _).mp hIfull) ((mFull_iff_full e hparams _).mp hJfull))

omit [IsDomain R] in
private theorem mFull_iff_weaklyFull_and_mul_full [Infinite (ResidueField R)] (I : Ideal R) :
    MFull e I ↔ WeaklyFull (maximalIdeal R) I ∧ Full e (I * maximalIdeal R) := by
  constructor
  · intro h
    obtain ⟨x, hx, hfull⟩ := h.exists_member
    have hw := mFullAt_implies_weaklyFull hx hfull
    refine ⟨hw, h.mono (fun x _ hx => ?_)⟩
    exact hx.trans hw.symm
  · rintro ⟨hw, hfull⟩
    exact hfull.mono (fun x _ hx => hx.trans hw)

private theorem full_tail_iff (hparams : ParameterQuotients (R := R))
    (I : Ideal R) (a : ℕ) :
    Tail (maximalIdeal R) (MFull e) I a ↔ Tail (maximalIdeal R) (Full e) I a := by
  exact ⟨fun h k hk => (mFull_iff_full e hparams _).mp (h k hk),
    fun h k hk => (mFull_iff_full e hparams _).mpr (h k hk)⟩

variable [Infinite (ResidueField R)]

/-- An eventual m-full tail and a weakly full tail give an m-full tail starting at
the weakly full threshold, by backward induction using the next shifted ideal. -/
private theorem weak_tail_iff (hparams : ParameterQuotients (R := R))
    (I : Ideal R) (a : ℕ) (hexists : ∃ b, Tail (maximalIdeal R) (MFull e) I b) :
    Tail (maximalIdeal R) (MFull e) I a ↔
      Tail (maximalIdeal R) (WeaklyFull (maximalIdeal R)) I a := by
  constructor
  · intro h k hk
    exact ((mFull_iff_weaklyFull_and_mul_full e _).mp (h k hk)).1
  · obtain ⟨b, hb⟩ := hexists
    intro hw k hk
    have backward : ∀ d n : ℕ, b ≤ n + d → a ≤ n →
        MFull e (I * maximalIdeal R ^ n) := by
      intro d
      induction d with
      | zero => simpa only [Nat.add_zero] using fun n hn (_ : a ≤ n) => hb n hn
      | succ d ih =>
        intro n hnd han
        have hnext : MFull e (I * maximalIdeal R ^ (n + 1)) :=
          ih (n + 1) (by omega) (Nat.le_succ_of_le han)
        apply (mFull_iff_weaklyFull_and_mul_full e _).mpr
        refine ⟨hw n han, (mFull_iff_full e hparams _).mp ?_⟩
        simpa only [pow_succ, mul_assoc] using hnext
    exact backward b k (Nat.le_add_left _ _) hk

inductive Kind
  | mFull | full | weaklyFull

def property (r : Kind) : Ideal R → Prop :=
  match r with
  | .mFull => MFull e
  | .full => Full e
  | .weaklyFull => WeaklyFull (maximalIdeal R)

theorem tail_iff_kind (hparams : ParameterQuotients (R := R)) (I : Ideal R) (a : ℕ)
    (hexists : ∃ b, Tail (maximalIdeal R) (MFull e) I b) (r : Kind) :
    Tail (maximalIdeal R) (MFull e) I a ↔ Tail (maximalIdeal R) (property e r) I a := by
  cases r with
  | mFull => rfl
  | full => exact full_tail_iff e hparams I a
  | weaklyFull => exact weak_tail_iff e hparams I a hexists

theorem all_kind_exists (hparams : ParameterQuotients (R := R)) {I : Ideal R}
    (h : ∃ b, Tail (maximalIdeal R) (MFull e) I b) (r : Kind) :
    ∃ a, Tail (maximalIdeal R) (property e r) I a := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, (tail_iff_kind e hparams I a ⟨a, ha⟩ r).mp ha⟩

end Generic

section PrincipalLocal

open IsLocalRing

variable [IsLocalRing R] [IsNoetherianRing R]

private theorem exists_unit_mul_pow_of_principal_maximal {t a : R}
    (ht : maximalIdeal R = span {t}) (ha : a ≠ 0) :
    ∃ n : ℕ, ∃ u : R, IsUnit u ∧ a = u * t ^ n := by
  classical
  have h : ∃ n : ℕ, a ∉ maximalIdeal R ^ n := by
    by_contra! hn
    apply ha
    have hx : a ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by simpa using hn
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at hx
    exact (Submodule.mem_bot R).mp hx
  let n := Nat.find h
  have hn : a ∉ maximalIdeal R ^ n := Nat.find_spec h
  have hn0 : n ≠ 0 := by
    intro h0
    exact hn (by simp [h0])
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hak : a ∈ maximalIdeal R ^ k := by
    by_contra hnot
    have hmin := Nat.find_min' h hnot
    omega
  rw [ht, Ideal.span_singleton_pow] at hak
  obtain ⟨u, hu⟩ := mem_span_singleton'.mp hak
  refine ⟨k, u, ?_, hu.symm⟩
  by_contra hunit
  have hum : u ∈ maximalIdeal R := hunit
  have ha' := Ideal.mul_mem_mul hum (show t ^ k ∈ maximalIdeal R ^ k by
    rw [ht, Ideal.span_singleton_pow]
    exact mem_span_singleton_self _)
  exact hn (by simpa only [hk, pow_succ', hu] using ha')

private theorem domain_and_principal_of_principal_maximal {t : R}
    (ht : maximalIdeal R = span {t}) (hnotnil : ¬ IsNilpotent t) :
    IsDomain R ∧ IsPrincipalIdealRing R := by
  have hpow : ∀ n : ℕ, t ^ n ≠ 0 := fun n h => hnotnil ⟨n, h⟩
  refine ⟨?_, ⟨?_⟩⟩
  · have hmul : ∀ a b : R, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by
      intro a b ha hb hab
      obtain ⟨n, u, hu, rfl⟩ := exists_unit_mul_pow_of_principal_maximal ht ha
      obtain ⟨k, v, hv, rfl⟩ := exists_unit_mul_pow_of_principal_maximal ht hb
      have hz : (u * v) * t ^ (n + k) = 0 := by
        rw [pow_add]
        convert hab using 1
        ac_rfl
      exact hpow _ ((hu.mul hv).mul_left_cancel (by simpa using hz))
    have : NoZeroDivisors R := ⟨fun {a b} h => by
      by_contra! hn
      exact hmul a b hn.1 hn.2 h⟩
    exact NoZeroDivisors.to_isDomain R
  · intro I
    classical
    by_cases hI : I = ⊥
    · rw [hI]
      infer_instance
    have hex : ∃ n : ℕ, t ^ n ∈ I := by
      obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      obtain ⟨n, u, hu, rfl⟩ := exists_unit_mul_pow_of_principal_maximal ht ha
      exact ⟨n, (I.unit_mul_mem_iff_mem hu).mp haI⟩
    let n := Nat.find hex
    refine ⟨⟨t ^ n, le_antisymm ?_ ((span_singleton_le_iff_mem I).mpr (Nat.find_spec hex))⟩⟩
    intro a ha
    by_cases ha0 : a = 0
    · simp [ha0]
    obtain ⟨k, u, hu, rfl⟩ := exists_unit_mul_pow_of_principal_maximal ht ha0
    have hnk : n ≤ k := Nat.find_min' hex ((I.unit_mul_mem_iff_mem hu).mp ha)
    exact (mem_span_singleton').mpr
      ⟨u * t ^ (k - n), by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hnk]⟩

end PrincipalLocal

section RegularLocal

open IsLocalRing

variable [IsRegularLocalRing R]

private theorem finrank_cotangent_eq_two (hdim : ringKrullDim R = 2) :
    Module.finrank (ResidueField R) (CotangentSpace R) = 2 := by
  have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp ‹IsRegularLocalRing R›
  rw [hdim] at h
  exact_mod_cast h

noncomputable def cotangentCoordinates (hdim : ringKrullDim R = 2) :
    CotangentSpace R ≃ₗ[ResidueField R] (Fin 2 → ResidueField R) :=
  (Module.finBasisOfFinrankEq _ _ (finrank_cotangent_eq_two hdim)).equivFun

private theorem exists_complementary_parameter (hdim : ringKrullDim R = 2)
    (x : maximalIdeal R) (hx : (x : R) ∉ maximalIdeal R ^ 2) :
    ∃ y : R, y ∉ (span {(x : R)} : Ideal R) ∧
      maximalIdeal R = span {(x : R)} + span {y} := by
  let m := maximalIdeal R
  have hcot : m.toCotangent x ≠ 0 := fun h => hx ((m.toCotangent_eq_zero x).mp h)
  obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (by rw [finrank_cotangent_eq_two hdim]; decide) hcot
  obtain ⟨y, rfl⟩ := m.toCotangent_surjective v
  have hspan :
      Submodule.span (ResidueField R) (Set.range ![m.toCotangent x, m.toCotangent y]) = ⊤ :=
    hv.span_eq_top_of_card_eq_finrank (by
      change Fintype.card (Fin 2) = Module.finrank (ResidueField R) (CotangentSpace R)
      simp [finrank_cotangent_eq_two hdim])
  have hy : (y : R) ∉ (span {(x : R)} : Ideal R) := by
    intro h
    obtain ⟨a, ha⟩ := mem_span_singleton'.mp h
    have hy' : y = a • x := Subtype.ext ha.symm
    have hrel : m.toCotangent y = (residue R a) • m.toCotangent x := by
      have hmap := (toCotangentSpace R).map_smulₛₗ a x
      simpa only [toCotangentSpace_apply, ← hy'] using hmap
    have hz := hv.eq_zero_of_pair (s := -(residue R a)) (t := 1) (by simp [hrel])
    exact one_ne_zero hz.2
  refine ⟨y, hy, ?_⟩
  have hgen : Submodule.span R ({x, y} : Set m) = ⊤ := by
    apply (CotangentSpace.span_image_eq_top_iff (R := R)).mp
    simpa [m, Matrix.range_cons, Set.image_insert_eq, Set.image_singleton, Set.pair_comm]
      using hspan
  have hmap := congrArg (Submodule.map m.subtype) hgen
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype,
      Set.image_insert_eq, Set.image_singleton] at hmap
  refine hmap.symm.trans ?_
  rw [Ideal.add_eq_sup, ← Ideal.span_union]
  simp [Set.pair_comm]


theorem parameterQuotients_of_regularLocal (hdim : ringKrullDim R = 2) :
    ParameterQuotients (R := R) := by
  intro x hxm hx
  obtain ⟨y, hy, hm⟩ := exists_complementary_parameter hdim ⟨x, hxm⟩ hx
  let X : Ideal R := span {x}
  let q : R →+* R ⧸ X := Ideal.Quotient.mk X
  have hXm : X ≤ maximalIdeal R := (span_singleton_le_iff_mem _).mpr hxm
  let := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hXm)
  let := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hmq : (maximalIdeal R).map q = maximalIdeal (R ⧸ X) := by
    ext z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    change Ideal.Quotient.mk X a ∈ (maximalIdeal R).map (Ideal.Quotient.mk X) ↔ _
    simp [sup_eq_left.mpr hXm]
  have ht : maximalIdeal (R ⧸ X) = span {q y} := by
    rw [← hmq]
    conv_lhs => rw [hm, Ideal.add_eq_sup, Ideal.map_sup]
    change X.map q ⊔ (span {y}).map q = span {q y}
    have hzero : X.map q = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    rw [hzero, bot_sup_eq, Ideal.map_span, Set.image_singleton]
  have hnotnil : ¬ IsNilpotent (q y) := by
    rintro ⟨n, hn⟩
    have hdimzero : Ring.KrullDimLE 0 (R ⧸ X) := by
      apply Ring.krullDimLE_zero_iff.mpr
      intro P hP
      have hyP : q y ∈ P := hP.mem_of_pow_mem n (by simpa only [hn] using P.zero_mem)
      have hmP : maximalIdeal (R ⧸ X) ≤ P := ht ▸ (span_singleton_le_iff_mem P).mpr hyP
      exact ((maximalIdeal.isMaximal (R ⧸ X)).eq_of_le hP.ne_top hmP) ▸
        maximalIdeal.isMaximal _
    have hdimQ := (ringKrullDimZero_iff_ringKrullDim_eq_zero).mp hdimzero
    have hle := Ideal.height_le_ringKrullDim_quotient_add_one (p := maximalIdeal R) hxm
    have hheight : (maximalIdeal R).height = ringKrullDim R :=
      (Ideal.height_eq_ringKrullDim_iff).mpr rfl
    rw [← hheight] at hdim
    rw [hdimQ, zero_add] at hle
    exact (by decide : ¬ ((2 : WithBot ℕ∞) ≤ 1)) (by exact_mod_cast hdim ▸ hle)
  obtain ⟨hdom, hpid⟩ := domain_and_principal_of_principal_maximal ht hnotnil
  exact ⟨(Ideal.Quotient.isDomain_iff_prime (I := X)).mp hdom, hpid, y, hy, hm⟩


/-- An element divisible by infinitely many pairwise distinct prime parameters
lies in every power of the maximal ideal. -/
private theorem eq_zero_of_infinitely_many_parameters
    {ι : Type*} (x : ι → R) (hm : ∀ i, x i ∈ maximalIdeal R)
    (hp : ∀ i, (span {x i} : Ideal R).IsPrime)
    (hsep : ∀ i j, i ≠ j → x i ∉ (span {x j} : Ideal R))
    {a : R} {S : Set ι} (hS : S.Infinite) (ha : ∀ i ∈ S, a ∈ span {x i}) : a = 0 := by
  have hpow : ∀ (n : ℕ) (a : R) (S : Set ι), S.Infinite →
      (∀ i ∈ S, a ∈ span {x i}) → a ∈ maximalIdeal R ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro a S hS ha
      obtain ⟨i, hi⟩ := hS.nonempty
      obtain ⟨b, hb⟩ := mem_span_singleton'.mp (ha i hi)
      have hrec : b ∈ maximalIdeal R ^ n := by
        refine ih b (S \ {i}) (hS.sdiff (Set.finite_singleton i)) (fun j hj => ?_)
        have hj' : i ≠ j := fun he => hj.2 (he ▸ Set.mem_singleton i)
        exact ((hp j).mem_or_mem (hb.symm ▸ ha j hj.1)).resolve_right (hsep i j hj')
      rw [← hb, pow_succ]
      exact Ideal.mul_mem_mul hrec (hm i)
  have h : a ∈ ⨅ n : ℕ, maximalIdeal R ^ n := by
    simpa using fun n => hpow n a S hS ha
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top] at h
  exact (Submodule.mem_bot R).mp h

theorem isDomain_of_regularLocal [Infinite (ResidueField R)] (hdim : ringKrullDim R = 2) :
    IsDomain R := by
  classical
  let e := cotangentCoordinates hdim
  let m := maximalIdeal R
  let aLift (c : ResidueField R) : m :=
    ((m.toCotangent_surjective) (e.symm ![1, c])).choose
  let x (c : ResidueField R) : R := aLift c
  have hcoords (c : ResidueField R) : e (m.toCotangent (aLift c)) = ![1, c] := by
    rw [show m.toCotangent (aLift c) = e.symm ![1, c] from
      ((m.toCotangent_surjective) (e.symm ![1, c])).choose_spec, e.apply_symm_apply]
  have hparam (c : ResidueField R) : x c ∉ m ^ 2 := by
    intro hx
    have hz := (m.toCotangent_eq_zero (aLift c)).mpr hx
    have h0 := congrFun (hcoords c) (0 : Fin 2)
    simp [hz] at h0
  have hp (c : ResidueField R) : (span {x c} : Ideal R).IsPrime :=
    (parameterQuotients_of_regularLocal hdim (x c) (aLift c).property (hparam c)).1
  have hsep (c d : ResidueField R) (hcd : c ≠ d) : x c ∉ (span {x d} : Ideal R) := by
    intro h
    obtain ⟨t, ht⟩ := mem_span_singleton'.mp h
    have he : aLift c = t • aLift d := Subtype.ext ht.symm
    have hs : m.toCotangent (aLift c) = residue R t • m.toCotangent (aLift d) := by
      have hh := (toCotangentSpace R).map_smulₛₗ t (aLift d)
      simpa only [toCotangentSpace_apply, ← he] using hh
    have hv : (![(1 : ResidueField R), c] : Fin 2 → ResidueField R) =
        residue R t • ![1, d] := by
      rw [← hcoords c, ← hcoords d, hs, map_smul]
    have h0 := congrFun hv (0 : Fin 2)
    have h1 := congrFun hv (1 : Fin 2)
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h1
    exact hcd (by rw [← h0, one_mul] at h1; exact h1)
  have : NoZeroDivisors R := by
    constructor
    intro a b hab
    let S : Set (ResidueField R) := {c | a ∈ (span {x c} : Ideal R)}
    by_cases hS : S.Infinite
    · exact Or.inl (eq_zero_of_infinitely_many_parameters x (fun i => (aLift i).property) hp hsep
        hS (fun _ h => h))
    · have hSc : Sᶜ.Infinite := (Set.not_infinite.mp hS).infinite_compl
      refine Or.inr (eq_zero_of_infinitely_many_parameters x (fun i => (aLift i).property) hp hsep
        hSc (fun i hi => ?_))
      exact ((hp i).mem_or_mem (hab ▸ Ideal.zero_mem _)).resolve_left hi
  exact NoZeroDivisors.to_isDomain R

end RegularLocal

end DaoSubadditivity
