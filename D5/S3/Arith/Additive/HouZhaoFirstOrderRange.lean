/- GID: D5/S3/Arith/Additive/HouZhaoFirstOrderRange
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/HouZhaoFirstOrderRange
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ternary first-order distances are four and five. Weight ≥ 5 forces full rank. -/

module

public import D5.S3.Arith.SumFreeCodeDimensionRefutation
public import D5.S3.Arith.SumFreeCodeMinimumWeightRefutation
import D5.S3.Arith.Additive.HouZhaoTernaryPlaneRange
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.GaloisField

/-! Hou and Zhao, arXiv:2609.31489v1, §4.2 after Theorem 4.6, ask
for the code parameters. Here the ternary first-order distance range is determined for n ≥ 2,
and minimum weight at least five determines the dimension. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Additive.HouZhaoFirstOrderRange

open scoped BigOperators
open Finset D5.S3.Arith

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ## Ternary error balls and syndrome counting -/
private abbrev T := ZMod 3
private abbrev Ball (I : Type*) [Fintype I] := {w : I → T // hammingNorm w ≤ 2}

private noncomputable def support (I : Type*) [Fintype I] (w : I → T) : Finset I :=
  univ.filter (fun i => w i ≠ 0)

@[simp] private theorem mem_support {I : Type*} [Fintype I] {w : I → T} {i : I} :
    i ∈ support I w ↔ w i ≠ 0 := by simp [support]

private abbrev LabelledSupport (I : Type*) :=
  Σ k : Fin 3, Σ s : {s : Finset I // s.card = k.val}, (↥s.val → {a : T // a ≠ 0})

private def decode {I : Type*} [DecidableEq I] (s : Finset I)
    (a : s → {z : T // z ≠ 0}) (i : I) : T :=
  if h : i ∈ s then (a ⟨i,h⟩).val else 0

private theorem support_decode {I : Type*} [Fintype I] [DecidableEq I] (s : Finset I)
    (a : s → {z : T // z ≠ 0}) : support I (decode s a) = s := by
  ext i
  rw [mem_support]
  by_cases h : i ∈ s
  · simp [decode, h, (a ⟨i,h⟩).property]
  · simp [decode, h]

private noncomputable def decodeBall {I : Type*} [Fintype I] [DecidableEq I]
    (e : LabelledSupport I) : Ball I :=
  ⟨decode e.2.1.val e.2.2, by
    change (support I (decode e.2.1.val e.2.2)).card ≤ 2
    rw [support_decode, e.2.1.property]
    exact Nat.le_of_lt_succ e.1.isLt⟩

private noncomputable def ballEquiv (I : Type*) [Fintype I] [DecidableEq I] :
    LabelledSupport I ≃ Ball I := Equiv.ofBijective decodeBall <| by
  constructor
  · rintro ⟨k, s, a⟩ ⟨l, t, b⟩ he
    have hw : decode s.val a = decode t.val b := congrArg Subtype.val he
    have hs : s.val = t.val := by
      simpa only [support_decode] using congrArg (support I) hw
    have hk : k = l := Fin.ext (s.property.symm.trans ((congrArg Finset.card hs).trans t.property))
    subst l
    have he' : s = t := Subtype.ext hs
    subst t
    have hab : a = b := by
      funext j
      apply Subtype.ext
      simpa [decode, j.property] using congrFun hw j.val
    subst b
    rfl
  · intro w
    refine ⟨⟨⟨hammingNorm w.val, Nat.lt_succ_of_le w.property⟩,
      ⟨support I w.val, rfl⟩, fun i => ⟨w.val i.val, mem_support.mp i.property⟩⟩, ?_⟩
    apply Subtype.ext
    funext i
    change (if h : i ∈ support I w.val then w.val i else 0) = w.val i
    by_cases h : w.val i = 0 <;> simp [mem_support, h]

private theorem card_ball (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card (Ball I) = 1 + 2 * (Fintype.card I)^2 := by
  rw [Fintype.card_congr (ballEquiv I).symm]
  unfold LabelledSupport
  rw [Fintype.card_sigma]
  have h (k : Fin 3) :
      Fintype.card (Σ s : {s : Finset I // s.card = k.val}, (↥s.val → {a : T // a ≠ 0})) =
        (Fintype.card I).choose k.val * 2 ^ k.val := by
    rw [Fintype.card_sigma]
    have hs (s : {s : Finset I // s.card = k.val}) : s.val.card = k.val := s.property
    simp [ZMod.card, hs]
  simp only [h, Fin.sum_univ_three]
  change (Fintype.card I).choose 0 * 2 ^ 0 + (Fintype.card I).choose 1 * 2 ^ 1 +
    (Fintype.card I).choose 2 * 2 ^ 2 = _
  generalize Fintype.card I = m
  have hm := Nat.choose_succ_right_eq m 1
  simp only [Nat.choose_one_right] at hm
  simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.choose_one_right, pow_one]
  cases m with
  | zero => decide
  | succ m =>
    have hm' : (m + 1).choose 2 * 2 = (m + 1) * m := hm
    calc
      _ = 1 + 2 * (m + 1) + 2 * ((m + 1).choose 2 * 2) := by ring
      _ = _ := by rw [hm']; ring

private theorem norm_add_le {I : Type*} [Fintype I] (u v : I → T) :
    hammingNorm (u + v) ≤ hammingNorm u + hammingNorm v := by
  classical
  change (support I (u + v)).card ≤ (support I u).card + (support I v).card
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  simp only [mem_union, mem_support, Pi.add_apply] at hi ⊢
  by_contra! hz
  exact hi (by rw [hz.1, hz.2, add_zero])

private theorem norm_neg {I : Type*} [Fintype I] (u : I → T) :
    hammingNorm (-u) = hammingNorm u := by simp [hammingNorm]

private theorem norm_sub_le {I : Type*} [Fintype I] (u v : I → T) :
    hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_le u (-v)

section Syndrome
variable {I W : Type*} [Fintype I] [AddCommGroup W] [Module T W]
variable (H : (I → T) →ₗ[T] W)

private def KernelLower (d : ℕ) : Prop :=
  ∀ w, H w = 0 → w ≠ 0 → d ≤ hammingNorm w

private theorem ball_le_syndromes (h : KernelLower H 5) :
    1 + 2 * (Fintype.card I)^2 ≤ 3 ^ Module.finrank T (LinearMap.range H) := by
  classical
  let _ : Fintype (LinearMap.range H) := Fintype.ofFinite _
  have hi : Function.Injective (fun w : Ball I => H.rangeRestrict w.val) := by
    intro u v huv
    apply Subtype.ext
    by_contra hne
    have hz : H (u.val - v.val) = 0 := by
      rw [map_sub, show H u.val = H v.val from congrArg Subtype.val huv, sub_self]
    have hn := h _ hz (sub_ne_zero.mpr hne)
    have hb := norm_sub_le u.val v.val
    have hu := u.property
    have hv := v.property
    omega
  have hc := Fintype.card_le_of_injective _ hi
  rwa [card_ball, Module.card_eq_pow_finrank (K := T) (V := LinearMap.range H), ZMod.card] at hc

private noncomputable def extendZero [DecidableEq I] (i : I)
    (w : {j : I // j ≠ i} → T) (j : I) : T :=
  if h : j ≠ i then w ⟨j,h⟩ else 0

omit [Fintype I] in
@[simp] private theorem extendZero_self [DecidableEq I] (i : I) (w : {j : I // j ≠ i} → T) :
    extendZero i w i = 0 := by classical simp [extendZero]

omit [Fintype I] in
@[simp] private theorem extendZero_ne [DecidableEq I] (i : I) (w : {j : I // j ≠ i} → T)
    (j : {j : I // j ≠ i}) : extendZero i w j.val = w j := by
  classical
  simp [extendZero, j.property]

private theorem norm_extendZero [DecidableEq I] (i : I) (w : {j : I // j ≠ i} → T) :
    hammingNorm (extendZero i w) = hammingNorm w := by
  classical
  change (support I (extendZero i w)).card = (support _ w).card
  let e : {j : I // j ≠ i} ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have he : support I (extendZero i w) = (support _ w).map e := by
    ext j
    by_cases h : j = i
    · subst j
      simp [e, mem_support, Finset.mem_map]
    · simp only [mem_support, Finset.mem_map]
      change extendZero i w j ≠ 0 ↔ ∃ x, w x ≠ 0 ∧ x.val = j
      rw [show extendZero i w j = w ⟨j,h⟩ from extendZero_ne i w ⟨j,h⟩]
      constructor
      · intro hw
        exact ⟨⟨j,h⟩, hw, rfl⟩
      · rintro ⟨x,hx,hxj⟩
        rwa [show (⟨j,h⟩ : {j : I // j ≠ i}) = x from Subtype.ext hxj.symm]
  rw [he, card_map]

private theorem norm_single_smul [DecidableEq I] (i : I) (c : T) :
    hammingNorm (c • Pi.single i (1 : T)) ≤ 1 := by
  classical
  change (support I (c • Pi.single i (1 : T))).card ≤ 1
  rw [← card_singleton i]
  apply card_le_card
  intro j hj
  rw [mem_singleton]
  by_contra h
  exact (mem_support.mp hj) (by simp [Pi.single_eq_of_ne h])

private theorem punctured_ball_le_syndromes [DecidableEq I] (i : I)
    (hi : H (Pi.single i (1 : T)) ≠ 0) (h : KernelLower H 6) :
    1 + 2 * (Fintype.card I - 1)^2 ≤ 3 ^ (Module.finrank T (LinearMap.range H) - 1) := by
  classical
  let b := H.rangeRestrict (Pi.single i (1 : T))
  let P : Submodule T (LinearMap.range H) := Submodule.span T {b}
  let Q := P.mkQ
  have hb : b ≠ 0 := fun he => hi (congrArg Subtype.val he)
  have hd := P.finrank_quotient_add_finrank
  have hp : Module.finrank T P = 1 := finrank_span_singleton hb
  rw [hp] at hd
  let _ : Fintype ((LinearMap.range H) ⧸ P) := Fintype.ofFinite _
  have hinj : Function.Injective
      (fun w : Ball {j : I // j ≠ i} => Q (H.rangeRestrict (extendZero i w.val))) := by
    intro u v huv
    apply Subtype.ext
    by_contra hne
    let z := extendZero i u.val - extendZero i v.val
    have hq : Q (H.rangeRestrict z) = 0 := by
      simp only [z, map_sub, sub_eq_zero]
      exact huv
    have hz : H.rangeRestrict z ∈ P := (Submodule.Quotient.mk_eq_zero P).mp hq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
    let w := z - c • Pi.single i (1 : T)
    have hk : H w = 0 := by
      have hc' : H (c • Pi.single i (1 : T)) = H z := by
        rw [map_smul]
        exact congrArg Subtype.val hc
      simp [w, hc']
    have hne' : w ≠ 0 := by
      intro he
      apply hne
      funext j
      have hj := congrFun he j.val
      apply sub_eq_zero.mp
      simpa [w, z, Pi.single_eq_of_ne j.property] using hj
    have hn := h _ hk hne'
    have hw := norm_sub_le z (c • Pi.single i (1 : T))
    have hz' := norm_sub_le (extendZero i u.val) (extendZero i v.val)
    rw [norm_extendZero, norm_extendZero] at hz'
    have hs := norm_single_smul i c
    have h4 : hammingNorm z ≤ 4 :=
      hz'.trans (Nat.add_le_add u.property v.property)
    have h5 : hammingNorm w ≤ 5 := hw.trans (Nat.add_le_add h4 hs)
    exact (by decide : ¬ 6 ≤ 5) (hn.trans h5)
  have hc := Fintype.card_le_of_injective _ hinj
  rw [card_ball, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Module.card_eq_pow_finrank (K := T) (V := (LinearMap.range H) ⧸ P), ZMod.card] at hc
  have hr : Module.finrank T ((LinearMap.range H) ⧸ P) =
      Module.finrank T (LinearMap.range H) - 1 := by omega
  rwa [hr] at hc

end Syndrome

/-! ## First-order parity rows and rank bounds -/
private abbrev Point := SumFreeCodeDimensionRefutation.V
private abbrev Word (n : ℕ) := Point n → T
private abbrev H {n : ℕ} (f : Point n → Point n) := SumFreeCodeDimensionRefutation.parityCheck n 1 f
private noncomputable abbrev distance {n : ℕ} (f : Point n → Point n) :=
  SumFreeCodeMinimumWeightRefutation.minimumWeight T n 1 f

private theorem parity_bridge {n : ℕ} (f : Point n → Point n) :
    SumFreeCodeMinimumWeightRefutation.parityCheck T n 1 f = H f := by
  ext w r
  cases r <;> rfl

private theorem sum_free_bridge {n : ℕ} (f : Point n → Point n) :
    SumFreeCodeMinimumWeightRefutation.SumFree T 1 f ↔ SumFreeCodeDimensionRefutation.SumFree 1 f :=
  Iff.rfl

private theorem le_distance_iff {n : ℕ} (f : Point n → Point n) (d : ℕ) :
    (d : ℕ∞) ≤ distance f ↔ KernelLower (H f) d := by
  unfold distance SumFreeCodeMinimumWeightRefutation.minimumWeight KernelLower
  rw [parity_bridge, le_sInf_iff]
  constructor
  · intro h w hw hw0
    exact ENat.natCast_le_natCast.mp (h _ ⟨w, hw0, hw, rfl⟩)
  · rintro h _ ⟨w, hw0, hw, rfl⟩
    exact ENat.natCast_le_natCast.mpr (h w hw hw0)

private def row0 (n : ℕ) : SumFreeCodeDimensionRefutation.Monomials n 1 :=
  ⟨0, by simp⟩

private def rowX {n : ℕ} (i : Fin n) : SumFreeCodeDimensionRefutation.Monomials n 1 :=
  ⟨Pi.single i 1, by
    change (∑ j : Fin n, ((Pi.single i 1 : Fin n → Fin 3) j).val) ≤ 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp⟩

private theorem rows_exhaustive {n : ℕ} (r : SumFreeCodeDimensionRefutation.Monomials n 1) :
    r = row0 n ∨ ∃ i, r = rowX i := by
  classical
  by_cases h : ∃ i, r.val i ≠ 0
  · obtain ⟨i, hi⟩ := h
    right
    refine ⟨i, Subtype.ext (funext fun j => ?_)⟩
    have hr := r.property
    change (∑ k : Fin n, (r.val k).val) ≤ 1 at hr
    have hr' := Finset.sum_le_one_iff.mp hr
    have hi' : (r.val i).val ≠ 0 := fun h => hi (Fin.ext h)
    by_cases hj : j = i
    · subst j
      exact Fin.ext (by simpa [rowX] using (hr' i i (mem_univ _) (mem_univ _) hi' hi').2)
    · rw [show (rowX i).val j = 0 by simp [rowX, Pi.single_eq_of_ne hj]]
      by_contra hne
      exact hj ((hr' i j (mem_univ _) (mem_univ _) hi' (fun h => hne (Fin.ext h))).1.symm)
  · left
    apply Subtype.ext
    funext i
    exact not_ne_iff.mp (fun hn => h ⟨i, hn⟩)

@[simp] private theorem row0_eval {n : ℕ} (f : Point n → Point n) (p : Point n) :
    SumFreeCodeDimensionRefutation.parityMatrix n 1 f (.inl (row0 n)) p = 1 := by
  change (∏ j : Fin n, p j ^ (0 : ℕ)) = 1
  simp

@[simp] private theorem rowX_eval {n : ℕ} (f : Point n → Point n) (i : Fin n) (p : Point n) :
    SumFreeCodeDimensionRefutation.parityMatrix n 1 f (.inl (rowX i)) p = p i := by
  change (∏ j : Fin n, p j ^ ((Pi.single i 1 : Fin n → Fin 3) j).val) = p i
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem parity_iff_moments {n : ℕ} (f : Point n → Point n) (w : Word n) :
    H f w = 0 ↔
      (∑ x, w x) = 0 ∧ (∑ x, w x • x) = 0 ∧ (∑ x, w x • f x) = 0 := by
  constructor
  · intro h
    have get (r : SumFreeCodeDimensionRefutation.Monomials n 1 ⊕ Fin n) :
        (∑ x, SumFreeCodeDimensionRefutation.parityMatrix n 1 f r x * w x) = 0 := congrFun h r
    refine ⟨by simpa using get (.inl (row0 n)), ?_, ?_⟩
    · funext i
      rw [Finset.sum_apply]
      simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using get (.inl (rowX i))
    · funext i
      rw [Finset.sum_apply]
      simpa [SumFreeCodeDimensionRefutation.parityMatrix, Pi.smul_apply, smul_eq_mul, mul_comm]
        using get (.inr i)
  · rintro ⟨hs, hx, hf⟩
    funext r
    change (∑ x, SumFreeCodeDimensionRefutation.parityMatrix n 1 f r x * w x) = 0
    cases r with
    | inl r =>
      rcases rows_exhaustive r with rfl | ⟨i,rfl⟩
      · simpa using hs
      · have h := congrFun hx i
        rw [Finset.sum_apply] at h
        simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using h
    | inr i =>
      have h := congrFun hf i
      rw [Finset.sum_apply] at h
      simpa [SumFreeCodeDimensionRefutation.parityMatrix, Pi.smul_apply, smul_eq_mul, mul_comm]
        using h

private theorem point_card (n : ℕ) : Fintype.card (Point n) = 3 ^ n := by
  simp [Point, SumFreeCodeDimensionRefutation.V, ZMod.card]

private theorem rank_le {n : ℕ} (f : Point n → Point n) :
    Module.finrank T (LinearMap.range (H f)) ≤ 2 * n + 1 := by
  have hsur : Function.Surjective (fun i : Option (Fin n) =>
      i.elim (row0 n) rowX) := by
    intro r
    rcases rows_exhaustive r with rfl | ⟨i,rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩
  have hcard := Fintype.card_le_of_surjective _ hsur
  have hb := (LinearMap.range (H f)).finrank_le
  change Module.finrank T (LinearMap.range (H f)) ≤ _ at hb
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] at hb
  rw [Fintype.card_option, Fintype.card_fin] at hcard
  omega

private theorem column_ne_zero {n : ℕ} (f : Point n → Point n) (i : Point n) :
    H f (Pi.single i (1 : T)) ≠ 0 := by
  intro h
  have hc := ((parity_iff_moments f _).mp h).1
  rw [Finset.sum_eq_single i] at hc
  · simp at hc
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem arithmetic (m : ℕ) (hm : 9 ≤ m) : m ^ 2 < 1 + 2 * (m - 1) ^ 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 9 + k - 1 = 8 + k by omega]
  nlinarith

private theorem distance_upper {n : ℕ} (hn : 2 ≤ n) (f : Point n → Point n) :
    distance f ≤ 5 := by
  by_contra! h
  have h6 : (6 : ℕ∞) ≤ distance f := by
    by_cases ht : distance f = ⊤
    · simp [ht]
    · rw [← ENat.natCast_toNat ht] at h ⊢
      exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp h))
  have hp := punctured_ball_le_syndromes (H f) 0 (column_ne_zero f 0)
    ((le_distance_iff f 6).mp h6)
  rw [point_card] at hp
  have hr := rank_le f
  have he : Module.finrank T (LinearMap.range (H f)) - 1 ≤ 2 * n := by omega
  have he' := Nat.pow_le_pow_right (by decide : 0 < 3) he
  rw [mul_comm 2 n, pow_mul] at he'
  have hn' : 9 ≤ 3 ^ n := Nat.pow_le_pow_right (by decide : 0 < 3) hn
  exact (not_lt_of_ge (hp.trans he')) (arithmetic (3 ^ n) hn')

private theorem dimension_at_five {n : ℕ} (f : Point n → Point n)
    (h : (5 : ℕ∞) ≤ distance f) :
    SumFreeCodeDimensionRefutation.codeDim n 1 f = 3 ^ n - 2 * n - 1 := by
  have hb := ball_le_syndromes (H f) ((le_distance_iff f 5).mp h)
  rw [point_card] at hb
  have hr := rank_le f
  have hr' : Module.finrank T (LinearMap.range (H f)) = 2 * n + 1 := by
    by_contra hne
    have he : Module.finrank T (LinearMap.range (H f)) ≤ 2 * n := by omega
    have he' := Nat.pow_le_pow_right (by decide : 0 < 3) he
    rw [mul_comm 2 n, pow_mul] at he'
    have hh := hb.trans he'
    omega
  have hn := (H f).finrank_range_add_finrank_ker
  change Module.finrank T (LinearMap.range (H f)) +
    Module.finrank T (LinearMap.ker (H f)) = _ at hn
  rw [hr', Module.finrank_pi, point_card] at hn
  unfold SumFreeCodeDimensionRefutation.codeDim
  change Module.finrank T (LinearMap.ker (H f)) = _
  omega

/-! ## Sum-freedom and the lower bound -/

private theorem sum_free_iff_lines {n : ℕ} (f : Point n → Point n) :
    SumFreeCodeDimensionRefutation.SumFree 1 f ↔
      ∀ a v : Point n, v ≠ 0 →
        f a + (f (a + v) + f (a + (2 : T) • v)) ≠ 0 := by
  have eq_sum (a : Point n) (u : Fin 1 → Point n) :
      (∑ c : Fin 1 → T, f (a + ∑ i, c i • u i)) =
      f a + (f (a + u 0) + f (a + (2 : T) • u 0)) := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) T)
      (fun c => f (a + ∑ i, c i • u i)) (fun t => f (a + t • u 0))
      (fun c => by simp [Equiv.funUnique, Equiv.piUnique])]
    rw [HouZhaoTernaryPlaneRange.ternary_univ,
      Finset.sum_insert (by decide : (0 : T) ∉ ({1, 2} : Finset T)),
      Finset.sum_pair (by decide : (1 : T) ≠ 2)]
    simp
  constructor
  · intro h a v hv
    let u : Fin 1 → Point n := fun _ => v
    exact (eq_sum a u) ▸ h a u (linearIndependent_unique_iff.mpr hv)
  · intro h a u hu
    rw [eq_sum]
    exact h a (u 0) (linearIndependent_unique_iff.mp hu)

private theorem sum_support {I A : Type*} [Fintype I] [AddCommMonoid A] (w : I → T)
    (term : I → A) (hzero : ∀ p, w p = 0 → term p = 0) :
    (∑ p ∈ Finset.univ.filter (fun p => w p ≠ 0), term p) = ∑ p : I, term p := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p _ hp
  apply hzero
  simpa using hp

private theorem parity_iff_support_moments {n : ℕ} (f : Point n → Point n) (w : Word n) :
    let S := Finset.univ.filter (fun p => w p ≠ 0)
    H f w = 0 ↔
      (∑ x ∈ S, w x) = 0 ∧ (∑ x ∈ S, w x • x) = 0 ∧ (∑ x ∈ S, w x • f x) = 0 := by
  dsimp only
  rw [sum_support w w (fun _ h => h),
    sum_support w (fun p => w p • p) (fun _ h => by rw [h, zero_smul]),
    sum_support w (fun p => w p • f p) (fun _ h => by rw [h, zero_smul])]
  exact parity_iff_moments f w

set_option synthInstance.maxSize 512 in
private theorem four_coefficients :
    ∀ a b c d : T, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      a + (b + (c + d)) = 0 →
        (b = a ∧ c = -a ∧ d = -a) ∨
        (c = a ∧ b = -a ∧ d = -a) ∨
        (d = a ∧ b = -a ∧ c = -a) := by
  decide

private theorem third_point {n : ℕ} (x y z : Point n) (h : x + (y + z) = 0) :
    x + (2 : T) • (y - x) = z := by
  funext i
  have hi : x i + (y i + z i) = 0 := congrFun h i
  change x i + (2 : T) * (y i - x i) = z i
  have e : (2 : T) = -1 := by decide
  rw [e]
  have h3 : (3 : T) = 0 := by decide
  linear_combination x i * h3 - hi

private theorem weight_lower {n : ℕ} {f : Point n → Point n}
    (hf : SumFreeCodeDimensionRefutation.SumFree 1 f) : KernelLower (H f) 4 := by
  intro w hw hw0
  let S := Finset.univ.filter (fun p : Point n => w p ≠ 0)
  have hs : S.card = hammingNorm w := rfl
  have hmem {p : Point n} (hp : p ∈ S) : w p ≠ 0 := (Finset.mem_filter.mp hp).2
  obtain ⟨hc, hp, hh⟩ := (parity_iff_support_moments f w).mp hw
  change (∑ p ∈ S, w p) = 0 at hc
  change (∑ p ∈ S, w p • p) = 0 at hp
  change (∑ p ∈ S, w p • f p) = 0 at hh
  have hpos := hammingNorm_pos_iff.mpr hw0
  by_contra! hlt
  have hsmall : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hsmall with h1 | h2 | h3
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    exact hmem (p := x) (by simp [hx]) (by simpa [hx] using hc)
  · obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp h2
    have hx : w x ≠ 0 := hmem (by simp [hS])
    have hc' : w x + w y = 0 := by simpa [hS, Finset.sum_pair hxy] using hc
    have hp' : w x • x + w y • y = 0 := by simpa [hS, Finset.sum_pair hxy] using hp
    rw [eq_neg_of_add_eq_zero_right hc', neg_smul, ← sub_eq_add_neg, ← smul_sub] at hp'
    exact hxy (sub_eq_zero.mp ((smul_eq_zero.mp hp').resolve_left hx))
  · obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp h3
    have hx : w x ≠ 0 := hmem (by simp [hS])
    have hy : w y ≠ 0 := hmem (by simp [hS])
    have hz : w z ≠ 0 := hmem (by simp [hS])
    have hx' : x ∉ ({y, z} : Finset (Point n)) := by simp [hxy, hxz]
    simp only [hS, Finset.sum_insert hx', Finset.sum_pair hyz] at hc hp hh
    obtain ⟨hy', hz'⟩ := HouZhaoTernaryPlaneRange.three_coefficients _ _ _ hx hy hz hc
    rw [← hy', ← hz', ← smul_add, ← smul_add] at hp hh
    have hxyz := (smul_eq_zero.mp hp).resolve_left hx
    have hline := (sum_free_iff_lines f).mp hf x (y - x) (sub_ne_zero.mpr hxy.symm)
    rw [add_sub_cancel, third_point x y z hxyz] at hline
    exact hline ((smul_eq_zero.mp hh).resolve_left hx)

private theorem distance_range {n : ℕ} (hn : 2 ≤ n) {f : Point n → Point n}
    (hf : SumFreeCodeDimensionRefutation.SumFree 1 f) : distance f = 4 ∨ distance f = 5 := by
  have hl := (le_distance_iff f 4).mpr (weight_lower hf)
  have hu := distance_upper hn f
  have hfin : distance f ≠ ⊤ := by
    intro h
    rw [h] at hu
    exact (by decide : ¬ (⊤ : ℕ∞) ≤ 5) hu
  have he := ENat.natCast_toNat hfin
  rw [← he] at hl hu
  have hl' : 4 ≤ (distance f).toNat := ENat.natCast_le_natCast.mp hl
  have hu' : (distance f).toNat ≤ 5 := ENat.natCast_le_natCast.mp hu
  have hc : (distance f).toNat = 4 ∨ (distance f).toNat = 5 := by omega
  rcases hc with hc | hc
  · left
    rw [← he, hc]
    rfl
  · right
    rw [← he, hc]
    rfl

private theorem square_line {R : Type*} [CommRing R] (h3 : (3 : R) = 0) (a v : R) :
    a ^ 2 + ((a + v)^2 + (a + (2 : R) * v)^2) = -(v ^ 2) := by
  have h2 : (2 : R) = -1 := by linear_combination h3
  rw [h2]
  linear_combination (a ^ 2 + v ^ 2) * h3

/-! ## Distance four from coordinatewise squaring -/
private def coordinateSquare {n : ℕ} (x : Point n) : Point n := fun i => x i ^ 2

private theorem coordinateSquare_sumFree (n : ℕ) :
    SumFreeCodeDimensionRefutation.SumFree 1 (@coordinateSquare n) := by
  apply (sum_free_iff_lines _).mpr
  intro a v hv h
  apply hv
  funext i
  have hi := congrFun h i
  change a i ^ 2 + ((a i + v i)^2 + (a i + (2 : T) * v i)^2) = 0 at hi
  rw [square_line (by decide : (3 : T) = 0)] at hi
  simpa using hi

set_option maxHeartbeats 600000 in
-- Checking the four support points expands the coordinate evaluations.
private theorem rectangle {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : Word n, w ≠ 0 ∧ H coordinateSquare w = 0 ∧ hammingNorm w = 4 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hh : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hji := hij.symm
  let u : Point n := Pi.single i 1
  let v : Point n := Pi.single j 1
  have hui : u i = 1 := Pi.single_eq_same i 1
  have huj : u j = 0 := Pi.single_eq_of_ne hji 1
  have hvi : v i = 0 := Pi.single_eq_of_ne hij 1
  have hvj : v j = 1 := Pi.single_eq_same j 1
  have h0u : 0 ≠ u := by
    intro h
    simpa [hui] using congrFun h i
  have h0v : 0 ≠ v := by
    intro h
    simpa [hvj] using congrFun h j
  have h0uv : 0 ≠ u + v := by
    intro h
    simpa [hui, hvi] using congrFun h i
  have huv : u ≠ v := by
    intro h
    simpa [hui, hvi] using congrFun h i
  have huu : u ≠ u + v := by
    intro h
    have hv0 : v = 0 := add_left_cancel (show u + v = u + 0 by simpa using h.symm)
    exact h0v hv0.symm
  have hvv : v ≠ u + v := by
    intro h
    have hu0 : u = 0 := add_right_cancel (show u + v = 0 + v by simpa using h.symm)
    exact h0u hu0.symm
  have hquad : coordinateSquare (u + v) = coordinateSquare u + coordinateSquare v := by
    funext k
    change (u k + v k) ^ 2 = u k ^ 2 + v k ^ 2
    by_cases hk : k = i
    · subst k
      simp [hvi]
    · have hzero : u k = 0 := Pi.single_eq_of_ne hk 1
      simp [hzero]
  let w : Word n := fun x =>
    if x = 0 then 1 else if x = u then -1 else if x = v then -1 else if x = u + v then 1 else 0
  have h0 : w 0 = 1 := by simp [w]
  have hu : w u = -1 := by simp [w,h0u.symm]
  have hv : w v = -1 := by simp [w,h0v.symm,huv.symm]
  have hs : w (u + v) = 1 := by simp [w,h0uv.symm,huu.symm,hvv.symm]
  have hsupport : Finset.univ.filter (fun x => w x ≠ 0) = {0, u, v, u+v} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    dsimp only [w]
    split_ifs <;> simp_all
  have h0' : (0 : Point n) ∉ ({u,v,u+v} : Finset (Point n)) := by simp [h0u,h0v,h0uv]
  have hu' : u ∉ ({v,u+v} : Finset (Point n)) := by simp [huv,huu]
  have hweight : hammingNorm w = 4 := by
    change (Finset.univ.filter (fun x => w x ≠ 0)).card = 4
    rw [hsupport]
    exact Finset.card_eq_four.mpr ⟨0,u,v,u+v,h0u,h0v,h0uv,huv,huu,hvv,rfl⟩
  refine ⟨w, hammingNorm_pos_iff.mp (by rw [hweight]; decide), ?_, hweight⟩
  apply (parity_iff_support_moments coordinateSquare w).mpr
  simp only [hsupport, Finset.sum_insert h0', Finset.sum_insert hu', Finset.sum_pair hvv,
    h0, hu, hv, hs]
  refine ⟨by decide, ?_, ?_⟩
  · simp only [smul_zero, neg_smul, one_smul, zero_add]
    abel
  · have hz : coordinateSquare (0 : Point n) = 0 := by funext k; simp [coordinateSquare]
    simp only [hz, smul_zero, neg_smul, one_smul, zero_add, hquad]
    abel

private theorem attain_four {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : Point n → Point n,
      SumFreeCodeDimensionRefutation.SumFree 1 f ∧ distance f = 4 := by
  have hf := coordinateSquare_sumFree n
  refine ⟨coordinateSquare, hf, le_antisymm ?_ ((le_distance_iff _ 4).mpr (weight_lower hf))⟩
  obtain ⟨w, hw0, hw, hw4⟩ := rectangle hn
  unfold distance SumFreeCodeMinimumWeightRefutation.minimumWeight
  rw [parity_bridge]
  exact sInf_le ⟨w, hw0, hw, by rw [hw4]; rfl⟩

/-! ## Distance five from finite-field squaring -/
private theorem pair_collision {R : Type*} [Field R] (h2 : (2 : R) ≠ 0)
    {a b c d : R} (hs : a + b = c + d) (hq : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    a = c ∨ a = d := by
  have he := congrArg (fun x : R => x ^ 2) hs
  have hprod : a * b = c * d := by
    have h : (2 : R) * (a * b - c * d) = 0 := by linear_combination he - hq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)
  have h : (a - c) * (a - d) = 0 := by linear_combination a * hs - hprod
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

private noncomputable def fieldEquiv {n : ℕ} (hn : n ≠ 0) :
    Point n ≃ₗ[T] GaloisField 3 n :=
  LinearEquiv.ofFinrankEq (R := T) (Point n) (GaloisField 3 n) (by
    rw [Module.finrank_pi, Fintype.card_fin, GaloisField.finrank 3 hn])

private noncomputable def fieldSquare {n : ℕ} (hn : n ≠ 0) (x : Point n) : Point n :=
  (fieldEquiv hn).symm ((fieldEquiv hn x) ^ 2)

private theorem fieldSquare_sumFree {n : ℕ} (hn : n ≠ 0) :
    SumFreeCodeDimensionRefutation.SumFree 1 (fieldSquare hn) := by
  apply (sum_free_iff_lines _).mpr
  intro a v hv h
  let e := fieldEquiv hn
  have h3 : (3 : GaloisField 3 n) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap T (GaloisField 3 n)) (by decide : (3 : T) = 0)
  have hs2 : algebraMap T (GaloisField 3 n) 2 = 2 := map_ofNat _ _
  have hh := congrArg e h
  change e (fieldSquare hn a + (fieldSquare hn (a + v) +
    fieldSquare hn (a + (2 : T) • v))) = e 0 at hh
  simp only [e, map_add, map_zero, fieldSquare, LinearEquiv.apply_symm_apply, map_smul] at hh
  rw [Algebra.smul_def, hs2, square_line h3] at hh
  exact hv (e.injective (by simpa using hh))

set_option maxHeartbeats 600000 in
-- Transporting both moments and normalizing the three coefficient cases needs more heartbeats.
private theorem fieldSquare_no_four {n : ℕ} (hn : n ≠ 0) {w : Word n}
    (hw : H (fieldSquare hn) w = 0) (hwt : hammingNorm w = 4) : False := by
  let f := fieldSquare hn
  let e := fieldEquiv hn
  let S := Finset.univ.filter (fun p : Point n => w p ≠ 0)
  have hS : S.card = 4 := hwt
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hset⟩ := Finset.card_eq_four.mp hS
  have hmem {p : Point n} (hp : p ∈ S) : w p ≠ 0 := (Finset.mem_filter.mp hp).2
  have hb' : b ∉ ({c,d} : Finset (Point n)) := by simp [hbc,hbd]
  have ha' : a ∉ ({b,c,d} : Finset (Point n)) := by simp [hab,hac,had]
  obtain ⟨h0, h1, h2⟩ := (parity_iff_support_moments f w).mp hw
  change (∑ p ∈ S, w p) = 0 at h0
  change (∑ p ∈ S, w p • p) = 0 at h1
  change (∑ p ∈ S, w p • f p) = 0 at h2
  simp only [hset, Finset.sum_insert ha', Finset.sum_insert hb', Finset.sum_pair hcd] at h0 h1 h2
  have ha : w a ≠ 0 := hmem (by simp [hset])
  have hb : w b ≠ 0 := hmem (by simp [hset])
  have hc : w c ≠ 0 := hmem (by simp [hset])
  have hd : w d ≠ 0 := hmem (by simp [hset])
  have htwo : (2 : GaloisField 3 n) ≠ 0 := by
    rw [← map_ofNat (algebraMap T (GaloisField 3 n)) 2]
    exact (map_ne_zero (algebraMap T (GaloisField 3 n))).mpr (by decide)
  have collide (x y z : Point n) (hax : a ≠ y) (haz : a ≠ z)
      (hp : w a • a + (w a • x + ((-w a) • y + (-w a) • z)) = 0)
      (hq : w a • f a + (w a • f x + ((-w a) • f y + (-w a) • f z)) = 0) : False := by
    simp only [neg_smul, ← smul_neg, ← smul_add] at hp hq
    have hs := (smul_eq_zero.mp hp).resolve_left ha
    have ht := (smul_eq_zero.mp hq).resolve_left ha
    have hs' : a + x = y + z := by
      apply sub_eq_zero.mp
      linear_combination hs
    have ht' : f a + f x = f y + f z := by
      apply sub_eq_zero.mp
      linear_combination ht
    have hp' : e a + e x = e y + e z := by simpa using congrArg e hs'
    have hq' : e a ^ 2 + e x ^ 2 = e y ^ 2 + e z ^ 2 := by
      have hh := congrArg e ht'
      change e (fieldSquare hn a + fieldSquare hn x) =
        e (fieldSquare hn y + fieldSquare hn z) at hh
      simpa only [e, map_add, fieldSquare, LinearEquiv.apply_symm_apply] using hh
    exact (pair_collision htwo hp' hq').elim (fun he => hax (e.injective he))
      (fun he => haz (e.injective he))
  rcases four_coefficients _ _ _ _ ha hb hc hd h0 with h | h | h
  · obtain ⟨hb,hc,hd⟩ := h
    rw [hb,hc,hd] at h1 h2
    exact collide b c d hac had h1 h2
  · obtain ⟨hc,hb,hd⟩ := h
    rw [hb,hc,hd] at h1 h2
    exact collide c b d hab had
      (by simpa only [add_assoc, add_left_comm, add_comm] using h1)
      (by simpa only [add_assoc, add_left_comm, add_comm] using h2)
  · obtain ⟨hd,hb,hc⟩ := h
    rw [hb,hc,hd] at h1 h2
    exact collide d b c hab hac
      (by simpa only [add_assoc, add_left_comm, add_comm] using h1)
      (by simpa only [add_assoc, add_left_comm, add_comm] using h2)

private theorem attain_five {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : Point n → Point n,
      SumFreeCodeDimensionRefutation.SumFree 1 f ∧ distance f = 5 := by
  have hne : n ≠ 0 := by omega
  let f := fieldSquare hne
  have hf := fieldSquare_sumFree hne
  refine ⟨f, hf, le_antisymm (distance_upper hn f) ((le_distance_iff f 5).mpr ?_)⟩
  intro w hw hw0
  have hlo := weight_lower hf w hw hw0
  by_contra! hhi
  exact fieldSquare_no_four hne hw (by omega)

/-! ## Exact distance range and dimension at minimum weight at least five -/
@[expose] public section

/-- The attainable minimum weights of the original ternary first-order code. -/
theorem houZhaoFirstOrderRange (n : ℕ) (hn : 2 ≤ n) (d : ℕ∞) :
    (∃ f : SumFreeCodeDimensionRefutation.V n → SumFreeCodeDimensionRefutation.V n,
      SumFreeCodeMinimumWeightRefutation.SumFree (ZMod 3) 1 f ∧
      SumFreeCodeMinimumWeightRefutation.minimumWeight (ZMod 3) n 1 f = d) ↔
    d = 4 ∨ d = 5 := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact distance_range hn ((sum_free_bridge f).mp hf)
  · rintro (rfl | rfl)
    · obtain ⟨f, hf, hd⟩ := attain_four hn
      exact ⟨f, (sum_free_bridge f).mpr hf, hd⟩
    · obtain ⟨f, hf, hd⟩ := attain_five hn
      exact ⟨f, (sum_free_bridge f).mpr hf, hd⟩

/-- Minimum weight at least five forces full parity rank for any map. -/
theorem houZhaoFirstOrderDimensionAtLeastFive {n : ℕ}
    (f : SumFreeCodeDimensionRefutation.V n → SumFreeCodeDimensionRefutation.V n)
    (hd : 5 ≤ SumFreeCodeMinimumWeightRefutation.minimumWeight (ZMod 3) n 1 f) :
    SumFreeCodeDimensionRefutation.codeDim n 1 f = 3 ^ n - 2 * n - 1 := by
  exact dimension_at_five f hd

end

end D5.S3.Arith.Additive.HouZhaoFirstOrderRange
