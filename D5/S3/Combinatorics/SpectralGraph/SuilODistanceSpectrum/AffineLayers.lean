/- GID: D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/AffineLayers
   generality: G
   mirror-B: none(waiver:private-consumed-implementation-described-at-endpoint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Free affine orbits and character coefficients for binary code layers. -/

module

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Free affine orbits and character coefficients for binary code layers -/

open Finset

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def support (x : F → Bool) : Finset F := univ.filter fun i => x i

def extendedCode [CharP F 2] : Set (F → Bool) :=
  {x | Even (support x).card ∧ ∑ i ∈ support x, i = 0}

omit [Fintype F] [DecidableEq F] in
theorem add_self_charTwo [CharP F 2] (a : F) : a + a = 0 := by
  rw [← two_mul, ← Nat.cast_two, CharP.cast_eq_zero F 2, zero_mul]

omit [DecidableEq F] in
theorem sum_disagreement [CharP F 2] (f : F → F) (x y : F → Bool) :
    (∑ i ∈ univ.filter fun i => x i ≠ y i, f i) =
      (∑ i ∈ support x, f i) + ∑ i ∈ support y, f i := by
  simp only [support, Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    cases x i <;> cases y i <;> simp [add_self_charTwo]

theorem extendedCode_separated [CharP F 2] :
    ∀ x ∈ (extendedCode : Set (F → Bool)), ∀ y ∈ (extendedCode : Set (F → Bool)),
      x ≠ y → 4 ≤ hammingDist x y := by
  intro x hx y hy hne
  obtain ⟨hxpar, hxsum⟩ := hx
  obtain ⟨hypar, hysum⟩ := hy
  let s := univ.filter fun i => x i ≠ y i
  have hn : s.card = hammingDist x y := rfl
  have hp : 0 < s.card := hn.symm ▸ (hammingDist_pos.mpr hne)
  have hpar := sum_disagreement (fun _ : F => (1 : F)) x y
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hpar
  change (s.card : F) = ((support x).card : F) + ((support y).card : F) at hpar
  have zero_of_even (n : ℕ) (hn : Even n) : (n : F) = 0 := by
    obtain ⟨k, rfl⟩ := hn
    simpa only [Nat.cast_add] using add_self_charTwo (k : F)
  rw [zero_of_even _ hxpar, zero_of_even _ hypar, add_zero] at hpar
  have hmod := (CharP.cast_eq_zero_iff F 2 s.card).mp hpar
  by_contra! hlt
  have htwo : s.card = 2 := by omega
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp htwo
  have hsum := sum_disagreement id x y
  change (∑ i ∈ s, i) = (∑ i ∈ support x, i) + ∑ i ∈ support y, i at hsum
  rw [hxsum, hysum, add_zero, hs, sum_insert (by simpa using hab), sum_singleton] at hsum
  apply hab
  have := add_self_charTwo b
  linear_combination hsum - this

section Affine

variable {K : Type*} [Field K]

def affinePerm (a : Kˣ) (b : K) : Equiv.Perm K where
  toFun x := (a : K) * x + b
  invFun x := (↑a⁻¹ : K) * (x - b)
  left_inv x := by simp
  right_inv x := by
    change (a : K) * ((↑a⁻¹ : K) * (x - b)) + b = x
    rw [← mul_assoc]
    simp

@[simp] theorem affinePerm_apply (a : Kˣ) (b x : K) :
    affinePerm a b x = (a : K) * x + b := rfl

theorem affine_two_transitive {x y x' y' : K} (hxy : x ≠ y) (hxy' : x' ≠ y') :
    ∃ a : Kˣ, ∃ b : K, affinePerm a b x = x' ∧ affinePerm a b y = y' := by
  have hx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hx' : y' - x' ≠ 0 := sub_ne_zero.mpr hxy'.symm
  let k := (y' - x') / (y - x)
  let a := Units.mk0 k (div_ne_zero hx' hx)
  refine ⟨a, x' - k * x, ?_, ?_⟩
  · change k * x + (x' - k * x) = x'
    ring
  · change k * y + (x' - k * x) = y'
    dsimp [k]
    field_simp
    ring

theorem affine_two_fixed {a : Kˣ} {b x y : K}
    (hxy : x ≠ y) (hx : affinePerm a b x = x) (hy : affinePerm a b y = y) :
    a = 1 ∧ b = 0 := by
  simp only [affinePerm_apply] at hx hy
  have hprod : ((a : K) - 1) * (x - y) = 0 := by linear_combination hx - hy
  have ha : (a : K) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hxy))
  refine ⟨Units.ext ha, ?_⟩
  rw [ha, one_mul] at hx
  linear_combination hx

end Affine

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Finset

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

omit [Field F] [DecidableEq F] [CharP F 2] in
theorem support_pullback (x : F → Bool) (e : Equiv.Perm F) :
    support (x ∘ e) = (support x).map e.symm.toEmbedding := by
  ext i
  simp only [support, mem_filter, mem_univ, true_and, Function.comp_apply, mem_map,
    Equiv.toEmbedding_apply]
  exact ⟨fun hi => ⟨e i, hi, e.symm_apply_apply i⟩, fun ⟨j, hj, h⟩ => by
    rw [← h, e.apply_symm_apply]
    exact hj⟩

omit [DecidableEq F] [CharP F 2] in
theorem affine_weight (a : Fˣ) (b : F) (x : F → Bool) :
    (support (x ∘ affinePerm a b)).card = (support x).card := by
  rw [support_pullback, card_map]

omit [DecidableEq F] [CharP F 2] in
theorem affine_pullback_sum (a : Fˣ) (b : F) (x : F → Bool) :
    (∑ i ∈ support (x ∘ affinePerm a b), i) =
      (↑a⁻¹ : F) * ((∑ i ∈ support x, i) - ((support x).card : F) * b) := by
  rw [support_pullback, sum_map]
  change (∑ i ∈ support x, (↑a⁻¹ : F) * (i - b)) = _
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]

omit [DecidableEq F] in
theorem affine_code (a : Fˣ) (b : F) (x : F → Bool) :
    x ∘ affinePerm a b ∈ extendedCode ↔ x ∈ extendedCode := by
  change (Even (support (x ∘ affinePerm a b)).card ∧ _ = 0) ↔
    (Even (support x).card ∧ _ = 0)
  rw [affine_weight, affine_pullback_sum]
  apply and_congr_right
  intro hp
  have hc : ((support x).card : F) = 0 := by
    obtain ⟨k, hk⟩ := hp
    rw [hk, ← two_mul, Nat.cast_mul, CharP.cast_eq_zero F 2, zero_mul]
  simp [hc, Units.ne_zero]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem affine_id :
    affinePerm (1 : Fˣ) 0 = Equiv.refl F := by
  ext i
  simp

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem affine_comp (a c : Fˣ) (b d : F) :
    (affinePerm a b) ∘ (affinePerm c d) = affinePerm (a * c) ((a : F) * d + b) := by
  funext i
  simp [mul_add, mul_assoc, add_assoc]

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem affine_inv (a : Fˣ) (b : F) :
    (affinePerm a b).symm = affinePerm a⁻¹ (-(↑a⁻¹ : F) * b) := by
  ext i
  change (↑a⁻¹ : F) * (i - b) = _
  simp [mul_add, sub_eq_add_neg]

def FreeAffineWord (x : F → Bool) : Prop :=
  ∀ a : Fˣ, ∀ b : F, x ∘ affinePerm a b = x → a = 1 ∧ b = 0

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem affine_eq_id_of_free {x : F → Bool} (hx : FreeAffineWord x)
    {a : Fˣ} {b : F} (h : x ∘ affinePerm a b = x) :
    affinePerm a b = Equiv.refl F := by
  obtain ⟨rfl, rfl⟩ := hx a b h
  exact affine_id

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem affine_pullback_inj {x : F → Bool} (hx : FreeAffineWord x) :
    Function.Injective (fun p : Fˣ × F => x ∘ affinePerm p.1 p.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have h : x ∘ (affinePerm a b ∘ (affinePerm c d).symm) = x := by
    funext i
    have hh := congrFun he ((affinePerm c d).symm i)
    simpa [Function.comp_apply] using hh
  rw [affine_inv, affine_comp] at h
  obtain ⟨ha, hb⟩ := hx _ _ h
  have heq : a = c := mul_inv_eq_one.mp ha
  subst c
  have hm : (a : F) * (-(↑a⁻¹ : F) * d) = -d := by
    rw [neg_mul, mul_neg, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hm, neg_add_eq_sub, sub_eq_zero] at hb
  cases hb
  rfl

omit [Fintype F] [DecidableEq F] [CharP F 2] in
theorem freeAffineWord_pullback (x : F → Bool) (a : Fˣ) (b : F) :
    FreeAffineWord (x ∘ affinePerm a b) ↔ FreeAffineWord x := by
  constructor
  · intro hx c d hcd
    have hleft :
        (x ∘ affinePerm a b) ∘ ((affinePerm a b).symm ∘ affinePerm c d ∘ affinePerm a b) =
          x ∘ affinePerm a b := by
      funext i
      simpa [Function.comp_apply] using congrFun hcd (affinePerm a b i)
    rw [affine_inv, affine_comp, affine_comp] at hleft
    have hId := affine_eq_id_of_free hx hleft
    have hComp : (affinePerm a b).symm ∘ affinePerm c d ∘ affinePerm a b = id := by
      rw [affine_inv, affine_comp, affine_comp, hId]
      rfl
    have hFix (i : F) : affinePerm c d i = i := by
      have hi := congrFun hComp ((affinePerm a b).symm i)
      simpa [Function.comp_apply] using congrArg (affinePerm a b) hi
    exact affine_two_fixed (zero_ne_one (α := F)) (hFix 0) (hFix 1)
  · intro hx c d hcd
    have he : x ∘ affinePerm a b ∘ affinePerm c d = x ∘ affinePerm a b := hcd
    rw [affine_comp] at he
    have hh := affine_pullback_inj hx (a₁ := (a * c, (a : F) * d + b)) (a₂ := (a,b)) he
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    change a * c = a at h1
    change (a : F) * d + b = b at h2
    exact ⟨mul_left_cancel (h1.trans (mul_one a).symm),
      (mul_eq_zero.mp (add_right_cancel (h2.trans (zero_add b).symm))).resolve_left a.ne_zero⟩

noncomputable def freeLayer (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (w : ℕ) : Finset (F → Bool) := by
  classical
  exact univ.filter fun x => (support x).card = w ∧ x ∈ extendedCode ∧ FreeAffineWord x

@[simp] theorem mem_freeLayer {w : ℕ} {x : F → Bool} :
    x ∈ freeLayer F w ↔ (support x).card = w ∧ x ∈ extendedCode ∧ FreeAffineWord x := by
  classical
  simp [freeLayer]

theorem freeLayer_invariant (w : ℕ) (a : Fˣ) (b : F) (x : F → Bool) :
    x ∘ affinePerm a b ∈ freeLayer F w ↔ x ∈ freeLayer F w := by
  rw [mem_freeLayer, mem_freeLayer, affine_weight, affine_code, freeAffineWord_pullback]

noncomputable def orbitWords (x : F → Bool) : Finset (F → Bool) := by
  classical
  exact univ.image fun p : Fˣ × F => x ∘ affinePerm p.1 p.2

omit [CharP F 2] in
@[simp] private theorem mem_orbitWords {x y : F → Bool} :
    y ∈ orbitWords x ↔ ∃ a : Fˣ, ∃ b : F, x ∘ affinePerm a b = y := by
  classical
  simp [orbitWords, Prod.exists]

omit [CharP F 2] in
theorem orbitWords_invariant (x : F → Bool) (a : Fˣ) (b : F) (y : F → Bool) :
    y ∘ affinePerm a b ∈ orbitWords x ↔ y ∈ orbitWords x := by
  simp only [mem_orbitWords]
  constructor
  · rintro ⟨c,d,h⟩
    have he : x ∘ affinePerm c d ∘ (affinePerm a b).symm = y := by
      funext i
      have hh := congrFun h ((affinePerm a b).symm i)
      simpa [Function.comp_apply] using hh
    rw [affine_inv, affine_comp] at he
    exact ⟨_, _, he⟩
  · rintro ⟨c,d,rfl⟩
    refine ⟨c * a, (c : F) * b + d, ?_⟩
    rw [← affine_comp]
    rfl

omit [CharP F 2] in
theorem orbitWords_card (x : F → Bool) (hx : FreeAffineWord x) :
    (orbitWords x).card = Fintype.card F * (Fintype.card F - 1) := by
  classical
  unfold orbitWords
  rw [card_image_of_injective _ (affine_pullback_inj hx), card_univ, Fintype.card_prod,
    Fintype.card_units, mul_comm]

omit [CharP F 2] in
theorem select_affine_orbits (S : Finset (F → Bool))
    (hfree : ∀ x ∈ S, FreeAffineWord x)
    (hinv : ∀ a : Fˣ, ∀ b : F, ∀ x, x ∘ affinePerm a b ∈ S ↔ x ∈ S)
    (k : ℕ) (hcap : Fintype.card F * (Fintype.card F - 1) * k ≤ S.card) :
    ∃ A ⊆ S, A.card = Fintype.card F * (Fintype.card F - 1) * k ∧
      ∀ a : Fˣ, ∀ b : F, ∀ x, x ∘ affinePerm a b ∈ A ↔ x ∈ A := by
  classical
  let L := Fintype.card F * (Fintype.card F - 1)
  have hL : 0 < L := Nat.mul_pos Fintype.card_pos (by have := Fintype.one_lt_card (α := F); omega)
  change L * k ≤ S.card at hcap
  change ∃ A ⊆ S, A.card = L * k ∧ _
  induction k generalizing S with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.mul_pos hL (by omega)) hcap)
    let O := orbitWords x
    have hO : O ⊆ S := by
      intro y hy
      obtain ⟨a,b,rfl⟩ := mem_orbitWords.mp hy
      exact (hinv a b x).mpr hx
    have hOc : O.card = L := orbitWords_card x (hfree x hx)
    have hs : (S \ O).card + L = S.card := by
      rw [← hOc]
      exact card_sdiff_add_card_eq_card hO
    obtain ⟨B,hB,hBcard,hBinv⟩ := ih (S \ O)
      (fun y hy => hfree y (mem_sdiff.mp hy).1)
      (fun a b y => by simp only [mem_sdiff, hinv, O, orbitWords_invariant])
      (by rw [Nat.mul_succ] at hcap; omega)
    refine ⟨B ∪ O, union_subset (hB.trans sdiff_subset) hO, ?_, ?_⟩
    · have hh : Disjoint B O := disjoint_of_subset_left hB sdiff_disjoint
      rw [card_union_of_disjoint hh, hBcard, hOc, Nat.mul_succ]
    · intro a b y
      simp only [mem_union, hBinv, O, orbitWords_invariant]

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Finset

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

theorem card_fixed_words_le {A : Type} [Fintype A] (e : Equiv.Perm A)
    (hfix : ∀ x y, e x = x → e y = y → x = y)
    (heven : Even (Fintype.card A)) :
    Nat.card {x : A → Bool // x ∘ e = x} ≤ 2 ^ (Fintype.card A / 2) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid e)
  let q : A → Q := Quotient.mk _
  let r : Q → A := Quotient.out
  let : Fintype Q := Fintype.ofFinite Q
  have hr (s : Q) : q (r s) = s := Quotient.out_eq s
  have hr' (s : Q) : q (e (r s)) = s := by
    refine (Quotient.sound (s := Equiv.Perm.SameCycle.setoid e) ?_).trans (hr s)
    exact Equiv.Perm.SameCycle.rfl.apply_left
  let S : Finset Q := univ.filter fun s => e (r s) = r s
  have hone : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    have hh : r s = r t := hfix _ _ (mem_filter.mp hs).2 (mem_filter.mp ht).2
    exact (hr s).symm.trans ((congrArg q hh).trans (hr t))
  have hbound (s : Q) :
      (if s ∈ S then 1 else 2) ≤ (univ.filter fun a => q a = s).card := by
    by_cases hs : s ∈ S
    · rw [ite_eq_left hs]
      exact Finset.card_pos.mpr ⟨r s, mem_filter.mpr ⟨mem_univ _, hr s⟩⟩
    · rw [ite_eq_right hs]
      apply Finset.one_lt_card.mpr
      refine ⟨e (r s), mem_filter.mpr ⟨mem_univ _, hr' s⟩,
        r s, mem_filter.mpr ⟨mem_univ _, hr s⟩, ?_⟩
      exact fun h => hs (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hsum := Finset.sum_le_sum (s := (univ : Finset Q)) fun s _ => hbound s
  rw [Finset.sum_card_fiberwise_eq_card_filter] at hsum
  simp at hsum
  have hlt : 2 * Fintype.card Q ≤ Fintype.card A + 1 := by
    have hsplit :
        (∑ s : Q, if s ∈ S then (1 : ℕ) else 2) =
          S.card + 2 * (Fintype.card Q - S.card) := by
      have heq (s : Q) : (if s ∈ S then (1 : ℕ) else 2) =
          (if s ∈ S then 1 else 0) + (if s ∉ S then 2 else 0) := by
        by_cases h : s ∈ S <;> simp [h]
      have hs : (univ.filter fun s : Q => s ∈ S) = S := by ext; simp
      have hs' : (univ.filter fun s : Q => s ∉ S) = univ \ S := by ext; simp
      simp only [heq, Finset.sum_add_distrib]
      rw [← Finset.sum_filter, ← Finset.sum_filter, hs, hs']
      simp [Finset.card_sdiff_of_subset, Nat.mul_comm]
    rw [hsplit] at hsum
    have := Finset.card_le_univ S
    omega
  have hq : Fintype.card Q ≤ Fintype.card A / 2 := by
    obtain ⟨k, hk⟩ := heven
    omega
  have fixed_pow (x : A → Bool) (hx : x ∘ e = x) (n : ℕ) (a : A) :
      x ((e ^ n) a) = x a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (congrFun hx ((e ^ n) a)).trans ih
  let embed (x : {x : A → Bool // x ∘ e = x}) : Q → Bool := fun s => x.val (r s)
  have hinj : Function.Injective embed := by
    intro x y h
    apply Subtype.ext
    funext a
    have hcycle : e.SameCycle (r (q a)) a := Quotient.exact (hr (q a))
    obtain ⟨n, hn⟩ := hcycle.exists_nat_pow_eq
    have hx := fixed_pow x.val x.property n (r (q a))
    have hy := fixed_pow y.val y.property n (r (q a))
    rw [hn] at hx hy
    exact hx.trans ((congrFun h (q a)).trans hy.symm)
  have hh := Nat.card_le_card_of_injective embed hinj
  rw [Nat.card_eq_fintype_card (α := Q → Bool), Fintype.card_fun, Fintype.card_bool] at hh
  exact hh.trans (Nat.pow_le_pow_right (by decide) hq)

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Finset Polynomial

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

theorem coeff_subset_product {A : Type*} [DecidableEq A] {R : Type*} [CommSemiring R]
    (S : Finset A) (f : A → R) (w : ℕ) :
    (∏ a ∈ S, (1 + C (f a) * X : R[X])).coeff w =
      ∑ t ∈ S.powersetCard w, ∏ a ∈ t, f a := by
  have h (t : Finset A) :
      (∏ a ∈ t, C (f a) * X : R[X]) = C (∏ a ∈ t, f a) * X ^ t.card := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
  simp only [add_comm (1 : R[X]), Finset.prod_add, Finset.prod_const_one, mul_one]
  rw [finsetSum_coeff]
  simp_rw [h, coeff_C_mul_X_pow, ← Finset.sum_filter]
  congr 1
  ext t
  simp only [mem_filter, mem_powerset, mem_powersetCard]
  exact and_congr_right fun _ => eq_comm

theorem character_count_indicator {F : Type*} [Fintype F] [DecidableEq F] [Field F]
    (χ : F → ℤ) (hχ : ∀ x y, χ (x + y) = χ x * χ y)
    (h₀ : χ 0 = 1) (hcancel : ∑ x, χ x = 0) (S : Finset F) (w : ℕ) :
    (∑ b : F, (∏ a ∈ S, (1 + C (χ (b * a)) * X : ℤ[X])).coeff w) =
      (Fintype.card F : ℤ) *
        ((S.powersetCard w).filter fun t => ∑ a ∈ t, a = 0).card := by
  simp_rw [coeff_subset_product]
  rw [Finset.sum_comm]
  have hprod (b : F) (t : Finset F) :
      (∏ a ∈ t, χ (b * a)) = χ (b * ∑ a ∈ t, a) := by
    induction t using Finset.induction_on with
    | empty => simp [h₀]
    | insert a t ha ih => simp [ha, ih, mul_add, hχ]
  have hsum (t : Finset F) :
      (∑ b : F, ∏ a ∈ t, χ (b * a)) =
        if ∑ a ∈ t, a = 0 then (Fintype.card F : ℤ) else 0 := by
    simp_rw [hprod]
    split
    · rename_i ht
      simp [ht, h₀]
    · rename_i ht
      let s := ∑ a ∈ t, a
      let e := Equiv.mulRight₀ s ht
      exact (Equiv.sum_comp e χ).trans hcancel
  simp_rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem balanced_sign_product {A : Type*} [Fintype A] (χ : A → ℤ) (m : ℕ)
    (hsign : ∀ a, χ a = 1 ∨ χ a = -1)
    (hpos : (univ.filter fun a => χ a = 1).card = m)
    (hneg : (univ.filter fun a => χ a ≠ 1).card = m) :
    (∏ a, (1 + C (χ a) * X : ℤ[X])) = (1 - X ^ 2) ^ m := by
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun a => χ a = 1)]
  have hp : (∏ a ∈ univ.filter (fun a => χ a = 1), (1 + C (χ a) * X : ℤ[X])) =
      (1 + X) ^ m := by
    rw [← hpos, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro a ha
    simp [(Finset.mem_filter.mp ha).2]
  have hn : (∏ a ∈ univ.filter (fun a => χ a ≠ 1), (1 + C (χ a) * X : ℤ[X])) =
      (1 - X) ^ m := by
    rw [← hneg, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro a ha
    have hh := (hsign a).resolve_left (Finset.mem_filter.mp ha).2
    simp [hh, sub_eq_add_neg]
  rw [hp, hn, ← mul_pow]
  congr 1
  ring

theorem coeff_one_sub_X_sq_pow (m k : ℕ) :
    ((1 - X ^ 2 : ℤ[X]) ^ m).coeff (2 * k) = (-1 : ℤ) ^ k * m.choose k := by
  have h1 : (1 - X ^ 2 : ℤ[X]) ^ m = expand ℤ 2 ((1 - X) ^ m) := by
    simp [expand_X]
  have h2 : ((1 - X : ℤ[X]) ^ m).coeff k = (-1 : ℤ) ^ k * m.choose k := by
    have h : (1 - X : ℤ[X]) ^ m =
        ∏ _ : Fin m, (1 + C (-1 : ℤ) * X : ℤ[X]) := by
      simp [sub_eq_add_neg]
    rw [h, coeff_subset_product]
    simp only [Finset.prod_const]
    have ht : ∀ t ∈ (univ : Finset (Fin m)).powersetCard k, t.card = k :=
      fun _ ht => (Finset.mem_powersetCard.mp ht).2
    rw [Finset.sum_congr rfl (fun t ht' => by rw [ht t ht'])]
    simp [Finset.card_powersetCard, mul_comm]
  rw [h1, coeff_expand_mul' (by decide), h2]

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum
