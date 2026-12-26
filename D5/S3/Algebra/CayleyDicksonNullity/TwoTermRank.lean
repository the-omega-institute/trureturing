/- GID: D5/S3/Algebra/CayleyDicksonNullity/TwoTermRank
   generality: G
   mirror-B: D5/B/S3/Algebra/CayleyDicksonNullity/TwoTermRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact nullity of multiplication by a combination of two basis vectors. -/

/-
admission_basis: escape-witness
IsMulBy: definition; consumer: `finrank_ker_two_term`.
finrank_ker_two_term: content.  escape_witness: the kernel equations couple the coordinates `k` and
  `k xor a xor b`, and a block is degenerate exactly when
  `α^2 n(e a) = ± β^2 n(e b)` with the sign given by the comparison of `PlaneSigns`.
finrank_ker_standard: specialization to the parameters `-1`; consumers: the zero-divisor and matrix
  modules of this directory.
Frozen neighbours: `D5.S3.Algebra.CayleyDicksonLeftRank` treats the pairs from opposite halves at
  the levels three and four with rational coefficients.  `D5.S3.Algebra.CayleyDicksonCrossHalfRank`
  reduces the pairs from opposite halves at every level to a count of nonzero determinants and does
  not evaluate that count.
-/

import D5.S3.Algebra.CayleyDicksonNullity.DoublingOrder
import D5.S3.Algebra.CayleyDicksonNullity.InvolutionBlocks
import D5.S3.Algebra.CayleyDicksonNullity.PlaneSigns

/-!
# Nullity of multiplication by a two-term element

Let `F` have characteristic different from two and let all parameters be nonzero.  For distinct
basis indices `a, b` and scalars `α, β`, not both zero, the module computes the nullity of left and
right multiplication by `α • e a + β • e b`, for both orders of factors in the doubling.
-/

set_option autoImplicit false

namespace D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank

open CayleyDicksonRank (sign)
open PairNullity DoublingAlgebra DoublingOrder PlaneSigns InvolutionBlocks

variable {F : Type*} [Field F] {g : ℕ → F}

/-! ### Scalars -/

private def common (g : ℕ → F) (n a b : ℕ) : F :=
  ∏ t ∈ Finset.range n, if a.testBit t && b.testBit t then - g t else 1

private theorem common_ne {n a b : ℕ} (hg : ∀ t < n, g t ≠ 0) : common g n a b ≠ 0 := by
  unfold common
  rw [Finset.prod_ne_zero_iff]
  intro t ht
  have := hg t (Finset.mem_range.1 ht)
  split_ifs <;> simp [this]

private theorem nrm_ne {n a : ℕ} (hg : ∀ t < n, g t ≠ 0) : nrm g n a ≠ 0 := by
  unfold nrm
  rw [Finset.prod_ne_zero_iff]
  intro t ht
  have := hg t (Finset.mem_range.1 ht)
  split_ifs <;> simp [this]

private theorem common_nrm (n a b k : ℕ) :
    common g n a k * common g n a (k ^^^ (a ^^^ b)) * nrm g n b =
      common g n b k * common g n b (k ^^^ (a ^^^ b)) * nrm g n a := by
  unfold common nrm
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit t <;> cases b.testBit t <;> cases k.testBit t <;> simp

private theorem coeff_ne {n a b : ℕ} (hg : ∀ t < n, g t ≠ 0) : coeff g n a b ≠ 0 := by
  refine mul_ne_zero ?_ (common_ne hg)
  rcases sign_cases n a b with h | h <;> simp [h]

/-- The determinant of a block vanishes exactly when the scaled norms agree up to the sign given by
the comparison of the four structure signs. -/
private theorem block_iff {n a b k : ℕ} (hg : ∀ t < n, g t ≠ 0) (α β : F) :
    α * coeff g n a k * (α * coeff g n a (k ^^^ (a ^^^ b))) =
        β * coeff g n b (k ^^^ (a ^^^ b)) * (β * coeff g n b k) ↔
      if Agree n a b k then α ^ 2 * nrm g n a = β ^ 2 * nrm g n b
      else α ^ 2 * nrm g n a = -(β ^ 2 * nrm g n b) := by
  have h := common_nrm (g := g) n a b k
  have hu := nrm_ne (a := a) hg
  have hv := nrm_ne (a := b) hg
  have hq := mul_ne_zero (common_ne (a := b) (b := k) hg)
    (common_ne (a := b) (b := k ^^^ (a ^^^ b)) hg)
  change α * (_ * common g n a k) * (α * (_ * common g n a (k ^^^ (a ^^^ b)))) =
    β * (_ * common g n b (k ^^^ (a ^^^ b))) * (β * (_ * common g n b k)) ↔ _
  generalize nrm g n a = u at *
  generalize nrm g n b = v at *
  generalize common g n a k = p at *
  generalize common g n a (k ^^^ (a ^^^ b)) = p' at *
  generalize common g n b k = q at *
  generalize common g n b (k ^^^ (a ^^^ b)) = q' at *
  have plus : α ^ 2 * (p * p') = β ^ 2 * (q * q') ↔ α ^ 2 * u = β ^ 2 * v := by
    constructor
    · intro H
      apply mul_left_cancel₀ hq
      linear_combination v * H - α ^ 2 * h
    · intro H
      apply mul_left_cancel₀ hv
      linear_combination α ^ 2 * h + q * q' * H
  have minus : α ^ 2 * (p * p') = -(β ^ 2 * (q * q')) ↔ α ^ 2 * u = -(β ^ 2 * v) := by
    constructor
    · intro H
      apply mul_left_cancel₀ hq
      linear_combination v * H - α ^ 2 * h
    · intro H
      apply mul_left_cancel₀ hv
      linear_combination α ^ 2 * h + q * q' * H
  rcases sign_cases n a k with h1 | h1 <;> rcases sign_cases n a (k ^^^ (a ^^^ b)) with h2 | h2 <;>
    rcases sign_cases n b k with h3 | h3 <;> rcases sign_cases n b (k ^^^ (a ^^^ b)) with
        h4 | h4 <;>
    simp only [Agree, h1, h2, h3, h4] <;> norm_num <;> first
      | (rw [← plus]; constructor <;> intro H <;> linear_combination H)
      | (rw [← minus]; constructor <;> intro H <;> linear_combination H)
      | (rw [← minus]; constructor <;> intro H <;> linear_combination -H)

/-! ### The kernel of a left multiplication -/

private theorem mem_ker_iff {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (α β : F) (x : CD g n) :
    (α • e g n a + β • e g n b) * x = 0 ↔ ∀ k : Fin (2 ^ n),
      α * coeff g n a k * (basis g n).equivFun x k +
        β * coeff g n b (partner ⟨a, ha⟩ ⟨b, hb⟩ k) * (basis g n).equivFun x
            (partner ⟨a, ha⟩ ⟨b, hb⟩ k) = 0 := by
  have hc := (basis_products (g := g) n).2.2
  have key : ∀ k : Fin (2 ^ n), (basis g n).repr ((α • e g n a + β • e g n b) * x)
      ⟨a ^^^ k, Nat.xor_lt_two_pow ha k.2⟩ =
      α * coeff g n a k * (basis g n).equivFun x k +
        β * coeff g n b (partner ⟨a, ha⟩ ⟨b, hb⟩ k) *
          (basis g n).equivFun x (partner ⟨a, ha⟩ ⟨b, hb⟩ k) := by
    intro k
    have e1 : a ^^^ (a ^^^ k.val) = k.val := Nat.xor_xor_cancel_left ..
    have e2 : b ^^^ (a ^^^ k.val) = k.val ^^^ (a ^^^ b) := by
      rw [Nat.xor_comm a k, Nat.xor_comm b, Nat.xor_assoc]
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, hc ⟨a, ha⟩, hc ⟨b, hb⟩]
    simp only [e1, e2, smul_eq_mul, Module.Basis.equivFun_apply, partner]
    ring
  constructor
  · intro h k
    rw [← key k, h, map_zero, Finsupp.zero_apply]
  · intro h
    rw [← (basis g n).repr.map_eq_zero_iff]
    ext r
    have := key ⟨a ^^^ r, Nat.xor_lt_two_pow ha r.2⟩
    rw [h] at this
    simp only [Nat.xor_xor_cancel_left] at this
    rw [Finsupp.zero_apply]
    exact this

/-- The three alternatives for the nullity `d` of multiplication by `α • e a + β • e b`. -/
private def Verdict (g : ℕ → F) (n a b : ℕ) (α β : F) (d : ℕ) : Prop :=
  (α ^ 2 * nrm g n a = β ^ 2 * nrm g n b → d = nu n a b) ∧
  (α ^ 2 * nrm g n a = -(β ^ 2 * nrm g n b) → d + nu n a b = 2 ^ (n - 1)) ∧
  (α ^ 2 * nrm g n a ≠ β ^ 2 * nrm g n b → α ^ 2 * nrm g n a ≠ -(β ^ 2 * nrm g n b) → d = 0)

private theorem verdict_left {n a b : ℕ} (hg : ∀ t < n, g t ≠ 0) (h2 : (2 : F) ≠ 0)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b) {α β : F} (hα : α ≠ 0) :
    Verdict g n a b α β (Module.finrank F
      (LinearMap.ker (LinearMap.mulLeft F (α • e g n a + β • e g n b)))) := by
  classical
  obtain ⟨hinv, hne⟩ := partner_involution (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    fun h => hab (congrArg Fin.val h)
  have h := two_mul_finrank_eq_card (basis g n).equivFun (partner ⟨a, ha⟩ ⟨b, hb⟩) hinv hne
    (fun k => α * coeff g n a k) (fun k => β * coeff g n b (partner ⟨a, ha⟩ ⟨b, hb⟩ k))
    (LinearMap.ker (LinearMap.mulLeft F (α • e g n a + β • e g n b)))
    (fun x => by rw [LinearMap.mem_ker, LinearMap.mulLeft_apply, mem_ker_iff ha hb])
  have hA : ∀ k, α * coeff g n a k ≠ 0 := fun k => mul_ne_zero hα (coeff_ne hg)
  simp only [hinv, hA, false_and, Finset.filter_false, Finset.card_empty, Nat.add_zero] at h
  have h' : 2 * Module.finrank F
      (LinearMap.ker (LinearMap.mulLeft F (α • e g n a + β • e g n b))) =
      ((Finset.range (2 ^ n)).filter fun k => if Agree n a b k then
        α ^ 2 * nrm g n a = β ^ 2 * nrm g n b
        else α ^ 2 * nrm g n a = -(β ^ 2 * nrm g n b)).card := by
    rw [h, Finset.card_filter, Finset.card_filter, Finset.sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact propext (block_iff hg α β)
  have hc : ((Finset.range (2 ^ n)).filter (Agree n a b)).card = 2 * nu n a b :=
    card_sign_agreement ha hb hab
  have hu : α ^ 2 * nrm g n a ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα) (nrm_ne hg)
  have hneg : ∀ w : F, w ≠ 0 → w ≠ -w := fun w hw h => by
    have : 2 * w = 0 := by linear_combination h
    exact (mul_ne_zero h2 hw) this
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h3 => ?_⟩
  · have hv : β ^ 2 * nrm g n b ≠ 0 := h1 ▸ hu
    have h3 : ¬ α ^ 2 * nrm g n a = -(β ^ 2 * nrm g n b) := by rw [h1]; exact hneg _ hv
    rw [Finset.filter_congr (q := Agree n a b) fun k _ => by
      by_cases h4 : Agree n a b k <;> simp only [h4, ↓reduceIte]
      · exact iff_of_true h1 trivial
      · exact iff_of_false h3 id, hc] at h'
    omega
  · have hv : β ^ 2 * nrm g n b ≠ 0 := fun h => hu (by rw [h1, h, neg_zero])
    have h3 : ¬ α ^ 2 * nrm g n a = β ^ 2 * nrm g n b := by rw [h1]; exact (hneg _ hv).symm
    rw [Finset.filter_congr (q := fun k => ¬ Agree n a b k) fun k _ => by
      by_cases h4 : Agree n a b k <;>
        simp only [h4, ↓reduceIte, not_true_eq_false, not_false_eq_true]
      · exact iff_of_false h3 id
      · exact iff_of_true h1 trivial] at h'
    have h4 := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ n)) (Agree n a b)
    rw [Finset.card_range] at h4
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
      rcases n with _ | m
      · simp at ha hb; omega
      · exact ⟨m, rfl⟩
    rw [Nat.add_sub_cancel]
    have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  · rw [Finset.filter_eq_empty_iff.2 fun k _ => by
      by_cases h4 : Agree n a b k <;> simp only [h4, h1, h3, ↓reduceIte, not_false_eq_true],
      Finset.card_empty] at h'
    omega

/-! ### Right multiplication and the other doubling -/

/-- `L` is one of the four multiplications by `v`: left or right multiplication in `CD g n`, or left
or right multiplication for the other order of factors in the doubling. -/
def IsMulBy {n : ℕ} (v : CD g n) (L : CD g n →ₗ[F] CD g n) : Prop :=
  L = LinearMap.mulLeft F v ∨ L = LinearMap.mulRight F v ∨ L = altMul g n v ∨
    L = (altMul g n).flip v

private theorem finrank_ker_transport {V : Type*} [AddCommGroup V] [Module F V]
    (E : V ≃ₗ[F] V) (L L' : V →ₗ[F] V) (h : ∀ x, E (L x) = L' (E x)) :
    Module.finrank F (LinearMap.ker L') = Module.finrank F (LinearMap.ker L) := by
  have : LinearMap.ker L' = (LinearMap.ker L).map E.toLinearMap := by
    ext y
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
      ← E.map_eq_zero_iff (x := L (E.symm y)), h, E.apply_symm_apply]
  rw [this, LinearEquiv.finrank_map_eq]

private theorem verdict_right {n a b : ℕ} (hg : ∀ t < n, g t ≠ 0) (h2 : (2 : F) ≠ 0)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b) {α β : F} (hα : α ≠ 0) :
    Verdict g n a b α β (Module.finrank F
      (LinearMap.ker (LinearMap.mulRight F (α • e g n a + β • e g n b)))) := by
  let c : ℕ → F := fun a => if a = 0 then 1 else -1
  have hc : ∀ a, c a ^ 2 = 1 := fun a => by simp only [c]; split_ifs <;> norm_num
  have hc0 : ∀ a, c a ≠ 0 := fun a h => by have := hc a; rw [h] at this; norm_num at this
  let S : CD g n ≃ₗ[F] CD g n := LinearEquiv.ofInvolutive (conj g n) (star_star (R := CD g n))
  have hS : ∀ x, S x = star x := fun _ => rfl
  have hstar : star (α • e g n a + β • e g n b) = (α * c a) • e g n a + (β * c b) • e g n b := by
    rw [← hS, map_add, map_smul, map_smul, hS, hS, (star_basis ha).1, (star_basis hb).1, smul_smul,
      smul_smul]
  have h := verdict_left (β := β * c b) hg h2 ha hb hab (mul_ne_zero hα (hc0 a))
  rw [finrank_ker_transport S (LinearMap.mulRight F (α • e g n a + β • e g n b)) _ fun x => by
    rw [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hS, hS, star_mul, hstar]] at h
  simpa only [Verdict, mul_pow, hc, mul_one] using h

private theorem verdict_all {n a b : ℕ} (hg : ∀ t < n, g t ≠ 0) (h2 : (2 : F) ≠ 0)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b) {α β : F} (hα : α ≠ 0)
    {L : CD g n →ₗ[F] CD g n} (hL : IsMulBy (α • e g n a + β • e g n b) L) :
    Verdict g n a b α β (Module.finrank F (LinearMap.ker L)) := by
  obtain ⟨Φ, hmul, -, -, he⟩ := exists_doubling_equiv g n
  have hsign : ∀ a < 2 ^ n, ∃ s : F, s ^ 2 = 1 ∧ Φ (e g n a) = s • e g n a := fun a ha => by
    rcases he a ha with h | h
    · exact ⟨1, by norm_num, by rw [h, one_smul]⟩
    · exact ⟨-1, by norm_num, by rw [h, neg_one_smul]⟩
  obtain ⟨s, hs, hsa⟩ := hsign a ha
  obtain ⟨t, ht, htb⟩ := hsign b hb
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hΦ : Φ ((α * s) • e g n a + (β * t) • e g n b) = α • e g n a + β • e g n b := by
    rw [map_add, map_smul, map_smul, hsa, htb, smul_smul, smul_smul, mul_assoc,
        mul_assoc, ← pow_two,
      ← pow_two, hs, ht, mul_one, mul_one]
  rcases hL with rfl | rfl | rfl | rfl
  · exact verdict_left hg h2 ha hb hab hα
  · exact verdict_right hg h2 ha hb hab hα
  · have h := verdict_left (β := β * t) hg h2 ha hb hab (mul_ne_zero hα hs0)
    rw [← finrank_ker_transport Φ _ (altMul g n (α • e g n a + β • e g n b)) fun x => by
      rw [LinearMap.mulLeft_apply, hmul, hΦ]] at h
    simpa only [Verdict, mul_pow, hs, ht, mul_one] using h
  · have h := verdict_right (β := β * t) hg h2 ha hb hab (mul_ne_zero hα hs0)
    rw [← finrank_ker_transport Φ _ ((altMul g n).flip (α • e g n a + β • e g n b)) fun x => by
      rw [LinearMap.mulRight_apply, hmul, hΦ, LinearMap.flip_apply]] at h
    simpa only [Verdict, mul_pow, hs, ht, mul_one] using h

/-! ### The theorems -/

/-- Let the characteristic of `F` differ from two, let the parameters `g 0, …, g (n-1)` be nonzero,
let `a ≠ b` be indices below `2^n` and let `α, β` be scalars, not both zero.  Let `L` be left or
right multiplication by `α • e a + β • e b` in `CD g n`, or left or right multiplication by the same
vector for the other order of factors in the doubling.  Write `N a = nrm g n a` for the norm of `e
a`.  The nullity of `L` is `nu n a b` if `α^2 N a = β^2 N b`.  It is `2^(n-1) - nu n a b` if
`α^2 N a = -β^2 N b`.  In all other cases `L` is invertible. -/
theorem finrank_ker_two_term {n a b : ℕ} (hg : ∀ t < n, g t ≠ 0) (h2 : (2 : F) ≠ 0)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hab : a ≠ b) {α β : F} (hαβ : α ≠ 0 ∨ β ≠ 0)
    {L : CD g n →ₗ[F] CD g n} (hL : IsMulBy (α • e g n a + β • e g n b) L) :
    (α ^ 2 * nrm g n a = β ^ 2 * nrm g n b →
      Module.finrank F (LinearMap.ker L) = nu n a b) ∧
    (α ^ 2 * nrm g n a = -(β ^ 2 * nrm g n b) →
      Module.finrank F (LinearMap.ker L) + nu n a b = 2 ^ (n - 1)) ∧
    (α ^ 2 * nrm g n a ≠ β ^ 2 * nrm g n b → α ^ 2 * nrm g n a ≠ -(β ^ 2 * nrm g n b) →
      Module.finrank F (LinearMap.ker L) = 0) := by
  rcases hαβ with hα | hβ
  · exact verdict_all hg h2 ha hb hab hα hL
  · rw [add_comm (α • e g n a)] at hL
    have h := verdict_all hg h2 hb ha hab.symm hβ hL
    rw [Verdict, nu_symm n b a] at h
    exact ⟨fun e => h.1 e.symm, fun e => h.2.1 (by rw [e, neg_neg]),
      fun e1 e2 => h.2.2 (Ne.symm e1) fun e => e2 (by rw [e, neg_neg])⟩

/-- In the standard algebra with `2^n` basis vectors, left and right multiplication by `e a + e b`
and by `e a - e b` have nullity `nu n a b`. -/
theorem finrank_ker_standard {n a b : ℕ} (h2 : (2 : F) ≠ 0) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (hab : a ≠ b) {s : F} (hs : s = 1 ∨ s = -1) :
    Module.finrank F
      (LinearMap.ker (LinearMap.mulLeft F (e (std F) n a + s • e (std F) n b))) = nu n a b ∧
    Module.finrank F
      (LinearMap.ker (LinearMap.mulRight F (e (std F) n a + s • e (std F) n b))) = nu n a b := by
  have hg : ∀ t < n, std F t ≠ 0 := fun _ _ => by simp [std]
  have hN : ∀ a, nrm (std F) n a = 1 := fun a => by simp [nrm, std]
  have hs2 : (1:F) ^ 2 * nrm (std F) n a = s ^ 2 * nrm (std F) n b := by
    rw [hN, hN]; rcases hs with rfl | rfl <;> norm_num
  have h1 := (finrank_ker_two_term (β := s) hg h2 ha hb hab (.inl one_ne_zero) (.inl rfl)).1 hs2
  have h3 := (finrank_ker_two_term (β := s) hg h2 ha hb hab (.inl one_ne_zero)
    (.inr (.inl rfl))).1 hs2
  rw [one_smul] at h1 h3
  exact ⟨h1, h3⟩

end D5.S3.Algebra.CayleyDicksonNullity.TwoTermRank
