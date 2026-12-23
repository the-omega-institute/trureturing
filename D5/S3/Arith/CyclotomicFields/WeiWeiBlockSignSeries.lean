/- GID: D5/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/WeiWeiBlockSignSeries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Order and polynomial evaluation of the block-sign residue weights. -/

import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.Analysis.Calculus.Deriv.Polynomial

section

namespace WeiWeiBlockSignFinite

open scoped BigOperators

/-- The odd classes modulo `4 * M`, detected on their canonical representatives. -/
abbrev OddResidue (M : ℕ) := {a : ZMod (4 * M) // Odd a.val}

/-- Whether the canonical representative lies in the positive block. -/
def lowerHalf {M : ℕ} (a : OddResidue M) : Prop := a.val.val < 2 * M

instance lowerHalfDecidable {M : ℕ} (a : OddResidue M) : Decidable (lowerHalf a) :=
  inferInstanceAs (Decidable (a.val.val < 2 * M))

/-- The real block sign on the odd residues. -/
noncomputable def blockSign {M : ℕ} (a : OddResidue M) : ℝ :=
  if lowerHalf a then 1 else -1

variable {M : ℕ}

/-- A permutation lowers the sum strictly exactly when it changes the sign block.
The weight order compares the canonical representatives in `[0, 4 * M)`. -/
theorem relabel_sum_comparison [NeZero M] (W : OddResidue M → ℝ)
    (hW : ∀ ⦃a b : OddResidue M⦄, a.val.val < b.val.val → W b < W a)
    (σ : Equiv.Perm (OddResidue M)) :
    ((∑ a, blockSign (σ a) * W a) = (∑ a, blockSign a * W a) ↔
      ∀ a, lowerHalf (σ a) ↔ lowerHalf a) ∧
    ((∑ a, blockSign (σ a) * W a) < (∑ a, blockSign a * W a) ↔
      ∃ a, ¬(lowerHalf (σ a) ↔ lowerHalf a)) := by
  classical
  have hmono : Monovary (blockSign (M := M)) W := by
    intro a b hab
    by_cases ha : lowerHalf a <;> by_cases hb : lowerHalf b <;>
      simp [blockSign, ha, hb]
    have hlt : a.val.val < b.val.val := lt_of_lt_of_le ha (Nat.le_of_not_gt hb)
    exact (not_lt_of_ge (hW hlt).le hab).elim
  have hcriterion : Monovary (blockSign ∘ σ) W ↔ ∀ a, lowerHalf (σ a) ↔ lowerHalf a := by
    refine ⟨?_, ?_⟩
    · intro hσ
      let A : Finset (OddResidue M) := Finset.univ.filter lowerHalf
      let B := A.map σ.symm.toEmbedding
      have hA (a : OddResidue M) : a ∈ A ↔ lowerHalf a := by simp [A]
      have hB (a : OddResidue M) : a ∈ B ↔ lowerHalf (σ a) := by
        rw [Finset.mem_map_equiv, Equiv.symm_symm, hA]
      have hcard : A.card = B.card := (Finset.card_map _).symm
      have hAB : A = B := by
        by_contra hne
        have hd : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr
          (fun hs => hne (Finset.eq_of_subset_of_card_le hs hcard.ge))
        have hcardDiff : (A \ B).card = (B \ A).card :=
          Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
        have hd' : (B \ A).Nonempty :=
          Finset.card_pos.mp (hcardDiff ▸ Finset.card_pos.mpr hd)
        obtain ⟨a, ha⟩ := hd
        obtain ⟨b, hb⟩ := hd'
        rw [Finset.mem_sdiff, hA, hB] at ha
        rw [Finset.mem_sdiff, hB, hA] at hb
        have hlt : a.val.val < b.val.val := lt_of_lt_of_le ha.1 (Nat.le_of_not_gt hb.2)
        have hbad : (1 : ℝ) ≤ -1 := by
          simpa [Function.comp_def, blockSign, ha.2, hb.1] using hσ (hW hlt)
        norm_num at hbad
      intro a
      rw [← hB, ← hA, hAB]
    · intro h a b hab
      simpa [Function.comp_def, blockSign, h] using hmono hab
  refine ⟨(hmono.sum_comp_perm_mul_eq_sum_mul_iff (σ := σ)).trans hcriterion, ?_⟩
  rw [hmono.sum_comp_perm_mul_lt_sum_mul_iff (σ := σ), hcriterion, not_forall]

private theorem unit_val_odd (v : (ZMod (4 * M))ˣ) :
    Odd (v : ZMod (4 * M)).val :=
  ((ZMod.val_coe_unit_coprime v).coprime_dvd_right (by omega : 2 ∣ 4 * M)).odd_of_right

private theorem odd_val_unit_mul (v : (ZMod (4 * M))ˣ) (a : ZMod (4 * M)) :
    Odd ((v : ZMod (4 * M)) * a).val ↔ Odd a.val := by
  have hmod : 2 ∣ 4 * M := by omega
  simp only [Nat.odd_iff, ZMod.val_mul, Nat.mod_mod_of_dvd _ hmod, Nat.mul_mod,
    Nat.odd_iff.mp (unit_val_odd v), one_mul, Nat.mod_mod]

/-- Multiplication by a unit permutes all odd classes, including nonunits. -/
def unitPerm (v : (ZMod (4 * M))ˣ) : Equiv.Perm (OddResidue M) :=
  (v.mulLeft).subtypePerm (odd_val_unit_mul v)

private theorem half_mul_odd [NeZero M] (a : ZMod (4 * M)) (ha : Odd a.val) :
    (↑(2 * M : ℕ) : ZMod (4 * M)) * a = ↑(2 * M : ℕ) := by
  obtain ⟨k, hk⟩ := ha
  have htwo : (↑(2 * M : ℕ) : ZMod (4 * M)) * 2 = 0 := by
    calc
      (↑(2 * M : ℕ) : ZMod (4 * M)) * 2 =
          (↑((2 * M) * 2 : ℕ) : ZMod (4 * M)) := by push_cast; rfl
      _ = 0 := by rw [show (2 * M) * 2 = 4 * M by omega, ZMod.natCast_self]
  conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val a, hk]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at htwo ⊢
  rw [mul_add, ← mul_assoc, htwo, zero_mul, zero_add, mul_one]

private theorem lower_of_preserves_small (v : ℕ) (hv : Odd v) (hvle : v ≤ M)
    (h : ∀ a : ℕ, Odd a → a < 2 * M → (v * a) % (4 * M) < 2 * M) :
    v = 1 := by
  by_contra hv1
  have hvodd := Nat.odd_iff.mp hv
  have hv3 : 3 ≤ v := by omega
  -- The first odd integer strictly above the quotient.
  let q := (2 * M) / v
  let a := 2 * ((q + 1) / 2) + 1
  have hqa : q + 1 ≤ a := by dsimp [a]; omega
  have haq : a ≤ q + 2 := by dsimp [a]; omega
  have ha : Odd a := ⟨(q + 1) / 2, rfl⟩
  have hqv : v * q ≤ 2 * M := by
    simpa [q, Nat.mul_comm] using Nat.div_mul_le_self (2 * M) v
  have hlow : 2 * M < v * a := calc
    2 * M < v * (q + 1) := by
      simpa [q, Nat.mul_comm] using Nat.lt_mul_div_succ (2 * M) (by omega : 0 < v)
    _ ≤ v * a := Nat.mul_le_mul_left v hqa
  have hupp : v * a ≤ 4 * M := calc
    v * a ≤ v * (q + 2) := Nat.mul_le_mul_left v haq
    _ = v * q + 2 * v := by rw [Nat.mul_add, Nat.mul_comm v 2]
    _ ≤ 4 * M := by omega
  have hproduct : v * a < 4 * M := by
    have := Nat.odd_iff.mp (hv.mul ha)
    omega
  have halow : a < 2 * M := by
    have := Nat.mul_le_mul_right a (show 2 ≤ v by omega)
    omega
  rw [← Nat.mod_eq_of_lt hproduct] at hlow
  exact (not_lt_of_ge hlow.le) (h a ha halow)

private theorem reflection_mul [NeZero M] (a : ZMod (4 * M)) (ha : Odd a.val) :
    ((↑(2 * M : ℕ) : ZMod (4 * M)) - 1) * a = ↑(2 * M : ℕ) - a := by
  rw [sub_mul, half_mul_odd a ha, one_mul]

private def reflectionUnit [NeZero M] : (ZMod (4 * M))ˣ := by
  have hM := NeZero.pos M
  let r : ZMod (4 * M) := ↑(2 * M : ℕ) - 1
  have hrNat : r = ↑(2 * M - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_one]
  have hval : r.val = 2 * M - 1 := by
    rw [hrNat, ZMod.val_natCast_of_lt (by omega)]
  have hr : r * r = 1 := by
    have hodd : Odd r.val := Nat.odd_iff.mpr (by rw [hval]; omega)
    change ((↑(2 * M : ℕ) : ZMod (4 * M)) - 1) * r = 1
    rw [reflection_mul r hodd]
    change (↑(2 * M : ℕ) : ZMod (4 * M)) - (↑(2 * M : ℕ) - 1) = 1
    ring
  exact ⟨r, r, hr, hr⟩

/-- The only unit multipliers that carry the lower half into itself have
canonical representatives `1` and `2 * M - 1`. -/
theorem lowerHalf_stabilizer [NeZero M] (v : (ZMod (4 * M))ˣ) :
    (∀ a : OddResidue M, lowerHalf a → lowerHalf (unitPerm v a)) ↔
    (v : ZMod (4 * M)).val = 1 ∨ (v : ZMod (4 * M)).val = 2 * M - 1 := by
  have hM := NeZero.pos M
  have hvalHalf : (↑(2 * M : ℕ) : ZMod (4 * M)).val = 2 * M :=
    ZMod.val_natCast_of_lt (by omega)
  have hreflection (a : ZMod (4 * M)) (hodd : Odd a.val) (ha : a.val ≤ 2 * M) :
      ((reflectionUnit : (ZMod (4 * M))ˣ) * a).val = 2 * M - a.val := by
    change (((↑(2 * M : ℕ) : ZMod (4 * M)) - 1) * a).val = _
    have hle : a.val ≤ (↑(2 * M : ℕ) : ZMod (4 * M)).val := by rwa [hvalHalf]
    rw [reflection_mul a hodd, ZMod.val_sub hle, hvalHalf]
  have hreflectionMaps (a : OddResidue M) (ha : lowerHalf a) :
      lowerHalf (unitPerm reflectionUnit a) := by
    have ha' : a.val.val < 2 * M := ha
    change ((reflectionUnit : (ZMod (4 * M))ˣ) * a.val).val < 2 * M
    rw [hreflection a.val a.property ha'.le]
    have := Nat.odd_iff.mp a.property
    omega
  have hlower_mul (u : (ZMod (4 * M))ˣ)
      (hp : ∀ a : OddResidue M, lowerHalf a → lowerHalf (unitPerm u a))
      (a : ℕ) (ha : Odd a) (ha' : a < 2 * M) :
      ((u : ZMod (4 * M)).val * a) % (4 * M) < 2 * M := by
    have hval : (a : ZMod (4 * M)).val = a := ZMod.val_natCast_of_lt (by omega)
    let b : OddResidue M := ⟨(a : ZMod (4 * M)), by rwa [hval]⟩
    have hbval : b.val.val = a := hval
    have hb : lowerHalf b := by simpa only [lowerHalf, hbval] using ha'
    have hmul : ((u : ZMod (4 * M)) * b.val).val < 2 * M := hp b hb
    simpa only [ZMod.val_mul, hbval] using hmul
  constructor
  · intro hp
    let x : ZMod (4 * M) := v
    have hxlow : x.val < 2 * M := by
      simpa only [mul_one, Nat.mod_eq_of_lt (ZMod.val_lt (v : ZMod (4 * M)))]
        using hlower_mul v hp 1 (by decide) (by omega)
    by_cases hxle : x.val ≤ M
    · exact Or.inl (lower_of_preserves_small x.val (unit_val_odd v) hxle (hlower_mul v hp))
    · let w := reflectionUnit * v
      have hwval : (w : ZMod (4 * M)).val = 2 * M - x.val :=
        hreflection x (unit_val_odd v) hxlow.le
      have hwle : (w : ZMod (4 * M)).val ≤ M := by rw [hwval]; omega
      have hwMaps (a : OddResidue M) (ha : lowerHalf a) : lowerHalf (unitPerm w a) := by
        have hcomp : unitPerm w a = unitPerm reflectionUnit (unitPerm v a) := by
          apply Subtype.ext
          change (↑w : ZMod (4 * M)) * a.val =
            (↑(reflectionUnit (M := M)) : ZMod (4 * M)) * ((↑v : ZMod (4 * M)) * a.val)
          simp [w, mul_assoc]
        rw [hcomp]
        exact hreflectionMaps _ (hp a ha)
      have hw := lower_of_preserves_small _ (unit_val_odd w) hwle (hlower_mul w hwMaps)
      rw [hwval] at hw
      refine Or.inr ?_
      change x.val = 2 * M - 1
      omega
  · rintro (h1 | href) a ha
    · have hv : (v : ZMod (4 * M)) = 1 := by
        rw [← ZMod.natCast_zmod_val (v : ZMod (4 * M)), h1, Nat.cast_one]
      change ((v : ZMod (4 * M)) * a.val).val < 2 * M
      rw [hv, one_mul]
      exact ha
    · have hv : v = reflectionUnit := by
        apply Units.ext
        change (v : ZMod (4 * M)) = ↑(2 * M : ℕ) - 1
        rw [← ZMod.natCast_zmod_val (v : ZMod (4 * M)), href,
          Nat.cast_sub (by omega : 1 ≤ 2 * M), Nat.cast_one]
      rw [hv]
      exact hreflectionMaps _ ha

/-- The sine sign appearing in Wei–Wei's odd Dirichlet series, evaluated on a residue. -/
noncomputable def paperSign (a : OddResidue M) : ℝ :=
  Real.sign (Real.sin (Real.pi * (a.val.val : ℝ) / (2 * (M : ℝ))))

/-- The paper's sine sign is the lower-half block sign on the entire odd carrier. -/
theorem blockSign_eq_paperSign [NeZero M] (a : OddResidue M) :
    blockSign a = paperSign a := by
  have hM := NeZero.pos M
  have haOdd := Nat.odd_iff.mp a.property
  have haPos : 0 < a.val.val := by omega
  have haTop := ZMod.val_lt a.val
  have hden : (0 : ℝ) < 2 * (M : ℝ) := mul_pos (by norm_num) (by exact_mod_cast hM)
  let θ := Real.pi * (a.val.val : ℝ) / (2 * (M : ℝ))
  change blockSign a = Real.sign (Real.sin θ)
  rw [blockSign]
  by_cases ha : lowerHalf a
  · have ha' : a.val.val < 2 * M := ha
    have hθpos : 0 < θ :=
      div_pos (mul_pos Real.pi_pos (by exact_mod_cast haPos)) hden
    have hθpi : θ < Real.pi := (div_lt_iff₀ hden).2 <|
      mul_lt_mul_of_pos_left (by exact_mod_cast ha') Real.pi_pos
    rw [ite_eq_left ha, Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi hθpos hθpi)]
  · have ha' : 2 * M < a.val.val := by
      change ¬ a.val.val < 2 * M at ha
      omega
    have hθpi : Real.pi < θ := by
      refine (lt_div_iff₀ hden).2 (mul_lt_mul_of_pos_left ?_ Real.pi_pos)
      exact_mod_cast ha'
    have hθtop : θ < 2 * Real.pi := by
      apply (div_lt_iff₀ hden).2
      calc
        Real.pi * (a.val.val : ℝ) < Real.pi * (4 * (M : ℝ)) :=
          mul_lt_mul_of_pos_left (by exact_mod_cast haTop) Real.pi_pos
        _ = (2 * Real.pi) * (2 * (M : ℝ)) := by ring
    have hs : 0 < Real.sin (θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθpi) (by linarith)
    rw [Real.sin_sub_pi] at hs
    rw [ite_eq_right ha, Real.sign_of_neg (neg_pos.mp hs)]

end WeiWeiBlockSignFinite

end

section

namespace WeiWeiBlockSignCotangent

open Complex Set Filter
open scoped Nat Topology

local notation "ℂ_ℤ" => Complex.integerComplement

private lemma negOrder (k : ℕ) : (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) := by
  push_cast
  omega

private lemma summableLocallyUniformlyOn_iteratedDerivWithin_cotTerm {k : ℕ} (hk : 1 ≤ k) :
    SummableLocallyUniformlyOn (fun n ↦ iteratedDerivWithin k (fun z ↦ cotTerm z n) ℂ_ℤ)
      ℂ_ℤ := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually isOpen_compl_range_intCast
  intro K hK hKc
  obtain ⟨R, hR⟩ := hKc.isBounded.exists_norm_le
  refine ⟨fun n : ℕ ↦ 2 * (k ! : ℝ) * (2 / (↑n + 1)) ^ (k + 1), ?_, ?_⟩
  · have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (k + 1))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by omega)
    have hs' := (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (k + 1))⁻¹) 1).2 hs
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_pow, inv_pow, mul_assoc] using
      (hs'.mul_left (2 * (k ! : ℝ) * 2 ^ (k + 1)))
  · obtain ⟨N, hN⟩ := exists_nat_gt (2 * R)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop N] with n hn w hw
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    -- Either sign of the shift has norm at least half of n + 1 on K.
    have bound (v : ℂ) (hv : ‖v‖ ≤ R) :
        ‖(v - ((n : ℂ) + 1)) ^ (-1 - k : ℤ)‖ ≤ (2 / ((n : ℝ) + 1)) ^ (k + 1) := by
      have htri : (n : ℝ) + 1 - ‖v‖ ≤ ‖v - ((n : ℂ) + 1)‖ := by
        have h := norm_sub_norm_le ((n + 1 : ℕ) : ℂ) v
        rw [Complex.norm_natCast] at h
        simpa only [Nat.cast_add, Nat.cast_one, norm_sub_rev] using h
      have hlow : ((n : ℝ) + 1) / 2 ≤ ‖v - ((n : ℂ) + 1)‖ := by linarith
      rw [negOrder, zpow_neg, zpow_natCast, norm_inv, norm_pow, ← inv_pow]
      have hrecip : ‖v - ((n : ℂ) + 1)‖⁻¹ ≤ 2 / ((n : ℝ) + 1) := by
        rw [← inv_div]
        exact (inv_le_inv₀ (by linarith) (by positivity)).2 hlow
      gcongr
    have hminus := bound w (hR w hw)
    have hplus := bound (-w) (by simpa using hR w hw)
    rw [eqOn_iteratedDerivWithin_cotTerm_integerComplement k n (hK hw), norm_mul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
    calc
      _ ≤ (k ! : ℝ) * ((2 / ((n : ℝ) + 1)) ^ (k + 1) + (2 / ((n : ℝ) + 1)) ^ (k + 1)) := by
        gcongr
        exact norm_add_le_of_le
          (by simpa only [norm_zpow, ← neg_add', norm_neg] using hplus) hminus
      _ = _ := by ring

private lemma differentiableOn_iteratedDerivWithin_cotTerm (n k : ℕ) :
    DifferentiableOn ℂ (iteratedDerivWithin k (fun z ↦ cotTerm z n) ℂ_ℤ) ℂ_ℤ := by
  suffices DifferentiableOn ℂ (fun z : ℂ ↦ (-1) ^ k * k ! * ((z + (n + 1)) ^ (-1 - k : ℤ) +
    (z - (n + 1)) ^ (-1 - k : ℤ))) ℂ_ℤ by
    exact this.congr fun _ hz ↦ eqOn_iteratedDerivWithin_cotTerm_integerComplement k n hz
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.add <;> refine DifferentiableOn.zpow (by fun_prop) <| .inl fun z hz ↦ ?_
  · simpa using integerComplement_add_ne_zero hz ((n : ℤ) + 1)
  · simpa [sub_eq_add_neg] using integerComplement_add_ne_zero hz (-((n : ℤ) + 1))

private theorem iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ ℂ_ℤ) :
    iteratedDerivWithin k (fun x : ℂ ↦ Real.pi * cot (Real.pi * x)) ℂ_ℤ z =
      (-1) ^ k * k ! * ∑' n : ℤ, 1 / (z + n) ^ (k + 1) := by
  have hopen : IsOpen ℂ_ℤ := isOpen_compl_range_intCast
  have hcot : ContDiffWithinAt ℂ k (fun x : ℂ ↦ (Real.pi : ℂ) * cot (Real.pi * x)) ℂ_ℤ z := by
    have hlinear : ContDiff ℂ k (fun x : ℂ ↦ (Real.pi : ℂ) * x) := by fun_prop
    simp only [Complex.cot]
    exact ContDiffWithinAt.mul (by fun_prop) (ContDiffWithinAt.div
      (Complex.contDiff_cos.comp hlinear).contDiffWithinAt
      (Complex.contDiff_sin.comp hlinear).contDiffWithinAt (sin_pi_mul_ne_zero hz))
  have hinv : ContDiffWithinAt ℂ k (fun x : ℂ ↦ 1 / x) ℂ_ℤ z :=
    ContDiffWithinAt.div (by fun_prop) (by fun_prop) (integerComplement.ne_zero hz)
  have hsplit :
      iteratedDerivWithin k (fun x : ℂ ↦ Real.pi * cot (Real.pi * x)) ℂ_ℤ z =
        iteratedDerivWithin k (fun x : ℂ ↦ Real.pi * cot (Real.pi * x) - 1 / x) ℂ_ℤ z +
          iteratedDerivWithin k (fun x : ℂ ↦ 1 / x) ℂ_ℤ z := by
    rw [← iteratedDerivWithin_fun_add hz hopen.uniqueDiffOn
      (hcot.sub hinv) hinv]
    simp only [sub_add_cancel]
  rw [hsplit, iteratedDerivWithin_one_div k hopen hz]
  have heq : iteratedDerivWithin k (fun x : ℂ ↦ Real.pi * cot (Real.pi * x) - 1 / x) ℂ_ℤ z =
      iteratedDerivWithin k (fun x ↦ ∑' n : ℕ, cotTerm x n) ℂ_ℤ z :=
    iteratedDerivWithin_congr (fun _ ht ↦ cot_series_rep' ht) hz
  rw [heq, iteratedDerivWithin_tsum k hopen hz
    (fun _ ht ↦ summable_cotTerm ht)
    (fun _ hl _ ↦ summableLocallyUniformlyOn_iteratedDerivWithin_cotTerm hl)
    (fun n l _ _ ht ↦ (differentiableOn_iteratedDerivWithin_cotTerm n l).differentiableAt
      (hopen.mem_nhds ht))]
  conv =>
    enter [1, 1, 1, n]
    rw [eqOn_iteratedDerivWithin_cotTerm_integerComplement k n hz]
  have hs : Summable (fun n : ℤ ↦ (z + n) ^ (-1 - k : ℤ)) := by
    simpa only [negOrder, zpow_neg, Int.cast_one, one_mul] using
      EisensteinSeries.linear_right_summable z 1 (k := ((k + 1 : ℕ) : ℤ)) (by omega)
  have hsPlus : Summable (fun n : ℕ ↦ (z + (n + 1)) ^ (-1 - k : ℤ)) := by
    simpa using (summable_nat_add_iff 1).2 (summable_int_iff_summable_nat_and_neg.1 hs).1
  have hsMinus : Summable (fun n : ℕ ↦ (z - (n + 1)) ^ (-1 - k : ℤ)) := by
    simpa [sub_eq_add_neg] using
      (summable_nat_add_iff 1).2 (summable_int_iff_summable_nat_and_neg.1 hs).2
  have hsum := tsum_of_add_one_of_neg_add_one
    (f := fun n : ℤ ↦ (z + n) ^ (-1 - k : ℤ)) (by simpa using hsPlus)
    (by simpa [sub_eq_add_neg] using hsMinus)
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_zero, Int.cast_neg,
    add_zero, ← sub_eq_add_neg] at hsum
  simp_rw [negOrder, zpow_neg, zpow_natCast, one_div]
  simp_rw [negOrder, zpow_neg, zpow_natCast] at hsum hsPlus hsMinus
  rw [tsum_mul_left, Summable.tsum_add hsPlus hsMinus, hsum]
  ring

end WeiWeiBlockSignCotangent

end

section

namespace WeiWeiBlockSignCotangent

open Complex Set
open scoped Nat

/-- The derivative identity at the nonintegral node used in the block-sign series. -/
private theorem iteratedDeriv_cot_pi_mul_at_rational {k M : ℕ} (hk : 1 ≤ k) (hM : 0 < M) {a : ℤ}
    (ha : ¬ (4 * (M : ℤ)) ∣ a) :
    iteratedDeriv k (fun x : ℂ ↦ Real.pi * cot (Real.pi * x)) ((a : ℂ) / (4 * (M : ℂ))) =
      (-1) ^ k * k ! * ∑' j : ℤ, 1 / ((a : ℂ) / (4 * (M : ℂ)) + j) ^ (k + 1) := by
  have hz : ((a : ℂ) / (4 * (M : ℂ))) ∈ integerComplement := by
    rw [mem_integerComplement_iff]
    rintro ⟨j, hj⟩
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have hq : (4 : ℂ) * M ≠ 0 := mul_ne_zero (by norm_num) hM'
    have hj' := (eq_div_iff hq).mp hj
    apply ha
    refine ⟨j, ?_⟩
    exact_mod_cast (hj'.symm.trans (mul_comm _ _))
  have hopen : IsOpen integerComplement := isOpen_compl_range_intCast
  rw [← iteratedDerivWithin_of_isOpen hopen hz]
  exact iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hk hz

/-- One odd residue class at the exponent of the Wei–Wei block-sign value. -/
private theorem tsum_blockSign_residue_eq_iteratedDeriv {M n : ℕ} (hM : 0 < M) (hn : 0 < n)
    {a : ℤ} (ha : Odd a) :
    (∑' j : ℤ, 1 / ((a : ℂ) + (4 * (M : ℂ)) * j) ^ (2 * n + 1)) =
      iteratedDeriv (2 * n) (fun x : ℂ ↦ Real.pi * cot (Real.pi * x))
        ((a : ℂ) / (4 * (M : ℂ))) / ((↑((2 * n) !) : ℂ) * (4 * (M : ℂ)) ^ (2 * n + 1)) := by
  have hnonint : ¬ (4 * (M : ℤ)) ∣ a := by
    intro h
    have hd : (2 : ℤ) ∣ 4 * (M : ℤ) := ⟨2 * (M : ℤ), by ring⟩
    exact (Int.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr (dvd_trans hd h))
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (4 : ℂ) * M ≠ 0 := mul_ne_zero (by norm_num) hM'
  have hderiv := iteratedDeriv_cot_pi_mul_at_rational (k := 2 * n) (by omega) hM hnonint
  have hsign : (-1 : ℂ) ^ (2 * n) = 1 := by
    rw [pow_mul]
    norm_num
  have hfac : (↑((2 * n) !) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * n)
  rw [hderiv, hsign, one_mul, mul_div_mul_left _ _ hfac, ← tsum_div_const]
  apply tsum_congr
  intro j
  have hlinear : (a : ℂ) + (4 * (M : ℂ)) * j =
      ((a : ℂ) / (4 * (M : ℂ)) + j) * (4 * (M : ℂ)) := by
    rw [add_mul, div_mul_cancel₀ _ hq, mul_comm (j : ℂ)]
  rw [hlinear, mul_pow, div_div]

end WeiWeiBlockSignCotangent

end

section

namespace WeiWeiBlockSignCotangent

open Complex Filter Polynomial
open scoped Topology

/-- The rational polynomial obtained by taking k cotangent derivatives and
removing the factor π^(k+1) for the function π cot(π x). -/
noncomputable def cotDerivativePolynomial : ℕ → ℚ[X]
  | 0 => X
  | k + 1 => (-1 - X ^ 2) * (cotDerivativePolynomial k).derivative

private theorem hasDerivAt_cot_of_sin_ne_zero {z : ℂ} (hz : sin z ≠ 0) :
    HasDerivAt cot (-1 - cot z ^ 2) z := by
  refine ((Complex.hasDerivAt_cos z).fun_div (Complex.hasDerivAt_sin z) hz).congr_deriv ?_
  have hsum := Complex.sin_sq_add_cos_sq z
  calc
    (-sin z * sin z - cos z * cos z) / sin z ^ 2 = (-1 : ℂ) / sin z ^ 2 := by
      rw [← hsum]
      ring
    _ = -1 - cot z ^ 2 := by
      rw [Complex.cot, div_pow]
      apply (div_eq_iff (pow_ne_zero 2 hz)).2
      rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hz)]
      linear_combination hsum

private theorem hasDerivAt_cot_pi_mul {x : ℂ} (hx : x ∈ integerComplement) :
    HasDerivAt (fun y : ℂ ↦ cot (Real.pi * y))
      ((-1 - cot (Real.pi * x) ^ 2) * Real.pi) x :=
  (hasDerivAt_cot_of_sin_ne_zero (sin_pi_mul_ne_zero hx)).comp x
    (hasDerivAt_const_mul (Real.pi : ℂ))

/-- All orders, including zero, of the complex derivative of π cot(π x)
on the open complement of the integers. -/
private theorem iteratedDeriv_cot_pi_mul_eq_polynomial (k : ℕ) {x : ℂ}
    (hx : x ∈ integerComplement) :
    iteratedDeriv k (fun y : ℂ ↦ Real.pi * cot (Real.pi * y)) x =
      (Real.pi : ℂ) ^ (k + 1) *
        (cotDerivativePolynomial k).eval₂ (algebraMap ℚ ℂ) (cot (Real.pi * x)) := by
  induction k generalizing x with
  | zero => simp [cotDerivativePolynomial]
  | succ k ih =>
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv k (fun y : ℂ ↦ Real.pi * cot (Real.pi * y)) =ᶠ[𝓝 x]
          (fun y : ℂ ↦ (Real.pi : ℂ) ^ (k + 1) *
            aeval (cot (Real.pi * y)) (cotDerivativePolynomial k)) := by
        filter_upwards [isOpen_compl_range_intCast.mem_nhds hx] with y hy
        simpa only [aeval_def] using ih hy
      have hpoly := ((cotDerivativePolynomial k).hasDerivAt_aeval
        (cot (Real.pi * x))).comp x (hasDerivAt_cot_pi_mul hx)
      have hderiv := (hpoly.const_mul ((Real.pi : ℂ) ^ (k + 1))).deriv
      simp only [Function.comp_apply] at hderiv
      rw [heq.deriv_eq, hderiv, cotDerivativePolynomial, pow_succ (Real.pi : ℂ) (k + 1)]
      simp only [aeval_def, eval₂_mul, eval₂_sub, eval₂_neg, eval₂_one, eval₂_pow, eval₂_X]
      ring

end WeiWeiBlockSignCotangent

end

section

namespace WeiWeiBlockSignCotangent

open Complex
open scoped Nat

/-- Evaluation of the Wei–Wei odd residue sum by the rational cotangent derivative polynomial. -/
theorem tsum_blockSign_residue_eq_cotDerivativePolynomial {M n : ℕ}
    (hM : 0 < M) (hn : 0 < n) {a : ℤ} (ha : Odd a) :
    (∑' j : ℤ, 1 / ((a : ℂ) + (4 * (M : ℂ)) * j) ^ (2 * n + 1)) =
      ((Real.pi : ℂ) ^ (2 * n + 1) *
        (cotDerivativePolynomial (2 * n)).eval₂ (algebraMap ℚ ℂ)
          (cot (Real.pi * ((a : ℂ) / (4 * (M : ℂ)))))) /
        ((↑((2 * n) !) : ℂ) * (4 * (M : ℂ)) ^ (2 * n + 1)) := by
  have hx : ((a : ℂ) / (4 * (M : ℂ))) ∈ integerComplement := by
    rw [mem_integerComplement_iff]
    rintro ⟨j, hj⟩
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have hdenom : (4 : ℂ) * M ≠ 0 := mul_ne_zero (by norm_num) hM'
    have ha' : a = j * (4 * (M : ℤ)) := by
      exact_mod_cast ((eq_div_iff hdenom).mp hj).symm
    exact (Int.not_even_iff_odd.mpr ha) ⟨2 * j * (M : ℤ), by rw [ha']; ring⟩
  rw [tsum_blockSign_residue_eq_iteratedDeriv hM hn ha,
    iteratedDeriv_cot_pi_mul_eq_polynomial (2 * n) hx]

end WeiWeiBlockSignCotangent

end

section

namespace WeiWeiBlockSignProgression

open WeiWeiBlockSignFinite
open scoped BigOperators

private abbrev OddPositive := {j : ℕ // Odd j}

variable {M : ℕ}

/-- Unique positive odd integers in the progressions of the odd residues. -/
private def progressionEquiv [NeZero M] : OddResidue M × ℕ ≃ OddPositive where
  toFun p := ⟨p.1.val.val + 4 * M * p.2, by
    have ha := Nat.odd_iff.mp p.1.property
    have hh : (4 * M * p.2) % 2 = 0 := by
      simp [Nat.mul_mod]
    rw [Nat.odd_iff, Nat.add_mod, ha, hh]⟩
  invFun j := (⟨(j.val : ZMod (4 * M)), by
    rw [ZMod.val_natCast, Nat.odd_iff, Nat.mod_mod_of_dvd _ (by omega : 2 ∣ 4 * M)]
    exact Nat.odd_iff.mp j.property⟩, j.val / (4 * M))
  left_inv := by
    rintro ⟨a, k⟩
    have hM := NeZero.pos M
    have ha := ZMod.val_lt a.val
    have hmod : (a.val.val + 4 * M * k) % (4 * M) = a.val.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : (a.val.val + 4 * M * k) / (4 * M) = k := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      apply ZMod.val_injective
      exact (ZMod.val_natCast _ _).trans hmod
    · exact hdiv
  right_inv := by
    intro j
    apply Subtype.ext
    change (j.val : ZMod (4 * M)).val + 4 * M * (j.val / (4 * M)) = j.val
    rw [ZMod.val_natCast, Nat.mod_add_div]

@[simp] private theorem progressionEquiv_val [NeZero M] (a : OddResidue M) (j : ℕ) :
    (progressionEquiv (a, j)).val = a.val.val + 4 * M * j := rfl

/-- The paper's sine sign on a positive odd integer. -/
private noncomputable def positiveSign (M : ℕ) (j : OddPositive) : ℝ :=
  Real.sign (Real.sin (Real.pi * (j.val : ℝ) / (2 * (M : ℝ))))

private theorem positiveSign_progression [NeZero M] (a : OddResidue M) (j : ℕ) :
    positiveSign M (progressionEquiv (a, j)) = paperSign a := by
  unfold positiveSign paperSign
  rw [progressionEquiv_val]
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have heq : Real.pi * ((a.val.val + 4 * M * j : ℕ) : ℝ) / (2 * (M : ℝ)) =
      Real.pi * (a.val.val : ℝ) / (2 * (M : ℝ)) + (j : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp
    ring
  rw [heq, Real.sin_add_nat_mul_two_pi]

/-- The positive progression weight of the canonical odd representative. -/
private noncomputable def weight (s : ℕ) (a : OddResidue M) : ℝ :=
  ∑' j : ℕ, 1 / ((a.val.val + 4 * M * j : ℕ) : ℝ) ^ s

private theorem summable_weight [NeZero M] (s : ℕ) (hs : 1 < s) (a : OddResidue M) :
    Summable (fun j : ℕ => 1 / ((a.val.val + 4 * M * j : ℕ) : ℝ) ^ s) := by
  apply (Real.summable_one_div_nat_pow.mpr hs).comp_injective
  intro i j hij
  have hM := NeZero.pos M
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4 * M) (Nat.add_left_cancel hij)

/-- The precise strict weight order required by the finite comparison. -/
private theorem weight_strict [NeZero M] (s : ℕ) (hs : 1 < s)
    {a b : OddResidue M} (hab : a.val.val < b.val.val) : weight s b < weight s a := by
  have ha := Nat.odd_iff.mp a.property
  have hterm (j : ℕ) :
      1 / ((b.val.val + 4 * M * j : ℕ) : ℝ) ^ s <
        1 / ((a.val.val + 4 * M * j : ℕ) : ℝ) ^ s := by
    have ha' : 0 < ((a.val.val + 4 * M * j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < a.val.val + 4 * M * j)
    have hab' : ((a.val.val + 4 * M * j : ℕ) : ℝ) <
        ((b.val.val + 4 * M * j : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_lt_add_right hab (4 * M * j)
    exact one_div_lt_one_div_of_lt (pow_pos ha' _) (pow_lt_pow_left₀ hab' ha'.le (by omega))
  exact Summable.tsum_lt_tsum (fun j => (hterm j).le) (hterm 0)
    (summable_weight s hs b) (summable_weight s hs a)

/-- The original odd-positive Dirichlet series of Definition 3.14. -/
noncomputable def paperSeries (M n : ℕ) : ℝ :=
  ∑' j : OddPositive, positiveSign M j / (j.val : ℝ) ^ (2 * n + 1)

private theorem summable_paperSeries [NeZero M] {n : ℕ} (hn : 0 < n) :
    Summable (fun j : OddPositive => positiveSign M j / (j.val : ℝ) ^ (2 * n + 1)) := by
  have hs : 1 < 2 * n + 1 := by omega
  apply ((Real.summable_one_div_nat_pow.mpr hs).comp_injective Subtype.val_injective).of_norm_bounded
  intro j
  have hsign : |positiveSign M j| ≤ 1 := by
    obtain ⟨⟨a, k⟩, rfl⟩ := (progressionEquiv (M := M)).surjective j
    rw [positiveSign_progression, ← blockSign_eq_paperSign]
    by_cases h : lowerHalf a <;> simp [blockSign, h]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg j.val : 0 ≤ (j.val : ℝ)) _)]
  exact div_le_div_of_nonneg_right hsign (pow_nonneg (Nat.cast_nonneg _) _)

/-- The exact finite splitting of the paper's series by the odd classes mod 4M. -/
private theorem paperSeries_eq_weight_sum [NeZero M] {n : ℕ} (hn : 0 < n) :
    paperSeries M n = ∑ a : OddResidue M, paperSign a * weight (2 * n + 1) a := by
  classical
  let f (j : OddPositive) := positiveSign M j / (j.val : ℝ) ^ (2 * n + 1)
  have hf : Summable f := summable_paperSeries hn
  have hp : Summable (fun p : OddResidue M × ℕ => f (progressionEquiv p)) :=
    progressionEquiv.summable_iff.mpr hf
  calc
    paperSeries M n = ∑' p : OddResidue M × ℕ, f (progressionEquiv p) :=
      (progressionEquiv.tsum_eq f).symm
    _ = ∑' a : OddResidue M, ∑' j : ℕ, f (progressionEquiv (a, j)) := hp.tsum_prod
    _ = ∑ a : OddResidue M, paperSign a * weight (2 * n + 1) a := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro a _
      simp only [f, positiveSign_progression, progressionEquiv_val, div_eq_mul_inv, weight,
        one_mul, tsum_mul_left]

/-- Negation permutes the odd residue classes. -/
private def negResidue : Equiv.Perm (OddResidue M) := unitPerm (-1)

@[simp] private theorem negResidue_coe (a : OddResidue M) :
    (negResidue a).val = -a.val := by
  change (↑(-1 : (ZMod (4 * M))ˣ) : ZMod (4 * M)) * a.val = -a.val
  simp

private theorem negResidue_val [NeZero M] (a : OddResidue M) :
    (negResidue a).val.val = 4 * M - a.val.val := by
  have : NeZero a.val := ⟨by
    intro h
    have ha := a.property
    simp [h] at ha⟩
  rw [negResidue_coe, ZMod.val_neg_of_ne_zero]

private theorem paperSign_negResidue [NeZero M] (a : OddResidue M) :
    paperSign (negResidue a) = -paperSign a := by
  rw [← blockSign_eq_paperSign, ← blockSign_eq_paperSign]
  have hval := negResidue_val a
  have hodd := Nat.odd_iff.mp a.property
  have hlt := ZMod.val_lt a.val
  have hflip : lowerHalf (negResidue a) ↔ ¬lowerHalf a := by
    unfold lowerHalf
    rw [hval]
    omega
  by_cases h : lowerHalf a <;> simp [blockSign, hflip, h]

/-- The two-sided residue term, with the sign of the odd power retained. -/
private noncomputable def bilateralTerm (s : ℕ) (a : OddResidue M) (j : ℤ) : ℝ :=
  1 / ((a.val.val : ℝ) + (4 * (M : ℝ)) * (j : ℝ)) ^ s

noncomputable def bilateralWeight (s : ℕ) (a : OddResidue M) : ℝ :=
  ∑' j : ℤ, bilateralTerm s a j

private theorem bilateralTerm_nat (s : ℕ) (a : OddResidue M) (j : ℕ) :
    bilateralTerm s a (j : ℤ) =
      1 / ((a.val.val + 4 * M * j : ℕ) : ℝ) ^ s := by
  simp [bilateralTerm, Nat.cast_add, Nat.cast_mul]

private theorem bilateralTerm_neg_add_one [NeZero M] {s : ℕ} (hs : Odd s)
    (a : OddResidue M) (j : ℕ) :
    bilateralTerm s a (-(↑j + 1)) =
      -(1 / (((negResidue a).val.val + 4 * M * j : ℕ) : ℝ) ^ s) := by
  have ha := (ZMod.val_lt a.val).le
  have heq : (a.val.val : ℝ) + (4 * (M : ℝ)) * ((-(↑j + 1) : ℤ) : ℝ) =
      -((((negResidue a).val.val + 4 * M * j : ℕ) : ℝ)) := by
    rw [Nat.cast_add, negResidue_val, Nat.cast_sub ha]
    push_cast
    ring
  rw [bilateralTerm, heq, hs.neg_pow, div_neg]

private theorem bilateralWeight_eq_sub [NeZero M] {s : ℕ} (hs : 1 < s) (ho : Odd s)
    (a : OddResidue M) : bilateralWeight s a = weight s a - weight s (negResidue a) := by
  have hp : Summable (fun j : ℕ => bilateralTerm s a (j : ℤ)) := by
    simpa only [bilateralTerm_nat] using summable_weight s hs a
  have hm : Summable (fun j : ℕ => bilateralTerm s a (-(↑j + 1))) := by
    simpa only [bilateralTerm_neg_add_one ho] using (summable_weight s hs (negResidue a)).neg
  rw [bilateralWeight, tsum_of_nat_of_neg_add_one hp hm]
  simp_rw [bilateralTerm_nat, bilateralTerm_neg_add_one ho, tsum_neg, weight, sub_eq_add_neg]

/-- The half-bilateral formula for any antisymmetric residue coefficient.
This includes the paper sign and its relabeling by any unit. -/
private theorem weight_sum_eq_half_bilateral [NeZero M] {s : ℕ} (hs : 1 < s) (ho : Odd s)
    (h : OddResidue M → ℝ) (hneg : ∀ a, h (negResidue a) = -h a) :
    (∑ a, h a * weight s a) = (1 / 2 : ℝ) * ∑ a, h a * bilateralWeight s a := by
  classical
  have hreindex := Equiv.sum_comp (negResidue (M := M)) (fun a => h a * weight s a)
  simp_rw [hneg, neg_mul, Finset.sum_neg_distrib] at hreindex
  simp_rw [bilateralWeight_eq_sub hs ho, mul_sub, Finset.sum_sub_distrib]
  linarith

theorem paperSeries_eq_half_bilateral [NeZero M] {n : ℕ} (hn : 0 < n) :
    paperSeries M n = (1 / 2 : ℝ) *
      ∑ a : OddResidue M, paperSign a * bilateralWeight (2 * n + 1) a := by
  rw [paperSeries_eq_weight_sum hn]
  exact weight_sum_eq_half_bilateral (by omega) ⟨n, rfl⟩ paperSign paperSign_negResidue

/-- Complex cast of the bilateral expression, with the same integer indexing. -/
theorem ofReal_bilateralWeight (s : ℕ) (a : OddResidue M) :
    (bilateralWeight s a : ℂ) =
      ∑' j : ℤ, 1 / ((a.val.val : ℂ) + (4 * (M : ℂ)) * j) ^ s := by
  rw [bilateralWeight, Complex.ofReal_tsum]
  unfold bilateralTerm
  push_cast
  rfl

theorem bilateralWeight_strict [NeZero M] {n : ℕ} (hn : 0 < n) {a b : OddResidue M}
    (hab : a.val.val < b.val.val) :
    bilateralWeight (2*n+1) b < bilateralWeight (2*n+1) a := by
  have hs : 1 < 2*n+1 := by omega
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  rw [bilateralWeight_eq_sub hs ho, bilateralWeight_eq_sub hs ho]
  have h1 := weight_strict (2*n+1) hs hab
  have h2 : (negResidue b).val.val < (negResidue a).val.val := by
    rw [negResidue_val, negResidue_val]
    have := ZMod.val_lt b.val
    omega
  exact sub_lt_sub h1 (weight_strict (2*n+1) hs h2)

end WeiWeiBlockSignProgression

end
