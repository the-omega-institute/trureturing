/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/CharacterSums
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite-field character sums for the translation coefficients on the projective line. -/

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite-field character sums for the translation coefficients on the projective line. -/

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

variable {F : Type*} [Field F]

private abbrev Source (F : Type*) [Field F] :=
  {p : F × F // p.1 ≠ p.2 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}

private abbrev Ratios (F : Type*) [Field F] :=
  {p : F × F // p.1 ≠ p.2 ∧ p.1 ≠ 1 ∧ p.2 ≠ 1}

private theorem ratios_sub (u v : F) (hv : v ≠ 0) (hv1 : v ≠ 1) :
    u / v - (u - 1) / (v - 1) = (v - u) / (v * (v - 1)) := by
  field_simp [hv, sub_ne_zero.mpr hv1]
  ring

private def toRatios (p : Source F) : Ratios F := by
  rcases p with ⟨⟨u, v⟩, huv, hv, hv1⟩
  have hv' : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  refine ⟨(u / v, (u - 1) / (v - 1)), ?_, ?_, ?_⟩
  · change u / v ≠ (u - 1) / (v - 1)
    rw [← sub_ne_zero, ratios_sub u v hv hv1]
    exact div_ne_zero (sub_ne_zero.mpr huv.symm) (mul_ne_zero hv hv')
  · change u / v ≠ 1
    intro h
    exact huv (by simpa only [one_mul] using (div_eq_iff hv).1 h)
  · change (u - 1) / (v - 1) ≠ 1
    intro h
    exact huv (by simpa only [one_mul, sub_left_inj] using (div_eq_iff hv').1 h)

private theorem inverse_v_sub_one (s t : F) (hst : s ≠ t) :
    (1 - t) / (s - t) - 1 = (1 - s) / (s - t) := by
  field_simp [sub_ne_zero.mpr hst]
  ring

private theorem inverse_u_sub_one (s t : F) (hst : s ≠ t) :
    s * ((1 - t) / (s - t)) - 1 = t * ((1 - t) / (s - t) - 1) := by
  field_simp [sub_ne_zero.mpr hst]
  ring

private def fromRatios (p : Ratios F) : Source F := by
  rcases p with ⟨⟨s, t⟩, hst, hs, ht⟩
  let v := (1 - t) / (s - t)
  have hv : v ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr hst)
  refine ⟨(s * v, v), ?_, hv, ?_⟩
  · change s * v ≠ v
    intro h
    exact hs (mul_right_cancel₀ hv (h.trans (one_mul v).symm))
  · change v ≠ 1
    rw [← sub_ne_zero, inverse_v_sub_one s t hst]
    exact div_ne_zero (sub_ne_zero.mpr hs.symm) (sub_ne_zero.mpr hst)

private def ratioEquiv : Source F ≃ Ratios F where
  toFun := toRatios
  invFun := fromRatios
  left_inv := by
    rintro ⟨⟨u, v⟩, huv, hv, hv1⟩
    apply Subtype.ext
    have hd : u / v - (u - 1) / (v - 1) ≠ 0 :=
      sub_ne_zero.mpr (toRatios (F := F) ⟨(u, v), huv, hv, hv1⟩).2.1
    have ev : (1 - (u - 1) / (v - 1)) / (u / v - (u - 1) / (v - 1)) = v := by
      apply (div_eq_iff hd).2
      field_simp [hv, sub_ne_zero.mpr hv1]
      ring
    change (u / v * _, _) = (u, v)
    rw [ev, div_mul_cancel₀ _ hv]
  right_inv := by
    rintro ⟨⟨s, t⟩, hst, hs, ht⟩
    apply Subtype.ext
    let v := (1 - t) / (s - t)
    have hv : v ≠ 0 := (fromRatios (F := F) ⟨(s, t), hst, hs, ht⟩).2.2.1
    have hv1 : v - 1 ≠ 0 :=
      sub_ne_zero.mpr (fromRatios (F := F) ⟨(s, t), hst, hs, ht⟩).2.2.2
    change (s * v / v, (s * v - 1) / (v - 1)) = (s, t)
    rw [mul_div_cancel_right₀ _ hv, inverse_u_sub_one s t hst, mul_div_cancel_right₀ _ hv1]

variable [Fintype F] [DecidableEq F]

private def summand (u v : F) : ℤ :=
  quadraticChar F (u * (u - 1) * v * (v - 1) * (u + v) * (u + v - 2))

private def cubic (z : F) : ℤ := quadraticChar F (z * (1 - z ^ 2))

private theorem summand_fromRatios (p : Ratios F) :
    summand (fromRatios p).1.1 (fromRatios p).1.2 = cubic p.1.1 * cubic p.1.2 := by
  rcases p with ⟨⟨s, t⟩, hst, hs, ht⟩
  let v := (1 - t) / (s - t)
  have hd : s - t ≠ 0 := sub_ne_zero.mpr hst
  have hv : v ≠ 0 := (fromRatios (F := F) ⟨(s, t), hst, hs, ht⟩).2.2.1
  have hv1 : v - 1 ≠ 0 :=
    sub_ne_zero.mpr (fromRatios (F := F) ⟨(s, t), hst, hs, ht⟩).2.2.2
  have hscale : v * (v - 1) / (s - t) ≠ 0 := div_ne_zero (mul_ne_zero hv hv1) hd
  have hfactor :
      (s * v) * (s * v - 1) * v * (v - 1) * (s * v + v) * (s * v + v - 2) =
        (s * (1 - s ^ 2)) * (t * (1 - t ^ 2)) * (v * (v - 1) / (s - t)) ^ 2 := by
    dsimp [v]
    field_simp [hd]
    ring
  change quadraticChar F
    ((s * v) * (s * v - 1) * v * (v - 1) * (s * v + v) * (s * v + v - 2)) =
    quadraticChar F (s * (1 - s ^ 2)) *
    quadraticChar F (t * (1 - t ^ 2))
  rw [hfactor, map_mul, map_mul, quadraticChar_sq_one' hscale, mul_one]

private theorem diagonal (hF : ringChar F ≠ 2) (u : F) :
    summand u u = quadraticChar F (u * (u - 1)) := by
  have htwo : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  unfold summand
  rw [show u * (u - 1) * u * (u - 1) * (u + u) * (u + u - 2) =
    (2 : F) ^ 2 * (u * (u - 1)) ^ 2 * (u * (u - 1)) by ring]
  by_cases hu : u * (u - 1) = 0
  · simp [hu]
  · rw [map_mul, map_mul, quadraticChar_sq_one' htwo, quadraticChar_sq_one' hu, one_mul, one_mul]

private theorem diagonal_sum (hF : ringChar F ≠ 2) :
    ∑ u : F, quadraticChar F (u * (u - 1)) = -1 := by
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one (F := F) hF)
  rw [(quadraticChar_isQuadratic F).inv] at hj
  calc
    ∑ u : F, quadraticChar F (u * (u - 1)) =
        quadraticChar F (-1) * jacobiSum (quadraticChar F) (quadraticChar F) := by
      rw [jacobiSum, mul_sum]
      apply sum_congr rfl
      intro u _
      rw [show u * (u - 1) = (-1 : F) * (u * (1 - u)) by ring, map_mul, map_mul]
    _ = -1 := by
      rw [hj, mul_neg, ← pow_two, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]

/-- A quadratic with two distinct roots has character sum `-1` in this normal form. -/
theorem quadraticChar_shifted_pair_sum (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    (∑ x : F, quadraticChar F (x * (x + d))) = -1 := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ (-d) (neg_ne_zero.mpr hd)), ← diagonal_sum hF]
  apply sum_congr rfl
  intro u _
  rw [Equiv.mulLeft₀_apply]
  rw [show (-d * u) * (-d * u + d) = d ^ 2 * (u * (u - 1)) by ring,
    map_mul, quadraticChar_sq_one' hd, one_mul]

theorem quadraticChar_neg_one_eq_neg_one_iff :
    quadraticChar F (-1) = -1 ↔ Fintype.card F % 4 = 3 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, not_ne_iff]

private theorem cubic_sum (hneg : quadraticChar F (-1) = -1) :
    ∑ z : F, cubic z = 0 := by
  have hodd (z : F) : cubic (-z) = -cubic z := by
    unfold cubic
    rw [show -z * (1 - (-z) ^ 2) = (-1 : F) * (z * (1 - z ^ 2)) by ring]
    rw [map_mul, hneg, neg_one_mul]
  have h := Equiv.sum_comp (Equiv.neg F) (cubic (F := F))
  simp only [Equiv.neg_apply, hodd, sum_neg_distrib] at h
  omega

private theorem cubic_sq_sum (hF : ringChar F ≠ 2) :
    ∑ z : F, cubic z ^ 2 = (Fintype.card F : ℤ) - 3 := by
  let roots : Finset F := {0, 1, -1}
  have hcard : roots.card = 3 := by
    have hn := Ring.neg_one_ne_one_of_char_ne_two (R := F) hF
    have hz : (0 : F) ∉ ({1, -1} : Finset F) := by simp
    have ho : (1 : F) ∉ ({-1} : Finset F) := by simpa using hn.symm
    change (insert (0 : F) ({1, -1} : Finset F)).card = 3
    rw [card_insert_of_notMem hz, card_insert_of_notMem ho, card_singleton]
  have hroots (z : F) : z * (1 - z ^ 2) = 0 ↔ z ∈ roots := by
    rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : F)), sq_eq_one_iff]
    simp [roots]
  have hone (z : F) : cubic z ^ 2 = if z ∉ roots then 1 else 0 := by
    by_cases hz : z ∈ roots
    · simp [cubic, (hroots z).2 hz, hz]
    · simp only [hz, not_false_eq_true, ite_true, cubic]
      exact quadraticChar_sq_one (mt (hroots z).1 hz)
  simp_rw [hone]
  rw [sum_boole, show univ.filter (fun z => z ∉ roots) = univ \ roots by ext; simp,
    card_sdiff, inter_univ, hcard, card_univ]
  have hle : 3 ≤ Fintype.card F := by
    rw [← hcard, ← card_univ]
    exact card_le_card (subset_univ roots)
  exact Int.ofNat_sub hle

omit [Field F] in
private theorem pair_sum_split (f : F → F → ℤ) :
    (∑ u : F, ∑ v : F, f u v) =
      (∑ u : F, f u u) + ∑ p : {p : F × F // p.1 ≠ p.2}, f p.1.1 p.1.2 := by
  let e : F ≃ {p : F × F // p.1 = p.2} :=
    { toFun := fun u => ⟨(u, u), rfl⟩
      invFun := fun p => p.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨(u, v), huv⟩ => Subtype.ext (Prod.ext rfl huv) }
  rw [← Fintype.sum_prod_type (fun p : F × F => f p.1 p.2),
    ← Fintype.sum_subtype_add_sum_subtype (fun p : F × F => p.1 = p.2)]
  congr 1
  exact (e.sum_comp (fun p => f p.1.1 p.1.2)).symm

private theorem sum_restrict {α : Type*} [Fintype α] (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (f : α → ℤ)
    (hq : ∀ x, q x → p x) (hz : ∀ x, p x → ¬q x → f x = 0) :
    (∑ x : {x // p x}, f x.1) = ∑ x : {x // q x}, f x.1 := by
  have hfilter (r : α → Prop) [DecidablePred r] :
      (∑ x : {x // r x}, f x.1) = ∑ x ∈ univ with r x, f x := by
    have hu : (univ : Finset {x // r x}) = (univ : Finset α).subtype r := by
      ext x
      simp
    rw [hu, Finset.sum_subtype_eq_sum_filter]
  rw [hfilter p, hfilter q]
  apply Finset.sum_congr_of_eq_on_inter
  · simpa only [mem_filter, mem_univ, true_and] using hz
  · simpa only [mem_filter, mem_univ, true_and] using
      (fun x hx hxp => False.elim (hxp (hq x hx)) : ∀ x, q x → ¬p x → f x = 0)
  · intro x _ _
    rfl

private theorem off_diagonal_sum :
    (∑ p : {p : F × F // p.1 ≠ p.2}, summand p.1.1 p.1.2) =
      ∑ p : {p : F × F // p.1 ≠ p.2}, cubic p.1.1 * cubic p.1.2 := by
  have hsource :
      (∑ p : {p : F × F // p.1 ≠ p.2}, summand p.1.1 p.1.2) =
        ∑ p : Source F, summand p.1.1 p.1.2 := by
    refine sum_restrict (fun p : F × F => p.1 ≠ p.2)
      (fun p => p.1 ≠ p.2 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1)
      (fun p => summand p.1 p.2) (fun _ h => h.1) ?_
    intro ⟨u, v⟩ huv h
    change u ≠ v at huv
    change ¬(u ≠ v ∧ v ≠ 0 ∧ v ≠ 1) at h
    by_cases hv : v = 0
    · simp [summand, hv]
    · have hv1 : v = 1 := by
        by_contra hv1
        exact h ⟨huv, hv, hv1⟩
      simp [summand, hv1]
  have hratios :
      (∑ p : {p : F × F // p.1 ≠ p.2}, cubic p.1.1 * cubic p.1.2) =
        ∑ p : Ratios F, cubic p.1.1 * cubic p.1.2 := by
    refine sum_restrict (fun p : F × F => p.1 ≠ p.2)
      (fun p => p.1 ≠ p.2 ∧ p.1 ≠ 1 ∧ p.2 ≠ 1)
      (fun p => cubic p.1 * cubic p.2) (fun _ h => h.1) ?_
    intro ⟨s, t⟩ hst h
    change s ≠ t at hst
    change ¬(s ≠ t ∧ s ≠ 1 ∧ t ≠ 1) at h
    by_cases hs : s = 1
    · simp [cubic, hs]
    · have ht : t = 1 := by
        by_contra ht
        exact h ⟨hst, hs, ht⟩
      simp [cubic, ht]
  rw [hsource, hratios, ← Equiv.sum_comp (ratioEquiv (F := F)).symm
    (fun p => summand p.1.1 p.1.2)]
  exact Finset.sum_congr rfl (fun p _ => summand_fromRatios p)

/-- The six-factor character sum arising from the affine Steinberg coefficient. -/
theorem quadraticChar_six_factor_sum (hF : ringChar F ≠ 2)
    (hneg : quadraticChar F (-1) = -1) :
    (∑ u : F, ∑ v : F,
      quadraticChar F (u * (u - 1) * v * (v - 1) * (u + v) * (u + v - 2))) =
      (2 : ℤ) - Fintype.card F := by
  change (∑ u : F, ∑ v : F, summand u v) = _
  rw [pair_sum_split, off_diagonal_sum]
  simp_rw [diagonal hF]
  rw [diagonal_sum hF]
  have hoff :
      (∑ p : {p : F × F // p.1 ≠ p.2}, cubic p.1.1 * cubic p.1.2) =
        -((Fintype.card F : ℤ) - 3) := by
    have h := pair_sum_split (fun s t : F => cubic s * cubic t)
    rw [← Finset.sum_mul_sum, cubic_sum hneg, zero_mul] at h
    simp_rw [← pow_two, cubic_sq_sum hF] at h
    omega
  rw [hoff]
  omega

/-- The six-factor sum for fields of cardinality congruent to three modulo four. -/
theorem quadraticChar_six_factor_sum_of_card_mod_four
    (hq : Fintype.card F % 4 = 3) :
    (∑ u : F, ∑ v : F,
      quadraticChar F (u * (u - 1) * v * (v - 1) * (u + v) * (u + v - 2))) =
      (2 : ℤ) - Fintype.card F := by
  have hF : ringChar F ≠ 2 := by
    intro h
    have he := FiniteField.even_card_of_char_two h
    have ho := Nat.odd_of_mod_four_eq_three hq
    omega
  exact quadraticChar_six_factor_sum hF (quadraticChar_neg_one_eq_neg_one_iff.mpr hq)

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

open scoped BigOperators
open Finset

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

section EqualityKernel

variable {X : Type*} [Fintype X] [DecidableEq X]

private def delta (a b : X) : ℤ := if a = b then 1 else 0

omit [Fintype X] in
private theorem delta_comm (a b : X) : delta a b = delta b a := by
  by_cases h : a = b
  · subst b
    rfl
  · simp [delta, h, Ne.symm h]

private theorem sum_delta_mul (a : X) (f : X → ℤ) :
    (∑ b : X, delta b a * f b) = f a := by
  simp [delta, ite_mul, sum_ite_eq']

/-- The equality kernel multiplied by the cardinality of its carrier. -/
def scaledEqualityTriple (a b c : X) : ℤ :=
  let n : ℤ := Fintype.card X
  n ^ 2 * delta a c * delta b c - n * delta a b - n * delta b c - n * delta c a + 2

private theorem scaledEqualityTriple_cycle (a b c : X) :
    scaledEqualityTriple b c a = scaledEqualityTriple a b c := by
  have hd : delta b a * delta c a = delta a c * delta b c := by
    by_cases h : a = c
    · subst c
      simp [delta]
    · simp [delta, h, Ne.symm h]
  unfold scaledEqualityTriple
  change _ * _ * _ - _ - _ - _ + _ = _ * _ * _ - _ - _ - _ + _
  rw [mul_assoc, mul_assoc, hd]
  ring

private theorem scaledEqualityTriple_sum_middle (a c : X) :
    (∑ b : X, scaledEqualityTriple a b c) = 0 := by
  have hd (z : X) : (∑ b : X, delta b z) = 1 := by
    simpa only [mul_one] using sum_delta_mul z (fun _ => 1)
  have hs : (∑ b : X, delta a b) = ∑ b : X, delta b a :=
    sum_congr rfl fun b _ => delta_comm a b
  unfold scaledEqualityTriple
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, hd, mul_one, sum_const,
    card_univ, nsmul_eq_mul, delta_comm c a]
  ring

/-- Pairing with the centered equality kernel selects the full diagonal. -/
private theorem scaledEqualityTriple_contract (f : X → X → X → ℤ)
    (h₁ : ∀ b c, ∑ a : X, f a b c = 0)
    (h₂ : ∀ a c, ∑ b : X, f a b c = 0)
    (h₃ : ∀ a b, ∑ c : X, f a b c = 0) :
    (∑ c : X, ∑ a : X, ∑ b : X, scaledEqualityTriple a b c * f a b c) =
      (Fintype.card X : ℤ) ^ 2 * ∑ c : X, f c c c := by
  let n : ℤ := Fintype.card X
  have htop (a c : X) :
      (∑ b : X, n ^ 2 * delta a c * delta b c * f a b c) =
        n ^ 2 * (delta a c * f a c c) := by
    simp only [mul_assoc, ← mul_sum, sum_delta_mul]
  have hab (a c : X) : (∑ b : X, n * delta a b * f a b c) = n * f a a c := by
    simp only [delta_comm a, mul_assoc, ← mul_sum, sum_delta_mul]
  have hbc (a c : X) : (∑ b : X, n * delta b c * f a b c) = n * f a c c := by
    simp only [mul_assoc, ← mul_sum, sum_delta_mul]
  have hca (a c : X) : (∑ b : X, n * delta c a * f a b c) = 0 := by
    rw [← mul_sum, h₂, mul_zero]
  have hconst (a c : X) : (∑ b : X, 2 * f a b c) = 0 := by
    rw [← mul_sum, h₂, mul_zero]
  have htrace₁ : (∑ c : X, ∑ a : X, f a a c) = 0 := by
    rw [sum_comm]
    simp [h₃]
  have htrace₂ : (∑ c : X, ∑ a : X, f a c c) = 0 := by
    simp [h₁]
  change (∑ c : X, ∑ a : X, ∑ b : X,
    (n ^ 2 * delta a c * delta b c - n * delta a b - n * delta b c - n * delta c a + 2) *
      f a b c) = _
  simp only [add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, htop, hab, hbc, hca,
    hconst, add_zero, sub_zero, ← mul_sum, sum_delta_mul, htrace₁, htrace₂, mul_zero]
  rfl

end EqualityKernel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Determinants for the representatives `(a, 1)` and `(1, 0)` of the projective line. -/
def projectiveDet : Option F → Option F → F
  | some a, some b => a - b
  | none, some _ => 1
  | some _, none => -1
  | none, none => 0

/-- The signed product of the three projective determinants. -/
def projectiveTriple (a b c : Option F) : ℤ :=
  quadraticChar F (projectiveDet a b * projectiveDet b c * projectiveDet c a)

private def translate (d : F) (a : Option F) : Option F := a.map (· + d)

private def correlation (a b c : Option F) : ℤ :=
  projectiveTriple a b c * projectiveTriple (translate 1 a) (translate (-1) b) c

omit [Fintype F] [DecidableEq F] in
private theorem translate_none (d : F) : translate d none = none := rfl

omit [Fintype F] [DecidableEq F] in
private theorem translate_some (d a : F) : translate d (some a) = some (a + d) := rfl

omit [Fintype F] [DecidableEq F] in
private theorem projectiveDet_swap (a b : Option F) :
    projectiveDet b a = -projectiveDet a b := by
  cases a <;> cases b <;> simp [projectiveDet, neg_sub]

theorem projectiveTriple_cycle (a b c : Option F) :
    projectiveTriple b c a = projectiveTriple a b c := by
  unfold projectiveTriple
  congr 1
  ring

theorem projectiveTriple_swap (hneg : quadraticChar F (-1) = -1) (a b c : Option F) :
    projectiveTriple b a c = -projectiveTriple a b c := by
  unfold projectiveTriple
  rw [projectiveDet_swap a b, projectiveDet_swap c a, projectiveDet_swap b c]
  rw [show -projectiveDet a b * -projectiveDet c a * -projectiveDet b c =
        (-1 : F) * (projectiveDet a b * projectiveDet b c * projectiveDet c a) by ring]
  rw [map_mul, hneg, neg_one_mul]

/-- Each fixed ordered pair has zero sum in the third coordinate. -/
theorem projectiveTriple_sum_right (hF : ringChar F ≠ 2) (a b : Option F) :
    (∑ c : Option F, projectiveTriple a b c) = 0 := by
  rw [Fintype.sum_option]
  cases a with
  | none =>
    cases b with
    | none => simp [projectiveTriple, projectiveDet]
    | some b =>
      simp only [projectiveTriple, projectiveDet, mul_zero, MulChar.map_zero, zero_add]
      rw [← Equiv.sum_comp (Equiv.addRight b), ← quadraticChar_sum_zero (F := F) hF]
      apply sum_congr rfl
      intro c _
      change quadraticChar F (1 * (b - (c + b)) * (-1)) = _
      congr 1
      ring
  | some a =>
    cases b with
    | none =>
      simp only [projectiveTriple, projectiveDet, zero_mul, mul_zero, MulChar.map_zero, zero_add]
      rw [← Equiv.sum_comp (Equiv.subLeft a), ← quadraticChar_sum_zero (F := F) hF]
      apply sum_congr rfl
      intro c _
      simp only [Equiv.subLeft_apply]
      congr 1
      ring
    | some b =>
      by_cases hab : a = b
      · simp [hab, projectiveTriple, projectiveDet]
      let d := a - b
      have hd : d ≠ 0 := sub_ne_zero.mpr hab
      have hadd : (∑ c : F, projectiveTriple (some a) (some b) (some c)) =
          -quadraticChar F (-d) := by
        rw [← Equiv.sum_comp (Equiv.addRight a)]
        calc
          _ = ∑ c : F, quadraticChar F (-d) * quadraticChar F (c * (c + d)) := by
            apply sum_congr rfl
            intro c _
            simp only [projectiveTriple, projectiveDet, ← map_mul]
            change quadraticChar F ((a - b) * (b - (c + a)) * ((c + a) - a)) = _
            congr 1
            dsimp [d]
            ring
          _ = _ := by rw [← mul_sum, quadraticChar_shifted_pair_sum hF hd, mul_neg_one]
      rw [hadd]
      simp only [projectiveTriple, projectiveDet, mul_neg_one, mul_one,
        add_neg_cancel, d]

theorem projectiveTriple_translation_diagonal_sum :
    (∑ a : Option F, projectiveTriple (a.map (· + 1)) (a.map (· - 1)) a) =
      (Fintype.card F : ℤ) * quadraticChar F 2 := by
  rw [Fintype.sum_option]
  have h (a : F) :
      projectiveTriple ((some a).map (· + 1)) ((some a).map (· - 1)) (some a) =
        quadraticChar F 2 := by
    simp only [Option.map_some, projectiveTriple, projectiveDet]
    congr 1
    ring
  simp_rw [h]
  simp only [Option.map_none, projectiveTriple, projectiveDet, zero_mul,
    MulChar.map_zero, zero_add, sum_const, card_univ, nsmul_eq_mul]

private def translation (d : F) : Equiv.Perm (Option F) :=
  Equiv.optionCongr (Equiv.addRight d)

omit [Fintype F] [DecidableEq F] in
private theorem translation_apply (d : F) (a : Option F) :
    translation d a = a.map (· + d) := by
  cases a <;> rfl

private def Centered {X : Type*} [Fintype X] (f : X → X → X → ℤ) : Prop :=
  (∀ b c, ∑ a : X, f a b c = 0) ∧
    (∀ a c, ∑ b : X, f a b c = 0) ∧
    (∀ a b, ∑ c : X, f a b c = 0)

private theorem Centered.perm {X : Type*} [Fintype X] {f : X → X → X → ℤ}
    (hf : Centered f) (e₁ e₂ : Equiv.Perm X) :
    Centered (fun a b c => f (e₁ a) (e₂ b) c) := by
  refine ⟨fun b c => ?_, fun a c => ?_, fun a b => hf.2.2 (e₁ a) (e₂ b)⟩
  · exact (Equiv.sum_comp e₁ (fun a => f a (e₂ b) c)).trans (hf.1 (e₂ b) c)
  · exact (Equiv.sum_comp e₂ (fun b => f (e₁ a) b c)).trans (hf.2.1 (e₁ a) c)

omit [Field F] in
private theorem equality_centered : Centered (scaledEqualityTriple (X := Option F)) := by
  refine ⟨fun b c => ?_, scaledEqualityTriple_sum_middle, fun a b => ?_⟩
  · calc
      ∑ a : Option F, scaledEqualityTriple a b c =
          ∑ a : Option F, scaledEqualityTriple c a b :=
        sum_congr rfl fun a _ => scaledEqualityTriple_cycle c a b
      _ = 0 := scaledEqualityTriple_sum_middle c b
  · simp_rw [← scaledEqualityTriple_cycle a]
    exact scaledEqualityTriple_sum_middle b a

private theorem triple_centered (hF : ringChar F ≠ 2) : Centered (projectiveTriple (F := F)) := by
  refine ⟨fun b c => ?_, fun a c => ?_, projectiveTriple_sum_right hF⟩
  · simp_rw [← projectiveTriple_cycle]
    exact projectiveTriple_sum_right hF b c
  · calc
      ∑ b : Option F, projectiveTriple a b c =
          ∑ b : Option F, projectiveTriple c a b :=
        sum_congr rfl fun b _ => projectiveTriple_cycle c a b
      _ = 0 := projectiveTriple_sum_right hF c a

private theorem equality_translation_diagonal_sum (hF : ringChar F ≠ 2) :
    (∑ a : Option F, scaledEqualityTriple (a.map (· + 1)) (a.map (· - 1)) a) =
      ((Fintype.card F : ℤ) + 1) * Fintype.card F := by
  rw [Fintype.sum_option]
  have h (a : F) :
      scaledEqualityTriple ((some a).map (· + 1)) ((some a).map (· - 1)) (some a) = 2 := by
    have h₁ : a + 1 ≠ a := by
      intro ha
      have := add_left_cancel (ha.trans (add_zero a).symm)
      exact one_ne_zero this
    have h₂ : a - 1 ≠ a := by
      intro ha
      have hn := add_left_cancel ((sub_eq_add_neg a 1).symm ▸ ha.trans (add_zero a).symm)
      exact (neg_ne_zero.mpr one_ne_zero) hn
    have h₃ : a + 1 ≠ a - 1 := by
      intro ha
      rw [sub_eq_add_neg] at ha
      exact (Ring.neg_one_ne_one_of_char_ne_two hF) (add_left_cancel ha).symm
    simp [scaledEqualityTriple, delta, h₁, h₂, h₃, Ne.symm h₁]
  simp_rw [h]
  simp only [Option.map_none, scaledEqualityTriple, delta, ite_true, mul_one, sum_const,
    card_univ, Fintype.card_option, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
  ring

/-- The counting inner product `⟨nU, K(nU)⟩`, where `n = q+1`. -/
theorem scaledEqualityTriple_translation_correlation (hF : ringChar F ≠ 2) :
    (∑ c : Option F, ∑ a : Option F, ∑ b : Option F,
      scaledEqualityTriple a b c * scaledEqualityTriple (a.map (· + 1)) (b.map (· - 1)) c) =
        ((Fintype.card F : ℤ) + 1) ^ 3 * Fintype.card F := by
  have hc := (equality_centered (F := F)).perm (translation 1) (translation (-1))
  have h := scaledEqualityTriple_contract _ hc.1 hc.2.1 hc.2.2
  simp only [translation_apply, ← sub_eq_add_neg, Fintype.card_option, Nat.cast_add,
    Nat.cast_one] at h
  rw [h, equality_translation_diagonal_sum hF]
  ring

/-- The counting inner product `⟨nU, KT⟩`, where `n = q+1`. -/
theorem scaledEqualityTriple_projectiveTriple_translation_correlation (hF : ringChar F ≠ 2) :
    (∑ c : Option F, ∑ a : Option F, ∑ b : Option F,
      scaledEqualityTriple a b c * projectiveTriple (a.map (· + 1)) (b.map (· - 1)) c) =
        ((Fintype.card F : ℤ) + 1) ^ 2 * Fintype.card F * quadraticChar F 2 := by
  have hc := (triple_centered hF).perm (translation 1) (translation (-1))
  have h := scaledEqualityTriple_contract _ hc.1 hc.2.1 hc.2.2
  simp only [translation_apply, ← sub_eq_add_neg, Fintype.card_option, Nat.cast_add,
    Nat.cast_one] at h
  rw [h, projectiveTriple_translation_diagonal_sum, mul_assoc]

omit [Fintype F] [DecidableEq F] in
private theorem translation_symm_apply (d : F) (a : Option F) :
    (translation d).symm a = translation (-d) a := by
  apply (translation d).injective
  rw [Equiv.apply_symm_apply, translation_apply, translation_apply]
  cases a <;> simp [add_assoc]

private theorem pairing_reindex {X : Type*} [Fintype X]
    (f g : X → X → X → ℤ) (e₁ e₂ : Equiv.Perm X) :
    (∑ c : X, ∑ a : X, ∑ b : X, f a b c * g (e₁ a) (e₂ b) c) =
      ∑ c : X, ∑ a : X, ∑ b : X, g a b c * f (e₁.symm a) (e₂.symm b) c := by
  apply sum_congr rfl
  intro c _
  rw [← Equiv.sum_comp e₁.symm]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp e₂.symm]
  apply sum_congr rfl
  intro b _
  simp [mul_comm]

/-- The counting inner product `⟨T, K(nU)⟩`, where `n = q+1`. -/
theorem projectiveTriple_scaledEqualityTriple_translation_correlation (hF : ringChar F ≠ 2)
    (hneg : quadraticChar F (-1) = -1) :
    (∑ c : Option F, ∑ a : Option F, ∑ b : Option F,
      projectiveTriple a b c * scaledEqualityTriple (a.map (· + 1)) (b.map (· - 1)) c) =
        -(((Fintype.card F : ℤ) + 1) ^ 2 * Fintype.card F * quadraticChar F 2) := by
  have hre := pairing_reindex (projectiveTriple (F := F)) scaledEqualityTriple
    (translation 1) (translation (-1))
  simp only [translation_symm_apply, neg_neg, translation_apply, ← sub_eq_add_neg] at hre
  rw [hre]
  have hc := (triple_centered hF).perm (translation (-1)) (translation 1)
  have h := scaledEqualityTriple_contract _ hc.1 hc.2.1 hc.2.2
  simp only [translation_apply, ← sub_eq_add_neg, Fintype.card_option, Nat.cast_add,
    Nat.cast_one] at h
  rw [h]
  have hswap (a : Option F) : projectiveTriple (a.map (· - 1)) (a.map (· + 1)) a =
      -projectiveTriple (a.map (· + 1)) (a.map (· - 1)) a :=
    projectiveTriple_swap hneg _ _ _
  simp_rw [hswap, sum_neg_distrib]
  rw [projectiveTriple_translation_diagonal_sum, mul_neg, mul_assoc]

private theorem all_finite (hF : ringChar F ≠ 2)
    (hneg : quadraticChar F (-1) = -1) (c : F) :
    (∑ a : F, ∑ b : F, correlation (some a) (some b) (some c)) =
      (2 : ℤ) - Fintype.card F := by
  let ea : F ≃ F := (Equiv.neg F).trans (Equiv.addRight c)
  rw [← Equiv.sum_comp ea]
  calc
    _ = ∑ u : F, ∑ v : F,
          quadraticChar F (u * (u - 1) * v * (v - 1) * (u + v) * (u + v - 2)) := by
      apply sum_congr rfl
      intro u _
      rw [← Equiv.sum_comp (Equiv.addRight c)]
      apply sum_congr rfl
      intro v _
      simp only [correlation, projectiveTriple, translate_some, projectiveDet, ← map_mul]
      change quadraticChar F
        (((-u + c) - (v + c)) * ((v + c) - c) * (c - (-u + c)) *
        (((-u + c + 1) - (v + c + -1)) * ((v + c + -1) - c) * (c - (-u + c + 1)))) =
        _
      congr 1
      ring
    _ = _ := quadraticChar_six_factor_sum hF hneg

private theorem first_infinity (hF : ringChar F ≠ 2) (c : F) :
    (∑ b : F, correlation none (some b) (some c)) = -1 := by
  rw [← Equiv.sum_comp (Equiv.subLeft c), ← quadraticChar_shifted_pair_sum hF one_ne_zero]
  apply sum_congr rfl
  intro b _
  simp only [correlation, projectiveTriple, translate_none, translate_some, projectiveDet,
    Equiv.subLeft_apply, ← map_mul]
  congr 1
  ring

private theorem second_infinity (hF : ringChar F ≠ 2) (c : F) :
    (∑ a : F, correlation (some a) none (some c)) = -1 := by
  rw [← Equiv.sum_comp (Equiv.addRight c), ← quadraticChar_shifted_pair_sum hF one_ne_zero]
  apply sum_congr rfl
  intro a _
  simp only [correlation, projectiveTriple, translate_none, translate_some, projectiveDet, ← map_mul]
  change quadraticChar F
    (((-1) * 1 * (c - (a + c))) * ((-1) * 1 * (c - (a + c + 1)))) = _
  congr 1
  ring

private theorem third_infinity (hF : ringChar F ≠ 2) (a : F) :
    (∑ b : F, correlation (some a) (some b) none) = -1 := by
  have hd : (-2 : F) ≠ 0 := neg_ne_zero.mpr (Ring.two_ne_zero hF)
  rw [← Equiv.sum_comp (Equiv.addRight a), ← quadraticChar_shifted_pair_sum hF hd]
  apply sum_congr rfl
  intro b _
  simp only [correlation, projectiveTriple, translate_some, projectiveDet, ← map_mul]
  change quadraticChar F
    ((a - (b + a)) * (-1) * 1 * (((a + 1) - (b + a + -1)) * (-1) * 1)) = _
  congr 1
  ring

/-- The counting inner product `⟨T, KT⟩` for the specified affine translations. -/
theorem projectiveTriple_translation_correlation (hF : ringChar F ≠ 2)
    (hneg : quadraticChar F (-1) = -1) :
    (∑ c : Option F, ∑ a : Option F, ∑ b : Option F,
      projectiveTriple a b c * projectiveTriple (a.map (· + 1)) (b.map (· - 1)) c) =
        -((Fintype.card F : ℤ) + 1) * Fintype.card F := by
  simp_rw [sub_eq_add_neg]
  change (∑ c : Option F, ∑ a : Option F, ∑ b : Option F, correlation a b c) = _
  simp only [Fintype.sum_option, sum_add_distrib]
  have hab (c : Option F) : correlation none none c = 0 := by
    simp [correlation, projectiveTriple, projectiveDet]
  have hac (b : Option F) : correlation none b none = 0 := by
    simp [correlation, projectiveTriple, projectiveDet]
  have hbc (a : Option F) : correlation a none none = 0 := by
    simp [correlation, projectiveTriple, projectiveDet]
  simp only [hab, hac, hbc, sum_const_zero, zero_add, add_zero,
    third_infinity hF, first_infinity hF, second_infinity hF, all_finite hF hneg,
    sum_const, card_univ, nsmul_eq_mul]
  ring

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
