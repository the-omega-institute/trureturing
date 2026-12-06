/- GID: D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Count the flipped bits of finite-support Laurent-polynomial excitations. -/

import D5.S1.Dynamics.Symbolic.FractalExcitation.SeparatedSyndrome
import Mathlib.Algebra.Group.UniqueProds.VectorSpace
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.BigOperators

/-!
# Quantitative bounds for fractal excitations

The Laurent ring encodes finite configurations on the infinite lattice.
The graph estimate bounds every preimage of the iterated syndrome from below.
The configuration constructed in Appendix C of Perković–Placke supplies the upper bound.
-/

set_option autoImplicit false

namespace D5.S1.Dynamics.Symbolic.FractalExcitation

open scoped BigOperators
open AddMonoidAlgebra

abbrev Site := ℤ × ℤ
abbrev F₂ := ZMod 2
abbrev Laurent := AddMonoidAlgebra F₂ Site
abbrev Config (q : ℕ) := Fin q → Laurent

/-- The coefficient at the labelled position `(i, u)` is the coefficient of
`X^u` in component `i`. -/
noncomputable def labelled {q : ℕ} : Config q ≃+ ((Fin q × Site) →₀ F₂) where
  toFun v := (Finsupp.equivFunOnFinite.symm (fun i => (v i).coeff)).uncurry
  invFun v i := ofCoeff (v.curry i)
  left_inv v := by
    funext i
    simp only [Finsupp.curry_uncurry, Finsupp.coe_equivFunOnFinite_symm, ofCoeff_coeff]
  right_inv v := by
    ext x
    rfl
  map_add' v w := by
    ext x
    simp [Finsupp.uncurry_apply, coeff_add]

@[simp] private theorem labelled_apply {q : ℕ} (v : Config q) (x : Fin q × Site) :
    labelled v x = (v x.1).coeff x.2 := rfl

noncomputable def weight {q : ℕ} (v : Config q) : ℕ := (labelled v).support.card

def latticeDist (x y : Site) : ℕ :=
  max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

@[simp] private theorem latticeDist_self (x : Site) : latticeDist x x = 0 := by
  simp [latticeDist]

private theorem latticeDist_comm (x y : Site) : latticeDist x y = latticeDist y x := by
  unfold latticeDist
  rw [show y.1 - x.1 = -(x.1 - y.1) by omega,
    show y.2 - x.2 = -(x.2 - y.2) by omega]
  simp only [Int.natAbs_neg]

private theorem latticeDist_triangle (x y z : Site) :
    latticeDist x z ≤ latticeDist x y + latticeDist y z := by
  unfold latticeDist
  apply max_le
  · rw [show x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) by omega]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [show x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) by omega]
    exact (Int.natAbs_add_le _ _).trans
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

@[simp] private theorem latticeDist_add_left (a x y : Site) :
    latticeDist (a + x) (a + y) = latticeDist x y := by
  simp [latticeDist, add_sub_add_left_eq_sub]

private theorem one_le_dist_of_ne {x y : Site} (h : x ≠ y) :
    1 ≤ latticeDist x y := by
  by_contra! hlt
  have hx := (le_max_left (x.1 - y.1).natAbs (x.2 - y.2).natAbs).trans_lt hlt
  have hy := (le_max_right (x.1 - y.1).natAbs (x.2 - y.2).natAbs).trans_lt hlt
  exact h (Prod.ext (by omega) (by omega))

private theorem latticeDist_nsmul (n : ℕ) (x y : Site) :
    latticeDist (n • x) (n • y) = n * latticeDist x y := by
  change max ((n • x.1) - (n • y.1)).natAbs ((n • x.2) - (n • y.2)).natAbs = _
  simp only [latticeDist, nsmul_eq_mul, ← mul_sub, Int.natAbs_mul, Int.natAbs_natCast, mul_max]

noncomputable def monomial (u : Site) : Laurent := single u 1

@[simp] private theorem monomial_zero : monomial 0 = 1 := by
  exact (AddMonoidAlgebra.one_def).symm

private theorem monomial_mul (u v : Site) : monomial u * monomial v = monomial (u + v) := by
  simp [monomial, single_mul_single]

@[simp] private theorem labelled_monomial_smul {q : ℕ} (v : Config q) (u : Site)
    (x : Fin q × Site) : labelled (monomial u • v) x = labelled v (x.1, x.2 - u) := by
  simp [monomial, coeff_single_mul_apply, sub_eq_add_neg, add_comm]

private theorem nonzero_eq_one (a : F₂) (ha : a ≠ 0) : a = 1 := by
  apply ZMod.val_injective 2
  have hlt : a.val < 2 := a.val_lt
  have hne : a.val ≠ 0 := by
    intro h
    exact ha (ZMod.val_injective 2 (h.trans (ZMod.val_zero : (0 : F₂).val = 0).symm))
  have hone : a.val = 1 := by omega
  simpa [ZMod.val_one_eq_one_mod] using hone

private theorem sum_monomials (f : Laurent) : (∑ v ∈ f.coeff.support, monomial v) = f := by
  calc
    _ = f.coeff.sum single := by
      unfold Finsupp.sum
      apply Finset.sum_congr rfl
      intro v hv
      rw [nonzero_eq_one _ (Finsupp.mem_support_iff.mp hv)]
      rfl
    _ = f := sum_coeff_single f

private instance : CharP Laurent 2 where
  cast_eq_zero_iff n := by
    rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_eq_zero]
    exact CharP.cast_eq_zero_iff F₂ 2 n

private theorem frobenius_monomials (f : Laurent) (r : ℕ) :
    f ^ (2 ^ r) = ∑ v ∈ f.coeff.support, monomial ((2 ^ r : ℕ) • v) := by
  conv_lhs => rw [← sum_monomials f]
  rw [sum_pow_char_pow (R := Laurent) (p := 2) (n := r)]
  simp only [monomial, single_pow, one_pow]

private theorem frobenius_action {q : ℕ} (f : Laurent) (r : ℕ) (v : Config q) :
    f ^ (2 ^ r) • v = ∑ u ∈ f.coeff.support, monomial ((2 ^ r : ℕ) • u) • v := by
  rw [frobenius_monomials, Finset.sum_smul]

private def shift {q : ℕ} (u : Site) : (Fin q × Site) ≃ (Fin q × Site) where
  toFun x := (x.1, u + x.2)
  invFun x := (x.1, x.2 - u)
  left_inv x := by simp [add_comm u x.2]
  right_inv x := by simp [add_comm u (x.2 - u)]

private theorem translated_support {q : ℕ} (u : Site) (v : Config q) :
    (labelled (monomial u • v)).support = (labelled v).support.map (shift u).toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv, Finsupp.mem_support_iff, Finsupp.mem_support_iff,
    labelled_monomial_smul]
  rfl

@[simp] private theorem weight_translate {q : ℕ} (u : Site) (v : Config q) :
    weight (monomial u • v) = weight v := by
  simp [weight, translated_support]

private theorem weight_sum_le {q : ℕ} {T : Type*} (s : Finset T) (v : T → Config q) (w : ℕ)
    (hw : ∀ i ∈ s, weight (v i) ≤ w) :
    weight (∑ i ∈ s, v i) ≤ s.card * w := by
  classical
  rw [weight, map_sum]
  refine (Finset.card_le_card (t := s.biUnion fun i => (labelled (v i)).support) ?_).trans
    (Finset.card_biUnion_le_card_mul s _ w hw)
  intro x hx
  exact Finset.mem_biUnion.mpr (Finsupp.mem_support_finsetSum x hx)

/-- Coordinate diameter, with the supremum over labels implementing spatial projection. -/
noncomputable def diameter {m : ℕ} (e : Config m) : ℕ :=
  (labelled e).support.sup fun x =>
    (labelled e).support.sup fun y => latticeDist x.2 y.2

private theorem le_diameter {m : ℕ} {e : Config m} {x y : Fin m × Site}
    (hx : labelled e x ≠ 0) (hy : labelled e y ≠ 0) :
    latticeDist x.2 y.2 ≤ diameter e :=
  (Finset.le_sup (f := fun y => latticeDist x.2 y.2) (Finsupp.mem_support_iff.mpr hy)).trans
    (Finset.le_sup (f := fun z => (labelled e).support.sup
      fun y => latticeDist z.2 y.2) (Finsupp.mem_support_iff.mpr hx))

/-- The origin columns are the entries of the Laurent matrix, grouped by bit type. -/
noncomputable def radius {q m : ℕ} (H : Config q →ₗ[Laurent] Config m) : ℕ :=
  max 1 (Finset.univ.sup fun i : Fin q =>
    (labelled (H (Pi.single i 1))).support.sup fun x => latticeDist x.2 0)

private theorem origin_locality {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (i : Fin q) (x : Fin m × Site) (hx : labelled (H (Pi.single i 1)) x ≠ 0) :
    latticeDist x.2 0 ≤ radius H := by
  exact (Finset.le_sup (f := fun y => latticeDist y.2 0)
    (Finsupp.mem_support_iff.mpr hx)).trans
    ((Finset.le_sup (f := fun j : Fin q => (labelled (H (Pi.single j 1))).support.sup
      fun y => latticeDist y.2 0) (Finset.mem_univ i)).trans (le_max_right _ _))

/-- The same radius works on every translated single input bit. -/
private theorem universal_locality {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (b : Fin q × Site) (c : F₂) (x : Fin m × Site)
    (hx : labelled (H (labelled.symm (Finsupp.single b c))) x ≠ 0) :
    latticeDist x.2 b.2 ≤ radius H := by
  have hc : c ≠ 0 := by
    intro h
    exact hx (by simp [h])
  rw [nonzero_eq_one _ hc] at hx
  have translate_bit : labelled.symm (Finsupp.single b 1) =
      monomial b.2 • (Pi.single b.1 1 : Config q) := by
    apply labelled.injective
    ext x
    rw [AddEquiv.apply_symm_apply, labelled_monomial_smul, labelled_apply]
    by_cases hi : x.1 = b.1
    · have he : x = b ↔ x.2 = b.2 := ⟨fun h => congrArg Prod.snd h, Prod.ext hi⟩
      simp [Finsupp.single_apply, hi, he, eq_comm (a := b), AddMonoidAlgebra.one_def,
        coeff_single, eq_comm (a := (0 : Site)), sub_eq_zero]
    · have hn : b ≠ x := fun h => hi (congrArg Prod.fst h.symm)
      simp [Ne.symm hi, hn]
  rw [translate_bit, map_smul, labelled_monomial_smul] at hx
  simpa [latticeDist] using origin_locality H b.1 (x.1, x.2 - b.2) hx

private theorem separated_translates {m : ℕ} (e : Config m) (n : ℕ)
    {u v : Site} (huv : u ≠ v) {x y : Fin m × Site}
    (hx : labelled (monomial (n • u) • e) x ≠ 0)
    (hy : labelled (monomial (n • v) • e) y ≠ 0) :
    n - diameter e ≤ latticeDist x.2 y.2 := by
  rw [labelled_monomial_smul] at hx hy
  let a := x.2 - n • u
  let b := y.2 - n • v
  have hab : latticeDist b a ≤ diameter e := le_diameter hy hx
  have hu : n • u + a = x.2 := by simp [a]
  have hv : n • v + b = y.2 := by simp [b]
  have scale : n ≤ latticeDist (n • u) (n • v) := by
    rw [latticeDist_nsmul]
    simpa using Nat.mul_le_mul_left n (one_le_dist_of_ne huv)
  have h := latticeDist_triangle x.2 y.2 (n • v + a)
  have hshift : latticeDist x.2 (n • v + a) = latticeDist (n • u) (n • v) := by
    rw [← hu, add_comm (n • u) a, add_comm (n • v) a, latticeDist_add_left]
  have heq : latticeDist y.2 (n • v + a) = latticeDist b a := by
    conv_lhs => rw [← hv]
    exact latticeDist_add_left _ _ _
  rw [hshift, heq] at h
  omega

private theorem translate_outside_range {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (e : Config m) (he : e ∉ Set.range H) (u : Site) :
    monomial u • e ∉ Set.range H := by
  rintro ⟨v, hv⟩
  apply he
  refine ⟨monomial (-u) • v, ?_⟩
  rw [map_smul, hv, smul_smul, monomial_mul, neg_add_cancel, monomial_zero, one_smul]

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance : TwoUniqueSums ℤ :=
  TwoUniqueSums.of_injective_addHom (Int.castAddHom ℚ).toAddHom
    (fun _ _ h => Int.cast_injective (α := ℚ) h) inferInstance

theorem nonzero_witness {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (f : Laurent) (p : Config q) (e : Config m)
    (hf : f ≠ 0) (hp : H p = f • e) (he : e ∉ Set.range H) :
    e ≠ 0 ∧ p ≠ 0 := by
  have hne : e ≠ 0 := by
    rintro rfl
    exact he ⟨0, map_zero H⟩
  refine ⟨hne, ?_⟩
  rintro rfl
  apply hne
  funext i
  have hi : f * e i = 0 := by
    simpa using (congrFun hp i).symm
  exact (mul_eq_zero.mp hi).resolve_left hf

theorem generator_card_ge_two {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (f : Laurent) (p : Config q) (e : Config m)
    (hf : f ≠ 0) (hp : H p = f • e) (he : e ∉ Set.range H) :
    2 ≤ f.coeff.support.card := by
  classical
  obtain ⟨v, hv⟩ : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hf (coeff_injective (by simpa using h)))
  by_contra! hlt
  have hall : ∀ x ∈ f.coeff.support, x = v := by
    intro x hx
    by_contra h
    exact (Nat.not_le_of_lt hlt) (Finset.one_lt_card.mpr ⟨x, hx, v, hv, h⟩)
  have hone : f = monomial v := by
    rw [← sum_monomials f]
    exact Finset.sum_eq_single_of_mem v hv (fun x hx h => (h (hall x hx)).elim)
  exact translate_outside_range H e he v ⟨p, hone ▸ hp⟩

private theorem weight_constructed {q : ℕ} (f : Laurent) (p : Config q) (r : ℕ) :
    weight (f ^ (2 ^ r - 1) • p) ≤ weight p * f.coeff.support.card ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hn : 0 < (2 : ℕ) ^ r := pow_pos (by omega) _
      have hsplit : (2 : ℕ) ^ (r + 1) - 1 = 2 ^ r + (2 ^ r - 1) := by
        rw [pow_succ, Nat.mul_two]
        omega
      rw [hsplit, pow_add, mul_smul, frobenius_action]
      calc
        _ ≤ f.coeff.support.card * weight (f ^ (2 ^ r - 1) • p) :=
          weight_sum_le _ _ _ (by intros; rw [weight_translate])
        _ ≤ f.coeff.support.card * (weight p * f.coeff.support.card ^ r) :=
          Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ac_rfl

private theorem constructed_syndrome {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (f : Laurent) (p : Config q) (e : Config m) (hp : H p = f • e) (r : ℕ) :
    H (f ^ (2 ^ r - 1) • p) = f ^ (2 ^ r) • e := by
  have hn : 0 < (2 : ℕ) ^ r := pow_pos (by omega) _
  rw [map_smul, hp, smul_smul, ← pow_succ, Nat.sub_add_cancel hn]

/-- All quantifiers in the registered two bounds, at arbitrary finite ranks. -/
theorem remark_2_11_bounds {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (f : Laurent) (p : Config q) (e : Config m)
    (hf : f ≠ 0) (hp : H p = f • e) (he : e ∉ Set.range H) (r : ℕ) :
    H (f ^ (2 ^ r - 1) • p) = f ^ (2 ^ r) • e ∧
    weight (f ^ (2 ^ r - 1) • p) ≤ weight p * f.coeff.support.card ^ r ∧
    (diameter e < 2 ^ r → ∀ Q : Config q, H Q = f ^ (2 ^ r) • e →
      2 ^ r ≤ diameter e + 2 * radius H * weight Q) := by
  refine ⟨constructed_syndrome H f p e hp r, weight_constructed f p r, ?_⟩
  intro hn Q hQ
  classical
  let T := labelled.toAddMonoidHom.comp (H.toAddMonoidHom.comp labelled.symm.toAddMonoidHom)
  let block (u : Site) := labelled (monomial ((2 ^ r : ℕ) • u) • e)
  obtain ⟨i, hi⟩ : f.coeff.support.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) (generator_card_ge_two H f p e hf hp he))
  have hT : T (labelled Q) = ∑ j ∈ f.coeff.support, block j := by
    change labelled (H (labelled.symm (labelled Q))) = _
    rw [AddEquiv.symm_apply_apply, hQ, frobenius_action, map_sum]
  have hobstruction : block i ∉ Set.range T := by
    rintro ⟨v, hv⟩
    apply translate_outside_range H e he ((2 ^ r : ℕ) • i)
    exact ⟨labelled.symm v, labelled.injective hv⟩
  have hlocal : ∀ b c x y, T (Finsupp.single b c) x ≠ 0 →
      T (Finsupp.single b c) y ≠ 0 → latticeDist x.2 y.2 ≤ 2 * radius H := by
    intro b c x y hx hy
    have hx' := universal_locality H b c x hx
    have hy' := universal_locality H b c y hy
    rw [latticeDist_comm y.2 b.2] at hy'
    exact (latticeDist_triangle _ b.2 _).trans (by omega)
  have hbound := separated_preimage_bound T Prod.snd latticeDist latticeDist_self
    latticeDist_triangle (2 * radius H) (2 ^ r - diameter e) hlocal f.coeff.support
    block i hi hobstruction (fun j _ k _ hjk x y hx hy =>
      separated_translates e _ hjk hx hy) (Nat.sub_pos_of_lt hn) (labelled Q) hT
  change 2 ^ r - diameter e ≤ 2 * radius H * weight Q at hbound
  omega

/-- The energy bound holds even while translated copies overlap. -/
theorem syndrome_weight_le {m : ℕ} (f : Laurent) (e : Config m) (r : ℕ) :
    weight (f ^ (2 ^ r) • e) ≤ f.coeff.support.card * weight e := by
  rw [frobenius_action]
  apply weight_sum_le
  intro i _
  rw [weight_translate]

/-- Once the spatial translates are separated, all labelled checks survive. -/
theorem separated_syndrome_weight {m : ℕ} (f : Laurent) (e : Config m) (r : ℕ)
    (hn : diameter e < 2 ^ r) :
    weight (f ^ (2 ^ r) • e) = f.coeff.support.card * weight e := by
  classical
  let blocks (u : Site) := labelled (monomial ((2 ^ r : ℕ) • u) • e)
  have hd : ∀ i j, i ≠ j → Disjoint (blocks i).support (blocks j).support := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have h := separated_translates e _ hij
      (Finsupp.mem_support_iff.mp hxi) (Finsupp.mem_support_iff.mp hxj)
    rw [latticeDist_self] at h
    omega
  have hs : weight (f ^ (2 ^ r) • e) = (f.coeff.support.biUnion
      fun i => (blocks i).support).card := by
    rw [weight, frobenius_action, map_sum]
    exact congrArg Finset.card (Finsupp.support_sum_eq_biUnion _ hd)
  rw [hs, Finset.card_biUnion (fun i _ j _ hij => hd i j hij)]
  change (∑ i ∈ f.coeff.support, weight (monomial ((2 ^ r : ℕ) • i) • e)) = _
  simp

/-- A nonzero multiplier annihilating a nonzero cokernel class. -/
def FractalGenerator {q m : ℕ} (H : Config q →ₗ[Laurent] Config m) (f : Laurent) : Prop :=
  f ≠ 0 ∧ ∃ p e, H p = f • e ∧ e ∉ Set.range H

/-- A uniform exponential lower bound after the translated blocks separate. -/
theorem weight_lower_exponential {q m : ℕ} (H : Config q →ₗ[Laurent] Config m)
    (f : Laurent) (p : Config q) (e : Config m)
    (hf : f ≠ 0) (hp : H p = f • e) (he : e ∉ Set.range H) (r : ℕ)
    (hr : max 1 (2 * diameter e) ≤ 2 ^ r)
    (Q : Config q) (hQ : H Q = f ^ (2 ^ r) • e) :
    2 ^ r ≤ 4 * radius H * weight Q := by
  have hn := max_le_iff.mp hr
  have hsep : diameter e < (2 : ℕ) ^ r := by omega
  have hlower := (remark_2_11_bounds H f p e hf hp he r).2.2 hsep Q hQ
  have hmul : 4 * radius H * weight Q = 2 * (2 * radius H * weight Q) := by
    simp only [← Nat.mul_assoc]
  rw [hmul]
  omega

end D5.S1.Dynamics.Symbolic.FractalExcitation
