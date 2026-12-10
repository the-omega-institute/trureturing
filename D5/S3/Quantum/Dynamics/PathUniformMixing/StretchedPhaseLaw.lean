/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.RingTheory.RootsOfUnity.Complex]
   utility: none
   digest: A finite phase law with exact stretched moments and block product one. -/

module

public import D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Prod
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! The grouped and permuted branches for path phases at powers of odd integers. -/

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw

open PrimePowerRelations

/-- The uniform average of a complex readout on a finite sample space. -/
private noncomputable def average {A : Type*} [Fintype A] (f : A → ℂ) : ℂ :=
  (∑ a, f a) / Fintype.card A

private theorem average_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : B → ℂ) : average (fun a => f (e a)) = average f := by
  simp only [average, e.sum_comp, Fintype.card_congr e]

private theorem average_const {A : Type*} [Fintype A] [Nonempty A] (c : ℂ) :
    average (fun _ : A => c) = c := by
  simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem average_mul_const {A : Type*} [Fintype A] (f : A → ℂ) (c : ℂ) :
    average (fun a => f a * c) = average f * c := by
  rw [average, ← Finset.sum_mul, average, mul_div_right_comm]

private theorem average_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℂ) :
    average f = average (fun b => average (fun a => f (a, b))) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type_right,
    ← Finset.sum_div, div_div]

/-- The coordinate readouts at two distinct positions factor under independent uniform draws. -/
private theorem average_independent {G A : Type*} [Fintype G] [Fintype A] [Nonempty A]
    [DecidableEq G] {i j : G} (hij : i ≠ j) (f g : A → ℂ) :
    average (fun draw : G → A => f (draw i) * g (draw j)) = average f * average g := by
  let ei := Equiv.funSplitAt i A
  let ej := Equiv.funSplitAt (⟨j, hij.symm⟩ : {k : G // k ≠ i}) A
  let e := ei.trans (Equiv.prodCongr (Equiv.refl A) ej)
  have hf (draw : G → A) : (e draw).1 = draw i ∧ (e draw).2.1 = draw j := ⟨rfl, rfl⟩
  calc
    _ = average (fun draw : A × (A × ({k : {k : G // k ≠ i} // k ≠ ⟨j, hij.symm⟩} → A)) =>
          f draw.1 * g draw.2.1) := by
      rw [← average_equiv e]
      rfl
    _ = _ := by
      rw [average_prod]
      simp only [average_mul_const]
      rw [average_prod]
      simp only [average_const, ← average_mul_const, mul_comm (average f)]

/-- The marginal at one coordinate of independent uniform draws is uniform. -/
private theorem average_marginal {G A : Type*} [Fintype G] [Fintype A] [Nonempty A]
    [DecidableEq G] (i : G) (f : A → ℂ) :
    average (fun draw : G → A => f (draw i)) = average f := by
  calc
    _ = average (fun draw : A × ({j : G // j ≠ i} → A) => f draw.1) :=
      average_equiv (Equiv.funSplitAt i A) _
    _ = _ := by rw [average_prod]; simp only [average_const]

private theorem perm_exists_pair {I : Type*} {i j a b : I}
    (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm I, σ i = a ∧ σ j = b := by
  classical
  let τ := Equiv.swap i a
  have hi : τ i = a := Equiv.swap_apply_left _ _
  have hj : a ≠ τ j := hi ▸ fun h => hij (τ.injective h)
  refine ⟨τ.trans (Equiv.swap (τ j) b), ?_, ?_⟩
  · simp only [Equiv.trans_apply, hi, Equiv.swap_apply_of_ne_of_ne hj hab]
  · exact Equiv.swap_apply_left _ _

/-- The image of one label under a uniform permutation is uniform. -/
private theorem average_perm_marginal {I : Type*} [Fintype I] [DecidableEq I] (z : I → ℂ)
    (i : I) : average (fun σ : Equiv.Perm I => z (σ i)) = average z := by
  have hconst (j : I) :
      average (fun σ : Equiv.Perm I => z (σ j)) = average (fun σ : Equiv.Perm I => z (σ i)) := by
    simpa only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using
      average_equiv (Equiv.mulRight (Equiv.swap i j)) (fun σ : Equiv.Perm I => z (σ i))
  have hn : (Fintype.card I : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  apply (eq_div_iff hn).2
  calc
    _ = ∑ j : I, average (fun σ : Equiv.Perm I => z (σ j)) := by
      simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = _ := by
      simp only [average, ← Finset.sum_div]
      rw [Finset.sum_comm]
      simp only [Equiv.sum_comp]
      exact average_const _

/-- Averaging a product of two labelled entries over uniform permutations gives the
uniform ordered-distinct-pair moment. Repeated values can carry distinct labels. -/
private theorem average_perm_conj {I : Type*} [Fintype I] [DecidableEq I] (z : I → ℂ)
    (hunit : ∀ i, z i * conj (z i) = 1) {i j : I} (hij : i ≠ j) :
    average (fun σ : Equiv.Perm I => z (σ i) * conj (z (σ j))) =
      ((∑ a, z a) * conj (∑ a, z a) - Fintype.card I) /
        ((Fintype.card I : ℂ) * (Fintype.card I - 1)) := by
  let moment (a b : I) := average (fun σ : Equiv.Perm I => z (σ a) * conj (z (σ b)))
  have hconst {a b : I} (hab : a ≠ b) : moment a b = moment i j := by
    obtain ⟨τ, hτi, hτj⟩ := perm_exists_pair hij hab
    simpa only [moment, Equiv.coe_mulRight, Equiv.Perm.mul_apply, hτi, hτj] using
      (average_equiv (Equiv.mulRight τ) (fun σ : Equiv.Perm I => z (σ i) * conj (z (σ j))))
  have hdiag (a : I) : moment a a = 1 := by
    simp only [moment, hunit, average_const]
  have hrow (a : I) : ∑ b, moment a b =
      1 + ((Fintype.card I : ℂ) - 1) * moment i j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag]
    rw [Finset.sum_congr rfl (g := fun _ => moment i j) (fun b hb =>
      hconst (Finset.mem_erase.mp hb).1.symm)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩)]
    simp only [Nat.cast_one]
  have hall : ∑ a, ∑ b, moment a b =
      (Fintype.card I : ℂ) * (1 + ((Fintype.card I : ℂ) - 1) * moment i j) := by
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htotal : ∑ a, ∑ b, moment a b = (∑ a, z a) * conj (∑ a, z a) := by
    simp only [moment, average, ← Finset.sum_div]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I))
      (t := (Finset.univ : Finset (Equiv.Perm I)))]
    simp_rw [← Finset.mul_sum, ← map_sum, ← Finset.sum_mul]
    simp only [Equiv.sum_comp]
    exact average_const _
  have hcard : 1 < Fintype.card I := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
  have hc : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc' : (Fintype.card I : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show Fintype.card I ≠ 1 by omega)
  change moment i j = _
  rw [eq_div_iff (mul_ne_zero hc hc'), ← htotal, hall]
  ring

/-- At stretch parameter stretch the grouped branch occurs with probability x and its
permutation subbranch has conditional probability α. -/
private theorem strict_weights {p b s : ℝ} (hp : 1 < p) (hs : 2 * s = p - 1)
    (hb : s < b) :
    let n := b + s
    let m := p * b + s
    let L := 2 * m / (p * n + 2 * s)
    let stretch := (1 + L) / 2
    let x := (1 - stretch * s / m) / p
    let α := stretch * n / (2 * m * x)
    1 < L ∧ 1 < stretch ∧ 0 < x ∧ x < 1 ∧ 0 < α ∧ α < 1 ∧
      x + (1 - x) * (-1 / (p - 1)) = -stretch / (2 * m) ∧
      x * α * (-1 / n) = -stretch / (2 * m) := by
  intro n m L stretch x α
  have hp0 : 0 < p := by linarith
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := hs0.trans hb
  have hn : 0 < n := add_pos hb0 hs0
  have hm : 0 < m := add_pos (mul_pos hp0 hb0) hs0
  have hd : 0 < p * n + 2 * s := by positivity
  have hL : 1 < L := by
    apply (lt_div_iff₀ hd).2
    have hg := mul_pos hp0 (sub_pos.mpr hb)
    dsimp [n, m] at *
    nlinarith
  have hl : 1 < stretch := by dsimp [stretch]; linarith
  have hlL : stretch < L := by dsimp [stretch]; linarith
  have hl0 : 0 < stretch := by linarith
  have hbudget : stretch * (p * n + 2 * s) < 2 * m := (lt_div_iff₀ hd).mp hlL
  have hxform : p * x = 1 - stretch * s / m := by
    dsimp [x]
    field_simp
  have hbudget' : stretch * n < 2 * m * x := by
    apply lt_of_mul_lt_mul_left (a := p) _ hp0.le
    calc
      p * (stretch * n) < 2 * m - 2 * (stretch * s) := by linarith only [hbudget]
      _ = (2 * m) * (p * x) := by rw [hxform]; field_simp
      _ = p * (2 * m * x) := by ring
  have hx0 : 0 < x := by
    have hmx : 0 < 2 * m * x := (mul_pos hl0 hn).trans hbudget'
    exact pos_of_mul_pos_right hmx (by positivity : 0 ≤ 2 * m)
  have hx1 : x < 1 := by
    change (1 - stretch * s / m) / p < 1
    apply (div_lt_iff₀ hp0).2
    have hz : 0 < stretch * s / m := by positivity
    linarith
  have ha0 : 0 < α := div_pos (by positivity) (by positivity)
  have ha1 : α < 1 := (div_lt_one (by positivity : 0 < 2 * m * x)).2 hbudget'
  refine ⟨hL, hl, hx0, hx1, ha0, ha1, ?_, ?_⟩
  · calc
      x + (1 - x) * (-1 / (p - 1)) = (p * x - 1) / (p - 1) := by
        field_simp [sub_ne_zero.mpr hp.ne']
        ring
      _ = -stretch / (2 * m) := by
        rw [hxform, ← hs]
        field_simp
        ring
  · dsimp [α]
    field_simp

private structure Law (X : Type) where
  count : ℕ
  weight : Fin count → ℝ
  nonneg : ∀ a, 0 ≤ weight a
  mass : ∑ a, weight a = 1
  point : Fin count → X

private noncomputable def Law.expect {X : Type} (law : Law X) (readout : X → ℂ) : ℂ :=
  ∑ a, (law.weight a : ℂ) * readout (law.point a)

private noncomputable def uniform {A X : Type} [Fintype A] [Nonempty A]
    (f : A → X) : Law X where
  count := Fintype.card A
  weight := fun _ => (Fintype.card A : ℝ)⁻¹
  nonneg := fun _ => by positivity
  mass := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  point := f ∘ (Fintype.equivFin A).symm

private theorem uniform_expect {A X : Type} [Fintype A] [Nonempty A]
    (f : A → X) (g : X → ℂ) : (uniform f).expect g = average (g ∘ f) := by
  simp only [Law.expect, uniform, Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.mul_sum, average, div_eq_mul_inv, mul_comm]
  congr 1
  exact (Fintype.equivFin A).symm.sum_comp (g ∘ f)

private noncomputable def mix {X : Type} (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (first second : Law X) : Law X where
  count := first.count + second.count
  weight := Sum.elim (fun a => x * first.weight a) (fun a => (1 - x) * second.weight a) ∘
    finSumFinEquiv.symm
  nonneg := fun a => by
    rcases h : finSumFinEquiv.symm a with i | j
    · simpa only [Function.comp_apply, h, Sum.elim_inl] using mul_nonneg hx (first.nonneg i)
    · simpa only [Function.comp_apply, h, Sum.elim_inr] using
        mul_nonneg (sub_nonneg.mpr hx') (second.nonneg j)
  mass := by
    rw [← Equiv.sum_comp (finSumFinEquiv : Fin first.count ⊕ Fin second.count ≃ _)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, first.mass, second.mass, mul_one,
      add_sub_cancel]
  point := Sum.elim first.point second.point ∘ finSumFinEquiv.symm

private theorem mix_expect {X : Type} (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (first second : Law X) (g : X → ℂ) :
    (mix x hx hx' first second).expect g =
      x * first.expect g + (1 - x) * second.expect g := by
  let u := mix x hx hx' first second
  let f (a : Fin (first.count + second.count)) : ℂ := (u.weight a : ℂ) * g (u.point a)
  change (∑ a, f a) = _
  rw [← (finSumFinEquiv : Fin first.count ⊕ Fin second.count ≃ _).sum_comp f]
  simp only [f, u, Law.expect, mix, Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    mul_assoc, ← Finset.mul_sum]

private theorem mix_support {X : Type} {P : X → Prop} (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (first second : Law X) (hfirst : ∀ a, P (first.point a))
    (hsecond : ∀ a, P (second.point a)) : ∀ a, P ((mix x hx hx' first second).point a) := by
  intro a
  change P (Sum.elim first.point second.point (finSumFinEquiv.symm a))
  cases finSumFinEquiv.symm a with
  | inl i => exact hfirst i
  | inr j => exact hsecond j

private noncomputable def root {p : ℕ} (ζ : ℂ) (a : Fin p) : ℂ := ζ ^ a.val

private theorem root_pow {p : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : Fin p) :
    root ζ a ^ p = 1 := by rw [root, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

private theorem root_norm {p : ℕ} (hp : p ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : Fin p) :
    ‖root ζ a‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (root_pow hζ a) hp

private theorem root_unit {p : ℕ} (hp : p ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : Fin p) :
    root ζ a * conj (root ζ a) = 1 := by simp only [Complex.mul_conj', root_norm hp hζ, Complex.ofReal_one, one_pow]

private theorem root_sum {p : ℕ} (hp : 1 < p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∑ a : Fin p, root ζ a = 0 := by
  rw [show (fun a : Fin p => root ζ a) = fun a => ζ ^ a.val from rfl,
    Fin.sum_univ_eq_sum_range]
  exact hζ.geom_sum_eq_zero hp

private theorem root_sum_sq {p : ℕ} (hp : 1 < p) (hpodd : Odd p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) : ∑ a : Fin p, root ζ a ^ 2 = 0 := by
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.2
    (fun hd => (Nat.not_even_iff_odd.mpr hpodd) (even_iff_two_dvd.mpr hd))
  have he (a : Fin p) : root ζ a ^ 2 = root (ζ ^ 2) a := by
    rw [root, root, ← pow_mul, ← pow_mul, mul_comm]
  simp only [he, root_sum hp (hζ.pow_of_coprime 2 hcop)]

private theorem root_prod {p : ℕ} (hpodd : Odd p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∏ a : Fin p, root ζ a = 1 := by
  obtain ⟨s, hs⟩ := hpodd
  have hsum : ∑ a : Fin p, a.val = p * s := by
    rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => n), Finset.sum_range_id, show p - 1 = 2 * s by omega]
    rw [show p * (2 * s) = (p * s) * 2 by ring, Nat.mul_div_cancel _ (by decide)]
  simp only [root, Finset.prod_pow_eq_pow_sum, hsum, pow_mul, hζ.pow_eq_one, one_pow]

private abbrev Slot (b p s : ℕ) := (Fin b × Fin p) ⊕ Fin s
private abbrev Group (b s : ℕ) := Fin b ⊕ Fin s

private def groupOf {b p s : ℕ} : Slot b p s → Group b s :=
  Sum.elim (fun a => .inl a.1) Sum.inr

private noncomputable def dispersedRoot {b p s : ℕ} (ζ : ℂ) (i : Slot b p s) :
    Fin p × Equiv.Perm (Fin p) → ℂ :=
  match i with
  | .inl (_, a) => fun draw => root ζ (draw.2 a)
  | .inr _ => fun draw => root ζ draw.1

private noncomputable def dispersed {b p s : ℕ} (ζ : ℂ)
    (draw : Group b s → Fin p × Equiv.Perm (Fin p)) (i : Slot b p s) : ℂ :=
  dispersedRoot ζ i (draw (groupOf i))

private theorem dispersed_mean {b p s : ℕ} [Nonempty (Fin p)] (hp : 1 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (i : Slot b p s) :
    average (dispersedRoot ζ i) = 0 := by
  cases i with
  | inl u =>
    change average (fun v : Fin p × Equiv.Perm (Fin p) => root ζ (v.2 u.2)) = 0
    rw [average_prod]
    simp only [average_const]
    rw [average_perm_marginal]
    simp only [average, root_sum hp hζ, zero_div]
  | inr u =>
    change average (fun v : Fin p × Equiv.Perm (Fin p) => root ζ v.1) = 0
    rw [average_prod]
    have hz : average (root ζ : Fin p → ℂ) = 0 := by
      simp only [average, root_sum hp hζ, zero_div]
    simp only [hz, average_const]

private theorem dispersed_moment {b p s : ℕ} [Nonempty (Fin p)] (hp : 1 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {i j : Slot b p s} (hij : i ≠ j) :
    average (fun draw : Group b s → Fin p × Equiv.Perm (Fin p) =>
      dispersed ζ draw i * conj (dispersed ζ draw j)) =
      if groupOf i = groupOf j then -1 / ((p : ℂ) - 1) else 0 := by
  split_ifs with hgroup
  · have hblock : ∃ (r : Fin b) (a d : Fin p), i = .inl (r, a) ∧ j = .inl (r, d) ∧ a ≠ d := by
      rcases i with ⟨r, a⟩ | i <;> rcases j with ⟨r', d⟩ | j <;> simp [groupOf] at hgroup
      · subst r'
        exact ⟨r, a, d, rfl, rfl, fun h => hij (by rw [h])⟩
      · exact (hij (congrArg Sum.inr hgroup)).elim
    obtain ⟨r, a, d, rfl, rfl, had⟩ := hblock
    change average (fun draw : Group b s → Fin p × Equiv.Perm (Fin p) =>
      root ζ ((draw (.inl r)).2 a) * conj (root ζ ((draw (.inl r)).2 d))) = _
    rw [average_marginal (Sum.inl r : Group b s)
      (fun draw : Fin p × Equiv.Perm (Fin p) => root ζ (draw.2 a) * conj (root ζ (draw.2 d)))]
    rw [average_prod]
    simp only [average_const]
    rw [average_perm_conj (root ζ) (root_unit (by omega) hζ) had,
      root_sum hp hζ, map_zero, zero_mul, zero_sub, Fintype.card_fin]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  · change average (fun draw : Group b s → Fin p × Equiv.Perm (Fin p) =>
      dispersedRoot ζ i (draw (groupOf i)) * conj (dispersedRoot ζ j (draw (groupOf j)))) = _
    rw [average_independent hgroup (dispersedRoot ζ i) (fun u => conj (dispersedRoot ζ j u)),
      dispersed_mean hp hζ, zero_mul]

private abbrev Missing (t p : ℕ) [NeZero p] := (Fin t × Fin p) ⊕ {a : Fin p // a ≠ 0}

private noncomputable def missingRoot {t p : ℕ} [NeZero p] (ζ : ℂ) : Missing t p → ℂ :=
  Sum.elim (fun a => root ζ a.2) (fun a => root ζ a.val)

private theorem missing_card {t p : ℕ} [NeZero p] :
    Fintype.card (Missing t p) = t * p + (p - 1) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

private theorem missing_sum {t p : ℕ} [NeZero p] (hp : 1 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) : ∑ a : Missing t p, missingRoot ζ a = -1 := by
  have h := Fintype.sum_eq_add_sum_compl (0 : Fin p) (root ζ)
  rw [root_sum hp hζ, show root ζ (0 : Fin p) = 1 by simp [root]] at h
  rw [Finset.sum_subtype (p := fun a : Fin p => a ≠ 0) ({0}ᶜ : Finset (Fin p)) (fun a => by simp) (root ζ)] at h
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [missingRoot, Sum.elim_inl, Sum.elim_inr, root_sum hp hζ, Finset.sum_const_zero, zero_add]
  linear_combination -h

private theorem grouped_independent {b p s : ℕ} [Nonempty (Fin p)] (hp : 1 < p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (i j : Group b s) :
    average (fun draw : Group b s → Fin p => root ζ (draw i) * conj (root ζ (draw j))) =
      if i = j then 1 else 0 := by
  split_ifs with hij
  · subst j
    simp only [root_unit (by omega) hζ, average_const]
  · rw [average_independent hij (root ζ) (fun u => conj (root ζ u)), show average (root ζ : Fin p → ℂ) = 0 by
      simp [average, root_sum hp hζ], zero_mul]

private theorem grouped_permuted {G : Type} [Fintype G] [DecidableEq G] {t p : ℕ}
    [NeZero p] {ζ : ℂ} (hp : 1 < p) (hζ : IsPrimitiveRoot ζ p) (hG : 1 < Fintype.card G)
    (e : G ≃ Missing t p) (i j : G) :
    average (fun draw : Equiv.Perm (Missing t p) =>
      missingRoot ζ (draw (e i)) * conj (missingRoot ζ (draw (e j)))) =
      if i = j then 1 else -1 / (Fintype.card G : ℂ) := by
  have hu (a : Missing t p) : missingRoot ζ a * conj (missingRoot ζ a) = 1 := by
    cases a <;> exact root_unit (by omega) hζ _
  split_ifs with hij
  · subst j
    simp only [hu, average_const]
  · rw [average_perm_conj _ hu (e.injective.ne hij), missing_sum hp hζ, ← Fintype.card_congr e]
    simp only [map_neg, map_one, neg_mul_neg, one_mul]
    have h1 : (Fintype.card G : ℂ) - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast (show Fintype.card G ≠ 1 by omega)
    have h0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring

private def good {b p s : ℕ} (z : Slot b p s → ℂ) : Prop :=
  (∀ i, z i ^ p = 1) ∧ ∀ r : Fin b, ∏ a : Fin p, z (.inl (r, a)) = 1

private theorem good_grouped {b p s : ℕ} {z : Group b s → ℂ}
    (h : ∀ i, z i ^ p = 1) : good (p := p) (z ∘ groupOf) := by
  refine ⟨fun i => h _, fun r => ?_⟩
  change (∏ _ : Fin p, z (.inl r)) = 1
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h (.inl r)

private theorem good_dispersed {b p s : ℕ} {ζ : ℂ} (hpodd : Odd p)
    (hζ : IsPrimitiveRoot ζ p) (draw : Group b s → Fin p × Equiv.Perm (Fin p)) :
    good (dispersed ζ draw) := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · cases i <;> exact root_pow hζ _
  · change (∏ a : Fin p, root ζ ((draw (.inl r)).2 a)) = 1
    exact (Equiv.prod_comp (draw (.inl r)).2 (root ζ)).trans (root_prod hpodd hζ)

private noncomputable def rotated {A I : Type} {p : ℕ} (ζ : ℂ) (f : A → I → ℂ)
    (draw : Fin p × A) (i : I) : ℂ :=
  root ζ draw.1 * f draw.2 i

private theorem good_rotated {A : Type} {b p s : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {f : A → Slot b p s → ℂ} (hf : ∀ a, good (f a)) (draw : Fin p × A) :
    good (rotated ζ f draw) := by
  refine ⟨fun i => ?_, fun r => ?_⟩
  · rw [rotated, mul_pow, root_pow hζ, (hf draw.2).1, one_mul]
  · simp only [rotated, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, root_pow hζ, (hf draw.2).2, mul_one]

private theorem rotated_conj {A I : Type} [Fintype A] [Nonempty A] {p : ℕ}
    [Nonempty (Fin p)] (hp : p ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (f : A → I → ℂ) (i j : I) :
    (uniform (rotated (p := p) ζ f)).expect (fun z => z i * conj (z j)) =
      average (fun a => f a i * conj (f a j)) := by
  rw [uniform_expect, average_prod]
  have h (a : A) (c : Fin p) :
      rotated ζ f (c, a) i * conj (rotated ζ f (c, a) j) =
        f a i * conj (f a j) := by
    simp only [rotated, map_mul]
    calc
      _ = (root ζ c * conj (root ζ c)) * (f a i * conj (f a j)) := by ring
      _ = _ := by rw [root_unit hp hζ, one_mul]
  simp only [Function.comp_apply, h, average_const]

private theorem rotated_nonconj {A I : Type} [Fintype A] [Nonempty A] {p : ℕ}
    [Nonempty (Fin p)] (hp : 1 < p) (hpodd : Odd p) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (f : A → I → ℂ) (i j : I) :
    (uniform (rotated (p := p) ζ f)).expect (fun z => z i * z j) = 0 := by
  rw [uniform_expect, average_prod]
  have h (a : A) (c : Fin p) :
      rotated ζ f (c, a) i * rotated ζ f (c, a) j =
        root ζ c ^ 2 * (f a i * f a j) := by simp only [rotated]; ring
  have hz : average (fun c : Fin p => root ζ c ^ 2) = 0 := by
    simp only [average, root_sum_sq hp hpodd hζ, zero_div]
  simp only [Function.comp_apply, h, average_mul_const, hz, zero_mul, average_const]

private theorem of_blocks {p b s t : ℕ} (hp : 1 < p) (hpodd : Odd p)
    (hs : 2 * s + 1 = p) (hb : s < b) (hn : b + s = t * p + (p - 1)) :
    let m : ℝ := (p : ℝ) * b + s
    let n : ℝ := (b : ℝ) + s
    let L := 2 * m / (p * n + 2 * s)
    let stretch := (1 + L) / 2
    let x := (1 - stretch * s / m) / p
    let alpha := stretch * n / (2 * m * x)
    1 < L ∧ 1 < stretch ∧ 0 < x ∧ x < 1 ∧ 0 < alpha ∧ alpha < 1 ∧
    ∃ law : Law (Slot b p s → ℂ),
      (∀ a, good (law.point a)) ∧
      (∀ i j, i ≠ j → law.expect (fun z => z i * conj (z j)) = (-stretch / (2 * m) : ℝ)) ∧
      (∀ i j, law.expect (fun z => z i * z j) = 0) := by
  classical
  intro m n L stretch x alpha
  have hp0 : p ≠ 0 := by omega
  let : NeZero p := ⟨hp0⟩
  let : Nonempty (Fin p) := ⟨0⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp0
  have hc : Fintype.card (Group b s) = b + s := by simp [Group]
  have hG : 1 < Fintype.card (Group b s) := by omega
  let e : Group b s ≃ Missing t p := Fintype.equivOfCardEq (by rw [hc, missing_card, hn])
  have weights := strict_weights
    (p := (p : ℝ)) (b := (b : ℝ)) (s := (s : ℝ))
    (by exact_mod_cast hp)
    (by
      have h : (2 : ℝ) * s + 1 = p := by exact_mod_cast hs
      linarith)
    (by exact_mod_cast hb)
  change 1 < L ∧ 1 < stretch ∧ 0 < x ∧ x < 1 ∧ 0 < alpha ∧ alpha < 1 ∧
    x + (1 - x) * (-1 / ((p : ℝ) - 1)) = -stretch / (2 * m) ∧
    x * alpha * (-1 / n) = -stretch / (2 * m) at weights
  obtain ⟨hL, hStretch, hx, hx', ha, ha', hSame, hDiff⟩ := weights
  let f (draw : Group b s → Fin p) (i : Slot b p s) := root ζ (draw (groupOf i))
  let g (draw : Equiv.Perm (Missing t p)) (i : Slot b p s) :=
    missingRoot ζ (draw (e (groupOf i)))
  let u (draw : Group b s → Fin p × Equiv.Perm (Fin p)) (i : Slot b p s) :=
    dispersed ζ draw i
  let first := uniform (rotated (p := p) ζ g)
  let second := uniform (rotated (p := p) ζ f)
  let third := uniform (rotated (p := p) ζ u)
  let grouped := mix alpha ha.le ha'.le first second
  let law := mix x hx.le hx'.le grouped third
  refine ⟨hL, hStretch, hx, hx', ha, ha', law, ?_, ?_, ?_⟩
  · apply mix_support
    · apply mix_support
      · intro a
        have hg (draw : Equiv.Perm (Missing t p)) : good (g draw) := by
          refine good_grouped (z := fun k => missingRoot ζ (draw (e k))) (fun k => ?_)
          cases draw (e k) <;> exact root_pow hζ _
        exact good_rotated hζ hg _
      · intro a
        have hf (draw : Group b s → Fin p) : good (f draw) :=
          good_grouped (z := fun k => root ζ (draw k)) (fun _ => root_pow hζ _)
        exact good_rotated hζ hf _
    · intro a
      exact good_rotated hζ (good_dispersed hpodd hζ) _
  · intro i j hij
    change (mix x hx.le hx'.le (mix alpha ha.le ha'.le first second) third).expect
      (fun z => z i * conj (z j)) = _
    have hfirst : first.expect (fun z => z i * conj (z j)) =
        if groupOf i = groupOf j then 1 else -1 / (Fintype.card (Group b s) : ℂ) :=
      (rotated_conj hp0 hζ g i j).trans
        (grouped_permuted hp hζ hG e (groupOf i) (groupOf j))
    have hsecond : second.expect (fun z => z i * conj (z j)) =
        if groupOf i = groupOf j then 1 else 0 :=
      (rotated_conj hp0 hζ f i j).trans
        (grouped_independent hp hζ (groupOf i) (groupOf j))
    have hthird : third.expect (fun z => z i * conj (z j)) =
        if groupOf i = groupOf j then -1 / ((p : ℂ) - 1) else 0 :=
      (rotated_conj hp0 hζ u i j).trans (dispersed_moment hp hζ hij)
    rw [mix_expect, mix_expect, hfirst, hsecond, hthird, hc]
    by_cases hh : groupOf i = groupOf j
    · simp only [ite_eq_left hh]
      have hcSame := congrArg (fun v : ℝ => (v : ℂ)) hSame
      push_cast at hcSame ⊢
      linear_combination hcSame
    · simp only [ite_eq_right hh, mul_zero, add_zero, Nat.cast_add]
      have hcDiff := congrArg (fun v : ℝ => (v : ℂ)) hDiff
      push_cast [n] at hcDiff ⊢
      linear_combination hcDiff
  · intro i j
    change (mix x hx.le hx'.le (mix alpha ha.le ha'.le first second) third).expect
      (fun z => z i * z j) = _
    rw [mix_expect, mix_expect]
    have hfirst : first.expect (fun z => z i * z j) = 0 := rotated_nonconj hp hpodd hζ g i j
    have hsecond : second.expect (fun z => z i * z j) = 0 := rotated_nonconj hp hpodd hζ f i j
    have hthird : third.expect (fun z => z i * z j) = 0 := rotated_nonconj hp hpodd hζ u i j
    simp only [hfirst, hsecond, hthird, mul_zero, add_zero]

private abbrev Block (p h r : ℕ) :=
  ↥(Finset.univ.filter (fun i : PathIndex (p * h) => foldedResidue h i.val = r))

private theorem path_slots {p h b s : ℕ} (hh : h = 2 * b + 1) (hm : p * h / 2 = p * b + s) :
    ∃ e : Slot b p s ≃ PathIndex (p * h),
      ∀ r : Fin b, ∃ f : Fin p ≃ Block p h (r.val + 1),
        ∀ a : Fin p, e (.inl (r, a)) = (f a).val := by
  let f (r : Fin b) : Fin p ≃ Block p h (r.val + 1) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, card_folded_block (by omega) (by have := r.isLt; omega)])
  let left (u : Fin b × Fin p) : {i : PathIndex (p * h) // foldedResidue h i.val ≠ 0} :=
    ⟨(f u.1 u.2).val, by
      have hr := (Finset.mem_filter.mp (f u.1 u.2).property).2
      rw [hr]
      omega⟩
  have hl : Function.Bijective left := by
    constructor
    · rintro ⟨r, a⟩ ⟨r', a'⟩ he
      have hv := congrArg Subtype.val he
      have hr := (Finset.mem_filter.mp (f r a).property).2
      have hr' := (Finset.mem_filter.mp (f r' a').property).2
      change (f r a).val = (f r' a').val at hv
      rw [hv, hr'] at hr
      have heq : r = r' := Fin.ext (by omega)
      subst r'
      exact congrArg ((r, ·)) ((f r).injective (Subtype.ext hv))
    · intro i
      let j := foldedResidue h i.val.val
      have hpos : j ≠ 0 := i.property
      have hj : j ≤ b := by
        have hlow : j ≤ i.val.val % h := min_le_left _ _
        have hhigh : j ≤ h - i.val.val % h := min_le_right _ _
        have hmod := Nat.mod_lt i.val.val (show 0 < h by omega)
        omega
      let r : Fin b := ⟨j - 1, by omega⟩
      have hr : foldedResidue h i.val.val = r.val + 1 := by
        change j = j - 1 + 1
        omega
      let k : Block p h (r.val + 1) := ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
      refine ⟨(r, (f r).symm k), Subtype.ext ?_⟩
      change (f r ((f r).symm k)).val = i.val
      rw [Equiv.apply_symm_apply]
  let eLeft := Equiv.ofBijective left hl
  have hcard : Fintype.card {i : PathIndex (p * h) // ¬foldedResidue h i.val ≠ 0} = s := by
    rw [Fintype.card_subtype_compl, ← Fintype.card_congr eLeft, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, Nat.card_Icc, hm, Nat.add_sub_cancel]
    rw [Nat.mul_comm p b, Nat.add_sub_cancel_left]
  let eRight : Fin s ≃ {i : PathIndex (p * h) // ¬foldedResidue h i.val ≠ 0} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  refine ⟨(Equiv.sumCongr eLeft eRight).trans (Equiv.sumCompl _), fun r => ⟨f r, fun _ => rfl⟩⟩

/-- For each power of an odd integer greater than one with exponent at least three, there is a finite law of
unit phases on the even-index frequencies. Its atoms have product one in each
nonzero folded-residue block. All distinct conjugate pairs have the same stretched
negative moment, and all nonconjugate pairs, including repeated indices, have zero moment. -/
public theorem finite_stretched_phase_law {p e : ℕ} (hp : 1 < p) (hpodd : Odd p) (he : 2 ≤ e) :
    let h := p ^ e
    let q := p ^ (e + 1)
    let b := h / 2
    let s := p / 2
    let n : ℝ := (b : ℝ) + s
    let m : ℝ := (q / 2 : ℕ)
    let L := 2 * m / (p * n + 2 * s)
    let stretch := (1 + L) / 2
    let x := (1 - stretch * s / m) / p
    let alpha := stretch * n / (2 * m * x)
    1 < L ∧ 1 < stretch ∧ 0 < x ∧ x < 1 ∧ 0 < alpha ∧ alpha < 1 ∧
      ∃ (k : ℕ) (w : Fin k → ℝ) (z : Fin k → PathIndex q → ℂ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ (∀ a i, ‖z a i‖ = 1) ∧
        (∀ a r, 1 ≤ r → r ≤ b →
          (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => foldedResidue h i.val = r),
            z a i) = 1) ∧
        (∀ i j, i ≠ j → (∑ a, (w a : ℂ) * (z a i * conj (z a j))) = (-stretch / (2 * m) : ℝ)) ∧
        (∀ i j, (∑ a, (w a : ℂ) * (z a i * z a j)) = 0) := by
  intro h q b s n m L stretch x alpha
  have hp0 : 0 < p := Nat.zero_lt_one.trans hp
  have hq : q = p * h := by dsimp [q, h]; rw [pow_succ']
  have hodd := hpodd
  obtain ⟨s', hs'⟩ := hodd
  have hss : s = s' := by dsimp [s]; omega
  have hs : 2 * s + 1 = p := by omega
  obtain ⟨t, ht⟩ := hpodd.pow (n := e - 1)
  have hpow : p ^ (e - 1) * p = h := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ e by omega)]
  have hh' : h = 2 * (t * p + s) + 1 := by rw [← hpow, ht]; nlinarith
  have hb' : b = t * p + s := by dsimp [b]; omega
  have hh : h = 2 * b + 1 := by omega
  have htpos : 0 < t := by
    have hz := Nat.pow_le_pow_right hp0 (show 1 ≤ e - 1 by omega)
    rw [pow_one, ht] at hz
    omega
  have hb : s < b := by
    have := Nat.mul_pos htpos hp0
    omega
  have hgroups : b + s = t * p + (p - 1) := by omega
  have hm : p * h / 2 = p * b + s := by
    have ht : p * h = 2 * (p * b + s) + 1 := by rw [hh]; nlinarith
    omega
  have hmr : ((p * h / 2 : ℕ) : ℝ) = p * b + s := by rw [hm]; push_cast; rfl
  dsimp only [alpha, x, stretch, L, m]
  rw [hq, hmr]
  obtain ⟨hL, hStretch, hx, hx', ha, ha', law, hgood, hconj, hnoconj⟩ :=
    of_blocks hp hpodd hs hb hgroups
  obtain ⟨index, hindex⟩ := path_slots hh hm
  refine ⟨hL, hStretch, hx, hx', ha, ha', law.count, law.weight,
    fun a i => law.point a (index.symm i), law.nonneg, law.mass, ?_, ?_, ?_, ?_⟩
  · intro a i
    exact Complex.norm_eq_one_of_pow_eq_one ((hgood a).1 _) hp0.ne'
  · intro a r hr hrb
    let j : Fin b := ⟨r - 1, by omega⟩
    have hj : j.val + 1 = r := by change r - 1 + 1 = r; omega
    rw [← hj]
    obtain ⟨f, hf⟩ := hindex j
    let read (i : PathIndex (p * h)) := law.point a (index.symm i)
    change (∏ i ∈ Finset.univ.filter (fun i : PathIndex (p * h) =>
      foldedResidue h i.val = j.val + 1), read i) = 1
    rw [← Finset.prod_coe_sort]
    have hcomp : ∀ k : Fin p, read (f k).val = law.point a (.inl (j, k)) := by
      intro k
      rw [← hf k]
      simp only [read, index.symm_apply_apply]
    calc
      _ = ∏ k : Fin p, read (f k).val := (f.prod_comp (fun i => read i.val)).symm
      _ = ∏ k : Fin p, law.point a (.inl (j, k)) := Finset.prod_congr rfl (fun k _ => hcomp k)
      _ = 1 := (hgood a).2 j
  · intro i j hij
    simpa only [Law.expect, m, n, L, stretch, hmr] using
      hconj (index.symm i) (index.symm j) (index.symm.injective.ne hij)
  · intro i j
    exact hnoconj (index.symm i) (index.symm j)

/-- Two independently permuted copies of a word, with opposite signs on the singletons. -/
private noncomputable def oppositePerm {b : ℕ} (word : Fin b → ℂ)
    (draw : Equiv.Perm (Fin b) × Equiv.Perm (Fin b)) : Group b b → ℂ :=
  Sum.elim (fun i => word (draw.1 i)) (fun i => -word (draw.2 i))

private theorem average_conj {A : Type*} [Fintype A] (f : A → ℂ) :
    average (fun a => conj (f a)) = conj (average f) := by
  simp only [average, map_div₀, map_sum, map_natCast]

private theorem average_neg {A : Type*} [Fintype A] (f : A → ℂ) :
    average (fun a => -f a) = -average f := by
  simp only [average, Finset.sum_neg_distrib, neg_div]

private theorem average_perm_cross {b : ℕ} (word : Fin b → ℂ) (i j : Fin b) :
    average (fun draw : Equiv.Perm (Fin b) × Equiv.Perm (Fin b) =>
      word (draw.1 i) * conj (word (draw.2 j))) = average word * conj (average word) := by
  rw [average_prod]
  simp only [average_mul_const, average_perm_marginal]
  simp_rw [mul_comm (average word)]
  rw [average_mul_const, average_conj, average_perm_marginal, mul_comm]

private theorem opposite_moment {b : ℕ} (word : Fin b → ℂ)
    (hunit : ∀ i, word i * conj (word i) = 1) {i j : Group b b} (hij : i ≠ j) :
    let S := ∑ a, word a
    average (fun draw => oppositePerm word draw i * conj (oppositePerm word draw j)) =
      match i, j with
      | .inl _, .inl _ | .inr _, .inr _ => (S * conj S - b) / ((b : ℂ) * (b - 1))
      | _, _ => -(S * conj S) / (b : ℂ) ^ 2 := by
  rcases i with i | i <;> rcases j with j | j
  · simp only [oppositePerm, Sum.elim_inl, average_prod, average_const]
    rw [average_perm_conj word hunit (fun h => hij (congrArg Sum.inl h)), Fintype.card_fin]
  · simp only [oppositePerm, Sum.elim_inl, Sum.elim_inr, map_neg, mul_neg, average_neg]
    rw [average_perm_cross]
    simp only [average, map_div₀, map_natCast, Fintype.card_fin]
    rw [div_mul_div_comm, pow_two, neg_div]
  · simp only [oppositePerm, Sum.elim_inl, Sum.elim_inr, neg_mul, average_neg]
    rw [← average_equiv (Equiv.prodComm (Equiv.Perm (Fin b)) (Equiv.Perm (Fin b)))]
    change -average (fun draw : Equiv.Perm (Fin b) × Equiv.Perm (Fin b) =>
      word (draw.1 i) * conj (word (draw.2 j))) = _
    rw [average_perm_cross]
    simp only [average, map_div₀, map_natCast, Fintype.card_fin]
    rw [div_mul_div_comm, pow_two, neg_div]
  · simp only [oppositePerm, Sum.elim_inr, map_neg, neg_mul_neg, average_prod, average_const]
    rw [average_perm_conj word hunit (fun h => hij (congrArg Sum.inr h)), Fintype.card_fin]

/-- The evenly spaced word with exponents 0, 2, …, 2b − 2. -/
private noncomputable def spacedWord {b : ℕ} (ζ : ℂ) (i : Fin b) : ℂ :=
  ζ ^ (2 * i.val)

private theorem spacedWord_sum_norm {p b : ℕ} (hp : 5 ≤ p) (hb : 2 * b + 1 = p)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p) (hRe : 0 ≤ ζ.re) :
    ‖∑ a : Fin b, spacedWord ζ a‖ ≤ 1 := by
  let S := ∑ a : Fin b, spacedWord ζ a
  have hsum : S = ∑ i ∈ Finset.range b, (ζ ^ 2) ^ i := by
    simp only [S, spacedWord, Fin.sum_univ_eq_sum_range, pow_mul]
  have hgeom : S * (ζ ^ 2 - 1) = ζ ^ (2 * b) - 1 := by
    rw [hsum, geom_sum_mul, pow_mul]
  have hpow : ζ ^ (2 * b) * ζ = 1 := by rw [← pow_succ, hb, hζ.pow_eq_one]
  have hζne : ζ - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact hζ.ne_one (by omega)
  have hprod : (ζ - 1) * (ζ * (ζ + 1) * S + 1) = 0 := by
    linear_combination ζ * hgeom + hpow
  have heq : ζ * (ζ + 1) * S = -1 := by
    have h := (mul_eq_zero.mp hprod).resolve_left hζne
    linear_combination h
  have hζnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (by omega)
  have hpos : 1 ≤ ‖ζ + 1‖ := by
    have h := Complex.re_le_norm (ζ + 1)
    simp only [Complex.add_re, Complex.one_re] at h
    linarith
  have hn := congrArg norm heq
  simp only [norm_mul, hζnorm, one_mul, norm_neg, norm_one] at hn
  calc
    ‖S‖ = 1 * ‖S‖ := (one_mul _).symm
    _ ≤ ‖ζ + 1‖ * ‖S‖ := mul_le_mul_of_nonneg_right hpos (norm_nonneg _)
    _ = 1 := hn

private theorem square_root_re_nonneg {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ (Complex.exp (2 * Real.pi * Complex.I / p)).re := by
  have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p : ℝ) := by linarith
  have hangle : 2 * Real.pi / (p : ℝ) ≤ Real.pi / 2 := by
    apply (div_le_iff₀ hp0).2
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ (p : ℝ) - 4 by linarith)]
  have harg : (2 * Real.pi * Complex.I / (p : ℂ)) =
      ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero,
    Real.exp_zero, one_mul]
  exact Real.cos_nonneg_of_mem_Icc ⟨by
    have hn : 0 ≤ 2 * Real.pi / (p : ℝ) := by positivity
    linarith [Real.pi_pos], hangle⟩

private theorem square_weights {p : ℝ} (hp : 3 ≤ p) :
    let stretch := 1 + 1 / (2 * p)
    let x := (1 - stretch / (p + 1)) / p
    let alpha := stretch * p * (p - 2) / ((p - 1) * (p + 1 - stretch))
    1 < stretch ∧ 0 < x ∧ x < 1 ∧ 0 < alpha ∧ alpha < 1 ∧
      x + (1 - x) * (-1 / (p - 1)) = -stretch / (p ^ 2 - 1) ∧
      x * alpha * (-1 / (p - 2)) = -stretch / (p ^ 2 - 1) := by
  intro stretch x alpha
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hStretch : 1 < stretch := by
    dsimp [stretch]
    linarith [show 0 < (1 : ℝ) / (2 * p) by positivity]
  have hStretch' : stretch < 2 := by
    have h := (div_lt_one (show 0 < 2 * p by positivity)).2 (show 1 < 2 * p by linarith)
    dsimp [stretch]
    linarith
  have hGap : 0 < p + 1 - stretch := by linarith
  have hxs : x = (p + 1 - stretch) / (p * (p + 1)) := by
    dsimp [x]
    field_simp
  have hx : 0 < x := by rw [hxs]; positivity
  have hx' : x < 1 := by
    change (1 - stretch / (p + 1)) / p < 1
    apply (div_lt_one hp0).2
    have h : 0 < stretch / (p + 1) := by positivity
    linarith
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have ha' : alpha < 1 := by
    dsimp [alpha]
    apply (div_lt_one (mul_pos hp1 hGap)).2
    have hd : stretch - 1 = 1 / (2 * p) := by dsimp [stretch]; ring
    have h : (stretch - 1) * (p ^ 2 - p - 1) < p := by
      rw [hd, div_mul_eq_mul_div]
      apply (div_lt_iff₀ (show 0 < 2 * p by positivity)).2
      nlinarith [sq_nonneg p]
    nlinarith only [h]
  have hfactor : p ^ 2 - 1 = (p - 1) * (p + 1) := by ring
  refine ⟨hStretch, hx, hx', ha, ha', ?_, ?_⟩
  · rw [hxs, hfactor]
    field_simp
    ring
  · rw [hxs, hfactor]
    dsimp [alpha]
    field_simp

private theorem opposite_mix_weights {b u : ℝ} (hb : 1 < b) (hu : u ≤ 1) :
    let t := (b ^ 2 / (2 * b - 1) - u) / (b ^ 2 - u)
    0 ≤ t ∧ t ≤ 1 ∧
      t * ((b ^ 2 - b) / (b * (b - 1))) + (1 - t) * ((u - b) / (b * (b - 1))) =
        -1 / (2 * b - 1) ∧
      t * (-b ^ 2 / b ^ 2) + (1 - t) * (-u / b ^ 2) = -1 / (2 * b - 1) := by
  intro t
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hd : 0 < 2 * b - 1 := by linarith
  have hbelow : u ≤ b ^ 2 / (2 * b - 1) := hu.trans
    ((le_div_iff₀ hd).2 (by nlinarith [sq_nonneg (b - 1)]))
  have habove : b ^ 2 / (2 * b - 1) < b ^ 2 := by
    apply (div_lt_iff₀ hd).2
    nlinarith [mul_pos (sq_pos_of_pos hb0) hb1]
  have hgap : 0 < b ^ 2 - u := sub_pos.mpr (hbelow.trans_lt habove)
  have hbalance : t * b ^ 2 + (1 - t) * u = b ^ 2 / (2 * b - 1) := by
    calc
      _ = t * (b ^ 2 - u) + u := by ring
      _ = _ := by dsimp [t]; rw [div_mul_cancel₀ _ hgap.ne']; ring
  refine ⟨div_nonneg (sub_nonneg.mpr hbelow) hgap.le,
    (div_le_one hgap).2 (by linarith), ?_, ?_⟩
  · calc
      _ = (t * b ^ 2 + (1 - t) * u - b) / (b * (b - 1)) := by ring
      _ = _ := by
        rw [hbalance]
        have hnum : b ^ 2 / (2 * b - 1) - b = -(b * (b - 1)) / (2 * b - 1) := by
          apply (eq_div_iff hd.ne').2
          rw [sub_mul, div_mul_cancel₀ _ hd.ne']
          ring
        rw [hnum, div_right_comm, neg_div, div_self (mul_ne_zero hb0.ne' hb1.ne')]
  · calc
      _ = -(t * b ^ 2 + (1 - t) * u) / b ^ 2 := by ring
      _ = _ := by rw [hbalance]; field_simp

private theorem square_opposite_law {p b : ℕ} [Nonempty (Fin p)] (hp : 1 < p)
    (hb : 2 * b + 1 = p) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ p)
    (hRe : 5 ≤ p → 0 ≤ ζ.re) :
    ∃ law : Law (Group b b → ℂ),
      (∀ a i, ‖law.point a i‖ = 1) ∧
      (∀ a r, law.point a (.inl r) ^ p = 1) ∧
      (∀ i j, i ≠ j → law.expect (fun z => z i * conj (z j)) = -1 / ((p : ℂ) - 2)) ∧
      (∀ i j, law.expect (fun z => z i * z j) = 0) := by
  have hp0 : p ≠ 0 := by omega
  have hpodd : Odd p := ⟨b, by omega⟩
  let L (word : Fin b → ℂ) := uniform (rotated (p := p) ζ (oppositePerm word))
  have hnorm (word : Fin b → ℂ) (hw : ∀ i, word i ^ p = 1) :
      ∀ a i, ‖(L word).point a i‖ = 1 := by
    intro a i
    change ‖rotated ζ (oppositePerm word) _ i‖ = 1
    simp only [rotated, norm_mul, root_norm hp0 hζ, one_mul]
    cases i <;> simp only [oppositePerm, Sum.elim_inl, Sum.elim_inr, norm_neg] <;>
      exact Complex.norm_eq_one_of_pow_eq_one (hw _) hp0
  have hpow (word : Fin b → ℂ) (hw : ∀ i, word i ^ p = 1) :
      ∀ a r, (L word).point a (.inl r) ^ p = 1 := by
    intro a r
    change (rotated ζ (oppositePerm word) _ (.inl r)) ^ p = 1
    simp only [rotated, oppositePerm, Sum.elim_inl, mul_pow, root_pow hζ, hw, mul_one]
  have hnon (word : Fin b → ℂ) (i j : Group b b) :
      (L word).expect (fun z => z i * z j) = 0 :=
    rotated_nonconj hp hpodd hζ _ i j
  let equalWord : Fin b → ℂ := fun _ => 1
  have hOne : ∀ i, equalWord i ^ p = 1 := fun _ => one_pow _
  by_cases hsmall : b = 1
  · subst b
    have hp3 : p = 3 := by omega
    refine ⟨L equalWord, hnorm _ hOne, hpow _ hOne, ?_, hnon _⟩
    intro i j hij
    change (uniform (rotated ζ (oppositePerm equalWord))).expect _ = _
    rw [rotated_conj hp0 hζ]
    rcases i with i | i <;> rcases j with j | j
    · exact (hij (congrArg Sum.inl (Subsingleton.elim i j))).elim
    · norm_num [oppositePerm, equalWord, average_const, hp3]
    · norm_num [oppositePerm, equalWord, average_const, hp3]
    · exact (hij (congrArg Sum.inr (Subsingleton.elim i j))).elim
  have hbN : 1 < b := by omega
  have hbR : (1 : ℝ) < b := by exact_mod_cast hbN
  have hbc : (2 : ℂ) * b + 1 = p := by exact_mod_cast hb
  let word : Fin b → ℂ := spacedWord ζ
  have hWord (i : Fin b) : word i ^ p = 1 := by
    change (ζ ^ (2 * i.val)) ^ p = 1
    rw [← pow_mul, mul_comm (2 * i.val) p, pow_mul, hζ.pow_eq_one, one_pow]
  have hUnit (w : Fin b → ℂ) (hw : ∀ i, w i ^ p = 1) (i : Fin b) :
      w i * conj (w i) = 1 := by
    simp only [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one (hw i) hp0,
      Complex.ofReal_one, one_pow]
  let S := ∑ a, word a
  let u := ‖S‖ ^ 2
  have hS : ‖S‖ ≤ 1 := spacedWord_sum_norm (by omega) hb ζ hζ (hRe (by omega))
  have hu : u ≤ 1 := by dsimp [u]; nlinarith [norm_nonneg S]
  let t : ℝ := ((b : ℝ) ^ 2 / (2 * b - 1) - u) / ((b : ℝ) ^ 2 - u)
  obtain ⟨ht0, ht1, hSame, hCross⟩ := opposite_mix_weights hbR hu
  change 0 ≤ t at ht0
  change t ≤ 1 at ht1
  let law := mix t ht0 ht1 (L equalWord) (L word)
  refine ⟨law, ?_, ?_, ?_, ?_⟩
  · exact mix_support (P := fun z => ∀ i, ‖z i‖ = 1) t ht0 ht1
      (L equalWord) (L word) (hnorm _ hOne) (hnorm _ hWord)
  · exact mix_support (P := fun z => ∀ r, z (.inl r) ^ p = 1) t ht0 ht1
      (L equalWord) (L word) (hpow _ hOne) (hpow _ hWord)
  · intro i j hij
    have hread (w : Fin b → ℂ) :=
      rotated_conj hp0 hζ (oppositePerm w) i j
    change (mix t ht0 ht1 (L equalWord) (L word)).expect _ = _
    rw [mix_expect, hread equalWord, hread word,
      opposite_moment equalWord (hUnit _ hOne) hij, opposite_moment word (hUnit _ hWord) hij]
    have hsum : (∑ a, equalWord a) = (b : ℂ) := by simp [equalWord]
    have hden : (p : ℂ) - 2 = 2 * b - 1 := by linear_combination -hbc
    change t * (((b : ℝ) ^ 2 - b) / (b * (b - 1))) +
      (1 - t) * ((u - b) / (b * (b - 1))) = -1 / (2 * b - 1) at hSame
    change t * (-(b : ℝ) ^ 2 / (b : ℝ) ^ 2) +
      (1 - t) * (-u / (b : ℝ) ^ 2) = -1 / (2 * b - 1) at hCross
    have hsC := congrArg Complex.ofReal hSame
    have hcC := congrArg Complex.ofReal hCross
    simp only [u, S] at hsC hcC
    push_cast at hsC hcC
    rw [hden, hsum]
    rcases i with i | i <;> rcases j with j | j
    all_goals
      simp only [map_natCast, ← pow_two, Complex.mul_conj']
      first | exact hsC | exact hcC
  · intro i j
    change (mix t ht0 ht1 (L equalWord) (L word)).expect _ = _
    rw [mix_expect, hnon, hnon, mul_zero, mul_zero, add_zero]

private def unitBlocks {b p s : ℕ} (z : Slot b p s → ℂ) : Prop :=
  (∀ i, ‖z i‖ = 1) ∧ ∀ r : Fin b, ∏ a : Fin p, z (.inl (r, a)) = 1

private theorem unitBlocks_of_good {b p s : ℕ} (hp : p ≠ 0) {z : Slot b p s → ℂ}
    (hz : good z) : unitBlocks z :=
  ⟨fun i => Complex.norm_eq_one_of_pow_eq_one (hz.1 i) hp, hz.2⟩

private theorem square_of_blocks {p b : ℕ} (hp : 1 < p) (hb : 2 * b + 1 = p) :
    let stretch : ℝ := 1 + 1 / (2 * p)
    1 < stretch ∧ ∃ law : Law (Slot b p b → ℂ),
      (∀ a, unitBlocks (law.point a)) ∧
      (∀ i j, i ≠ j → law.expect (fun z => z i * conj (z j)) = (-stretch / ((p : ℝ) ^ 2 - 1) : ℝ)) ∧
      (∀ i j, law.expect (fun z => z i * z j) = 0) := by
  classical
  intro stretch
  have hp0 : p ≠ 0 := by omega
  have hpodd : Odd p := ⟨b, by omega⟩
  let : NeZero p := ⟨hp0⟩
  let : Nonempty (Fin p) := ⟨0⟩
  let ζ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp0
  let x := (1 - stretch / (p + 1)) / p
  let alpha := stretch * p * (p - 2) / ((p - 1) * (p + 1 - stretch))
  have weights := square_weights (p := (p : ℝ)) (by exact_mod_cast (show 3 ≤ p by omega))
  change 1 < stretch ∧ 0 < x ∧ x < 1 ∧ 0 < alpha ∧ alpha < 1 ∧
    x + (1 - x) * (-1 / ((p : ℝ) - 1)) = -stretch / ((p : ℝ) ^ 2 - 1) ∧
    x * alpha * (-1 / ((p : ℝ) - 2)) = -stretch / ((p : ℝ) ^ 2 - 1) at weights
  obtain ⟨hstretch, hx, hx', ha, ha', hSame, hDiff⟩ := weights
  obtain ⟨rel, hNorm, hPow, hConj, hNon⟩ := square_opposite_law hp hb ζ hζ
    (fun h => square_root_re_nonneg h)
  let first : Law (Slot b p b → ℂ) :=
    { count := rel.count
      weight := rel.weight
      nonneg := rel.nonneg
      mass := rel.mass
      point := fun a => rel.point a ∘ groupOf }
  let f (draw : Group b b → Fin p) (i : Slot b p b) := root ζ (draw (groupOf i))
  let u (draw : Group b b → Fin p × Equiv.Perm (Fin p)) (i : Slot b p b) := dispersed ζ draw i
  let second := uniform (rotated (p := p) ζ f)
  let third := uniform (rotated (p := p) ζ u)
  let grouped := mix alpha ha.le ha'.le first second
  let law := mix x hx.le hx'.le grouped third
  refine ⟨hstretch, law, ?_, ?_, ?_⟩
  · apply mix_support
    · apply mix_support
      · intro a
        refine ⟨fun i => hNorm a (groupOf i), fun r => ?_⟩
        change (∏ _ : Fin p, rel.point a (.inl r)) = 1
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hPow a r
      · intro a
        have hf (draw : Group b b → Fin p) : good (f draw) :=
          good_grouped (z := fun k => root ζ (draw k)) (fun _ => root_pow hζ _)
        exact unitBlocks_of_good hp0 (good_rotated hζ hf _)
    · intro a
      exact unitBlocks_of_good hp0 (good_rotated hζ (good_dispersed hpodd hζ) _)
  · intro i j hij
    change (mix x hx.le hx'.le (mix alpha ha.le ha'.le first second) third).expect _ = _
    have hfirst : first.expect (fun z => z i * conj (z j)) =
        if groupOf i = groupOf j then 1 else -1 / ((p : ℂ) - 2) := by
      change rel.expect (fun z => z (groupOf i) * conj (z (groupOf j))) = _
      split_ifs with h
      · simp only [← h, Complex.mul_conj', Law.expect, hNorm, one_pow, Complex.ofReal_one,
          mul_one, ← Complex.ofReal_sum, rel.mass]
      · exact hConj _ _ h
    have hsecond : second.expect (fun z => z i * conj (z j)) =
        if groupOf i = groupOf j then 1 else 0 :=
      (rotated_conj hp0 hζ f i j).trans (grouped_independent hp hζ (groupOf i) (groupOf j))
    have hthird : third.expect (fun z => z i * conj (z j)) =
        if groupOf i = groupOf j then -1 / ((p : ℂ) - 1) else 0 :=
      (rotated_conj hp0 hζ u i j).trans (dispersed_moment hp hζ hij)
    rw [mix_expect, mix_expect, hfirst, hsecond, hthird]
    by_cases h : groupOf i = groupOf j
    · simp only [ite_eq_left h, mul_one]
      have hc := congrArg Complex.ofReal hSame
      push_cast at hc ⊢
      linear_combination hc
    · simp only [ite_eq_right h, mul_zero, add_zero]
      have hc := congrArg Complex.ofReal hDiff
      push_cast at hc ⊢
      linear_combination hc
  · intro i j
    change (mix x hx.le hx'.le (mix alpha ha.le ha'.le first second) third).expect _ = _
    rw [mix_expect, mix_expect]
    have hfirst : first.expect (fun z => z i * z j) = 0 := hNon (groupOf i) (groupOf j)
    have hsecond : second.expect (fun z => z i * z j) = 0 := rotated_nonconj hp hpodd hζ f i j
    have hthird : third.expect (fun z => z i * z j) = 0 := rotated_nonconj hp hpodd hζ u i j
    simp only [hfirst, hsecond, hthird, mul_zero, add_zero]

/-- At the square of an odd integer greater than one, the opposite-permuted singleton
branch gives strict stretch `1 + 1 / (2 * p)` on the product-one subgroup. -/
public theorem finite_square_stretched_phase_law {p : ℕ} (hp : 1 < p) (hpodd : Odd p) :
    let q := p * p
    let b := p / 2
    let stretch : ℝ := 1 + 1 / (2 * p)
    1 < stretch ∧
      ∃ (k : ℕ) (w : Fin k → ℝ) (z : Fin k → PathIndex q → ℂ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ (∀ a i, ‖z a i‖ = 1) ∧
        (∀ a r, 1 ≤ r → r ≤ b →
          (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => foldedResidue p i.val = r),
            z a i) = 1) ∧
        (∀ i j, i ≠ j →
          (∑ a, (w a : ℂ) * (z a i * conj (z a j))) = (-stretch / ((p : ℝ) ^ 2 - 1) : ℝ)) ∧
        (∀ i j, (∑ a, (w a : ℂ) * (z a i * z a j)) = 0) := by
  intro q b stretch
  obtain ⟨s, hs⟩ := hpodd
  have hb : 2 * b + 1 = p := by dsimp [b]; omega
  have hm : p * p / 2 = p * b + b := by
    have h : p * p = 2 * (p * b + b) + 1 := by
      rw [show p * p = p * (2 * b + 1) by rw [hb]]
      nlinarith only [hb]
    omega
  obtain ⟨hstretch, law, hgood, hconj, hnon⟩ := square_of_blocks hp hb
  obtain ⟨index, hindex⟩ := path_slots (p := p) (h := p) (b := b) (s := b) hb.symm hm
  refine ⟨hstretch, law.count, law.weight, fun a i => law.point a (index.symm i),
    law.nonneg, law.mass, fun a i => (hgood a).1 _, ?_, ?_, ?_⟩
  · intro a r hr hrb
    let j : Fin b := ⟨r - 1, by omega⟩
    have hj : j.val + 1 = r := by change r - 1 + 1 = r; omega
    rw [← hj]
    obtain ⟨f, hf⟩ := hindex j
    let read (i : PathIndex q) := law.point a (index.symm i)
    change (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => foldedResidue p i.val = j.val + 1),
      read i) = 1
    rw [← Finset.prod_coe_sort]
    calc
      _ = ∏ k : Fin p, read (f k).val := (f.prod_comp (fun i => read i.val)).symm
      _ = ∏ k : Fin p, law.point a (.inl (j, k)) := by
        apply Finset.prod_congr rfl
        intro k _
        rw [← hf k]
        simp only [read, index.symm_apply_apply]
      _ = 1 := (hgood a).2 j
  · intro i j hij
    exact hconj (index.symm i) (index.symm j) (index.symm.injective.ne hij)
  · intro i j
    exact hnon (index.symm i) (index.symm j)

end D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
