/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/HigherPowerStretchedPhaseLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/HigherPowerStretchedPhaseLaw
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.RingTheory.RootsOfUnity.Complex]
   utility: none
   digest: A finite phase law with exact stretched moments and block product one. -/

module

public import D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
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

end D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
