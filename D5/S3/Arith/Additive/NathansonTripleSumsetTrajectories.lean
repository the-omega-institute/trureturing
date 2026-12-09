/- GID: D5/S3/Arith/Additive/NathansonTripleSumsetTrajectories
   generality: I
   mirror-B: D5/B/S3/Arith/Additive/NathansonTripleSumsetTrajectories
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Three-element integer sets have exactly ℓ ordinary sumset-cardinality prefixes of length ℓ for ℓ ≥ 4. -/

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nathanson's three-element sumset trajectories

For `4 ≤ ℓ`, the profiles of ordinary iterated sumsets of three-element integer
finsets, in coordinates `h = 1, …, ℓ`, are exactly the `ℓ` distinct profiles
`h ↦ (h + 2).choose 2 - (h + 2 - b).choose 2` for `2 ≤ b ≤ ℓ + 1`.
Here subtraction is in `ℕ`. The triple `{0, 1, b}` realizes the profile for `b`.

Melvyn B. Nathanson, *Problems in additive number theory, VI: Sizes of sumsets
of finite sets*, arXiv:2411.02365v5, §7, Problem 12. The count for a fixed normalized triple
follows the canonical coefficient-pair argument in the proof of Theorem 9.
-/

open scoped Pointwise

namespace D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories

private theorem mem_nsmul_affine_triple (u d a b : ℤ) {h : ℕ} {z : ℤ} :
    z ∈ h • ({u, u + d * a, u + d * b} : Finset ℤ) ↔
      ∃ x y : ℕ, x + y ≤ h ∧ z = (h : ℤ) * u + d * ((x : ℤ) * a + (y : ℤ) * b) := by
  induction h generalizing z with
  | zero =>
      rw [zero_nsmul, Finset.mem_zero]
      constructor
      · rintro rfl
        exact ⟨0, 0, by omega, by simp⟩
      · rintro ⟨x, y, hxy, hz⟩
        have hx : x = 0 := by omega
        have hy : y = 0 := by omega
        simpa [hx, hy] using hz
  | succ h ih =>
      rw [succ_nsmul, Finset.mem_add]
      constructor
      · rintro ⟨s, hs, t, ht, rfl⟩
        obtain ⟨x, y, hxy, rfl⟩ := (ih (z := s)).mp hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · refine ⟨x, y, by omega, ?_⟩
          simp only [Nat.cast_succ]
          ring
        · refine ⟨x + 1, y, by omega, ?_⟩
          simp only [Nat.cast_succ]
          ring
        · refine ⟨x, y + 1, by omega, ?_⟩
          simp only [Nat.cast_succ]
          ring
      · rintro ⟨x, y, hxy, rfl⟩
        cases x with
        | succ x =>
            refine ⟨_, (ih (z := _)).mpr ⟨x, y, by omega, rfl⟩, u + d * a, by simp, ?_⟩
            simp only [Nat.cast_succ]
            ring
        | zero =>
            cases y with
            | succ y =>
                refine ⟨_, (ih (z := _)).mpr ⟨0, y, by omega, rfl⟩, u + d * b, by simp, ?_⟩
                simp only [Nat.cast_succ, Nat.cast_zero]
                ring
            | zero =>
                refine ⟨_, (ih (z := _)).mpr ⟨0, 0, by omega, rfl⟩, u, by simp, ?_⟩
                simp only [Nat.cast_succ, Nat.cast_zero]
                ring

private def triangle (h : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (h + 1)).product (Finset.range (h + 1))).filter
    (fun p => p.1 + p.2 ≤ h)

private theorem mem_triangle {h : ℕ} {p : ℕ × ℕ} :
    p ∈ triangle h ↔ p.1 + p.2 ≤ h := by
  simp only [triangle, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  omega

private theorem card_triangle (h : ℕ) : (triangle h).card = (h + 2).choose 2 := by
  let r := Finset.range (h + 2)
  calc
    (triangle h).card = ((r.product r).filter fun p => p.1 < p.2).card := by
      refine Finset.card_bij' (fun p _ => (p.1, p.1 + p.2 + 1))
        (fun p _ => (p.1, p.2 - p.1 - 1)) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := mem_triangle.mp hp
        simp only [r, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        simp only [r, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp
        exact mem_triangle.mpr (by omega)
      · intro p _
        apply Prod.ext
        · rfl
        · change p.1 + p.2 + 1 - p.1 - 1 = p.2
          omega
      · intro p hp
        simp only [r, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range] at hp
        apply Prod.ext
        · rfl
        · change p.1 + (p.2 - p.1 - 1) + 1 = p.2
          omega
    _ = (h + 2).choose 2 := by
      simpa only [r, Finset.product_eq_sprod, Finset.card_range] using
        (Finset.card_product_filter_lt (s := r))

private theorem card_discarded (h b : ℕ) :
    ((triangle h).filter fun p => ¬p.1 < b).card = (h + 2 - b).choose 2 := by
  by_cases hb : b ≤ h
  · rw [show h + 2 - b = h - b + 2 by omega, ← card_triangle]
    refine Finset.card_bij' (fun p _ => (p.1 - b, p.2))
      (fun p _ => (p.1 + b, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, mem_triangle] at hp
      exact mem_triangle.mpr (by omega)
    · intro p hp
      have hp' := mem_triangle.mp hp
      rw [Finset.mem_filter, mem_triangle]
      exact ⟨by omega, by omega⟩
    · intro p hp
      have hbp : b ≤ p.1 := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
      exact Prod.ext (Nat.sub_add_cancel hbp) rfl
    · intro p _
      exact Prod.ext (by omega) rfl
  · have hempty : (triangle h).filter (fun p => ¬p.1 < b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      rw [Finset.mem_filter, mem_triangle] at hp
      omega
    rw [hempty, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega : h + 2 - b < 2)]

private theorem card_canonical_pairs (h b : ℕ) :
    ((triangle h).filter fun p => p.1 < b).card =
      (h + 2).choose 2 - (h + 2 - b).choose 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := triangle h) (fun p => p.1 < b)
  rw [card_discarded, card_triangle] at hsplit
  omega

private theorem card_nsmul_affine_triple (u d : ℤ) (hd : d ≠ 0) {a b : ℕ}
    (hab : a < b) (hcop : a.Coprime b) (h : ℕ) :
    (h • ({u, u + d * (a : ℤ), u + d * (b : ℤ)} : Finset ℤ)).card =
      (h + 2).choose 2 - (h + 2 - b).choose 2 := by
  let coeff (p : ℕ × ℕ) : ℕ := p.1 * a + p.2 * b
  let value (p : ℕ × ℕ) : ℤ := (h : ℤ) * u + d * (coeff p : ℤ)
  have hb : 0 < b := by omega
  rw [← card_canonical_pairs h b]
  symm
  refine Finset.card_nbij value ?_ ?_ ?_
  · intro p hp
    change p ∈ (triangle h).filter (fun p => p.1 < b) at hp
    have hp' : p.1 + p.2 ≤ h := mem_triangle.mp (Finset.mem_filter.mp hp).1
    change value p ∈ h • ({u, u + d * (a : ℤ), u + d * (b : ℤ)} : Finset ℤ)
    apply (mem_nsmul_affine_triple u d (a : ℤ) (b : ℤ)).mpr
    exact ⟨p.1, p.2, hp', by simp only [value, coeff, Nat.cast_add, Nat.cast_mul]⟩
  · intro p hp q hq heq
    change p ∈ (triangle h).filter (fun p => p.1 < b) at hp
    change q ∈ (triangle h).filter (fun p => p.1 < b) at hq
    have hp' : p.1 < b := (Finset.mem_filter.mp hp).2
    have hq' : q.1 < b := (Finset.mem_filter.mp hq).2
    change (h : ℤ) * u + d * (coeff p : ℤ) = (h : ℤ) * u + d * (coeff q : ℤ) at heq
    have hcast : (coeff p : ℤ) = (coeff q : ℤ) :=
      mul_left_cancel₀ hd (add_left_cancel heq)
    have he : p.1 * a + p.2 * b = q.1 * a + q.2 * b := by
      change coeff p = coeff q
      exact_mod_cast hcast
    have hm : Nat.ModEq b (p.1 * a + p.2 * b) (q.1 * a + q.2 * b) := by
      rw [he]
    have hm' : Nat.ModEq b (p.1 * a) (q.1 * a) := by
      simpa only [Nat.add_mul_modulus_modEq_iff, Nat.modEq_add_mul_modulus_iff] using hm
    have hx : p.1 = q.1 :=
      (Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one hm').eq_of_lt_of_lt hp' hq'
    rw [hx] at he
    exact Prod.ext hx (Nat.eq_of_mul_eq_mul_right hb (Nat.add_left_cancel he))
  · intro z hz
    change z ∈ h • ({u, u + d * (a : ℤ), u + d * (b : ℤ)} : Finset ℤ) at hz
    obtain ⟨x, y, hxy, hz'⟩ := (mem_nsmul_affine_triple u d (a : ℤ) (b : ℤ)).mp hz
    let r := x % b
    let q := x / b
    have hx : r + b * q = x := Nat.mod_add_div x b
    have hr : r < b := Nat.mod_lt x hb
    have hmul : a * q ≤ b * q := Nat.mul_le_mul_right q hab.le
    have hbudget : r + (y + a * q) ≤ h := by omega
    refine ⟨(r, y + a * q), ?_, ?_⟩
    · change (r, y + a * q) ∈ (triangle h).filter (fun p => p.1 < b)
      exact Finset.mem_filter.mpr ⟨mem_triangle.mpr hbudget, hr⟩
    · have hcoeff : r * a + (y + a * q) * b = x * a + y * b := by
        calc
          _ = (r + b * q) * a + y * b := by ring
          _ = _ := by rw [hx]
      calc
        value (r, y + a * q) = (h : ℤ) * u + d * ((r * a + (y + a * q) * b : ℕ) : ℤ) :=
          rfl
        _ = (h : ℤ) * u + d * ((x : ℤ) * (a : ℤ) + (y : ℤ) * (b : ℤ)) := by
          simp only [hcoeff, Nat.cast_add, Nat.cast_mul]
        _ = z := hz'.symm

private theorem sorted_triple {A : Finset ℤ} (hA : A.card = 3) :
    ∃ u v w : ℤ, u < v ∧ v < w ∧ A = {u, v, w} := by
  let g := A.orderEmbOfFin hA
  refine ⟨g 0, g 1, g 2, g.strictMono (by decide), g.strictMono (by decide), ?_⟩
  ext z
  constructor
  · intro hz
    have hz' : z ∈ Set.range g := by
      change z ∈ Set.range (A.orderEmbOfFin hA)
      rw [Finset.range_orderEmbOfFin]
      exact hz
    obtain ⟨i, rfl⟩ := hz'
    fin_cases i <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl) <;> exact A.orderEmbOfFin_mem hA _

private theorem exists_normalized_profile {A : Finset ℤ} (hA : A.card = 3) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ h : ℕ,
      (h • A).card = (h + 2).choose 2 - (h + 2 - b).choose 2 := by
  obtain ⟨u, v, w, huv, hvw, rfl⟩ := sorted_triple hA
  let s := (v - u).toNat
  let t := (w - u).toNat
  have hs : (s : ℤ) = v - u := Int.toNat_of_nonneg (by omega)
  have ht : (t : ℤ) = w - u := Int.toNat_of_nonneg (by omega)
  have hspos : 0 < s := by omega
  have hst : s < t := by omega
  let g := s.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hspos
  let a := s / g
  let b := t / g
  have ha_mul : a * g = s := Nat.div_mul_cancel (Nat.gcd_dvd_left s t)
  have hb_mul : b * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right s t)
  have ha : 0 < a := by
    by_cases ha0 : a = 0
    · have hs0 : s = 0 := calc
        s = a * g := ha_mul.symm
        _ = 0 := by rw [ha0, zero_mul]
      exact False.elim (hspos.ne' hs0)
    · exact Nat.pos_of_ne_zero ha0
  have hab : a < b := Nat.lt_of_mul_lt_mul_right (by rw [ha_mul, hb_mul]; exact hst)
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have haZ : (a : ℤ) * (g : ℤ) = (s : ℤ) := by exact_mod_cast ha_mul
  have hbZ : (b : ℤ) * (g : ℤ) = (t : ℤ) := by exact_mod_cast hb_mul
  have hv : v = u + (g : ℤ) * (a : ℤ) := by
    rw [mul_comm, haZ, hs]
    ring
  have hw : w = u + (g : ℤ) * (b : ℤ) := by
    rw [mul_comm, hbZ, ht]
    ring
  refine ⟨b, by omega, fun h => ?_⟩
  calc
    (h • ({u, v, w} : Finset ℤ)).card =
        (h • ({u, u + (g : ℤ) * (a : ℤ), u + (g : ℤ) * (b : ℤ)} : Finset ℤ)).card := by
      rw [← hv, ← hw]
    _ = _ := card_nsmul_affine_triple u (g : ℤ) (by omega) hab hcop h

/-- The explicit profiles give exactly the length-`ℓ` trajectories of three-element
integer finsets, and there are `ℓ` of them. Coordinate `i` counts the `(i.val + 1)`-fold sumset. -/
theorem three_element_sumset_trajectories (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    let profile : ℕ → Fin ℓ → ℕ := fun b i =>
      (i.val + 1 + 2).choose 2 - (i.val + 1 + 2 - b).choose 2
    let trajectories := (Finset.Icc 2 (ℓ + 1)).image profile
    trajectories.card = ℓ ∧ ∀ t : Fin ℓ → ℕ,
      t ∈ trajectories ↔ ∃ A : Finset ℤ, A.card = 3 ∧
        ∀ i : Fin ℓ, t i = ((i.val + 1) • A).card := by
  intro profile trajectories
  have separates {b c : ℕ} (hb : 2 ≤ b) (hc : c ≤ ℓ + 1) (hbc : b < c) :
      profile b ≠ profile c := by
    intro heq
    let i : Fin ℓ := ⟨b - 1, by omega⟩
    have hi : i.val + 1 + 2 = b + 2 := by
      change b - 1 + 1 + 2 = b + 2
      omega
    have he := congrFun heq i
    change (i.val + 1 + 2).choose 2 - (i.val + 1 + 2 - b).choose 2 =
      (i.val + 1 + 2).choose 2 - (i.val + 1 + 2 - c).choose 2 at he
    rw [hi, show b + 2 - b = 2 by omega, Nat.choose_self,
      Nat.choose_eq_zero_of_lt (by omega : b + 2 - c < 2), Nat.sub_zero] at he
    have hpos : 0 < (b + 2).choose 2 := Nat.choose_pos (by omega)
    omega
  have hinj : Set.InjOn profile (↑(Finset.Icc 2 (ℓ + 1)) : Set ℕ) := by
    intro b hb c hc heq
    have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
    have hc' := Finset.mem_Icc.mp (Finset.mem_coe.mp hc)
    rcases lt_trichotomy b c with hlt | rfl | hgt
    · exact (separates hb'.1 hc'.2 hlt heq).elim
    · rfl
    · exact (separates hc'.1 hb'.2 hgt heq.symm).elim
  refine ⟨?_, ?_⟩
  · change ((Finset.Icc 2 (ℓ + 1)).image profile).card = ℓ
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · intro t
    change t ∈ (Finset.Icc 2 (ℓ + 1)).image profile ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
      let A : Finset ℤ := {0, 1, (b : ℤ)}
      have hA : A.card = 3 := by
        exact Finset.card_eq_three.mpr ⟨0, 1, (b : ℤ), by decide, by omega, by omega, rfl⟩
      refine ⟨A, hA, fun i => ?_⟩
      have h := card_nsmul_affine_triple 0 1 (by decide) (a := 1) (b := b)
        (by omega) (Nat.coprime_one_left b) (i.val + 1)
      simpa only [A, profile, Nat.cast_one, one_mul, zero_add] using h.symm
    · rintro ⟨A, hA, ht⟩
      obtain ⟨b, hb, hA'⟩ := exists_normalized_profile hA
      refine ⟨min b (ℓ + 1), Finset.mem_Icc.mpr ⟨le_min hb (by omega), min_le_right _ _⟩, ?_⟩
      funext i
      rw [ht i, hA' (i.val + 1)]
      change (i.val + 1 + 2).choose 2 - (i.val + 1 + 2 - min b (ℓ + 1)).choose 2 =
        (i.val + 1 + 2).choose 2 - (i.val + 1 + 2 - b).choose 2
      by_cases hb' : b ≤ ℓ + 1
      · rw [min_eq_left hb']
      · have hi : i.val < ℓ := i.isLt
        rw [min_eq_right (by omega : ℓ + 1 ≤ b),
          Nat.choose_eq_zero_of_lt (by omega : i.val + 1 + 2 - (ℓ + 1) < 2),
          Nat.choose_eq_zero_of_lt (by omega : i.val + 1 + 2 - b < 2)]

end D5.S3.Arith.Additive.NathansonTripleSumsetTrajectories
