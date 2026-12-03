/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/DoubleStarArithmetic
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The attained arithmetic bounds for double stars coincide for all positive leaf counts. -/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Order.Lattice.Nat

/-!
The arithmetic identity asked for by Fokam Souop and Bitjoka, arXiv:2611.38607v1,
Section 9, Problem 1.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic

/-- The expression indexed by the denominator in the rounded lower bound. -/
@[expose] public def lowerTerm (a b h : ℕ) : ℕ :=
  h * (2 * ((a + b) ⌈/⌉ h) - 1 + (a ⌈/⌉ h) + (b ⌈/⌉ h))

/-- The two construction terms for an enlargement of the leaf counts. -/
@[expose] public def upperTerm (A B : ℕ) : ℕ :=
  min (3 * (A + B) - A.gcd B) (5 * max A B)

/-- The minimum over the paper's denominator range for positive leaf counts. -/
@[expose] public noncomputable def lowerMin (a b : ℕ) : ℕ :=
  sInf {n | ∃ h, 1 ≤ h ∧ h < a + b ∧ n = lowerTerm a b h}

/-- The minimum over all coordinatewise enlargements of the leaf counts. -/
@[expose] public noncomputable def upperMin (a b : ℕ) : ℕ :=
  sInf {n | ∃ A B, a ≤ A ∧ b ≤ B ∧ n = upperTerm A B}

private theorem lowerMin_attained {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ h, 1 ≤ h ∧ h < a + b ∧ lowerMin a b = lowerTerm a b h :=
  Nat.sInf_mem (s := {n | ∃ h, 1 ≤ h ∧ h < a + b ∧ n = lowerTerm a b h})
    ⟨lowerTerm a b 1, 1, le_rfl, by omega, rfl⟩

private theorem upperMin_attained (a b : ℕ) :
    ∃ A B, a ≤ A ∧ b ≤ B ∧ upperMin a b = upperTerm A B :=
  Nat.sInf_mem (s := {n | ∃ A B, a ≤ A ∧ b ≤ B ∧ n = upperTerm A B})
    ⟨upperTerm a b, a, b, le_rfl, le_rfl, rfl⟩

private theorem lowerTerm_at_one (a b : ℕ) : lowerTerm a b 1 = 3 * (a + b) - 1 := by
  simp only [lowerTerm, Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, one_mul]
  omega

private theorem ceilDiv_pos {x h : ℕ} (hx : 0 < x) (hh : 0 < h) : 0 < x ⌈/⌉ h := by
  by_contra! hz
  have hcover := (ceilDiv_le_iff_le_mul hh).1 hz
  exact hx.not_ge (by simpa using hcover)

private theorem ceilDiv_eq_one {x h : ℕ} (hx : 0 < x) (hle : x ≤ h) :
    x ⌈/⌉ h = 1 := by
  have hh := hx.trans_le hle
  have hupper : x ⌈/⌉ h ≤ 1 := (ceilDiv_le_iff_le_mul hh).2 (by simpa using hle)
  exact le_antisymm hupper (ceilDiv_pos hx hh)

private theorem lowerMin_le_at_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    lowerMin a b ≤ 3 * (a + b) - 1 :=
  (Nat.sInf_le (s := {n | ∃ h, 1 ≤ h ∧ h < a + b ∧ n = lowerTerm a b h})
    ⟨1, le_rfl, by omega, rfl⟩).trans_eq (lowerTerm_at_one a b)

private theorem lowerMin_le_term {a b h : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    lowerMin a b ≤ lowerTerm a b h := by
  by_cases hsmall : h < a + b
  · exact Nat.sInf_le (s := {n | ∃ d, 1 ≤ d ∧ d < a + b ∧ n = lowerTerm a b d})
      ⟨h, hh, hsmall, rfl⟩
  · have hlarge : a + b ≤ h := le_of_not_gt hsmall
    have ha' : a ≤ h := by omega
    have hb' : b ≤ h := by omega
    rw [lowerTerm, ceilDiv_eq_one (Nat.add_pos_left ha b) hlarge,
      ceilDiv_eq_one ha ha', ceilDiv_eq_one hb hb']
    have hbound := lowerMin_le_at_one ha hb
    omega

private theorem lowerMin_le_gcdTerm {a b A B : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haA : a ≤ A) (hbB : b ≤ B) : lowerMin a b ≤ 3 * (A + B) - A.gcd B := by
  let g := A.gcd B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B (ha.trans_le haA)
  obtain ⟨p, hp⟩ := Nat.gcd_dvd_left A B
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right A B
  change A = g * p at hp
  change B = g * q at hq
  have hsum : A + B = g * (p + q) := by rw [hp, hq, Nat.mul_add]
  have hpq : 0 < p + q := by
    by_contra! hzero
    have : p = 0 := by omega
    simp [this] at hp
    omega
  have hp' : a ⌈/⌉ g ≤ p := (ceilDiv_le_iff_le_mul hg).2 (haA.trans_eq hp)
  have hq' : b ⌈/⌉ g ≤ q := (ceilDiv_le_iff_le_mul hg).2 (hbB.trans_eq hq)
  have hr' : (a + b) ⌈/⌉ g ≤ p + q :=
    (ceilDiv_le_iff_le_mul hg).2 ((Nat.add_le_add haA hbB).trans_eq hsum)
  calc
    lowerMin a b ≤ lowerTerm a b g := lowerMin_le_term ha hb hg
    _ ≤ g * (3 * (p + q) - 1) := Nat.mul_le_mul_left g (by omega)
    _ = 3 * (A + B) - g := by rw [Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm g 3, ← hsum]

private theorem lowerMin_le_maxTerm {a b A B : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haA : a ≤ A) (hbB : b ≤ B) : lowerMin a b ≤ 5 * max A B := by
  let M := max A B
  have haM : a ≤ M := haA.trans (le_max_left A B)
  have hbM : b ≤ M := hbB.trans (le_max_right A B)
  have hM : 0 < M := ha.trans_le haM
  have hr : (a + b) ⌈/⌉ M ≤ 2 := (ceilDiv_le_iff_le_mul hM).2 (by omega)
  calc
    lowerMin a b ≤ lowerTerm a b M := lowerMin_le_term ha hb hM
    _ ≤ M * 5 := by
      rw [lowerTerm, ceilDiv_eq_one ha haM, ceilDiv_eq_one hb hbM]
      exact Nat.mul_le_mul_left M (by omega)
    _ = 5 * max A B := Nat.mul_comm _ _

private theorem ceilDiv_add_bounds {a b h : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    (a + b) ⌈/⌉ h ≤ (a ⌈/⌉ h) + (b ⌈/⌉ h) ∧
    (a ⌈/⌉ h) + (b ⌈/⌉ h) ≤ (a + b) ⌈/⌉ h + 1 := by
  let p := a ⌈/⌉ h
  let q := b ⌈/⌉ h
  let r := (a + b) ⌈/⌉ h
  have hp : 0 < p := ceilDiv_pos ha hh
  have hq : 0 < q := ceilDiv_pos hb hh
  have hpa : a ≤ h * p := (ceilDiv_le_iff_le_mul hh).1 le_rfl
  have hqb : b ≤ h * q := (ceilDiv_le_iff_le_mul hh).1 le_rfl
  have hrs : a + b ≤ h * r := (ceilDiv_le_iff_le_mul hh).1 le_rfl
  have hap : h * (p - 1) < a := by
    apply lt_of_not_ge
    intro hle
    have : p ≤ p - 1 := (ceilDiv_le_iff_le_mul hh).2 hle
    omega
  have hbq : h * (q - 1) < b := by
    apply lt_of_not_ge
    intro hle
    have : q ≤ q - 1 := (ceilDiv_le_iff_le_mul hh).2 hle
    omega
  refine ⟨(ceilDiv_le_iff_le_mul hh).2 ?_, ?_⟩
  · rw [Nat.mul_add]
    exact Nat.add_le_add hpa hqb
  · have hbefore : h * ((p - 1) + (q - 1)) < h * r := by
      rw [Nat.mul_add]
      exact (Nat.add_lt_add hap hbq).trans_le hrs
    have := Nat.lt_of_mul_lt_mul_left hbefore
    change p + q ≤ r + 1
    omega

/-- Problem 1 for every pair of positive leaf counts. -/
public theorem result (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : lowerMin a b = upperMin a b := by
  apply le_antisymm
  · obtain ⟨A, B, haA, hbB, hU⟩ := upperMin_attained a b
    rw [hU, upperTerm]
    exact le_min (lowerMin_le_gcdTerm ha hb haA hbB) (lowerMin_le_maxTerm ha hb haA hbB)
  · obtain ⟨h, hh, _, hL⟩ := lowerMin_attained ha hb
    let p := a ⌈/⌉ h
    let q := b ⌈/⌉ h
    let r := (a + b) ⌈/⌉ h
    have hp : a ≤ h * p := (ceilDiv_le_iff_le_mul hh).1 le_rfl
    have hq : b ≤ h * q := (ceilDiv_le_iff_le_mul hh).1 le_rfl
    have hr : a + b ≤ h * r := (ceilDiv_le_iff_le_mul hh).1 le_rfl
    have hrpos : 0 < r := ceilDiv_pos (Nat.add_pos_left ha b) hh
    have hbounds : r ≤ p + q ∧ p + q ≤ r + 1 := ceilDiv_add_bounds ha hb hh
    have hsum : r = p + q := by
      by_contra hne
      have hbranch : p + q = r + 1 := by omega
      have hfactor : 2 * r - 1 + p + q = 3 * r := by omega
      have hL' : lowerMin a b = 3 * (h * r) := by
        rw [hL]
        change h * (2 * r - 1 + p + q) = _
        rw [hfactor, Nat.mul_left_comm]
      have := lowerMin_le_at_one ha hb
      omega
    have hg : h ≤ (h * p).gcd (h * q) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (ha.trans_le hp))
        (Nat.dvd_gcd (dvd_mul_right h p) (dvd_mul_right h q))
    calc
      upperMin a b ≤ upperTerm (h * p) (h * q) :=
        Nat.sInf_le (s := {n | ∃ A B, a ≤ A ∧ b ≤ B ∧ n = upperTerm A B})
          ⟨h * p, h * q, hp, hq, rfl⟩
      _ ≤ 3 * (h * p + h * q) - (h * p).gcd (h * q) := min_le_left _ _
      _ ≤ 3 * (h * r) - h := by rw [← Nat.mul_add, ← hsum]; omega
      _ = lowerMin a b := by
        rw [hL]
        change _ = h * (2 * r - 1 + p + q)
        have hfactor : 2 * r - 1 + p + q = 3 * r - 1 := by omega
        rw [hfactor, Nat.mul_sub, Nat.mul_one, Nat.mul_left_comm h 3]

end D5.S3.Combinatorics.Graph.CayleyGraphs.DoubleStarArithmetic
