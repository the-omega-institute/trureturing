/- GID: D5/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OctantThirdCornerOverlap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Fib.Basic]
   utility: none
   digest: Gives the sharp squared overlap of the specified depth-three octant corner plane at every positive integer height budget. -/

import Lean
import Mathlib.Data.Nat.Fib.Basic

/-!
# Sharp finite-height overlap in the signed third-corner plane

In the fixed rational orthonormal plane of the specified depth-three octant corner,
the shear sends the ordered probes `(q,p)` and `(-p,q)` to `(q+4*p,p)` and `(4*q-p,q)`.
Their dot product is four times the mixed quadratic and their determinant is the
height. The two-dimensional Gram identity gives the squared normalized ray
overlap as the ratio of the integer numerator and denominator below.

[Source](https://github.com/the-omega-institute/trureturing-requests/issues/1396#issuecomment-7396028566)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap

/-- Squared height of the signed integer address. -/
def height (p q : Int) : Int := p*p + q*q

private def mixed (p q : Int) : Int := q * q + 4 * p * q - p * p

private def defect (p q : Int) : Int := p * p + p * q - q * q

private theorem defect_flip (p q : Int) : defect q (p + q) = -defect p q := by
  unfold defect
  grind

private theorem nat_descent (p q : Nat) (h : p * p + p * q = q * q) : p = 0 ∧ q = 0 := by
  by_cases hz : p = 0
  · subst p
    constructor
    · rfl
    · have hh : q * q = 0 := by simpa using h.symm
      simpa using (Nat.mul_eq_zero.mp hh)
  by_cases hq : q = 0
  · subst q
    have hh : p * p = 0 := by simpa using h
    simp_all
  have hlt : p < q := by
    apply Classical.byContradiction
    intro hc
    have hn : q ≤ p := by omega
    have ha : q * q ≤ p * p := Nat.mul_le_mul hn hn
    have hb : 0 < p * q := Nat.mul_pos (by omega) (by omega)
    omega
  let r := q-p
  have heq : q = p + r := by dsimp [r]; omega
  have hr : r * r + r * p = p * p := by
    rw [heq] at h
    grind
  obtain ⟨_, hp⟩ := nat_descent r p hr
  contradiction
termination_by q

private theorem signed_descent (p q : Int) (h : p * p + p * q = q * q) : p = 0 ∧ q = 0 := by
  have nonneg_case (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (he : x * x + x * y = y * y) : x = 0 ∧ y = 0 := by
    have he' : x.toNat * x.toNat + x.toNat * y.toNat = y.toNat * y.toNat := by
      have h1 : x = (x.toNat : Int) := by omega
      have h2 : y = (y.toNat : Int) := by omega
      rw [h1,h2] at he
      exact Int.ofNat_inj.mp he
    obtain ⟨a,b⟩ := nat_descent _ _ he'
    omega
  have pos_y (x y : Int) (hy : 0 ≤ y) (he : x * x + x * y = y * y) : x = 0 ∧ y = 0 := by
    by_cases hx : 0 ≤ x
    · exact nonneg_case x y hx hy he
    · have hu : 0 ≤ -y-x := by
        apply Classical.byContradiction
        intro hn
        have ht : 0 < x + y := by omega
        have hp : x * (x + y) < 0 := Int.mul_neg_of_neg_of_pos (by omega) ht
        have hs : 0 ≤ y * y := Int.mul_nonneg hy hy
        grind
      have hh : (-y-x) * (-y-x) + (-y-x) * y = y * y := by grind
      obtain ⟨h1,h2⟩ := nonneg_case (-y-x) y hu hy hh
      omega
  by_cases hq : 0 ≤ q
  · exact pos_y p q hq h
  · obtain ⟨h1,h2⟩ := pos_y (-p) (-q) (by omega) (by grind)
    omega

private abbrev fibPair (n : Nat) : Nat × Nat := (Nat.fib n, Nat.fib (n + 1))

private theorem fib_pair_succ (n : Nat) :
    fibPair (n + 1) = ((fibPair n).2, (fibPair n).1 + (fibPair n).2) := by
  simp [fibPair, Nat.fib_add_two]

private def unitPair (p q : Nat) : Prop :=
  p * p + p * q + 1 = q * q ∨ q * q + 1 = p * p + p * q

private theorem positive_unit_is_fib (p q : Nat) (hq : 0 < q) (h : unitPair p q) :
    ∃ n, fibPair n = (p,q) := by
  unfold unitPair at h
  by_cases hp : p = 0
  · subst p
    have hs : q * q = 1 := by omega
    have h1 : q = 1 := by
      apply Classical.byContradiction
      intro hn
      have h2 : 2 ≤ q := by omega
      have h4 := Nat.mul_le_mul h2 h2
      omega
    exact ⟨0, by subst q; rfl⟩
  have hle : p ≤ q := by
    apply Classical.byContradiction
    intro hn
    have ht : q + 1 ≤ p := by omega
    have hsq := Nat.mul_le_mul ht ht
    have hb : 0 < p * q := Nat.mul_pos (by omega) hq
    have hf : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by grind
    omega
  let r := q-p
  have he : q = p + r := by dsimp [r]; omega
  have hr : unitPair r p := by
    rw [he] at h
    unfold unitPair
    rcases h with h | h
    · right; grind
    · left; grind
  have hn : r + p < p + q := by dsimp [r]; omega
  obtain ⟨n,ee⟩ := positive_unit_is_fib r p (by omega) hr
  exact ⟨n + 1, by rw [fib_pair_succ, ee, he, Nat.add_comm]⟩
termination_by p + q

private theorem height_growth (p q : Nat) (h : q > 0) :
    q * q + (p + q) * (p + q) < 3 * (p * p + q * q) := by
  have hs : 0 ≤ ((p:Int)-(q:Int)) * ((p:Int)-(q:Int)) := by have hh := Int.sq_nonneg ((p:Int)-(q:Int)); grind
  have hp : 0 ≤ (p:Int) * (p:Int) := Int.mul_nonneg (by omega) (by omega)
  have he : 3 * ((p:Int) * p + q * q) - (q * q + (p + q) * (p + q)) =
    (p:Int) * p + ((p:Int)-q) * ((p:Int)-q) := by grind
  have hw : 0 < (p:Int) * p + ((p:Int)-q) * ((p:Int)-q) := by
    by_cases hz : p = 0
    · subst p
      have hh : 0 < (q:Int) * q := Int.mul_pos (by omega) (by omega)
      grind
    · have hh : 0 < (p:Int) * p := Int.mul_pos (by omega) (by omega)
      omega
  have hi : (q:Int) * q + ((p:Int) + q) * (p + q) < 3 * ((p:Int) * p + q * q) := by omega
  exact Int.ofNat_lt.mp hi

private theorem mod_square (z : Int) : z * z % 5 = 0 ∨ z * z % 5 = 1 ∨ z * z % 5 = 4 := by
  rw [Int.mul_emod]
  have hc : z%5 = 0 ∨ z%5 = 1 ∨ z%5 = 2 ∨ z%5 = 3 ∨ z%5 = 4 := by omega
  rcases hc with h|h|h|h|h <;> simp [h]

private theorem defect_size (p q : Int) (hn : p ≠ 0 ∨ q ≠ 0) :
    defect p q = 1 ∨ defect p q = -1 ∨ 4 ≤ (defect p q).natAbs := by
  have hzero : defect p q ≠ 0 := by
    intro h
    have he : p * p + p * q = q * q := by unfold defect at h; omega
    obtain ⟨hp,hq⟩ := signed_descent _ _ he
    omega
  have he : (2 * p + q) * (2 * p + q) = 4 * (defect p q) + 5 * q * q := by unfold defect; grind
  have hm := mod_square (2 * p + q)
  rw [he] at hm
  have hdiv : (4 * defect p q + 5 * q * q)%5 = (4 * defect p q)%5 := by
    have ht : 5 * q * q = q * q * 5 := by grind
    rw [ht, Int.add_mul_emod_self_right]
  rw [hdiv] at hm
  omega

/-- The squared height of the consecutive Fibonacci pair. -/
def fibHeight (n : Nat) : Nat :=
  Nat.fib n * Nat.fib n + Nat.fib (n + 1) * Nat.fib (n + 1)

private theorem from_nn (x y : Int) (hx : 0 ≤ x) (hy : 0 < y)
    (hd : defect x y = 1 ∨ defect x y = -1) :
    ∃ n, height x y = (fibHeight n : Int) := by
  let a := x.toNat
  let b := y.toNat
  have ha : x = (a:Int) := by dsimp [a]; omega
  have hb : y = (b:Int) := by dsimp [b]; omega
  have hu : unitPair a b := by
    unfold unitPair
    unfold defect at hd
    rcases hd with h|h
    · right
      apply Int.ofNat_inj.mp
      show (b:Int) * b + 1 = (a:Int) * a + a * b
      rw [←ha,←hb]; omega
    · left
      apply Int.ofNat_inj.mp
      show (a:Int) * a + a * b + 1 = (b:Int) * b
      rw [←ha,←hb]; omega
  obtain ⟨n,hn⟩ := positive_unit_is_fib a b (by omega) hu
  refine ⟨n, ?_⟩
  change height x y = ((fibPair n).1 * (fibPair n).1 + (fibPair n).2 * (fibPair n).2 : Nat)
  rw [hn, ha, hb]
  rfl

private theorem unit_height (p q : Int) (hd : defect p q = 1 ∨ defect p q = -1) :
    ∃ n, height p q = (fibHeight n : Int) := by
  have rot (x y : Int) : defect (-y) x = -defect x y := by unfold defect; grind
  have rh (x y : Int) : height (-y) x = height x y := by unfold height; grind
  have neg (x y : Int) : defect (-x) (-y) = defect x y := by unfold defect; grind
  have nh (x y : Int) : height (-x) (-y) = height x y := by unfold height; grind
  have half (x y : Int) (hx : 0 ≤ x) (hh : defect x y = 1 ∨ defect x y = -1) :
      ∃ n, height x y = (fibHeight n : Int) := by
    by_cases hy : 0 < y
    · exact from_nn _ _ hx hy hh
    · by_cases hpos : 0 < x
      · rw [←rh x y]
        apply from_nn _ _ (by omega) hpos
        rw [rot]; omega
      · have x0 : x = 0 := by omega
        subst x
        have yneg : 0 < -y := by
          by_cases yy : y = 0
          · subst y; simp [defect] at hh
          · omega
        rw [←nh 0 y]
        apply from_nn _ _ (by omega) yneg
        rw [neg]; exact hh
  by_cases hp : 0 ≤ p
  · exact half _ _ hp hd
  · rw [←nh p q]
    apply half _ _ (by omega)
    rw [neg]; exact hd

private theorem fib_pos (n : Nat) : 0 < (fibPair n).2 := by
  exact Nat.fib_pos.2 (by omega)

private theorem fib_size (n : Nat) : fibHeight n < fibHeight (n + 1) ∧ fibHeight (n + 1) < 3 * fibHeight n := by
  let p := (fibPair n).1
  let q := (fibPair n).2
  have hq : 0 < q := fib_pos n
  have step : fibHeight (n + 1) = q * q + (p + q) * (p + q) := by
    change (fibPair (n + 1)).1 * (fibPair (n + 1)).1 +
      (fibPair (n + 1)).2 * (fibPair (n + 1)).2 = _
    rw [fib_pair_succ]
  rw [step]
  change p * p + q * q < q * q + (p + q) * (p + q) ∧ q * q + (p + q) * (p + q) < 3 * (p * p + q * q)
  constructor
  · have hqq : 0 < q * q := Nat.mul_pos hq hq
    have he : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by grind
    omega
  · exact height_growth _ _ hq

private theorem fib_mono (n m : Nat) (hn : n ≤ m) : fibHeight n ≤ fibHeight m := by
  induction m with
  | zero =>
    have he : n = 0 := by omega
    exact he ▸ Nat.le_refl _
  | succ m ih =>
    by_cases he : n = m + 1
    · subst n; omega
    · have a := ih (by omega)
      have b := (fib_size m).1
      omega

private theorem budget_interval (B : Nat) (hb : 0 < B) :
    ∃ n, fibHeight n ≤ B ∧ B < fibHeight (n + 1) := by
  induction B with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k; exact ⟨0, by decide⟩
    · obtain ⟨n,lo,hi⟩ := ih (by omega)
      by_cases h : k + 1 < fibHeight (n + 1)
      · exact ⟨n, by omega⟩
      · have a := (fib_size (n + 1)).1
        exact ⟨n + 1, by omega⟩

private theorem integer_separation (p q : Int) (n : Nat) (hn : p ≠ 0 ∨ q ≠ 0)
    (cap : height p q < (fibHeight (n + 1) : Int)) :
    height p q ≤ (fibHeight n : Int) * (defect p q).natAbs := by
  have hh : (0:Nat) < fibHeight n := by
    have hk := fib_mono 0 n (by omega)
    change 1 ≤ fibHeight n at hk
    omega
  rcases defect_size p q hn with hu|hu|hg
  · obtain ⟨m,hm⟩ := unit_height p q (Or.inl hu)
    have mn : m ≤ n := by
      apply Classical.byContradiction
      intro h
      have bad := fib_mono (n + 1) m (by omega)
      omega
    have bd := fib_mono m n mn
    simp [hu,hm]
    omega
  · obtain ⟨m,hm⟩ := unit_height p q (Or.inr hu)
    have mn : m ≤ n := by
      apply Classical.byContradiction
      intro h
      have bad := fib_mono (n + 1) m (by omega)
      omega
    have bd := fib_mono m n mn
    simp [hu,hm]
    omega
  · have g := (fib_size n).2
    have bound := Nat.mul_le_mul_left (fibHeight n) hg
    have hcast : ((fibHeight n * (defect p q).natAbs : Nat) : Int) =
      (fibHeight n : Int) * (defect p q).natAbs := rfl
    omega

private theorem fib_defect (n : Nat) : defect ((fibPair n).1:Int) ((fibPair n).2:Int) = 1 ∨
    defect ((fibPair n).1:Int) ((fibPair n).2:Int) = -1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [fib_pair_succ]
    change defect ((fibPair n).2:Int) ((fibPair n).1 + (fibPair n).2: Int) = 1 ∨ _
    have hf := defect_flip ((fibPair n).1:Int) ((fibPair n).2:Int)
    change _ ∨ defect ((fibPair n).2:Int) ((fibPair n).1 + (fibPair n).2: Int) = -1
    omega


/-- Integer numerator of the squared fixed-metric ray overlap. -/
def overlapNum (p q : Int) : Int := 16 * (mixed p q) ^ 2
/-- Integer denominator of the squared fixed-metric ray overlap. -/
def overlapDen (p q : Int) : Int := (height p q) ^ 2 + overlapNum p q

private theorem comparison_identity (p q h : Int) :
   (80 * h ^ 2-64) * overlapDen p q-overlapNum p q * (81 * h ^ 2-64) =
   64 * ((h * defect p q) ^ 2-(height p q) ^ 2) := by
  unfold overlapDen overlapNum mixed defect height
  grind

private theorem overlap_upper (p q : Int) (n : Nat) (hn : p ≠ 0 ∨ q ≠ 0)
    (cap : height p q < (fibHeight (n + 1) : Int)) :
    overlapNum p q * (81 * (fibHeight n:Int) ^ 2-64) ≤
    (80 * (fibHeight n:Int) ^ 2-64) * overlapDen p q := by
  let h : Int := fibHeight n
  let a := height p q
  let d := defect p q
  have hsq : 0 ≤ a := by
    have a1 := Int.sq_nonneg p
    have a2 := Int.sq_nonneg q
    dsimp [a,height]; grind
  have ha : a ≤ h * (d.natAbs:Int) := integer_separation _ _ _ hn cap
  have hh : a * a ≤ (h * (d.natAbs:Int)) * (h * (d.natAbs:Int)) :=
    Int.mul_le_mul ha ha hsq (by omega)
  have hsign : (d.natAbs:Int) = d ∨ (d.natAbs:Int) = -d := by omega
  have hp : a ^ 2 ≤ (h * d) ^ 2 := by
    rcases hsign with hh'|hh' <;> rw [hh'] at hh <;> grind
  have hi := comparison_identity p q h
  change overlapNum p q * (81 * h ^ 2-64) ≤ (80 * h ^ 2-64) * overlapDen p q
  dsimp [a,d] at hp
  omega


private theorem overlap_den_pos (p q : Int) (hn : p ≠ 0 ∨ q ≠ 0) :
    0 < overlapDen p q := by
  have hp := Int.sq_nonneg p
  have hq := Int.sq_nonneg q
  have hheight : 0 < height p q := by
    unfold height
    rcases hn with hp' | hq'
    · have hpp : 0 < p ^ 2 := by
        rw [pow_two]
        exact lt_of_le_of_ne (by simpa [pow_two] using hp)
          (Ne.symm fun h => hp' ((Int.mul_eq_zero.mp h).elim id id))
      grind
    · have hqq : 0 < q ^ 2 := by
        rw [pow_two]
        exact lt_of_le_of_ne (by simpa [pow_two] using hq)
          (Ne.symm fun h => hq' ((Int.mul_eq_zero.mp h).elim id id))
      grind
  have hs : 0 < height p q * height p q := Int.mul_pos hheight hheight
  have ha := Int.sq_nonneg (mixed p q)
  unfold overlapDen overlapNum
  grind

private theorem fib_overlap_values (n : Nat) :
    let p : Int := Nat.fib n
    let q : Int := Nat.fib (n + 1)
    let h : Int := fibHeight n
    overlapNum p q = 80 * h ^ 2 - 64 ∧ overlapDen p q = 81 * h ^ 2 - 64 := by
  let p : Int := Nat.fib n
  let q : Int := Nat.fib (n + 1)
  let h : Int := fibHeight n
  have hh : height p q = h := rfl
  have hu : defect p q = 1 ∨ defect p q = -1 := fib_defect n
  have hid : overlapNum p q = 80 * (height p q) ^ 2 - 64 * (defect p q) ^ 2 := by
    unfold overlapNum mixed height defect
    grind
  rw [hh] at hid
  change overlapNum p q = 80 * h ^ 2 - 64 ∧ overlapDen p q = 81 * h ^ 2 - 64
  rcases hu with hu | hu <;> rw [hu] at hid <;> unfold overlapDen <;> rw [hh] <;> grind

/-- For every positive budget, the last Fibonacci height within the budget
gives the sharp squared overlap of the specified third-corner probe pair.
The bound uses integer cross products and holds for every nonzero signed address
within the budget. A primitive consecutive Fibonacci address attains it. -/
theorem every_budget (B : Nat) (hb : 0 < B) :
    ∃ n : Nat, fibHeight n ≤ B ∧ B < fibHeight (n + 1) ∧
      0 < fibHeight n ∧ (∀ d : Nat, d ∣ Nat.fib n → d ∣ Nat.fib (n + 1) → d = 1) ∧
      (∀ p q : Int, (p ≠ 0 ∨ q ≠ 0) → height p q ≤ (B : Int) →
        0 < overlapDen p q ∧
        overlapNum p q * (81 * (fibHeight n : Int) ^ 2 - 64) ≤
          (80 * (fibHeight n : Int) ^ 2 - 64) * overlapDen p q) ∧
      (let p : Int := Nat.fib n
       let q : Int := Nat.fib (n + 1)
       let h : Int := fibHeight n
       overlapNum p q = 80 * h ^ 2 - 64 ∧ overlapDen p q = 81 * h ^ 2 - 64 ∧
         overlapNum p q * (81 * h ^ 2 - 64) = (80 * h ^ 2 - 64) * overlapDen p q) := by
  obtain ⟨n, hlo, hhi⟩ := budget_interval B hb
  have hpos := fib_mono 0 n (Nat.zero_le n)
  change 1 ≤ fibHeight n at hpos
  refine ⟨n, hlo, hhi, hpos, ?_, ?_, ?_⟩
  · intro d hp hq
    exact Nat.eq_one_of_dvd_one ((Nat.fib_coprime_fib_succ n) ▸ Nat.dvd_gcd hp hq)
  · intro p q hn hc
    exact ⟨overlap_den_pos p q hn, overlap_upper p q n hn (by omega)⟩
  · dsimp only
    obtain ⟨hnum, hden⟩ := fib_overlap_values n
    exact ⟨hnum, hden, by rw [hnum, hden]⟩

end D5.S3.Geometry.UnitQuaternions.OctantThirdCornerOverlap
