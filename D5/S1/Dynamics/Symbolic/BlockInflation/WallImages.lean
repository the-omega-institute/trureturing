/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/WallImages
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/WallImages
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With close scales a binary rule on the line sends a wall to a wall or to a constant. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Images of constant configurations and of configurations with one wall

A wall is a configuration on the line with one value to the left of a point and the other value
from that point on. Let `F` be a binary rule of finite radius that commutes with shifts, and assume
that its set of scales contains close pairs. Comparing `b` and `b + t` steps, with `t` small against
`b`, shows that the image of a wall is again a wall or a constant.

* `HasRadius r F`: `F` commutes with shifts, and the new value at `i` depends only on the cells at
  distance at most `r`.
* `hasRadius_iterate`: the iterate `F^t` has radius `r t`.
* `image_const_wall`: there are three cases. All constants and walls go to one constant;
  or constants are fixed, and the two kinds of walls are shifted, each by its own amount; or
  constants are exchanged, and every wall goes to the opposite wall, shifted by a common amount.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.WallImages

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales

/-- The rule `F` commutes with shifts, and `F x i` depends only on the values `x j` with
`|j - i| ≤ r`. -/
structure HasRadius (r : ℕ) (F : (ℤ → Bool) → ℤ → Bool) : Prop where
  /-- Configurations that agree on `[i - r, i + r]` have the same new value at `i`. -/
  loc : ∀ x y i, (∀ j : ℤ, i - r ≤ j → j ≤ i + r → x j = y j) → F x i = F y i
  /-- The rule commutes with all shifts. -/
  shift : ∀ (p : ℤ) x, F (fun i => x (i - p)) = fun i => F x (i - p)

/-- The configuration with the value `c` to the left of `p` and the other value from `p` on. -/
def wall (c : Bool) (p : ℤ) : ℤ → Bool := fun i => if i < p then c else !c

variable {F : (ℤ → Bool) → ℤ → Bool} {r : ℕ}

private theorem HasRadius.iterate_loc (hF : HasRadius r F) (t : ℕ) : ∀ (x y : ℤ → Bool) (i : ℤ),
    (∀ j : ℤ, i - r * t ≤ j → j ≤ i + r * t → x j = y j) → F^[t] x i = F^[t] y i := by
  induction t with
  | zero => intro x y i h; exact h i (by simp) (by simp)
  | succ t ih =>
    intro x y i h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hF.loc _ _ _ fun j hj1 hj2 => ih _ _ _ fun k hk1 hk2 => h k ?_ ?_
    · push_cast; linarith
    · push_cast; linarith

private theorem HasRadius.iterate_shift (hF : HasRadius r F) (t : ℕ) (p : ℤ) (x : ℤ → Bool) :
    F^[t] (fun i => x (i - p)) = fun i => F^[t] x (i - p) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hF.shift]

/-- **Iterates.** If the rule `F` has radius `r`, its iterate `F^t` has radius `r t`. -/
theorem hasRadius_iterate (hF : HasRadius r F) (t : ℕ) : HasRadius (r * t) F^[t] where
  loc x y i h := hF.iterate_loc t x y i fun j h1 h2 =>
    h j (by push_cast; exact h1) (by push_cast; exact h2)
  shift := hF.iterate_shift t

/-- The value of `F` on constant configurations. -/
private def onConst (F : (ℤ → Bool) → ℤ → Bool) (a : Bool) : Bool := F (fun _ => a) 0

private theorem HasRadius.const (hF : HasRadius r F) (a : Bool) :
    F (fun _ => a) = fun _ => onConst F a := by
  funext i
  have h := congrFun (hF.shift i fun _ => a) i
  rwa [sub_self] at h

private theorem HasRadius.iterate_const (hF : HasRadius r F) (t : ℕ) (a : Bool) :
    F^[t] (fun _ => a) = fun _ => (onConst F)^[t] a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, hF.const, Function.iterate_succ_apply']

private theorem wall_shift (c : Bool) (p : ℤ) : wall c p = fun i => wall c 0 (i - p) := by
  funext i
  simp only [wall, sub_neg]

private theorem inflate_wall {b : ℕ} (hb : 1 ≤ b) (c : Bool) (p : ℤ) :
    inflate b (wall c p) = wall c (b * p) := by
  funext i
  have h : i / (b : ℤ) < p ↔ i < b * p := by
    rw [Int.ediv_lt_iff_lt_mul (by exact_mod_cast hb), mul_comm]
  simp only [inflate, wall, h]

private theorem HasRadius.iterate_wall_left (hF : HasRadius r F) (t : ℕ) (c : Bool) {p i : ℤ}
    (h : i + r * t < p) : F^[t] (wall c p) i = (onConst F)^[t] c := by
  rw [← congrFun (hF.iterate_const t c) i]
  exact hF.iterate_loc t _ _ _ fun j _ hj => ite_eq_left (by linarith)

private theorem HasRadius.iterate_wall_right (hF : HasRadius r F) (t : ℕ) (c : Bool) {p i : ℤ}
    (h : p ≤ i - r * t) : F^[t] (wall c p) i = (onConst F)^[t] (!c) := by
  rw [← congrFun (hF.iterate_const t (!c)) i]
  exact hF.iterate_loc t _ _ _ fun j hj _ => ite_eq_right (by linarith)

private theorem HasRadius.wall_left (hF : HasRadius r F) (c : Bool) {p i : ℤ} (h : i + r < p) :
    F (wall c p) i = onConst F c := hF.iterate_wall_left 1 c (by simpa using h)

private theorem HasRadius.wall_right (hF : HasRadius r F) (c : Bool) {p i : ℤ} (h : p ≤ i - r) :
    F (wall c p) i = onConst F (!c) := hF.iterate_wall_right 1 c (by simpa using h)

private theorem mem_scaleSet_pos {b : ℕ} (hb : b ∈ scaleSet F) : (0 : ℤ) < b := by
  exact_mod_cast hb.1

/-- Comparison of two scales on a wall: `F^t (I_b y) = I_{b+t} y` for `y = F(wall)`. -/
private theorem two_scales_wall {b t : ℕ} (hb : b ∈ scaleSet F) (hbt : b + t ∈ scaleSet F)
    (c : Bool) : F^[t] (inflate b (F (wall c 0))) = inflate (b + t) (F (wall c 0)) := by
  rw [← hb.2, ← hbt.2, inflate_wall hb.1, inflate_wall hbt.1, mul_zero, mul_zero,
    ← Function.iterate_add_apply, Nat.add_comm t b]

/-- If constants go to the constant `α`, so do the configurations with one wall. -/
private theorem HasRadius.wall_of_const (hF : HasRadius r F) (hr : 1 ≤ r)
    (hS : HasClosePairs (scaleSet F)) {α : Bool} (hφ : ∀ a, onConst F a = α) (c : Bool) :
    F (wall c 0) = fun _ => α := by
  funext P
  by_cases h1 : P + r < 0
  · rw [hF.wall_left c h1, hφ]
  by_cases h2 : 0 ≤ P - r
  · rw [hF.wall_right c h2, hφ]
  obtain ⟨b, hb, t, ht, hbt, -, -, hK⟩ := hS (4 * r) 0 1 one_pos
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hK' : 4 * ((r : ℤ) * t) ≤ b := by exact_mod_cast (by rw [← mul_assoc]; exact hK)
  have hrt : (1 : ℤ) ≤ r * t := one_le_mul_of_one_le_of_one_le hr' ht'
  have hPt1 : (t : ℤ) * P ≤ r * t := by nlinarith
  have hPt2 : -((r : ℤ) * t) ≤ t * P := by nlinarith
  have hbpos := mem_scaleSet_pos hb
  have h3 := congrFun (two_scales_wall hb hbt c) (b * P + r * t)
  set y := F (wall c 0) with hy
  have h4 : F^[t] (inflate b y) (b * P + r * t) = (onConst F)^[t] (y P) := by
    rw [← congrFun (hF.iterate_const t (y P)) (b * P + r * t)]
    refine hF.iterate_loc t _ _ _ fun j hj1 hj2 => congrArg y ?_
    rw [Int.ediv_eq_iff_of_pos hbpos]
    constructor <;> linarith
  have h5 : inflate (b + t) y (b * P + r * t) = y P := by
    refine congrArg y ?_
    rw [Int.ediv_eq_iff_of_pos (by push_cast; linarith)]
    push_cast
    constructor <;> linarith
  rw [h4, h5] at h3
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [Function.iterate_succ_apply', hφ] at h3
  exact h3.symm

/-- If `F` acts injectively on constants, a configuration with one wall goes to a configuration
with one wall. -/
private theorem HasRadius.wall_of_injective (hF : HasRadius r F) (hr : 1 ≤ r)
    (hS : HasClosePairs (scaleSet F))
    (hφ : Function.Injective (onConst F))
    (hper : ∀ b t, b ∈ scaleSet F → b + t ∈ scaleSet F → ∀ a, (onConst F)^[t] a = a)
    (d : Bool) : ∃ p : ℤ, -r ≤ p ∧ p ≤ r ∧ F (wall d 0) = wall (onConst F d) p := by
  obtain ⟨b, hb, t, ht, hbt, -, -, hK⟩ := hS (4 * r) 0 1 one_pos
  have hnot : ∀ a, onConst F (!a) = !(onConst F a) := fun a =>
    Bool.eq_not_of_ne (hφ.ne (by cases a <;> simp))
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hK' : 4 * ((r : ℤ) * t) ≤ b := by exact_mod_cast (by rw [← mul_assoc]; exact hK)
  have hrt : (1 : ℤ) ≤ r * t := one_le_mul_of_one_le_of_one_le hr' ht'
  have hbpos := mem_scaleSet_pos hb
  have hbtpos : (0 : ℤ) < ((b + t : ℕ) : ℤ) := mem_scaleSet_pos hbt
  -- the image under `F^t` of a wall is a wall
  obtain ⟨e, he⟩ : ∃ e, F^[t] (wall d 0) = wall d e := by
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.1 hφ) d
    have hyl : ∀ P : ℤ, P + r < 0 → F (wall c 0) P = d := fun P hP => by
      rw [hF.wall_left c hP, hc]
    have hyr : F (wall c 0) r = !d := by
      rw [hF.wall_right c (by simp), hnot, hc]
    have h3 := two_scales_wall hb hbt c
    generalize F (wall c 0) = y at hyl hyr h3
    obtain ⟨P, hP, hPmin⟩ := Int.exists_least_of_bdd (P := fun P => y P ≠ d)
      ⟨-r, fun z hz => by
        by_contra hlt
        exact hz (hyl z (by omega))⟩ ⟨r, by rw [hyr]; cases d <;> simp⟩
    have h4 : ∀ i : ℤ, -(r * t) - 1 ≤ i → i ≤ r * t →
        F^[t] (wall d 0) i = y ((i + b * P) / ((b + t : ℕ) : ℤ)) := by
      intro i hi1 hi2
      have h5 : F^[t] (wall d 0) i = F^[t] (wall d (b * P)) (i + b * P) := by
        rw [wall_shift d (b * P), hF.iterate_shift]
        change _ = F^[t] (wall d 0) (i + b * P - b * P)
        rw [add_sub_cancel_right]
      rw [h5]
      refine Eq.trans (hF.iterate_loc t _ _ _ fun j hj1 hj2 => ?_) (congrFun h3 (i + b * P))
      change wall d (b * P) j = y (j / (b : ℤ))
      by_cases hj : j < b * P
      · have h6 : j / (b : ℤ) = P - 1 := by
          rw [Int.ediv_eq_iff_of_pos hbpos]
          constructor <;> linarith
        rw [wall, ite_eq_left hj, h6]
        by_contra hne
        have := hPmin (P - 1) (Ne.symm hne)
        omega
      · have h6 : j / (b : ℤ) = P := by
          rw [Int.ediv_eq_iff_of_pos hbpos]
          constructor <;> linarith
        rw [wall, ite_eq_right hj, h6]
        exact (Bool.eq_not_of_ne hP).symm
    set Q := (-(r * t) - 1 + b * P) / ((b + t : ℕ) : ℤ) with hQ
    have hQ' := (Int.ediv_eq_iff_of_pos hbtpos).1 hQ.symm
    set e := (Q + 1) * ((b + t : ℕ) : ℤ) - b * P with he
    have hbt' : ((b + t : ℕ) : ℤ) = b + t := by push_cast; ring
    have h5 : ∀ i : ℤ, -(r * t) - 1 ≤ i → i ≤ r * t →
        F^[t] (wall d 0) i = if i < e then y Q else y (Q + 1) := by
      intro i hi1 hi2
      rw [h4 i hi1 hi2]
      split_ifs with hie
      · congr 1
        rw [Int.ediv_eq_iff_of_pos hbtpos]
        constructor <;> linarith
      · congr 1
        rw [Int.ediv_eq_iff_of_pos hbtpos]
        constructor <;> linarith
    have h6 : y Q = d := by
      have h7 := h5 (-(r * t) - 1) le_rfl (by linarith)
      rw [ite_eq_left (by linarith), hF.iterate_wall_left t d (by linarith), hper b t hb hbt] at h7
      exact h7.symm
    have h8 := h5 (r * t) (by linarith) le_rfl
    rw [hF.iterate_wall_right t d (by linarith), hper b t hb hbt] at h8
    have h9 : e ≤ r * t := by
      by_contra hlt
      rw [ite_eq_left (by linarith), h6] at h8
      cases d <;> simp at h8
    rw [ite_eq_right (by linarith)] at h8
    refine ⟨e, funext fun i => ?_⟩
    by_cases hi1 : i < -(r * t) - 1
    · rw [hF.iterate_wall_left t d (by linarith), hper b t hb hbt, wall, ite_eq_left (by linarith)]
    by_cases hi2 : r * t < i
    · rw [hF.iterate_wall_right t d (by linarith), hper b t hb hbt, wall,
        ite_eq_right (by linarith)]
    · rw [h5 i (by linarith) (by linarith), h6, ← h8, wall]
  have he' : ∀ p, F^[t] (wall d p) = wall d (p + e) := by
    intro p
    rw [wall_shift d p, hF.iterate_shift, he, wall_shift d (p + e), wall_shift d e]
    funext i
    dsimp only
    congr 1
    ring
  have hiter : ∀ n : ℕ, F^[t * n] (wall d 0) = wall d (n * e) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, he']
      congr 1
      push_cast
      ring
  -- divide `b` by `t`
  set n := b / t with hn
  set ρ := b % t with hρ
  have hdiv : ρ + t * n = b := Nat.mod_add_div b t
  have hρt : (ρ : ℤ) + 1 ≤ t := by exact_mod_cast Nat.mod_lt b (by omega : 0 < t)
  have hrρ : (r : ℤ) * ρ ≤ r * t - r := by nlinarith
  have hrρ0 : (0 : ℤ) ≤ r * ρ := by positivity
  have h1 : ∀ q : ℤ, ∀ i, i / (b : ℤ) = q →
      F (wall d 0) q = F^[ρ] (wall d (n * e)) i := by
    intro q i hi
    rw [← hiter, ← Function.iterate_add_apply, hdiv]
    have h2 := congrFun (hb.2 (wall d 0)) i
    rw [inflate_wall hb.1, mul_zero] at h2
    rw [h2, ← hi]
    rfl
  have hρnot : (onConst F)^[ρ] (!d) = !((onConst F)^[ρ] d) :=
    Bool.eq_not_of_ne ((hφ.iterate ρ).ne (by cases d <;> simp))
  have h2 : ∀ q : ℤ, F (wall d 0) q =
      wall ((onConst F)^[ρ] d) (-((r * ρ - n * e) / (b : ℤ))) q := by
    intro q
    have h3 : q < -((r * ρ - n * e) / (b : ℤ)) ↔ b * q + r * ρ < n * e := by
      rw [lt_neg, Int.ediv_lt_iff_lt_mul hbpos]
      constructor <;> intro h <;> linarith
    rw [wall]
    by_cases h4 : b * q + r * ρ < n * e
    · rw [ite_eq_left (h3.2 h4), h1 q (b * q) (Int.mul_ediv_cancel_left _ hbpos.ne'),
        hF.iterate_wall_left ρ d h4]
    · rw [ite_eq_right (h3.not.2 h4), h1 q (b * q + b - 1) (by
        rw [Int.ediv_eq_iff_of_pos hbpos]; constructor <;> linarith),
        hF.iterate_wall_right ρ d (by linarith), hρnot]
  set p := -((r * ρ - n * e) / (b : ℤ)) with hp
  have h3 : (onConst F)^[ρ] d = onConst F d := by
    have h4 := h2 (min (-r - 1) (p - 1))
    have h5 := min_le_left (-(r : ℤ) - 1) (p - 1)
    have h6 := min_le_right (-(r : ℤ) - 1) (p - 1)
    rw [hF.wall_left d (by linarith), wall, ite_eq_left (by linarith)] at h4
    exact h4.symm
  rw [h3] at h2
  refine ⟨p, ?_, ?_, funext h2⟩
  · by_contra hlt
    have h4 := h2 (-r - 1)
    rw [hF.wall_left d (by linarith), wall, ite_eq_right (by omega)] at h4
    cases h5 : onConst F d <;> simp [h5] at h4
  · by_contra hlt
    have h4 := h2 r
    rw [hF.wall_right d (by linarith), wall, ite_eq_left (by omega), hnot] at h4
    cases h5 : onConst F d <;> simp [h5] at h4

private theorem wall_injective {c : Bool} {p q : ℤ} (h : wall c p = wall c q) : p = q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := congrFun h p
    rw [wall, wall, ite_eq_right (lt_irrefl _), ite_eq_left hlt] at h1
    cases c <;> simp at h1
  · have h1 := congrFun h q
    rw [wall, wall, ite_eq_right (lt_irrefl _), ite_eq_left hlt] at h1
    cases c <;> simp at h1

/-- **Constants and walls.** Let `F` be a binary rule of finite radius on the line that commutes
with shifts and whose scales contain close pairs. Then one of three cases holds. All constants and
all walls go to one constant. Or every constant is fixed, and the walls with the value 0 on the
left are shifted by `p`, those with the value 1 on the left by `q`. Or the two constants are
exchanged, and every wall goes to the opposite wall shifted by one and the same `p`. -/
theorem image_const_wall (hF : HasRadius r F) (hS : HasClosePairs (scaleSet F)) :
    (∃ α, (∀ a, F (fun _ => a) = fun _ => α) ∧ ∀ c s, F (wall c s) = fun _ => α) ∨
    (∃ p q : ℤ, (∀ a, F (fun _ => a) = fun _ => a) ∧
      ∀ s, F (wall false s) = wall false (s + p) ∧ F (wall true s) = wall true (s + q)) ∨
    ∃ p : ℤ, (∀ a, F (fun _ => a) = fun _ => !a) ∧ ∀ c s, F (wall c s) = wall (!c) (s + p) := by
  have hr : HasRadius (r + 1) F :=
    ⟨fun x y i h => hF.loc x y i fun j h1 h2 => h j (by push_cast; linarith)
      (by push_cast; linarith), hF.shift⟩
  have hr1 : 1 ≤ r + 1 := Nat.le_add_left 1 r
  have hmove : ∀ {c d : Bool} {p : ℤ}, F (wall c 0) = wall d p →
      ∀ s, F (wall c s) = wall d (s + p) := by
    intro c d p h s
    rw [wall_shift c s, hF.shift, h, wall_shift d p, wall_shift d (s + p)]
    funext i
    change wall d 0 (i - s - p) = wall d 0 (i - (s + p))
    rw [sub_sub]
  by_cases hinj : onConst F false = onConst F true
  · have hφ : ∀ a, onConst F a = onConst F true := by
      intro a
      cases a
      · exact hinj
      · rfl
    refine Or.inl ⟨onConst F true, fun a => by rw [hF.const, hφ], fun c s => ?_⟩
    rw [wall_shift c s, hF.shift, hr.wall_of_const hr1 hS hφ]
  refine Or.inr ?_
  have hφ : Function.Injective (onConst F) := by
    intro a a' h
    cases a <;> cases a' <;> first | rfl | exact absurd h hinj | exact absurd h.symm hinj
  have hnot : ∀ a, onConst F (!a) = !(onConst F a) := fun a =>
    Bool.eq_not_of_ne (hφ.ne (by cases a <;> simp))
  have hscale : ∀ {b : ℕ}, b ∈ scaleSet F → ∀ a, (onConst F)^[b] a = onConst F a := by
    intro b hb a
    have h : F^[b] (fun _ => a) = inflate b (F fun _ => a) := hb.2 fun _ => a
    rw [hF.iterate_const, hF.const] at h
    exact congrFun h 0
  have hper : ∀ b t, b ∈ scaleSet F → b + t ∈ scaleSet F → ∀ a, (onConst F)^[t] a = a := by
    intro b t hb hbt a
    obtain ⟨c, rfl⟩ := Finite.injective_iff_surjective.1 hφ a
    rw [← hscale hb c, ← Function.iterate_add_apply, Nat.add_comm t b, hscale hbt, hscale hb]
  obtain ⟨p, -, -, hp⟩ := hr.wall_of_injective hr1 hS hφ hper false
  obtain ⟨q, -, -, hq⟩ := hr.wall_of_injective hr1 hS hφ hper true
  by_cases hid : onConst F true = true
  · -- the constants are fixed
    have hone : ∀ a, onConst F a = a := by
      intro a
      cases a
      · have := hnot true
        rwa [hid] at this
      · exact hid
    rw [hone] at hp hq
    exact Or.inl ⟨p, q, fun a => by rw [hF.const, hone], fun s => ⟨hmove hp s, hmove hq s⟩⟩
  · -- the constants are exchanged
    have hflip : ∀ a, onConst F a = !a := by
      have h1 : onConst F true = false := by simpa using hid
      intro a
      cases a
      · have := hnot true
        rwa [h1] at this
      · exact h1
    rw [hflip] at hp hq
    obtain ⟨b, hb, -, -, -, hb2, -⟩ := hS 0 2 1 one_pos
    -- the scale `b` is odd
    have hodd : Odd b := by
      by_contra h1
      have h2 := hscale hb true
      rw [funext hflip, Bool.involutive_not.iterate_even (Nat.not_odd_iff_even.1 h1), id] at h2
      exact absurd h2 (by simp)
    obtain ⟨k, hk⟩ := hodd
    have hw2 : ∀ j : ℕ, F^[2 * j] (wall false 0) = wall false (j * (p + q)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, hmove hp, Bool.not_false, hmove hq, Bool.not_true]
        congr 1
        push_cast
        ring
    have h1 : wall true (b * p) = wall true (k * (p + q) + p) := by
      have h2 : F^[b] (wall false 0) = inflate b (F (wall false 0)) := by
        rw [← hb.2, inflate_wall hb.1, mul_zero]
      rw [hp, Bool.not_false, inflate_wall hb.1] at h2
      rw [← h2, hk]
      exact (Function.iterate_succ_apply' F (2 * k) _).trans (by
        rw [hw2, hmove hp, Bool.not_false])
    have h2 := wall_injective h1
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hpq : p = q := by
      have h3 : (k : ℤ) * (p - q) = 0 := by
        rw [hk] at h2
        push_cast at h2
        linarith
      rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
    refine Or.inr ⟨p, fun a => by rw [hF.const, hflip], fun c => ?_⟩
    cases c
    · exact hmove hp
    · exact hpq ▸ hmove hq

end D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
