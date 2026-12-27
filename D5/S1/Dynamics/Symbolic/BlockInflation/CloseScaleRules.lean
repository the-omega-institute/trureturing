/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A binary rule with close scales is an interval OR or AND, or a complemented shift. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.WallImages
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Close scales force an interval maximum or minimum, or a complemented shift

Let `F` be a binary rule of finite radius on the line that commutes with shifts, and assume that
its scales contain close pairs: members `b < b + t` with `t / b` arbitrarily small. Then `F` is
constant, or the maximum or the minimum over a nonempty finite interval of shifts, or a shift
followed by the complement.

The proof compares `F` with a rule `G` of the list that acts in the same way on constants and on
walls. On an inflated configuration every window of bounded length sees at most one wall, so `F`
and `G` agree there for the first few steps. For the maximum over an interval of length at least
two, the zeros of an inflated configuration form long gaps. They shrink at a constant speed and
never interact, which gives agreement on configurations with finitely many zeros, and by locality on
all configurations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open D5.S1.Dynamics.Symbolic.BlockInflation.CloseScales
open D5.S1.Dynamics.Symbolic.BlockInflation.WallImages

/-- Constant, or maximum or minimum over a nonempty finite interval of shifts. The one-point
intervals give the shifts. -/
def IsWindowRule (F : (ℤ → Bool) → ℤ → Bool) : Prop :=
  (∃ a, F = fun _ _ => a) ∨
    ∃ m n : ℤ, m ≤ n ∧ ((F = fun x i => (Finset.Icc m n).sup fun j => x (i + j)) ∨
      F = fun x i => (Finset.Icc m n).inf fun j => x (i + j))

/-- A shift followed by the complement. -/
def IsComplementShift (F : (ℤ → Bool) → ℤ → Bool) : Prop :=
  ∃ p : ℤ, F = fun x i => !(x (i + p))

variable {F : (ℤ → Bool) → ℤ → Bool} {r : ℕ}

private theorem radius_mono (hF : HasRadius r F) {R : ℕ} (h : r ≤ R) : HasRadius R F := by
  have h' : (r : ℤ) ≤ R := by exact_mod_cast h
  exact ⟨fun x y i hxy => hF.loc x y i fun j h1 h2 => hxy j (by linarith) (by linarith), hF.shift⟩

/-! ### Configurations with sparse walls -/

/-- Every window of `R` consecutive cells sees at most one change of value. -/
private def Sparse (R : ℤ) (x : ℤ → Bool) : Prop :=
  ∀ i : ℤ, ∃ c p, ∀ j, i ≤ j → j < i + R → x j = wall c p j

private theorem Sparse.mono {R R' : ℤ} {x : ℤ → Bool} (h : Sparse R x) (hR : R' ≤ R) :
    Sparse R' x := fun i =>
  let ⟨c, p, hp⟩ := h i
  ⟨c, p, fun j h1 h2 => hp j h1 (by linarith)⟩

private theorem inflate_eq_of_ediv {b : ℕ} (hb : 1 ≤ b) (y : ℤ → Bool) {j q : ℤ}
    (h1 : b * q ≤ j) (h2 : j < b * q + b) : inflate b y j = y q :=
  congrArg y ((Int.ediv_eq_iff_of_pos (by exact_mod_cast hb)).2 ⟨by linarith, by linarith⟩)

private theorem inflate_mul {b : ℕ} (hb : 1 ≤ b) (y : ℤ → Bool) (q : ℤ) :
    inflate b y (b * q) = y q :=
  inflate_eq_of_ediv hb y le_rfl (by linarith [(by exact_mod_cast hb : (1 : ℤ) ≤ b)])

private theorem sparse_inflate {b : ℕ} (hb : 1 ≤ b) (y : ℤ → Bool) :
    Sparse (b + 1) (inflate b y) := by
  intro i
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  obtain ⟨q, hq⟩ : ∃ q, q = i / (b : ℤ) := ⟨_, rfl⟩
  have hi := (Int.ediv_eq_iff_of_pos hb0).1 hq.symm
  have h1 : ∀ j, i ≤ j → j < i + (b + 1) → j < b * (q + 1) → inflate b y j = y q :=
    fun j h1 h2 h3 => inflate_eq_of_ediv hb y (by linarith) (by linarith)
  have h2 : ∀ j, i ≤ j → j < i + (b + 1) → ¬ j < b * (q + 1) → inflate b y j = y (q + 1) :=
    fun j h1 h2 h3 => inflate_eq_of_ediv hb y (by linarith) (by linarith)
  by_cases h3 : y q = y (q + 1)
  · refine ⟨y q, i + (b + 1), fun j h4 h5 => ?_⟩
    rw [wall, ite_eq_left h5]
    by_cases h6 : j < b * (q + 1)
    · exact h1 j h4 h5 h6
    · rw [h2 j h4 h5 h6, h3]
  · refine ⟨y q, b * (q + 1), fun j h4 h5 => ?_⟩
    rw [wall]
    split_ifs with h6
    · exact h1 j h4 h5 h6
    · rw [h2 j h4 h5 h6]
      exact Bool.eq_not_of_ne (Ne.symm h3)

/-- Two rules that agree on configurations with one wall agree on sparse ones. -/
private theorem agree_of_sparse {G : (ℤ → Bool) → ℤ → Bool} (hF : HasRadius r F)
    (hG : HasRadius r G)
    (h : ∀ c p, F (wall c p) = G (wall c p)) {x : ℤ → Bool} (hx : Sparse (2 * r + 1) x) :
    F x = G x := by
  funext i
  obtain ⟨c, p, hp⟩ := hx (i - r)
  rw [hF.loc x (wall c p) i fun j h1 h2 => hp j h1 (by linarith), h,
    ← hG.loc x (wall c p) i fun j h1 h2 => hp j h1 (by linarith)]

/-- If constants and walls go to one constant, the rule is constant. -/
private theorem eq_const (hF : HasRadius r F) (hS : HasClosePairs (scaleSet F))
    {α : Bool} (hc : ∀ a, F (fun _ => a) = fun _ => α)
    (hw : ∀ c s, F (wall c s) = fun _ => α) : F = fun _ _ => α := by
  obtain ⟨b, hb, -, -, -, hb2, -⟩ := hS 0 (2 * r) 1 one_pos
  have hG : HasRadius r (fun (_ : ℤ → Bool) (_ : ℤ) => α) := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  funext x v
  have h1 : F (inflate b x) = fun _ => α := agree_of_sparse hF hG hw
    ((sparse_inflate hb.1 x).mono (by exact_mod_cast (by omega : 2 * r + 1 ≤ b + 1)))
  have h3 : ∀ n, F^[n + 1] (inflate b x) = fun _ => α := fun n => by
    rw [Function.iterate_succ_apply, h1, Function.iterate_fixed (hc α)]
  have h4 := h3 (b - 1)
  rw [Nat.sub_add_cancel hb.1, hb.2] at h4
  rw [← inflate_mul hb.1 (F x) v, h4]

private theorem iterate_not_comm {φ : Bool → Bool} (h : ∀ a, φ (!a) = !(φ a)) (n : ℕ) (a : Bool) :
    φ^[n] (!a) = !(φ^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h, Function.iterate_succ_apply']

/-- If both walls move by the same amount, the rule is a shift, possibly with a complement. -/
private theorem eq_shift (hF : HasRadius r F) (hS : HasClosePairs (scaleSet F))
    {φ : Bool → Bool} {p : ℤ} (hc : ∀ a, F (fun _ => a) = fun _ => φ a)
    (hφ : ∀ a, φ (!a) = !(φ a)) (hw : ∀ c s, F (wall c s) = wall (φ c) (s + p)) :
    F = fun x i => φ (x (i - p)) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = r + p.natAbs := ⟨_, rfl⟩
  have hp1 : -(R : ℤ) ≤ p := by omega
  have hp2 : p ≤ R := by omega
  replace hF := radius_mono hF (R := R) (by omega)
  clear hR
  obtain ⟨b, hb, -, -, -, hb2, -⟩ := hS 0 (2 * R) 1 one_pos
  have hiter : ∀ (n : ℕ) (a : Bool), F^[n] (fun _ => a) = fun _ => φ^[n] a := by
    intro n a
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hc, Function.iterate_succ_apply']
  have hper : ∀ a, φ^[b] a = φ a := by
    intro a
    have h : F^[b] (fun _ => a) = inflate b (F fun _ => a) := hb.2 fun _ => a
    rw [hiter, hc] at h
    exact congrFun h 0
  have hG : HasRadius R (fun x i => φ (x (i - p))) := by
    refine ⟨fun x y i h => congrArg φ (h _ (by linarith) (by linarith)), fun s x => ?_⟩
    funext i
    change φ (x (i - p - s)) = φ (x (i - s - p))
    rw [sub_right_comm]
  have h1 : ∀ c s, F (wall c s) = (fun (x : ℤ → Bool) i => φ (x (i - p))) (wall c s) := by
    intro c s
    rw [hw]
    funext i
    change (if i < s + p then φ c else !(φ c)) = φ (if i - p < s then c else !c)
    by_cases h : i < s + p
    · rw [ite_eq_left h, ite_eq_left (by linarith)]
    · rw [ite_eq_right h, ite_eq_right (by linarith), hφ]
  have h2 : ∀ (x : ℤ → Bool) (n : ℕ),
      F^[n] (inflate b x) = fun i => φ^[n] (inflate b x (i - n * p)) := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, agree_of_sparse hF hG h1]
      · funext i
        rw [Function.iterate_succ_apply',
          show i - p - (n : ℤ) * p = i - ((n + 1 : ℕ) : ℤ) * p by push_cast; ring]
      · intro i
        obtain ⟨c, q, hq⟩ := ((sparse_inflate hb.1 x).mono
          (by exact_mod_cast (by omega : 2 * R + 1 ≤ b + 1) : (2 * R + 1 : ℤ) ≤ b + 1))
          (i - n * p)
        refine ⟨φ^[n] c, q + n * p, fun j h3 h4 => ?_⟩
        change φ^[n] (inflate b x (j - n * p)) = _
        rw [hq _ (by linarith) (by linarith), wall, wall]
        by_cases h : j < q + n * p
        · rw [ite_eq_left h, ite_eq_left (by linarith)]
        · rw [ite_eq_right h, ite_eq_right (by linarith), iterate_not_comm hφ]
  funext x v
  rw [← inflate_mul hb.1 (F x) v, ← hb.2, h2]
  change φ^[b] (inflate b x (b * v - b * p)) = _
  rw [← mul_sub, inflate_mul hb.1, hper]

/-! ### Maxima over intervals of shifts -/

private theorem ext_false {x y : ℤ → Bool} (h : ∀ i, x i = false ↔ y i = false) : x = y := by
  funext i
  have := h i
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- The maximum over the shifts in `[m, n]`. -/
private noncomputable def orRule (m n : ℤ) (x : ℤ → Bool) (i : ℤ) : Bool :=
  (Finset.Icc m n).sup fun j => x (i + j)

private theorem orRule_eq_false {m n : ℤ} {x : ℤ → Bool} {i : ℤ} :
    orRule m n x i = false ↔ ∀ j, m ≤ j → j ≤ n → x (i + j) = false := by
  rw [orRule, show false = (⊥ : Bool) from rfl, Finset.sup_eq_bot_iff]
  simp only [Finset.mem_Icc, and_imp]

private theorem hasRadius_orRule {m n : ℤ} (hm : -r ≤ m) (hn : n ≤ r) :
    HasRadius r (orRule m n) := by
  refine ⟨fun x y i h => Finset.sup_congr rfl fun j hj => ?_, fun p x => ?_⟩
  · rw [Finset.mem_Icc] at hj
    exact h _ (by linarith) (by linarith)
  · funext i
    refine Finset.sup_congr rfl fun j _ => ?_
    change x (i + j - p) = x (i - p + j)
    rw [sub_add_eq_add_sub]

/-- The configuration with zero set `[C, A)`. -/
private def gap (C A : ℤ) : ℤ → Bool := fun i => decide ¬(C ≤ i ∧ i < A)

private theorem gap_eq_false {C A i : ℤ} : gap C A i = false ↔ C ≤ i ∧ i < A := by
  rw [gap, decide_eq_false_iff_not, not_not]

private theorem gap_empty {C A : ℤ} (h : A ≤ C) : gap C A = fun _ => true := by
  funext i
  rw [gap, decide_eq_true_eq]
  rintro ⟨h1, h2⟩
  linarith

private theorem gap_shift (C A s : ℤ) : gap (C + s) (A + s) = fun i => gap C A (i - s) := by
  refine ext_false fun i => ?_
  rw [gap_eq_false, gap_eq_false]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem inflate_gap {b : ℕ} (hb : 1 ≤ b) (C A : ℤ) :
    inflate b (gap C A) = gap (b * C) (b * A) := by
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  refine ext_false fun i => ?_
  change gap C A (i / (b : ℤ)) = false ↔ _
  rw [gap_eq_false, gap_eq_false, Int.le_ediv_iff_mul_le hb0, Int.ediv_lt_iff_lt_mul hb0,
    mul_comm C, mul_comm A]

private theorem orRule_gap {m n : ℤ} (h : m ≤ n) (C A : ℤ) :
    orRule m n (gap C A) = gap (C - m) (A - n) := by
  refine ext_false fun i => ?_
  rw [orRule_eq_false, gap_eq_false]
  simp only [gap_eq_false]
  constructor
  · intro h1
    have h2 := h1 m le_rfl h
    have h3 := h1 n h le_rfl
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ j hj1 hj2
    constructor <;> linarith

private theorem wall_true_eq_false {p i : ℤ} : wall true p i = false ↔ p ≤ i := by
  simp [wall]

private theorem wall_false_eq_false {p i : ℤ} : wall false p i = false ↔ i < p := by
  simp [wall]

private theorem orRule_wall {m n : ℤ} (h : m ≤ n) (c : Bool) (p : ℤ) :
    orRule m n (wall c p) = wall c (if c then p - m else p - n) := by
  refine ext_false fun i => ?_
  rw [orRule_eq_false]
  cases c
  · simp only [wall_false_eq_false, Bool.false_eq_true, ite_false]
    exact ⟨fun h1 => by linarith [h1 n h le_rfl], fun h1 j _ hj => by linarith⟩
  · simp only [wall_true_eq_false, ite_true]
    exact ⟨fun h1 => by linarith [h1 m le_rfl h], fun h1 j hj _ => by linarith⟩

private theorem Sparse.orRule {m n : ℤ} (h : m ≤ n) {R : ℤ} {x : ℤ → Bool} (hx : Sparse R x) :
    Sparse (R - (n - m)) (orRule m n x) := by
  intro i
  obtain ⟨c, p, hp⟩ := hx (i + m)
  refine ⟨c, if c then p - m else p - n, fun j h1 h2 => ?_⟩
  rw [← orRule_wall h]
  refine Finset.sup_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  exact hp _ (by linarith) (by linarith)

private theorem sparse_gap {C A R : ℤ} (h : R ≤ A - C) : Sparse (R + 1) (gap C A) := by
  intro i
  by_cases h1 : C ≤ i
  · refine ⟨false, A, fun j h2 h3 => ?_⟩
    have h4 : gap C A j = false ↔ wall false A j = false := by
      rw [gap_eq_false, wall_false_eq_false]
      exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
    cases h5 : gap C A j <;> cases h6 : wall false A j <;> simp_all
  · refine ⟨true, C, fun j h2 h3 => ?_⟩
    have h4 : gap C A j = false ↔ wall true C j = false := by
      rw [gap_eq_false, wall_true_eq_false]
      exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩
    cases h5 : gap C A j <;> cases h6 : wall true C j <;> simp_all

/-- A cellular automaton with close scales that acts on constants and on walls as the maximum
over `[m, n]`. -/
private structure OrLike (r : ℕ) (F : (ℤ → Bool) → ℤ → Bool) (m n : ℤ) : Prop where
  ca : HasRadius r F
  close : HasClosePairs (scaleSet F)
  lt : m < n
  lo : -r ≤ m
  hi : n ≤ r
  one : F (fun _ => true) = fun _ => true
  walls : ∀ c p, F (wall c p) = orRule m n (wall c p)

namespace OrLike

variable {m n : ℤ}

private theorem eq_of_sparse (hF : OrLike r F m n) {x : ℤ → Bool} (hx : Sparse (2 * r + 1) x) :
    F x = orRule m n x :=
  agree_of_sparse hF.ca (hasRadius_orRule hF.lo hF.hi) hF.walls hx

private theorem iterate_one (hF : OrLike r F m n) (t : ℕ) :
    F^[t] (fun _ => true) = fun _ => true := Function.iterate_fixed hF.one t

private theorem iterate_one_of_le (hF : OrLike r F m n) {x : ℤ → Bool} {s t : ℕ}
    (h : F^[s] x = fun _ => true) (hst : s ≤ t) : F^[t] x = fun _ => true := by
  rw [← Nat.sub_add_cancel hst, Function.iterate_add_apply, h, hF.iterate_one]

private theorem iterate_gap (hF : OrLike r F m n) (C A : ℤ) (k : ℕ)
    (h : 2 * r + (n - m) * k ≤ A - C + (n - m)) :
    F^[k] (gap C A) = gap (C - k * m) (A - k * n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := hF.lt
    push_cast at h
    rw [Function.iterate_succ_apply', ih (by linarith),
      hF.eq_of_sparse (sparse_gap (by linarith)), orRule_gap hF.lt.le]
    push_cast
    congr 1 <;> ring

private theorem iterate_sparse (hF : OrLike r F m n) (k : ℕ) : ∀ x : ℤ → Bool,
    Sparse (2 * r + 1 + (n - m) * k) x → F^[k] x = (orRule m n)^[k] x := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    intro x hx
    have hlt := hF.lt
    have h1 : (0 : ℤ) ≤ (n - m) * k := mul_nonneg (by linarith) (by positivity)
    push_cast at hx
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      hF.eq_of_sparse (hx.mono (by linarith))]
    exact ih _ ((hx.orRule hlt.le).mono (by linarith))

/-- Zeros spread at most with the speed `r`. -/
private theorem zeros_loc (hF : OrLike r F m n) {x : ℤ → Bool} {C A : ℤ}
    (hx : ∀ i, x i = false → C ≤ i ∧ i < A) (k : ℕ) {i : ℤ} (hi : F^[k] x i = false) :
    C - r * k ≤ i ∧ i < A + r * k := by
  by_contra hno
  have h1 : F^[k] x i = F^[k] (fun _ => true) i := by
    refine (hasRadius_iterate hF.ca k).loc _ _ _ fun j h1 h2 => ?_
    push_cast at h1 h2
    by_contra h3
    have h4 := hx j (by simpa using h3)
    exact hno ⟨by linarith, by linarith⟩
  rw [hF.iterate_one, hi] at h1
  exact Bool.false_ne_true h1

omit F in
private theorem zeros_orRule (h : m ≤ n) {x : ℤ → Bool} {C A : ℤ}
    (hx : ∀ i, x i = false → C ≤ i ∧ i < A) (k : ℕ) : ∀ {i : ℤ},
    (orRule m n)^[k] x i = false → C - k * m ≤ i ∧ i < A - k * n := by
  induction k with
  | zero => intro i hi; simpa using hx i hi
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply', orRule_eq_false] at hi
    have h1 := ih (hi m le_rfl h)
    have h2 := ih (hi n h le_rfl)
    push_cast
    constructor <;> linarith

/-- A gap that is not longer than the window closes in one step. -/
private theorem short_gap (hF : OrLike r F m n) {l : ℕ} (hl1 : 1 ≤ l) (hl2 : (l : ℤ) ≤ n - m) :
    F (gap 0 l) = fun _ => true := by
  have hlt := hF.lt
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  obtain ⟨H, hH⟩ : ∃ H : ℕ, (H : ℤ) = n - m := ⟨(n - m).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have hH0 : 0 < H := by omega
  obtain ⟨e, he⟩ : ∃ e, H = l + e := ⟨H - l, by omega⟩
  obtain ⟨b, hb, t, ht, hbt, hb4, ⟨κ, hκ⟩, hK⟩ := hF.close (2 * H) (4 * r) H hH0
  have hbt' := Int.natCast_pos.2 hbt.1
  have hb' := Int.natCast_pos.2 hb.1
  by_contra hne
  set y := F (gap 0 l) with hy
  -- the extent of the zero set of `y`
  have hzero : ∀ i, y i = false → 0 - (r : ℤ) * (1 : ℕ) ≤ i ∧ i < l + r * (1 : ℕ) := fun i hi =>
    hF.zeros_loc (x := gap 0 l) (fun i hi => gap_eq_false.1 hi) 1 hi
  obtain ⟨z, hz⟩ : ∃ z, y z = false := by
    by_contra hno
    push Not at hno
    exact hne (funext fun i => by simpa using hno i)
  obtain ⟨C, hC, hCmin⟩ := Int.exists_least_of_bdd (P := fun i => y i = false)
    ⟨_, fun i hi => (hzero i hi).1⟩ ⟨z, hz⟩
  obtain ⟨A, hA, hAmax⟩ := Int.exists_greatest_of_bdd (P := fun i => y i = false)
    ⟨_, fun i hi => (hzero i hi).2.le⟩ ⟨z, hz⟩
  have hCA : C ≤ A := hCmin A hA
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = -(κ * l * m) := ⟨_, rfl⟩
  have htl : (t : ℤ) = (n - m) * κ := by rw [← hH]; exact_mod_cast hκ
  -- compare the two scales
  have h1 : inflate (b + t) y = fun i => (orRule m n)^[κ * e] (inflate b y) (i - s) := by
    have h2 : F^[κ * l] (gap 0 ((b + t : ℕ) * l)) = fun i => inflate b (gap 0 l) (i - s) := by
      rw [hF.iterate_gap, inflate_gap hb.1, ← gap_shift]
      · congr 1
        · rw [hs]; push_cast; ring
        · rw [hs]; push_cast; rw [htl]; ring
      · push_cast
        rw [htl]
        have h3 : (r : ℤ) * 4 ≤ b := by exact_mod_cast (by omega : r * 4 ≤ b)
        have h4 : (b : ℤ) * 1 ≤ b * l :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hl1) hb'.le
        nlinarith
    have h3 : F^[b] (fun i => inflate b (gap 0 l) (i - s)) = fun i => inflate b y (i - s) := by
      rw [(hasRadius_iterate hF.ca b).shift s (inflate b (gap 0 l)), hb.2]
    have h4 : F^[κ * e] (inflate b y) = (orRule m n)^[κ * e] (inflate b y) := by
      refine hF.iterate_sparse _ _ ((sparse_inflate hb.1 y).mono ?_)
      have h5 : H * (κ * e) ≤ H * t := by
        rw [hκ, he]
        exact Nat.mul_le_mul_left _ ((Nat.mul_comm κ e).le.trans
          (Nat.mul_le_mul_right _ (Nat.le_add_left e l)))
      have h6 : 2 * r + 1 + H * (κ * e) ≤ b + 1 := by
        have : 2 * H * t = 2 * (H * t) := by ring
        omega
      rw [← hH]
      exact_mod_cast h6
    rw [hy, ← hbt.2, inflate_gap hbt.1, mul_zero,
      show b + t = κ * e + (b + κ * l) by rw [hκ, he]; ring, Function.iterate_add_apply,
      Function.iterate_add_apply,
      show ((κ * e + (b + κ * l) : ℕ) : ℤ) = ((b + t : ℕ) : ℤ) by rw [hκ, he]; push_cast; ring,
      h2, h3, (hasRadius_iterate hF.ca (κ * e)).shift s (inflate b y), h4]
  have h2 : ∀ i, inflate b y i = false → b * C ≤ i ∧ i < b * (A + 1) := by
    intro i hi
    have h3 : C ≤ i / (b : ℤ) := hCmin _ hi
    have h4 : i / (b : ℤ) < A + 1 := Int.lt_add_one_of_le (hAmax _ hi)
    rw [Int.le_ediv_iff_mul_le hb'] at h3
    rw [Int.ediv_lt_iff_lt_mul hb'] at h4
    constructor <;> linarith
  have h3 := zeros_orRule hlt.le h2 (κ * e) (i := ((b + t : ℕ) : ℤ) * C - s) (by
    rw [← congrFun h1 (((b + t : ℕ) : ℤ) * C), inflate_mul hbt.1]
    exact hC)
  have h4 := zeros_orRule hlt.le h2 (κ * e) (i := ((b + t : ℕ) : ℤ) * (A + 1) - 1 - s) (by
    rw [← congrFun h1 (((b + t : ℕ) : ℤ) * (A + 1) - 1),
      inflate_eq_of_ediv hbt.1 y (q := A) (by linarith) (by linarith)]
    exact hA)
  have h5 : (0 : ℤ) ≤ ((κ * e : ℕ) : ℤ) * (n - m) := mul_nonneg (by positivity) (by linarith)
  have h6 : (1 : ℤ) * 1 ≤ t * (A + 1 - C) :=
    mul_le_mul (by exact_mod_cast ht) (by linarith) zero_le_one (by positivity)
  have h7 : ((b + t : ℕ) : ℤ) = b + t := by push_cast; ring
  rw [h7] at h3 h4
  nlinarith [h3.1, h4.2]

/-- The rule on a single gap. -/
private theorem apply_gap (hF : OrLike r F m n) (C A : ℤ) :
    F (gap C A) = gap (C - m) (A - n) := by
  have hlt := hF.lt
  by_cases h0 : A ≤ C
  · rw [gap_empty h0, gap_empty (by linarith), hF.one]
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = A - C := ⟨(A - C).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have h1 : F (gap 0 l) = gap (0 - m) (l - n) := by
    by_cases h2 : (l : ℤ) ≤ n - m
    · rw [hF.short_gap (by omega) h2, gap_empty (by linarith)]
    · obtain ⟨b, hb, -, -, -, hb2, -⟩ := hF.close 0 (2 * r) 1 one_pos
      have hb' := Int.natCast_pos.2 hb.1
      have hb3 : 2 * (r : ℤ) ≤ b := by exact_mod_cast hb2
      suffices h4 : inflate b (F (gap 0 l)) = inflate b (gap (0 - m) (l - n)) by
        funext v
        rw [← inflate_mul hb.1 (F _) v, h4, inflate_mul hb.1]
      rw [← hb.2, inflate_gap hb.1, inflate_gap hb.1, hF.iterate_gap]
      · congr 1 <;> ring
      · have h3 : (b : ℤ) * (n - m + 1) ≤ b * l :=
          mul_le_mul_of_nonneg_left (by linarith [Int.add_one_le_of_lt (not_le.1 h2)]) hb'.le
        linarith
  have h2 : gap C A = fun i => gap 0 l (i - C) := by
    rw [← gap_shift, hl]
    congr 1 <;> ring
  rw [h2, hF.ca.shift, h1, ← gap_shift, hl]
  congr 1 <;> ring

/-- There is a common time after which every short gap that closes at all is closed. -/
private theorem exists_closing_time (hF : OrLike r F m n) : ∃ T : ℕ, ∀ L : ℕ, L < 2 * r →
    (∃ t, F^[t] (gap 0 L) = fun _ => true) → F^[T] (gap 0 L) = fun _ => true := by
  have h : ∀ L : ℕ, ∃ T, (∃ t, F^[t] (gap 0 L) = fun _ => true) →
      F^[T] (gap 0 L) = fun _ => true := by
    intro L
    by_cases h : ∃ t, F^[t] (gap 0 L) = fun _ => true
    · obtain ⟨t, ht⟩ := h
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose T hT using h
  refine ⟨∑ L ∈ Finset.range (2 * r), T L, fun L hL ht => hF.iterate_one_of_le (hT L ht) ?_⟩
  exact Finset.single_le_sum (f := T) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hL)

/-- During the `b` steps the zeros of one inflated gap stay in a moving interval. -/
private theorem gap_zeros (hF : OrLike r F m n) {T : ℕ} (hT : ∀ L : ℕ, L < 2 * r →
    (∃ t, F^[t] (gap 0 L) = fun _ => true) → F^[T] (gap 0 L) = fun _ => true)
    {b : ℕ} (hb : b ∈ scaleSet F) (hbr : 2 * r ≤ b) {t : ℕ} (htb : t ≤ b) (C A : ℤ) {i : ℤ}
    (hi : F^[t] (inflate b (gap C A)) i = false) :
    b * C - t * m - 2 * r * T ≤ i ∧ i < b * A - t * n + 2 * r * T := by
  have hlt := hF.lt
  have hlo := hF.lo
  have hhi := hF.hi
  have hb' := Int.natCast_pos.2 hb.1
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hbr' : 2 * (r : ℤ) ≤ b := by exact_mod_cast hbr
  have hM : (0 : ℤ) ≤ 2 * r * T := by positivity
  rw [inflate_gap hb.1] at hi
  by_cases h0 : A ≤ C
  · rw [gap_empty (mul_le_mul_of_nonneg_left h0 hb'.le), hF.iterate_one] at hi
    exact absurd hi (by simp)
  have hAC : (b : ℤ) * 1 ≤ b * (A - C) := mul_le_mul_of_nonneg_left (by linarith) hb'.le
  by_cases h1 : 2 * r + (n - m) * t ≤ b * A - b * C + (n - m)
  · rw [hF.iterate_gap _ _ _ h1, gap_eq_false] at hi
    constructor <;> linarith [hi.1, hi.2]
  -- the gap is short, it reaches a length below `2 r` at the time `τ < t`
  have h2 : A - C ≤ n - m := by
    by_contra h3
    have h4 : (b : ℤ) * (n - m + 1) ≤ b * (A - C) :=
      mul_le_mul_of_nonneg_left (by linarith [Int.add_one_le_of_lt (not_le.1 h3)]) hb'.le
    have h5 : (n - m) * (t : ℤ) ≤ (n - m) * b :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast htb) (by linarith)
    exact h1 (by linarith)
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : ℕ, 2 * r + (n - m) * τ ≤ b * A - b * C + (n - m) ∧
      b * A - b * C < 2 * r + (n - m) * τ := by
    have h3 : 0 ≤ (b * A - b * C + (n - m) - 2 * r) / (n - m) :=
      Int.ediv_nonneg (by linarith) (by linarith)
    refine ⟨((b * A - b * C + (n - m) - 2 * r) / (n - m)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg h3]
    have h4 := (Int.ediv_eq_iff_of_pos (by linarith : 0 < n - m)).1
      (rfl : (b * A - b * C + (n - m) - 2 * r) / (n - m) = _)
    constructor <;> linarith
  have hτt : τ < t := by
    by_contra h3
    have h5 : (n - m) * (t : ℤ) ≤ (n - m) * τ :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast not_lt.1 h3) (by linarith)
    exact h1 (by linarith)
  obtain ⟨s, hs⟩ : ∃ s, t = s + τ := ⟨t - τ, by omega⟩
  have h3 := hF.iterate_gap (b * C) (b * A) τ hτ1
  rw [hs, Function.iterate_add_apply, h3] at hi
  by_cases h4 : b * A - τ * n ≤ b * C - τ * m
  · rw [gap_empty h4, hF.iterate_one] at hi
    exact absurd hi (by simp)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (L : ℤ) = b * A - τ * n - (b * C - τ * m) :=
    ⟨(b * A - τ * n - (b * C - τ * m)).toNat, Int.toNat_of_nonneg (by linarith)⟩
  have h5 : gap (b * C - τ * m) (b * A - τ * n) = fun i => gap 0 L (i - (b * C - τ * m)) := by
    rw [← gap_shift, hL]
    congr 1 <;> ring
  have hclosed : F^[T] (gap 0 L) = fun _ => true := by
    refine hT L (by have : (L : ℤ) < 2 * r := by linarith
                    exact_mod_cast this) ⟨b - τ, ?_⟩
    have h6 : F^[b] (inflate b (gap C A)) = fun _ => true := by
      rw [hb.2, hF.apply_gap, gap_empty (by linarith)]
      rfl
    rw [inflate_gap hb.1, ← Nat.sub_add_cancel (show τ ≤ b by omega), Function.iterate_add_apply,
      Nat.sub_add_cancel (show τ ≤ b by omega), h3, h5, (hasRadius_iterate hF.ca _).shift] at h6
    funext j
    have h7 := congrFun h6 (j + (b * C - τ * m))
    simpa using h7
  by_cases h6 : T ≤ s
  · rw [h5, (hasRadius_iterate hF.ca _).shift, hF.iterate_one_of_le hclosed h6] at hi
    exact absurd hi (by simp)
  have h7 := hF.zeros_loc (fun i hi => gap_eq_false.1 hi) s hi
  have h8 : (r : ℤ) * s ≤ r * T :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast (not_le.1 h6).le) hr0
  have h9 : -((r : ℤ) * s) ≤ m * s := by nlinarith [(Int.natCast_nonneg s : (0 : ℤ) ≤ s)]
  have h10 : n * s ≤ (r : ℤ) * s := by nlinarith [(Int.natCast_nonneg s : (0 : ℤ) ≤ s)]
  rw [hs]
  push_cast
  constructor <;> linarith [h7.1, h7.2]

/-- Gaps do not see each other: the rule on configurations with finitely many zeros. -/
private theorem apply_finite (hF : OrLike r F m n) {T : ℕ} (hT : ∀ L : ℕ, L < 2 * r →
    (∃ t, F^[t] (gap 0 L) = fun _ => true) → F^[T] (gap 0 L) = fun _ => true)
    {b : ℕ} (hb : b ∈ scaleSet F) (hbr : 4 * r * T + 2 * r ≤ b) (w : ℕ) :
    ∀ (x : ℤ → Bool) (C : ℤ), (∀ i, x i = false → C ≤ i ∧ i < C + w) →
      F x = orRule m n x ∧ ∀ A, (∀ i, x i = false → i < A) → ∀ t ≤ b, ∀ i,
        F^[t] (inflate b x) i = false → i < b * A - t * n + 2 * r * T := by
  have hlt := hF.lt
  have hb' := Int.natCast_pos.2 hb.1
  have hbr' : 4 * (r : ℤ) * T + 2 * r ≤ b := by exact_mod_cast hbr
  have hbr2 : 2 * r ≤ b := le_trans (Nat.le_add_left _ _) hbr
  have hrec : ∀ (t : ℕ) (x : ℤ → Bool) (i : ℤ), F^[t + 1] x i = F (F^[t] x) i := fun t x i => by
    rw [Function.iterate_succ_apply']
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro x C hx
    by_cases h0 : ∀ i, x i = true
    · have h1 : x = fun _ => true := funext h0
      have h2 : inflate b x = fun _ => true := by rw [h1]; rfl
      refine ⟨?_, fun A _ t _ i hi => ?_⟩
      · rw [h1, hF.one]
        refine ext_false fun i => ?_
        rw [orRule_eq_false]
        exact ⟨fun h => absurd h (by simp), fun h => absurd (h m le_rfl hlt.le) (by simp)⟩
      · rw [h2, hF.iterate_one] at hi
        exact absurd hi (by simp)
    push Not at h0
    obtain ⟨z, hz⟩ := h0
    have hz : x z = false := by simpa using hz
    -- the last zero and the last one before it
    obtain ⟨a, ha, hamax⟩ := Int.exists_greatest_of_bdd (P := fun i => x i = false)
      ⟨_, fun i hi => (hx i hi).2.le⟩ ⟨z, hz⟩
    obtain ⟨e, ⟨he, hea⟩, hemax⟩ := Int.exists_greatest_of_bdd (P := fun i => x i = true ∧ i < a)
      ⟨_, fun i hi => hi.2.le⟩ ⟨C - 1, by
        by_contra hno
        have h1 := (hx (C - 1) (by simpa using hno)).1
        linarith, by linarith [(hx a ha).1]⟩
    set u : ℤ → Bool := fun i => if i < e then x i else true with hu
    have hxu : x = fun i => u i && gap (e + 1) (a + 1) i := by
      refine ext_false fun i => ?_
      rw [Bool.and_eq_false_iff, gap_eq_false]
      change _ ↔ (if i < e then x i else true) = false ∨ _
      split_ifs with h1
      · exact ⟨Or.inl, fun h => h.resolve_right fun h => by linarith [h.1]⟩
      · constructor
        · intro h2
          refine Or.inr ⟨?_, Int.lt_add_one_of_le (hamax i h2)⟩
          rcases (not_lt.1 h1).lt_or_eq with h3 | h3
          · exact h3
          · rw [← h3, he] at h2
            exact absurd h2 (by simp)
        · rintro (h2 | ⟨h2, h3⟩)
          · exact absurd h2 (by simp)
          · by_contra h4
            have h5 : i < a := (Int.le_of_lt_add_one h3).lt_of_ne fun h5 => h4 (h5 ▸ ha)
            have h6 := hemax i ⟨by simpa using h4, h5⟩
            linarith
    have hu0 : ∀ i, u i = false → x i = false ∧ i < e := by
      intro i hi
      change (if i < e then x i else true) = false at hi
      split_ifs at hi with h1
      exact ⟨hi, h1⟩
    have haC := hx a ha
    obtain ⟨hFu, hub⟩ := ih (e - C).toNat (by omega) u C (fun i hi => by
      have h1 := hu0 i hi
      have h2 := (hx i h1.1).1
      exact ⟨h2, by omega⟩)
    have hub := hub e fun i hi => (hu0 i hi).2
    have hgb : ∀ t ≤ b, ∀ i, F^[t] (inflate b (gap (e + 1) (a + 1))) i = false →
        b * (e + 1) - t * m - 2 * r * T ≤ i ∧ i < b * (a + 1) - t * n + 2 * r * T :=
      fun t ht i hi => hF.gap_zeros hT hb hbr2 ht _ _ hi
    -- the two parts evolve independently
    have hsplit : ∀ t ≤ b, ∀ i, F^[t] (inflate b x) i =
        (F^[t] (inflate b u) i && F^[t] (inflate b (gap (e + 1) (a + 1))) i) := by
      intro t
      induction t with
      | zero =>
        intro _ i
        conv_lhs => rw [hxu]
        rfl
      | succ t iht =>
        intro ht i
        have ht' : t ≤ b := by omega
        have h1 : (∀ j, i - r ≤ j → j ≤ i + r → F^[t] (inflate b u) j = true) ∨
            ∀ j, i - r ≤ j → j ≤ i + r → F^[t] (inflate b (gap (e + 1) (a + 1))) j = true := by
          by_contra hno
          push Not at hno
          obtain ⟨⟨j, hj1, hj2, hj3⟩, k, hk1, hk2, hk3⟩ := hno
          have h2 := hub t ht' j (by simpa using hj3)
          have h3 := (hgb t ht' k (by simpa using hk3)).1
          have h4 : (0 : ℤ) ≤ t * (n - m) := mul_nonneg (by positivity) (by linarith)
          linarith
        have h5 : ∀ y : ℤ → Bool, (∀ j, i - r ≤ j → j ≤ i + r → y j = true) → F y i = true :=
          fun y hy => (hF.ca.loc y (fun _ => true) i hy).trans (congrFun hF.one i)
        rw [hrec, hrec, hrec]
        rcases h1 with h1 | h1
        · rw [h5 _ h1, Bool.true_and]
          refine hF.ca.loc _ _ _ fun j hj1 hj2 => ?_
          rw [iht ht' j, h1 j hj1 hj2, Bool.true_and]
        · rw [h5 _ h1, Bool.and_true]
          refine hF.ca.loc _ _ _ fun j hj1 hj2 => ?_
          rw [iht ht' j, h1 j hj1 hj2, Bool.and_true]
    refine ⟨?_, fun A hA t ht i hi => ?_⟩
    · refine ext_false fun i => ?_
      have h1 := hsplit b le_rfl (b * i)
      rw [hb.2, hb.2, hb.2, inflate_mul hb.1, inflate_mul hb.1, inflate_mul hb.1, hFu,
        hF.apply_gap, ← orRule_gap hlt.le] at h1
      rw [h1, Bool.and_eq_false_iff, orRule_eq_false, orRule_eq_false, orRule_eq_false]
      constructor
      · intro h2 j hj1 hj2
        rw [hxu, Bool.and_eq_false_iff]
        exact h2.imp (fun h => h j hj1 hj2) fun h => h j hj1 hj2
      · intro h2
        have h3 : e < i + m ∨ i + n < e := by
          by_contra hno
          push Not at hno
          have h4 := h2 (e - i) (by linarith) (by linarith)
          rw [add_sub_cancel, he] at h4
          exact absurd h4 (by simp)
        rcases h3 with h3 | h3
        · refine Or.inr fun j hj1 hj2 => gap_eq_false.2 ⟨by linarith, ?_⟩
          exact Int.lt_add_one_of_le (hamax _ (h2 j hj1 hj2))
        · refine Or.inl fun j hj1 hj2 => ?_
          change (if i + j < e then x (i + j) else true) = false
          rw [ite_eq_left (by linarith)]
          exact h2 j hj1 hj2
    · rw [hsplit t ht i, Bool.and_eq_false_iff] at hi
      have haA := hA a ha
      rcases hi with hi | hi
      · have h1 := hub t ht i hi
        have h2 : (b : ℤ) * e ≤ b * A := mul_le_mul_of_nonneg_left (by linarith) hb'.le
        linarith
      · have h1 := (hgb t ht i hi).2
        have h2 : (b : ℤ) * (a + 1) ≤ b * A := mul_le_mul_of_nonneg_left (by linarith) hb'.le
        linarith

/-- A rule that acts on constants and walls as a maximum over an interval is that maximum. -/
private theorem eq_orRule (hF : OrLike r F m n) : F = orRule m n := by
  obtain ⟨T, hT⟩ := hF.exists_closing_time
  obtain ⟨b, hb, -, -, -, hb2, -⟩ := hF.close 0 (4 * r * T + 2 * r) 1 one_pos
  funext x i
  set x' : ℤ → Bool := fun j => if i - r ≤ j ∧ j ≤ i + r then x j else true with hx'
  have h1 : ∀ j, i - r ≤ j → j ≤ i + r → x j = x' j := fun j h1 h2 => (ite_eq_left ⟨h1, h2⟩).symm
  rw [hF.ca.loc x x' i h1, (hasRadius_orRule hF.lo hF.hi).loc x x' i h1]
  refine congrFun (hF.apply_finite hT hb hb2 (2 * r + 1) x' (i - r) fun j hj => ?_).1 i
  change (if i - r ≤ j ∧ j ≤ i + r then x j else true) = false at hj
  split_ifs at hj with h2
  push_cast
  exact ⟨h2.1, by linarith [h2.2]⟩

end OrLike

/-! ### Conjugation by the complement -/

private def conj (F : (ℤ → Bool) → ℤ → Bool) : (ℤ → Bool) → ℤ → Bool :=
  fun x i => !(F (fun j => !(x j)) i)

private theorem conj_conj (F : (ℤ → Bool) → ℤ → Bool) : conj (conj F) = F := by
  funext x i
  simp only [conj, Bool.not_not]

private theorem iterate_conj (F : (ℤ → Bool) → ℤ → Bool) (n : ℕ) (x : ℤ → Bool) :
    (conj F)^[n] x = fun i => !(F^[n] (fun j => !(x j)) i) := by
  induction n with
  | zero => funext i; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext i
    change (!(F (fun j => !(!(F^[n] (fun j => !(x j)) j))) i)) = _
    simp only [Bool.not_not]

private theorem scaleLaw_conj {b : ℕ} (h : ScaleLaw F b) : ScaleLaw (conj F) b := by
  intro x
  rw [iterate_conj]
  funext i
  exact congrArg (fun y : ℤ → Bool => !(y i)) (h fun j => !(x j))

private theorem scaleSet_conj (F : (ℤ → Bool) → ℤ → Bool) : scaleSet (conj F) = scaleSet F := by
  ext b
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, scaleLaw_conj h.2⟩⟩
  have := scaleLaw_conj h.2
  rwa [conj_conj] at this

private theorem radius_conj {r : ℕ} (hF : HasRadius r F) : HasRadius r (conj F) := by
  refine ⟨fun x y i h => ?_, fun p x => ?_⟩
  · exact congrArg not (hF.loc _ _ i fun j h1 h2 => congrArg not (h j h1 h2))
  · funext i
    exact congrArg not (congrFun (hF.shift p fun j => !(x j)) i)

private theorem not_sup (s : Finset ℤ) (f : ℤ → Bool) : (!(s.sup f)) = s.inf fun j => !(f j) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sup_cons, Finset.inf_cons, ← ih]
    exact Bool.not_or _ _

private theorem conj_orRule (m n : ℤ) :
    conj (orRule m n) = fun x i => (Finset.Icc m n).inf fun j => x (i + j) := by
  funext x i
  simp only [conj, orRule, not_sup, Bool.not_not]

/-! ### The classification -/

/-- The case in which the constants are fixed and the two walls move apart. -/
private theorem eq_orRule_of_walls (hF : HasRadius r F)
    (hS : HasClosePairs (scaleSet F)) {p q : ℤ} (hpq : p < q)
    (hone : F (fun _ => true) = fun _ => true)
    (hw0 : ∀ s, F (wall false s) = wall false (s + p))
    (hw1 : ∀ s, F (wall true s) = wall true (s + q)) : F = orRule (-q) (-p) := by
  refine OrLike.eq_orRule (r := r + p.natAbs + q.natAbs)
    ⟨radius_mono hF (by omega), hS, by linarith, by omega, by omega, hone, fun c s => ?_⟩
  rw [orRule_wall (by linarith)]
  cases c
  · rw [hw0]; simp
  · rw [hw1]; simp

/-- **Close scales.** Let `F` be a binary rule of finite radius on the line that commutes with
shifts and whose scales contain close pairs. Then `F` is constant, or a maximum or a minimum over a
nonempty finite interval of shifts, or a shift followed by the complement. -/
theorem window_or_complement (hF : HasRadius r F) (hS : HasClosePairs (scaleSet F)) :
    IsWindowRule F ∨ IsComplementShift F := by
  rcases image_const_wall hF hS with ⟨a, hc, hw⟩ | ⟨p, q, hc, hw⟩ | ⟨p, hc, hw⟩
  · exact Or.inl (Or.inl ⟨a, eq_const hF hS hc hw⟩)
  · refine Or.inl (Or.inr ?_)
    rcases lt_trichotomy p q with hlt | rfl | hlt
    · exact ⟨-q, -p, by linarith, Or.inl (eq_orRule_of_walls hF hS hlt (hc true)
        (fun s => (hw s).1) fun s => (hw s).2)⟩
    · refine ⟨-p, -p, le_rfl, Or.inl ?_⟩
      have h1 := eq_shift hF hS (φ := id) hc (fun _ => rfl) (p := p) fun c s => by
        cases c
        · exact (hw s).1
        · exact (hw s).2
      conv_lhs => rw [h1]
      funext x i
      rw [Finset.Icc_self, Finset.sup_singleton, sub_eq_add_neg, id]
    · refine ⟨-p, -q, by linarith, Or.inr ?_⟩
      have hS' : HasClosePairs (scaleSet (conj F)) := by
        rw [scaleSet_conj]
        exact hS
      have hnotwall : ∀ c s, (fun j => !(wall c s j)) = wall (!c) s := by
        intro c s
        funext j
        change (!(if j < s then c else !c)) = if j < s then !c else !!c
        split_ifs <;> rfl
      have hcw : ∀ c s, conj F (wall c s) = fun i => !(F (wall (!c) s) i) := by
        intro c s
        rw [← hnotwall]
        rfl
      have h1 := eq_orRule_of_walls (radius_conj hF) hS' hlt ?_ (fun s => ?_) fun s => ?_
      · rw [← conj_conj F, h1, conj_orRule]
      · change (fun i => !(F (fun _ => false) i)) = _
        rw [hc]
        rfl
      · rw [hcw, Bool.not_false, (hw s).2, hnotwall, Bool.not_true]
      · rw [hcw, Bool.not_true, (hw s).1, hnotwall, Bool.not_false]
  · refine Or.inr ⟨-p, ?_⟩
    have h1 := eq_shift hF hS (φ := not) hc (fun _ => rfl) hw
    conv_lhs => rw [h1]
    funext x i
    rw [sub_eq_add_neg]

end D5.S1.Dynamics.Symbolic.BlockInflation.CloseScaleRules
