/- GID: D5/S1/Dynamics/Symbolic/BlockInflation/SquareRules
   generality: G
   mirror-B: D5/B/S1/Dynamics/Symbolic/BlockInflation/SquareRules
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly 24 binary plane rules with a two by two window obey the scale law at 2 and 3. -/

import D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# The binary rules on the plane with a two by two window

A rule on `ℤ²` with window `{0, 1}²` is given by a Boolean function of the four cells `a`, `b`
(the lower row) and `c`, `d` (the upper row), so there are `2^16` such rules.

* `squareRule_tfae`: the scale law at 2 and at 3, the scale law at every `b ≥ 1`, and membership of
  the table in the explicit list `exactTables` are equivalent.
* `ncard_squareRule_scaleLaw`: exactly 24 of the `2^16` rules satisfy the scale law at 2 and at 3.

Twenty of the tables of the list are nested maxima and minima. The other four, such as
`ac ∨ bd ∨ bc`, lie between two nested rules and are treated by describing the evolution of a
diagonal pattern. The other tables are excluded by a finite search over partially known tables,
which the kernel evaluates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Dynamics.Symbolic.BlockInflation.SquareRules

open D5.S1.Dynamics.Symbolic.BlockInflation.ScaleSets
open D5.S1.Dynamics.Symbolic.BlockInflation.NestedExtrema

/-- A Boolean function of the four cells `a = x (u, v)`, `b = x (u + 1, v)`, `c = x (u, v + 1)`,
`d = x (u + 1, v + 1)`. -/
abbrev SquareTable := Bool → Bool → Bool → Bool → Bool

/-- The rule on `ℤ²` with window `{0, 1}²` and the table `g`. -/
def squareRule (g : SquareTable) (x : (Fin 2 → ℤ) → Bool) (v : Fin 2 → ℤ) : Bool :=
  g (x v) (x (v + Pi.single 0 1)) (x (v + Pi.single 1 1))
    (x (v + Pi.single 0 1 + Pi.single 1 1))

/-- The 24 tables of the classification: two constants, four shifts, OR and AND over the two
rows, the two columns and the whole square, and the two families
`ac ∨ bd ∨ ε`, `ab ∨ cd ∨ ε` with `ε ∈ {0, bc, ad, bc ∨ ad}`. -/
def exactTables : List SquareTable :=
  [fun _ _ _ _ => false, fun _ _ _ _ => true,
    fun a _ _ _ => a, fun _ b _ _ => b, fun _ _ c _ => c, fun _ _ _ d => d,
    fun a b _ _ => a || b, fun a b _ _ => a && b, fun _ _ c d => c || d, fun _ _ c d => c && d,
    fun a _ c _ => a || c, fun a _ c _ => a && c, fun _ b _ d => b || d, fun _ b _ d => b && d,
    fun a b c d => a || b || c || d, fun a b c d => a && b && c && d,
    fun a b c d => a && c || b && d, fun a b c d => a && c || b && d || b && c,
    fun a b c d => a && c || b && d || a && d,
    fun a b c d => a && c || b && d || (b && c || a && d),
    fun a b c d => a && b || c && d, fun a b c d => a && b || c && d || b && c,
    fun a b c d => a && b || c && d || a && d,
    fun a b c d => a && b || c && d || (b && c || a && d)]

/-! ### Rules that are nested maxima and minima -/

private def maxQ (k : Fin 2) : Quantifier (Fin 2) := ⟨k, true, 0, 1, zero_le_one⟩

private def minQ (k : Fin 2) : Quantifier (Fin 2) := ⟨k, false, 0, 1, zero_le_one⟩

private def shiftQ (k : Fin 2) : Quantifier (Fin 2) := ⟨k, true, 1, 1, le_rfl⟩

private theorem maxQ_step (k : Fin 2) (x : (Fin 2 → ℤ) → Bool) (v : Fin 2 → ℤ) :
    quantifierStep (maxQ k) x v = (x v || x (v + Pi.single k 1)) := by
  change (Finset.Icc (0 : ℤ) 1).sup' (Finset.nonempty_Icc.2 zero_le_one)
    (fun i => x (v + Pi.single k i)) = _
  rw [Finset.sup'_eq_sup, show Finset.Icc (0 : ℤ) 1 = {0, 1} from rfl, Finset.sup_insert,
    Finset.sup_singleton, Pi.single_zero, add_zero]
  rfl

private theorem minQ_step (k : Fin 2) (x : (Fin 2 → ℤ) → Bool) (v : Fin 2 → ℤ) :
    quantifierStep (minQ k) x v = (x v && x (v + Pi.single k 1)) := by
  change (Finset.Icc (0 : ℤ) 1).inf' (Finset.nonempty_Icc.2 zero_le_one)
    (fun i => x (v + Pi.single k i)) = _
  rw [Finset.inf'_eq_inf, show Finset.Icc (0 : ℤ) 1 = {0, 1} from rfl, Finset.inf_insert,
    Finset.inf_singleton, Pi.single_zero, add_zero]
  rfl

private theorem shiftQ_step (k : Fin 2) (x : (Fin 2 → ℤ) → Bool) (v : Fin 2 → ℤ) :
    quantifierStep (shiftQ k) x v = x (v + Pi.single k 1) := by
  change (Finset.Icc (1 : ℤ) 1).sup' (Finset.nonempty_Icc.2 le_rfl)
    (fun i => x (v + Pi.single k i)) = _
  simp only [Finset.Icc_self, Finset.sup'_singleton]

private theorem law_of_nested {g : SquareTable} (qs : List (Quantifier (Fin 2)))
    (hnd : (qs.map Quantifier.axis).Nodup) (hqs : ∀ q ∈ qs, q.hi ≤ q.lo + 1)
    (hg : ∀ x v, squareRule g x v = nestedRule qs x v) {b : ℕ} (hb : 1 ≤ b) :
    ScaleLaw (squareRule g) b := by
  rw [show squareRule g = nestedRule qs from funext fun x => funext fun v => hg x v]
  rcases hb.lt_or_eq with hb | rfl
  · refine (scaleLaw_nestedRule_iff hb qs hnd).2 fun q hq => ?_
    have h : q ∈ qs.filter fun q => q.lo < q.hi := by
      revert hq
      rw [outsideFirstBlock]
      split
      · exact fun hq => absurd hq List.not_mem_nil
      · rename_i q' qs' h
        exact fun hq => h ▸ (List.dropWhile_sublist _).subset hq
    rw [List.mem_filter, decide_eq_true_eq] at h
    exact le_antisymm (hqs q h.1) h.2
  · exact (one_mem (scaleSet _)).2

private theorem add_single_comm (v : Fin 2 → ℤ) :
    v + Pi.single 1 1 + Pi.single 0 1 = v + Pi.single 0 1 + Pi.single 1 1 := add_right_comm _ _ _

/-- Closes the goals `squareRule g x v = nestedRule qs x v`. -/
local macro "nested_table" : tactic => `(tactic|
  (intro x v
   simp only [squareRule, nestedRule, maxQ_step, minQ_step, shiftQ_step, add_single_comm] <;>
   (generalize x v = a
    generalize x (v + Pi.single 0 1) = b
    generalize x (v + Pi.single 1 1) = c
    generalize x (v + Pi.single 0 1 + Pi.single 1 1) = d
    revert a b c d
    decide)))

/-! ### The rules between two nested rules -/

private theorem squareRule_apply (g : SquareTable) (x : (Fin 2 → ℤ) → Bool) (p q : ℤ) :
    squareRule g x ![p, q] =
      g (x ![p, q]) (x ![p + 1, q]) (x ![p, q + 1]) (x ![p + 1, q + 1]) := by
  have h0 : ![p, q] + Pi.single 0 1 = ![p + 1, q] := by
    funext i; fin_cases i <;> simp
  have h1 : ![p, q] + Pi.single 1 1 = ![p, q + 1] := by
    funext i; fin_cases i <;> simp
  have h2 : ![p + 1, q] + Pi.single 1 1 = ![p + 1, q + 1] := by
    funext i; fin_cases i <;> simp
  rw [squareRule, h0, h1, h2]

/-- Different tables give different rules. -/
private theorem squareRule_injective : Function.Injective squareRule := by
  intro g h heq
  funext a b c d
  have h1 := congrFun (congrFun heq fun w =>
    if w 1 < 1 then (if w 0 < 1 then a else b) else (if w 0 < 1 then c else d)) ![0, 0]
  rw [squareRule_apply, squareRule_apply] at h1
  exact h1

private theorem inflate_apply {b : ℕ} (hb : 1 ≤ b) (x : (Fin 2 → ℤ) → Bool) (p q : ℤ) {u v : ℤ}
    (hu : 0 ≤ u) (hu2 : u < 2 * b) (hv : 0 ≤ v) (hv2 : v < 2 * b) :
    inflate b x ![b * p + u, b * q + v] =
      if v < b then (if u < b then x ![p, q] else x ![p + 1, q])
      else (if u < b then x ![p, q + 1] else x ![p + 1, q + 1]) := by
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hdiv : ∀ p u : ℤ, 0 ≤ u → u < 2 * b →
      (b * p + u) / (b : ℤ) = if u < b then p else p + 1 := by
    intro p u h1 h2
    split_ifs with h3 <;> rw [Int.ediv_eq_iff_of_pos hb0] <;> constructor <;> linarith
  have h1 : ![b * p + u, b * q + v] / ((b : ℕ) : Fin 2 → ℤ) =
      ![if u < b then p else p + 1, if v < b then q else q + 1] := by
    funext i
    fin_cases i
    · exact hdiv p u hu hu2
    · exact hdiv q v hv hv2
  rw [inflate, h1]
  split_ifs <;> rfl

/-- A description of the ones of the evolution on a block and its neighbours, by induction on the
time. -/
private theorem evolution {g : SquareTable} {b : ℕ} {y : (Fin 2 → ℤ) → Bool} {p q : ℤ}
    (S : ℤ → ℤ → ℤ → Prop)
    (h0 : ∀ u v : ℤ, 0 ≤ u → u < 2 * b → 0 ≤ v → v < 2 * b → (y ![p + u, q + v] = true ↔ S 0 u v))
    (hS : ∀ t u v : ℤ, 0 ≤ t → t < b → 0 ≤ u → 0 ≤ v → ∀ A B C D : Bool, (A = true ↔ S t u v) →
      (B = true ↔ S t (u + 1) v) → (C = true ↔ S t u (v + 1)) →
      (D = true ↔ S t (u + 1) (v + 1)) → (g A B C D = true ↔ S (t + 1) u v)) (t : ℕ) :
    t ≤ b → ∀ u v : ℤ, 0 ≤ u → u < 2 * b - t → 0 ≤ v → v < 2 * b - t →
      ((squareRule g)^[t] y ![p + u, q + v] = true ↔ S t u v) := by
  induction t with
  | zero =>
    intro _ u v h1 h2 h3 h4
    exact h0 u v h1 (by simpa using h2) h3 (by simpa using h4)
  | succ t ih =>
    intro ht u v h1 h2 h3 h4
    push_cast at h2 h4 ⊢
    have ht' : t ≤ b := by omega
    rw [Function.iterate_succ_apply', squareRule_apply]
    refine hS t u v (by simp) (by exact_mod_cast ht) h1 h3 _ _ _ _
      (ih ht' u v h1 (by linarith) h3 (by linarith)) ?_ ?_ ?_
    · rw [add_assoc]
      exact ih ht' (u + 1) v (by linarith) (by linarith) h3 (by linarith)
    · rw [add_assoc]
      exact ih ht' u (v + 1) h1 (by linarith) (by linarith) (by linarith)
    · rw [add_assoc, add_assoc]
      exact ih ht' (u + 1) (v + 1) (by linarith) (by linarith) (by linarith) (by linarith)

private theorem iterate_le_iterate {g h : SquareTable}
    (hgh : ∀ a b c d a' b' c' d', a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' → g a b c d ≤ h a' b' c' d')
    (x : (Fin 2 → ℤ) → Bool) (n : ℕ) (v : Fin 2 → ℤ) :
    (squareRule g)^[n] x v ≤ (squareRule h)^[n] x v := by
  induction n generalizing v with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hgh _ _ _ _ _ _ _ _ (ih _) (ih _) (ih _) (ih _)

/-- A rule between two exact rules is exact as soon as it is exact on the patterns on which the
two rules differ. -/
private theorem law_of_between {g lo hi : SquareTable} {b : ℕ} (hb : 1 ≤ b)
    (hlo : ScaleLaw (squareRule lo) b) (hhi : ScaleLaw (squareRule hi) b)
    (h1 : ∀ a b c d a' b' c' d', a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' → lo a b c d ≤ g a' b' c' d')
    (h2 : ∀ a b c d a' b' c' d', a ≤ a' → b ≤ b' → c ≤ c' → d ≤ d' → g a b c d ≤ hi a' b' c' d')
    (hdiff : ∀ (x : (Fin 2 → ℤ) → Bool) (p q : ℤ),
      squareRule lo x ![p, q] ≠ squareRule hi x ![p, q] → ∀ u v : ℤ, 0 ≤ u → u < b → 0 ≤ v → v < b →
        (squareRule g)^[b] (inflate b x) ![b * p + u, b * q + v] = squareRule g x ![p, q]) :
    ScaleLaw (squareRule g) b := by
  intro x
  funext i
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  have hdec : i = ![b * (i 0 / (b : ℤ)) + i 0 % b, b * (i 1 / (b : ℤ)) + i 1 % b] := by
    funext k
    fin_cases k
    · exact (Int.mul_ediv_add_emod _ _).symm
    · exact (Int.mul_ediv_add_emod _ _).symm
  have hdiv : i / ((b : ℕ) : Fin 2 → ℤ) = ![i 0 / (b : ℤ), i 1 / (b : ℤ)] := by
    funext k
    fin_cases k <;> rfl
  have h3 := congrFun (hlo x) i
  have h4 := congrFun (hhi x) i
  have h5 := iterate_le_iterate h1 (inflate b x) b i
  have h6 := iterate_le_iterate h2 (inflate b x) b i
  rw [h3] at h5
  rw [h4] at h6
  rw [inflate, hdiv] at h5 h6
  rw [inflate, hdiv]
  by_cases h7 : squareRule lo x ![i 0 / (b : ℤ), i 1 / (b : ℤ)] =
      squareRule hi x ![i 0 / (b : ℤ), i 1 / (b : ℤ)]
  · have h8 : squareRule lo x ![i 0 / (b : ℤ), i 1 / (b : ℤ)] ≤
        squareRule g x ![i 0 / (b : ℤ), i 1 / (b : ℤ)] :=
      h1 _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl
    have h9 : squareRule g x ![i 0 / (b : ℤ), i 1 / (b : ℤ)] ≤
        squareRule hi x ![i 0 / (b : ℤ), i 1 / (b : ℤ)] :=
      h2 _ _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl
    rw [← h7] at h6 h9
    exact (le_antisymm h6 h5).trans (le_antisymm h8 h9)
  · have h8 := hdiff x _ _ h7 (i 0 % b) (i 1 % b) (Int.emod_nonneg _ hb0.ne')
      (Int.emod_lt_of_pos _ hb0) (Int.emod_nonneg _ hb0.ne') (Int.emod_lt_of_pos _ hb0)
    rwa [← hdec] at h8

private theorem law_columns {b : ℕ} (hb : 1 ≤ b) :
    ScaleLaw (squareRule fun a b c d => a && c || b && d) b :=
  law_of_nested [maxQ 0, minQ 1] (by decide) (by simp [maxQ, minQ]) (by nested_table) hb

private theorem law_columns_both {b : ℕ} (hb : 1 ≤ b) :
    ScaleLaw (squareRule fun a b c d => a && c || b && d || (b && c || a && d)) b :=
  law_of_nested [minQ 1, maxQ 0] (by decide) (by simp [maxQ, minQ]) (by nested_table) hb

/-- The values of an inflated configuration on a block with a diagonal pattern. -/
private theorem diagonal_values {b : ℕ} (hb : 1 ≤ b) {x : (Fin 2 → ℤ) → Bool} {p q : ℤ}
    {e : Bool} (h0 : x ![p, q] = e) (h1 : x ![p + 1, q] = !e) (h2 : x ![p, q + 1] = !e)
    (h3 : x ![p + 1, q + 1] = e) (u v : ℤ) (hu : 0 ≤ u) (hu2 : u < 2 * b) (hv : 0 ≤ v)
    (hv2 : v < 2 * b) : inflate b x ![b * p + u, b * q + v] =
      if v < b then (if u < b then e else !e) else (if u < b then !e else e) := by
  rw [inflate_apply hb x p q hu hu2 hv hv2, h0, h1, h2, h3]

private theorem diagonal_cases (A B C D : Bool)
    (h : (A && C || B && D) ≠ (A && C || B && D || (B && C || A && D))) :
    (A = false ∧ B = true ∧ C = true ∧ D = false) ∨
      (A = true ∧ B = false ∧ C = false ∧ D = true) := by
  revert A B C D
  decide

private theorem law_congr {g h : SquareTable} {n : ℕ} (hgh : ∀ a b c d, g a b c d = h a b c d)
    (hg : ScaleLaw (squareRule g) n) : ScaleLaw (squareRule h) n := by
  obtain rfl : g = h := by
    funext a b c d
    exact hgh a b c d
  exact hg

/-- `ac ∨ bd ∨ bc` is exact at every scale. -/
private theorem law_columns_bc {b : ℕ} (hb : 1 ≤ b) :
    ScaleLaw (squareRule fun a b c d => a && c || b && d || b && c) b := by
  refine law_of_between hb (law_columns hb) (law_columns_both hb) (by decide +kernel)
    (by decide +kernel) fun x p q hne u v hu hu2 hv hv2 => ?_
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  rw [squareRule_apply, squareRule_apply] at hne
  rcases diagonal_cases _ _ _ _ hne with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have key := evolution (g := fun a b c d => a && c || b && d || b && c) (b := b)
      (y := inflate b x) (p := b * p) (q := b * q)
      (fun t u v => (b ≤ v ∧ u < b) ∨ (b - t ≤ v ∧ v < b ∧ b - t ≤ u ∧ u < b) ∨
        (v < b - t ∧ b - t ≤ u)) ?_ ?_ b le_rfl u v hu (by linarith) hv (by linarith)
    · rw [squareRule_apply, h0, h1, h2, h3]
      exact key.2 (Or.inr (Or.inl ⟨by linarith, hv2, by linarith, hu2⟩))
    · intro u v hu hu2 hv hv2
      rw [diagonal_values hb h0 h1 h2 h3 u v hu hu2 hv hv2]
      split_ifs <;> simp <;> omega
    · intro t u v ht ht2 hu hv A B C D hA hB hC hD
      simp only [Bool.or_eq_true, Bool.and_eq_true, hA, hB, hC, hD]
      omega
  · have key := evolution (g := fun a b c d => a && c || b && d || b && c) (b := b)
      (y := inflate b x) (p := b * p) (q := b * q)
      (fun t u v => (b ≤ v ∧ b - t ≤ u) ∨ (v < b - t ∧ u < b)) ?_ ?_ b le_rfl u v hu
      (by linarith) hv (by linarith)
    · rw [squareRule_apply, h0, h1, h2, h3]
      refine Bool.eq_false_of_not_eq_true (key.not.2 fun h => ?_)
      rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
    · intro u v hu hu2 hv hv2
      rw [diagonal_values hb h0 h1 h2 h3 u v hu hu2 hv hv2]
      split_ifs <;> simp <;> omega
    · intro t u v ht ht2 hu hv A B C D hA hB hC hD
      simp only [Bool.or_eq_true, Bool.and_eq_true, hA, hB, hC, hD]
      omega

/-- `ac ∨ bd ∨ ad` is exact at every scale. -/
private theorem law_columns_ad {b : ℕ} (hb : 1 ≤ b) :
    ScaleLaw (squareRule fun a b c d => a && c || b && d || a && d) b := by
  refine law_of_between hb (law_columns hb) (law_columns_both hb) (by decide +kernel)
    (by decide +kernel) fun x p q hne u v hu hu2 hv hv2 => ?_
  have hb0 : (0 : ℤ) < b := by exact_mod_cast hb
  rw [squareRule_apply, squareRule_apply] at hne
  rcases diagonal_cases _ _ _ _ hne with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · have key := evolution (g := fun a b c d => a && c || b && d || a && d) (b := b)
      (y := inflate b x) (p := b * p) (q := b * q)
      (fun t u v => (b ≤ v ∧ u < b) ∨ (v < b - t ∧ b - t ≤ u)) ?_ ?_ b le_rfl u v hu
      (by linarith) hv (by linarith)
    · rw [squareRule_apply, h0, h1, h2, h3]
      refine Bool.eq_false_of_not_eq_true (key.not.2 fun h => ?_)
      rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
    · intro u v hu hu2 hv hv2
      rw [diagonal_values hb h0 h1 h2 h3 u v hu hu2 hv hv2]
      split_ifs <;> simp <;> omega
    · intro t u v ht ht2 hu hv A B C D hA hB hC hD
      simp only [Bool.or_eq_true, Bool.and_eq_true, hA, hB, hC, hD]
      omega
  · have key := evolution (g := fun a b c d => a && c || b && d || a && d) (b := b)
      (y := inflate b x) (p := b * p) (q := b * q)
      (fun t u v => (b ≤ v ∧ b - t ≤ u) ∨ (b - t ≤ v ∧ v < b ∧ b - t ≤ u ∧ u < b) ∨
        (v < b - t ∧ u < b)) ?_ ?_ b le_rfl u v hu (by linarith) hv (by linarith)
    · rw [squareRule_apply, h0, h1, h2, h3]
      exact key.2 (Or.inr (Or.inl ⟨by linarith, hv2, by linarith, hu2⟩))
    · intro u v hu hu2 hv hv2
      rw [diagonal_values hb h0 h1 h2 h3 u v hu hu2 hv hv2]
      split_ifs <;> simp <;> omega
    · intro t u v ht ht2 hu hv A B C D hA hB hC hD
      simp only [Bool.or_eq_true, Bool.and_eq_true, hA, hB, hC, hD]
      omega

/-- Exchange of the two axes. -/
private theorem scaleLaw_swap {g : SquareTable} {b : ℕ} (h : ScaleLaw (squareRule g) b) :
    ScaleLaw (squareRule fun a b c d => g a c b d) b := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 → ℤ) → Fin 2 → ℤ, ρ = fun v => ![v 1, v 0] := ⟨_, rfl⟩
  have h1 : ∀ v, ρ (ρ v) = v := fun v => by
    rw [hρ]; funext i; fin_cases i <;> rfl
  have h2 : ∀ v, ρ v / ((b : ℕ) : Fin 2 → ℤ) = ρ (v / (b : Fin 2 → ℤ)) := fun v => by
    rw [hρ]; funext i; fin_cases i <;> rfl
  have h3 : ∀ v, ρ (v + Pi.single 0 1) = ρ v + Pi.single 1 1 := fun v => by
    rw [hρ]; funext i; fin_cases i <;> simp
  have h4 : ∀ v, ρ (v + Pi.single 1 1) = ρ v + Pi.single 0 1 := fun v => by
    rw [hρ]; funext i; fin_cases i <;> simp
  have h5 : ∀ x v, squareRule (fun a b c d => g a c b d) x v =
      squareRule g (fun w => x (ρ w)) (ρ v) := by
    intro x v
    simp only [squareRule, ← h3, ← h4, h1, add_single_comm]
  have h6 : ∀ (n : ℕ) (x : (Fin 2 → ℤ) → Bool), (squareRule fun a b c d => g a c b d)^[n] x =
      fun v => (squareRule g)^[n] (fun w => x (ρ w)) (ρ v) := by
    intro n x
    induction n with
    | zero => funext v; exact congrArg x (h1 v).symm
    | succ n ih =>
      funext v
      rw [Function.iterate_succ_apply', ih, h5, Function.iterate_succ_apply']
      simp only [h1]
  intro x
  funext v
  have h7 : (fun w => inflate b x (ρ w)) = inflate b fun w => x (ρ w) := by
    funext w
    exact congrArg x (h2 w)
  rw [h6, h7, h _]
  change squareRule g _ (ρ v / ((b : ℕ) : Fin 2 → ℤ)) = squareRule _ x (v / _)
  rw [h2, h5]

private theorem scaleLaw_const {V A : Type*} [Div V] [NatCast V] (a : A) {b : ℕ} (hb : 1 ≤ b) :
    ScaleLaw (fun (_ : V → A) (_ : V) => a) b := by
  intro x
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  rfl

private theorem scaleLaw_of_mem_exactTables {g : SquareTable} (hg : g ∈ exactTables) {b : ℕ}
    (hb : 1 ≤ b) : ScaleLaw (squareRule g) b := by
  simp only [exactTables, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scaleLaw_const false hb
  · exact scaleLaw_const true hb
  · exact law_of_nested [] (by decide) (by simp) (by nested_table) hb
  · exact law_of_nested [shiftQ 0] (by decide) (by simp [shiftQ]) (by nested_table) hb
  · exact law_of_nested [shiftQ 1] (by decide) (by simp [shiftQ]) (by nested_table) hb
  · exact law_of_nested [shiftQ 0, shiftQ 1] (by decide) (by simp [shiftQ]) (by nested_table) hb
  · exact law_of_nested [maxQ 0] (by decide) (by simp [maxQ]) (by nested_table) hb
  · exact law_of_nested [minQ 0] (by decide) (by simp [minQ]) (by nested_table) hb
  · exact law_of_nested [shiftQ 1, maxQ 0] (by decide) (by simp [shiftQ, maxQ])
      (by nested_table) hb
  · exact law_of_nested [shiftQ 1, minQ 0] (by decide) (by simp [shiftQ, minQ])
      (by nested_table) hb
  · exact law_of_nested [maxQ 1] (by decide) (by simp [maxQ]) (by nested_table) hb
  · exact law_of_nested [minQ 1] (by decide) (by simp [minQ]) (by nested_table) hb
  · exact law_of_nested [shiftQ 0, maxQ 1] (by decide) (by simp [shiftQ, maxQ])
      (by nested_table) hb
  · exact law_of_nested [shiftQ 0, minQ 1] (by decide) (by simp [shiftQ, minQ])
      (by nested_table) hb
  · exact law_of_nested [maxQ 0, maxQ 1] (by decide) (by simp [maxQ]) (by nested_table) hb
  · exact law_of_nested [minQ 0, minQ 1] (by decide) (by simp [minQ]) (by nested_table) hb
  · exact law_columns hb
  · exact law_columns_bc hb
  · exact law_columns_ad hb
  · exact law_columns_both hb
  · exact scaleLaw_swap (law_columns hb)
  · exact law_congr (by decide) (scaleLaw_swap (law_columns_bc hb))
  · exact scaleLaw_swap (law_columns_ad hb)
  · exact law_congr (by decide) (scaleLaw_swap (law_columns_both hb))

/-! ### No other table: a finite search checked by the kernel -/

/-- The evolution on the quadrant of nonnegative cells, for a partially known table. -/
private def evalPartial (T : Bool → Bool → Bool → Bool → Option Bool) :
    ℕ → (ℕ → ℕ → Bool) → ℕ → ℕ → Option Bool
  | 0, y, u, v => some (y u v)
  | n + 1, y, u, v =>
    match evalPartial T n y u v, evalPartial T n y (u + 1) v, evalPartial T n y u (v + 1),
      evalPartial T n y (u + 1) (v + 1) with
    | some a, some b, some c, some d => T a b c d
    | _, _, _, _ => none

/-- The inflated two by two pattern `a, b, c, d`. -/
private def blockPattern (n : ℕ) (a b c d : Bool) (u v : ℕ) : Bool :=
  bif Nat.blt v n then (bif Nat.blt u n then a else b) else (bif Nat.blt u n then c else d)

private def allBool (f : Bool → Bool) : Bool := f false && f true

private theorem allBool_iff {f : Bool → Bool} : allBool f = true ↔ ∀ a, f a = true := by
  rw [allBool, Bool.and_eq_true]
  exact ⟨fun h a => by cases a; exacts [h.1, h.2], fun h => ⟨h _, h _⟩⟩

/-- The four inputs with the binary code `k`. -/
private def digits (k : ℕ) : Bool × Bool × Bool × Bool :=
  (k.testBit 3, k.testBit 2, k.testBit 1, k.testBit 0)

/-- The binary code of four inputs. -/
private def code (a b c d : Bool) : ℕ :=
  bif a then (bif b then (bif c then (bif d then 15 else 14) else (bif d then 13 else 12))
    else (bif c then (bif d then 11 else 10) else (bif d then 9 else 8)))
  else (bif b then (bif c then (bif d then 7 else 6) else (bif d then 5 else 4))
    else (bif c then (bif d then 3 else 2) else (bif d then 1 else 0)))

private theorem digits_code (a b c d : Bool) : digits (code a b c d) = (a, b, c, d) := by
  revert a b c d
  decide

/-- The partial table with the value `true` at the codes in the set of bits `P` and the value
`false` at the codes in the set of bits `N`. -/
private def look (P N : ℕ) (a b c d : Bool) : Option Bool :=
  bif P.testBit (code a b c d) then some true
  else bif N.testBit (code a b c d) then some false else none

/-- The known values do not violate the scale law at `n`, for the pattern with the code `k.1` and
the cell `k.2` of the block. -/
private def cellOk (T : Bool → Bool → Bool → Bool → Option Bool) (n : ℕ) (k : ℕ × ℕ × ℕ) : Bool :=
  let p := digits k.1
  match T p.1 p.2.1 p.2.2.1 p.2.2.2,
    evalPartial T n (blockPattern n p.1 p.2.1 p.2.2.1 p.2.2.2) k.2.1 k.2.2 with
  | some e, some e' => e == e' || !(Nat.blt k.2.1 n && Nat.blt k.2.2 n)
  | _, _ => true

/-- The checks at the scale 3 for a complete table. -/
private def lastChecks : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 2), (11, 0, 1), (2, 2, 1), (5, 1, 0), (3, 0, 1), (1, 1, 0), (13, 1, 0), (1, 0, 1),
   (4, 1, 2), (7, 1, 2), (7, 2, 1)]

/-- The order in which the values of a table are fixed, each with the checks at the scale 2 that
follow it. -/
private def searchPlan : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  [(0, []), (15, [(0, 0, 0)]), (5, []), (10, [(5, 0, 0), (5, 1, 0), (10, 0, 0), (10, 1, 0)]),
   (3, []), (12, [(3, 0, 0), (3, 0, 1), (12, 0, 0), (12, 0, 1)]), (1, []), (14, [(1, 0, 0),
   (14, 0, 0), (1, 0, 1), (14, 0, 1), (1, 1, 0), (14, 1, 0)]), (2, [(2, 0, 0), (1, 1, 0),
   (2, 0, 1), (14, 1, 1)]), (13, [(13, 0, 0), (14, 1, 0), (13, 0, 1), (1, 1, 1), (2, 1, 0),
   (13, 1, 0), (2, 0, 0)]), (4, [(4, 0, 0), (4, 1, 0), (1, 0, 1), (13, 0, 1), (14, 1, 1)]),
   (11, [(11, 0, 0), (14, 0, 1), (11, 1, 0), (2, 0, 1), (1, 1, 1), (4, 0, 1), (11, 0, 1),
   (4, 0, 0)]), (8, [(8, 0, 1), (2, 1, 1), (8, 0, 0), (8, 1, 0), (4, 1, 1), (14, 1, 1),
   (11, 1, 0), (13, 0, 1)]), (7, [(11, 1, 1), (7, 0, 1), (7, 0, 0), (7, 1, 0), (13, 1, 1),
   (7, 1, 1), (8, 1, 1), (1, 1, 1), (2, 0, 1), (4, 1, 0)]), (6, [(6, 0, 0), (6, 0, 1),
   (6, 1, 0), (6, 1, 1)]), (9, [(9, 0, 0), (9, 0, 1), (9, 1, 0), (9, 1, 1), (6, 0, 0),
   (6, 0, 1)])]

/-- Search through all tables, cutting a branch as soon as one of the listed checks fails. -/
private def search : List (ℕ × List (ℕ × ℕ × ℕ)) → ℕ → ℕ → Bool
  | [], P, N => !(lastChecks.all (cellOk (look P N) 3)) ||
      exactTables.any fun h => allBool fun a => allBool fun b => allBool fun c => allBool fun d =>
        look P N a b c d == some (h a b c d)
  | p :: ps, P, N =>
      (!(p.2.all (cellOk (look (P ||| 2 ^ p.1) N) 2)) || search ps (P ||| 2 ^ p.1) N) &&
        (!(p.2.all (cellOk (look P (N ||| 2 ^ p.1)) 2)) || search ps P (N ||| 2 ^ p.1))

private theorem search_eq_true : search searchPlan 0 0 = true := by decide +kernel

/-- The partial table given by `P` and `N` agrees with `g`. -/
private def Agrees (g : SquareTable) (P N : ℕ) : Prop :=
  ∀ k, (P.testBit k = true →
      g (digits k).1 (digits k).2.1 (digits k).2.2.1 (digits k).2.2.2 = true) ∧
    (N.testBit k = true →
      g (digits k).1 (digits k).2.1 (digits k).2.2.1 (digits k).2.2.2 = false)

private theorem Agrees.eq_of_look {g : SquareTable} {P N : ℕ} (h : Agrees g P N) (a b c d e : Bool)
    (he : look P N a b c d = some e) : g a b c d = e := by
  have h1 := h (code a b c d)
  simp only [digits_code] at h1
  rw [look] at he
  cases hP : P.testBit (code a b c d)
  · cases hN : N.testBit (code a b c d)
    · rw [hP, hN] at he
      exact absurd he (by simp)
    · rw [hP, hN] at he
      rw [h1.2 hN]
      exact Option.some_inj.1 he
  · rw [hP] at he
    rw [h1.1 hP]
    exact Option.some_inj.1 he

private theorem testBit_insert (P k i : ℕ) :
    (P ||| 2 ^ k).testBit i = true ↔ P.testBit i = true ∨ k = i := by
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]

private theorem evalPartial_sound {g : SquareTable} {T : Bool → Bool → Bool → Bool → Option Bool}
    (hT : ∀ a b c d e, T a b c d = some e → g a b c d = e) {y : ℕ → ℕ → Bool}
    {X : (Fin 2 → ℤ) → Bool} (hX : ∀ u v : ℕ, X ![(u : ℤ), (v : ℤ)] = y u v) (n : ℕ) :
    ∀ (u v : ℕ) (e : Bool), evalPartial T n y u v = some e →
      (squareRule g)^[n] X ![(u : ℤ), (v : ℤ)] = e := by
  induction n with
  | zero =>
    intro u v e h
    rw [evalPartial, Option.some_inj] at h
    exact (hX u v).trans h
  | succ n ih =>
    intro u v e h
    rw [evalPartial] at h
    split at h
    · rename_i a b c d h1 h2 h3 h4
      rw [Function.iterate_succ_apply', squareRule_apply, ih _ _ _ h1,
        show (u : ℤ) + 1 = ((u + 1 : ℕ) : ℤ) by push_cast; rfl,
        show (v : ℤ) + 1 = ((v + 1 : ℕ) : ℤ) by push_cast; rfl, ih _ _ _ h2, ih _ _ _ h3,
        ih _ _ _ h4]
      exact hT _ _ _ _ _ h
    · exact absurd h (by simp)

private theorem cellOk_of_scaleLaw {g : SquareTable} {n : ℕ} (hn : 1 ≤ n)
    (hg : ScaleLaw (squareRule g) n) {T : Bool → Bool → Bool → Bool → Option Bool}
    (hT : ∀ a b c d e, T a b c d = some e → g a b c d = e) (k : ℕ × ℕ × ℕ) :
    cellOk T n k = true := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨m, u, v⟩ := k
  obtain ⟨⟨a, b, c, d⟩, hp⟩ : ∃ p, digits m = p := ⟨_, rfl⟩
  simp only [cellOk, hp]
  split
  · rename_i e e' he he'
    rw [Bool.or_eq_true, or_iff_not_imp_right]
    intro huv
    have huv' : u < n ∧ v < n := by simpa [Nat.blt_eq] using huv
    obtain ⟨hu, hv⟩ := huv'
    obtain ⟨x, hx⟩ : ∃ x : (Fin 2 → ℤ) → Bool, x = fun w =>
      if w 1 < 1 then (if w 0 < 1 then a else b) else (if w 0 < 1 then c else d) := ⟨_, rfl⟩
    have hX : ∀ u v : ℕ, inflate n x ![(u : ℤ), (v : ℤ)] = blockPattern n a b c d u v := by
      intro u v
      have h1 : ∀ u : ℕ, (u : ℤ) / (n : ℤ) < 1 ↔ u < n := fun u => by
        rw [Int.ediv_lt_iff_lt_mul hn0, one_mul]
        exact Nat.cast_lt
      have h2 : inflate n x ![(u : ℤ), (v : ℤ)] = if (v : ℤ) / (n : ℤ) < 1 then
          (if (u : ℤ) / (n : ℤ) < 1 then a else b) else
          (if (u : ℤ) / (n : ℤ) < 1 then c else d) := by
        rw [hx]; rfl
      have h3 : ∀ u : ℕ, Nat.blt u n = decide (u < n) := fun u => by
        rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
      rw [h2, blockPattern, h3, h3]
      simp only [h1, Bool.cond_decide]
    have h1 := evalPartial_sound hT hX n u v e' he'
    rw [hg _] at h1
    have h2 : ![(u : ℤ), (v : ℤ)] / ((n : ℕ) : Fin 2 → ℤ) = ![0, 0] := by
      funext i
      fin_cases i
      · exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg u) (Int.ofNat_lt.2 hu)
      · exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg v) (Int.ofNat_lt.2 hv)
    have h3 : squareRule g x ![0, 0] = g a b c d := by
      rw [squareRule_apply, hx]
      rfl
    rw [inflate, h2, h3, hT _ _ _ _ _ he] at h1
    rw [h1]
    exact beq_self_eq_true _
  · rfl

private theorem mem_of_search {g : SquareTable} (h2 : ScaleLaw (squareRule g) 2)
    (h3 : ScaleLaw (squareRule g) 3) (ps : List (ℕ × List (ℕ × ℕ × ℕ))) :
    ∀ P N : ℕ, Agrees g P N → search ps P N = true → g ∈ exactTables := by
  induction ps with
  | nil =>
    intro P N hT h
    rw [search, List.all_eq_true.2 fun k _ => cellOk_of_scaleLaw (by norm_num) h3 hT.eq_of_look k,
      Bool.not_true, Bool.false_or, List.any_eq_true] at h
    obtain ⟨t, ht, h⟩ := h
    simp only [allBool_iff, beq_iff_eq] at h
    have : g = t := by
      funext a b c d
      exact hT.eq_of_look _ _ _ _ _ (h a b c d)
    exact this ▸ ht
  | cons p ps ih =>
    intro P N hT h
    rw [search, Bool.and_eq_true] at h
    cases hg : g (digits p.1).1 (digits p.1).2.1 (digits p.1).2.2.1 (digits p.1).2.2.2
    · have hT' : Agrees g P (N ||| 2 ^ p.1) := by
        refine fun k => ⟨(hT k).1, fun hk => ?_⟩
        rcases (testBit_insert N p.1 k).1 hk with hk | rfl
        · exact (hT k).2 hk
        · exact hg
      have h4 := h.2
      rw [List.all_eq_true.2 fun k _ => cellOk_of_scaleLaw one_le_two h2 hT'.eq_of_look k,
        Bool.not_true, Bool.false_or] at h4
      exact ih _ _ hT' h4
    · have hT' : Agrees g (P ||| 2 ^ p.1) N := by
        refine fun k => ⟨fun hk => ?_, (hT k).2⟩
        rcases (testBit_insert P p.1 k).1 hk with hk | rfl
        · exact (hT k).1 hk
        · exact hg
      have h4 := h.1
      rw [List.all_eq_true.2 fun k _ => cellOk_of_scaleLaw one_le_two h2 hT'.eq_of_look k,
        Bool.not_true, Bool.false_or] at h4
      exact ih _ _ hT' h4

/-- **The two by two window.** For a binary rule on `ℤ²` with window `{0, 1}²` the following are
equivalent: the scale law at 2 and at 3; the scale law at every `b ≥ 1`; the table of the rule is
one of the 24 tables `exactTables`. -/
theorem squareRule_tfae (g : SquareTable) :
    [ScaleLaw (squareRule g) 2 ∧ ScaleLaw (squareRule g) 3,
      ∀ b : ℕ, 1 ≤ b → ScaleLaw (squareRule g) b, g ∈ exactTables].TFAE := by
  tfae_have 1 → 3 := fun h => mem_of_search h.1 h.2 searchPlan 0 0
    (fun k => ⟨fun hk => absurd hk (by simp), fun hk => absurd hk (by simp)⟩) search_eq_true
  tfae_have 3 → 2 := fun h _ hb => scaleLaw_of_mem_exactTables h hb
  tfae_have 2 → 1 := fun h => ⟨h 2 one_le_two, h 3 (by norm_num)⟩
  tfae_finish

private theorem exactTables_nodup : exactTables.Nodup := by
  have h : (exactTables.map fun g => (List.finRange 16).map fun k : Fin 16 =>
      g (k.val.testBit 0) (k.val.testBit 1) (k.val.testBit 2) (k.val.testBit 3)).Nodup := by
    decide +kernel
  exact List.Nodup.of_map _ h

/-- **The count.** Exactly 24 of the `2^16` binary rules on `ℤ²` with window `{0, 1}²` satisfy the
scale law at 2 and at 3. -/
theorem ncard_squareRule_scaleLaw :
    {F | ∃ g, F = squareRule g ∧ ScaleLaw F 2 ∧ ScaleLaw F 3}.ncard = 24 := by
  classical
  have h : {F | ∃ g, F = squareRule g ∧ ScaleLaw F 2 ∧ ScaleLaw F 3} =
      squareRule '' (exactTables.toFinset : Set SquareTable) := by
    ext F
    constructor
    · rintro ⟨g, rfl, hg⟩
      exact ⟨g, List.mem_toFinset.2 (((squareRule_tfae g).out 1 3).1 hg), rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, rfl, ((squareRule_tfae g).out 3 1).1 (List.mem_toFinset.1 hg)⟩
  rw [h, Set.ncard_image_of_injective _ squareRule_injective, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup exactTables_nodup]
  rfl

end D5.S1.Dynamics.Symbolic.BlockInflation.SquareRules
