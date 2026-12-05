/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64ExactPurityRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least rational preparation rank of a two-sheet output is determined by its purity exactly at retentions zero and plus or minus one. -/

import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability
import D5.S3.QuadraticForms.LegendreThreeSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Least rational preparation rank at one output purity

`leastPreparationRank r k N` is the least rank of a rational density matrix whose
`k+1`-st iterate under `step r` is `N`. A reachable two-sheet output has least rank one
or two, decided by a three-square condition on its pulled-back sheet coordinates.
`purity_determines_least_rank_iff` shows that the output purity determines this rank
exactly when `r` is `0`, `1` or `-1`.
-/

open D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64RationalPureReachability

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank

/-- The ranks of the rational positive semidefinite trace-one inputs whose
`k+1`-st iterate under `step r` is the target `N`. -/
def preparationRanks (r : ℚ) (k : ℕ) (N : State) : Set ℕ :=
  {j | ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ M.rank = j ∧ (step r)^[k+1] M = N}

/-- The least rational preparation rank of `N`. It is `0` exactly when `N` is unreachable
(`leastPreparationRank_eq_zero_iff`). -/
noncomputable def leastPreparationRank (r : ℚ) (k : ℕ) (N : State) : ℕ :=
  sInf (preparationRanks r k N)

/-- Three rational squares complete the two pulled-back sheet coordinates to one. -/
private def Pure (x z : ℚ) : Prop := ∃ a b c : ℚ, x^2 + z^2 + a^2 + b^2 + c^2 = 1

/-- The Legendre obstruction class of a natural number. -/
private def exceptional (A : ℕ) : Prop := ∃ e v : ℕ, A = 4^e * (8*v+7)

private theorem sign_sq (n : ℕ) : ((-1:ℚ)^n)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem rank_pos {M : State} (h : M.trace = 1) : 1 ≤ M.rank := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  have hz : M = 0 := by
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    ext i j
    simpa [Matrix.mulVec_single] using congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
  rw [hz, Matrix.trace_zero] at h
  exact zero_ne_one h

private theorem least_iff {S : Set ℕ} {a : ℕ} (h : IsLeast S a) (j : ℕ) :
    IsLeast S j ↔ j = a :=
  ⟨fun hj => hj.unique h, fun e => e ▸ h⟩

private theorem pure_congr {x₁ z₁ x₂ z₂ : ℚ} (h : x₁^2 + z₁^2 = x₂^2 + z₂^2) :
    Pure x₁ z₁ ↔ Pure x₂ z₂ := by
  simp only [Pure, h]

/-- Purity of the full eight-by-eight output in its sheet coordinates. -/
private theorem purity_output (X Z : ℚ) :
    (output X Z * output X Z).trace = (1 + X^2 + Z^2) / 8 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    output, sheet, Fin.sum_univ_four]
  ring

private theorem one_mem_iff (r : ℚ) (k : ℕ) (X Z : ℚ) (hr : r ≠ 0) :
    1 ∈ preparationRanks r k (output X Z) ↔ Pure (X / r^(k+1)) Z := by
  have hm : r^(k+1) ≠ 0 := pow_ne_zero _ hr
  have signed (z : ℚ) : ((-1:ℚ)^(k+1) * z)^2 = z^2 := by rw [mul_pow, sign_sq, one_mul]
  rw [preparationRanks, Set.mem_ofPred_eq, rank_one_reachability]
  constructor
  · rintro ⟨x, z, h, he⟩
    have coords : (X, Z) = (r^(k+1) * x, (-1:ℚ)^(k+1) * z) := inject_output he
    obtain ⟨hx, hz⟩ := Prod.mk.inj coords
    simpa [Pure, hx, hz, hm, signed] using h
  · rintro ⟨a, b, c, h⟩
    refine ⟨X / r^(k+1), (-1:ℚ)^(k+1) * Z, ⟨a, b, c, by rwa [signed]⟩, ?_⟩
    rw [mul_div_cancel₀ _ hm, ← mul_assoc, ← sq, sign_sq, one_mul]

private theorem least_one (r : ℚ) (k : ℕ) (X Z : ℚ) (hr : r ≠ 0)
    (h : Pure (X / r^(k+1)) Z) : IsLeast (preparationRanks r k (output X Z)) 1 := by
  refine ⟨(one_mem_iff r k X Z hr).mpr h, ?_⟩
  rintro j ⟨M, _, ht, rfl, _⟩
  exact rank_pos ht

private theorem least_two (r : ℚ) (k : ℕ) (X Z : ℚ) (hr : r ≠ 0)
    (reach : (X / r^(k+1))^2 + Z^2 ≤ 1) (h : ¬ Pure (X / r^(k+1)) Z) :
    IsLeast (preparationRanks r k (output X Z)) 2 := by
  have reachable : ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step r)^[k+1] M = output X Z :=
    (two_sheet_reachability r k _).mpr ⟨X, Z, rfl, by simpa [hr] using reach⟩
  obtain ⟨M, hp, ht, h2, hM⟩ := (rank_at_most_two_suffices r k _).mp reachable
  have h1 : M.rank ≠ 1 := fun e => h ((one_mem_iff r k X Z hr).mp ⟨M, hp, ht, e, hM⟩)
  have h0 := rank_pos ht
  refine ⟨⟨M, hp, ht, by omega, hM⟩, ?_⟩
  rintro j ⟨M', hp', ht', rfl, hM'⟩
  have h0' := rank_pos ht'
  by_contra hlt
  have e : M'.rank = 1 := by omega
  exact h ((one_mem_iff r k X Z hr).mp ⟨M', hp', ht', e, hM'⟩)

/-- Every reachable target at nonzero retention is an output on the closed ellipse. -/
private theorem reachable_output {r : ℚ} {k : ℕ} {N : State} (hr : r ≠ 0)
    (h : ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step r)^[k+1] M = N) :
    ∃ X Z : ℚ, N = output X Z ∧ (X / r^(k+1))^2 + Z^2 ≤ 1 := by
  obtain ⟨X, Z, rfl, hd⟩ := (two_sheet_reachability r k N).mp h
  exact ⟨X, Z, rfl, by simpa [hr] using hd⟩

private theorem least_zero {k : ℕ} {N : State} (e : (preparationRanks 0 k N).Nonempty) :
    IsLeast (preparationRanks 0 k N) 1 := by
  obtain ⟨_, M, hp, ht, _, hM⟩ := e
  obtain ⟨X, Z, rfl, hd⟩ := (two_sheet_reachability 0 k N).mp ⟨M, hp, ht, hM⟩
  simp only [↓reduceIte] at hd
  obtain ⟨rfl, hz⟩ := hd
  refine ⟨(zero_retention_segment k _).mpr ⟨Z, hz, rfl⟩, ?_⟩
  rintro i ⟨M', _, ht', rfl, _⟩
  exact rank_pos ht'

/-- A target has a rational preparation exactly when it is the iterate of some
rational density input. -/
theorem preparationRanks_nonempty_iff (r : ℚ) (k : ℕ) (N : State) :
    (preparationRanks r k N).Nonempty ↔
      ∃ M : State, M.PosSemidef ∧ M.trace = 1 ∧ (step r)^[k+1] M = N :=
  ⟨fun ⟨_, M, hp, ht, _, hM⟩ => ⟨M, hp, ht, hM⟩, fun ⟨M, hp, ht, hM⟩ => ⟨_, M, hp, ht, rfl, hM⟩⟩

/-- `leastPreparationRank` is the least element of the preparation ranks whenever one exists. -/
theorem isLeast_preparationRanks_iff (r : ℚ) (k : ℕ) (N : State) (j : ℕ) :
    IsLeast (preparationRanks r k N) j ↔
      (preparationRanks r k N).Nonempty ∧ leastPreparationRank r k N = j := by
  constructor
  · intro h
    exact ⟨⟨j, h.1⟩, h.csInf_eq⟩
  · rintro ⟨ne, rfl⟩
    exact ⟨Nat.sInf_mem ne, fun _ hx => Nat.sInf_le hx⟩

/-- Every reachable target has least rational preparation rank one or two. -/
theorem leastPreparationRank_one_or_two (r : ℚ) (k : ℕ) (N : State)
    (e : (preparationRanks r k N).Nonempty) :
    leastPreparationRank r k N = 1 ∨ leastPreparationRank r k N = 2 := by
  by_cases r0 : r = 0
  · subst r0
    exact Or.inl ((isLeast_preparationRanks_iff 0 k N 1).mp (least_zero e)).2
  · obtain ⟨X, Z, rfl, hd⟩ :=
      reachable_output r0 ((preparationRanks_nonempty_iff r k N).mp e)
    by_cases h : Pure (X / r^(k+1)) Z
    · exact Or.inl ((isLeast_preparationRanks_iff _ _ _ _).mp (least_one r k X Z r0 h)).2
    · exact Or.inr ((isLeast_preparationRanks_iff _ _ _ _).mp (least_two r k X Z r0 hd h)).2

/-- The least rational preparation rank vanishes exactly on unreachable targets. -/
theorem leastPreparationRank_eq_zero_iff (r : ℚ) (k : ℕ) (N : State) :
    leastPreparationRank r k N = 0 ↔ preparationRanks r k N = ∅ := by
  constructor
  · intro h
    by_contra ne
    rcases leastPreparationRank_one_or_two r k N (Set.nonempty_iff_ne_empty.mpr ne) with e | e <;>
      omega
  · intro h
    rw [leastPreparationRank, h, Nat.sInf_empty]

/-- At nonzero retention an output has least rational preparation rank one exactly
when its pulled-back deficit is a sum of three rational squares. -/
theorem leastPreparationRank_eq_one_iff (r : ℚ) (k : ℕ) (X Z : ℚ) (hr : r ≠ 0) :
    leastPreparationRank r k (output X Z) = 1 ↔
      ∃ a b c : ℚ, (X / r^(k+1))^2 + Z^2 + a^2 + b^2 + c^2 = 1 := by
  constructor
  · intro h
    have ne : (preparationRanks r k (output X Z)).Nonempty := by
      by_contra ne
      rw [Set.not_nonempty_iff_eq_empty, ← leastPreparationRank_eq_zero_iff] at ne
      omega
    exact (one_mem_iff r k X Z hr).mp ((isLeast_preparationRanks_iff _ _ _ _).mpr ⟨ne, h⟩).1
  · intro h
    exact ((isLeast_preparationRanks_iff _ _ _ _).mp (least_one r k X Z hr h)).2

/-- At nonzero retention an output has least rational preparation rank two exactly
when it lies in the closed reachable ellipse and its pulled-back deficit is not a sum
of three rational squares. -/
theorem leastPreparationRank_eq_two_iff (r : ℚ) (k : ℕ) (X Z : ℚ) (hr : r ≠ 0) :
    leastPreparationRank r k (output X Z) = 2 ↔
      (X / r^(k+1))^2 + Z^2 ≤ 1 ∧
        ¬ ∃ a b c : ℚ, (X / r^(k+1))^2 + Z^2 + a^2 + b^2 + c^2 = 1 := by
  constructor
  · intro h
    have ne : (preparationRanks r k (output X Z)).Nonempty := by
      by_contra ne
      rw [Set.not_nonempty_iff_eq_empty, ← leastPreparationRank_eq_zero_iff] at ne
      omega
    obtain ⟨X', Z', he, hd⟩ := reachable_output hr ((preparationRanks_nonempty_iff r k _).mp ne)
    obtain ⟨hx, hz⟩ := Prod.mk.inj (inject_output he : (X, Z) = (X', Z'))
    subst hx hz
    refine ⟨hd, fun p => ?_⟩
    have := (leastPreparationRank_eq_one_iff r k X Z hr).mpr p
    omega
  · rintro ⟨hd, h⟩
    exact ((isLeast_preparationRanks_iff _ _ _ _).mp (least_two r k X Z hr hd h)).2

/-- Clearing a square denominator turns the deficit into a natural three-square target. -/
private theorem scaled (x z s : ℚ) (c : ℕ) (hs : s ≠ 0)
    (eqn : 1 - x^2 - z^2 = s^2 * (c:ℚ)) :
    Pure x z ↔ ¬ exceptional c := by
  rw [exceptional, ← D5.S3.QuadraticForms.LegendreThreeSquares.rational_ternary_iff]
  constructor
  · rintro ⟨a, b, d, h⟩
    refine ⟨a/s, b/s, d/s, ?_⟩
    field_simp
    linarith only [eqn, h]
  · rintro ⟨a, b, d, h⟩
    refine ⟨s*a, s*b, s*d, ?_⟩
    linear_combination s^2*h - eqn

/-- A multiplier congruent to one modulo eight preserves the obstruction class,
including every power of four. -/
private theorem unit_mul (A U : ℕ) (hu : U % 8 = 1) :
    exceptional (A*U) ↔ exceptional A := by
  have mod_mul (v : ℕ) : (v*U) % 8 = v % 8 := by
    simp [Nat.mul_mod, hu]
  constructor
  · rintro ⟨e, v, eq⟩
    have cp : Nat.Coprime 4 U := by
      change Nat.gcd 4 U = 1
      rw [Nat.gcd_rec]
      have h : U % 4 = 1 := by omega
      simp [h]
    obtain ⟨w, hw⟩ := (cp.pow_left e).dvd_of_dvd_mul_right (show 4^e ∣ A*U from ⟨_, eq⟩)
    rw [hw, Nat.mul_assoc] at eq
    have reduced : w*U = 8*v+7 := Nat.eq_of_mul_eq_mul_left (by positivity) eq
    have res := mod_mul w
    rw [reduced] at res
    exact ⟨e, w/8, by rw [hw]; congr 1; omega⟩
  · rintro ⟨e, v, rfl⟩
    have res := mod_mul (8*v+7)
    refine ⟨e, ((8*v+7)*U)/8, ?_⟩
    rw [Nat.mul_assoc]
    congr 1
    omega

private theorem not_exceptional_one : ¬ exceptional 1 := by
  rintro ⟨e, v, h⟩
  have positive : 0 < 4^e := by positivity
  nlinarith

private theorem exceptional_seven : exceptional 7 := ⟨0, 0, rfl⟩

/-- For every reduced ratio p/q below one, an explicit rational t in (0,1) puts the
horizontal point (t,0) and the vertical point (0,pt/q) in opposite three-square classes. -/
private theorem axis_parameter (p q : ℕ) (hp : 0 < p) (pq : p < q) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ (Pure t 0 ↔ ¬ Pure 0 (((p:ℚ)/q)*t)) := by
  classical
  let A := q^2 - p^2
  have ap : 0 < A := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left pq (by decide))
  have qa : (A:ℚ) = (q:ℚ)^2 - (p:ℚ)^2 := by
    dsimp [A]
    rw [Nat.cast_sub (Nat.pow_le_pow_left pq.le 2)]
    push_cast
    rfl
  let h : ℕ := if exceptional A then 1 else 7
  have hpos : 0 < h := by dsimp [h]; split <;> decide
  let L := 16*A^2*h
  let U := (L+1)^2 + 64*p^2*A*h
  let t : ℚ := ((L:ℚ)-1)/((L:ℚ)+1)
  have lp : 1 < L := by
    dsimp [L]
    have ah : 0 < A^2*h := by positivity
    nlinarith
  have lq : 1 < (L:ℚ) := by exact_mod_cast lp
  have ldn : (L:ℚ)+1 ≠ 0 := by positivity
  have aq : 0 < (A:ℚ) := by exact_mod_cast ap
  have qp : 0 < (q:ℚ) := by exact_mod_cast hp.trans pq
  have umod : U % 8 = 1 := by
    simp [U, L, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  refine ⟨t, div_pos (by linarith) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith), ?_⟩
  have horiz : Pure t 0 ↔ ¬ exceptional h := by
    apply scaled _ _ (8*(A:ℚ)/((L:ℚ)+1)) h (by positivity)
    dsimp [t, L]
    push_cast
    field_simp
    ring
  have vert : Pure 0 (((p:ℚ)/q)*t) ↔ ¬ exceptional A := by
    rw [← unit_mul A U umod]
    apply scaled _ _ (1/((q:ℚ)*((L:ℚ)+1))) (A*U) (by positivity)
    have Le : (L:ℚ) = 16*(A:ℚ)^2*(h:ℚ) := by dsimp [L]; push_cast; ring
    dsimp [t, U]
    push_cast
    field_simp
    rw [Le]
    linear_combination -(((16*(A:ℚ)^2*(h:ℚ)+1)^2)) * qa
  rw [horiz, vert]
  by_cases bad : exceptional A
  · simp [bad, h, not_exceptional_one]
  · simp [bad, h, exceptional_seven]

/-- A positive rational below one as a ratio of naturals. -/
private theorem ratio (μ : ℚ) (h0 : 0 < μ) (h1 : μ < 1) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ ((p:ℚ)/q) = μ := by
  have dn : (0:ℚ) < μ.den := by exact_mod_cast μ.den_pos
  have np : (0:ℚ) < μ.num := by
    have eq := μ.num_div_den
    have hd := (eq_div_iff dn.ne').mp eq.symm
    linarith only [hd, mul_pos h0 dn]
  have inat : (μ.num.toNat:ℤ) = μ.num := Int.toNat_of_nonneg (by exact_mod_cast np.le)
  have ratnum : (μ.num.toNat:ℚ) = μ.num := by exact_mod_cast inat
  have rep : (μ.num.toNat:ℚ)/μ.den = μ := by rw [ratnum, μ.num_div_den]
  refine ⟨μ.num.toNat, μ.den, ?_, ?_, rep⟩
  · exact_mod_cast (ratnum ▸ np : (0:ℚ) < μ.num.toNat)
  · have less := (div_lt_one dn).mp (rep ▸ h1)
    exact_mod_cast less

/-- Two strictly reachable axis outputs, one of each least rank, at every
nonzero retention whose effective square differs from one. -/
theorem opposite_axis_least_ranks (r : ℚ) (k : ℕ) (hr : r ≠ 0) (hm : (r^(k+1))^2 ≠ 1) :
    ∃ ρ : ℚ, 0 < ρ ∧ (ρ / r^(k+1))^2 < 1 ∧ ρ^2 < 1 ∧
      (output ρ 0 * output ρ 0).trace = (output 0 ρ * output 0 ρ).trace ∧
      ((leastPreparationRank r k (output ρ 0) = 1 ∧ leastPreparationRank r k (output 0 ρ) = 2) ∨
        (leastPreparationRank r k (output ρ 0) = 2 ∧
          leastPreparationRank r k (output 0 ρ) = 1)) := by
  set m := r^(k+1) with hmdef
  have mn : m ≠ 0 := pow_ne_zero _ hr
  have m2 : 0 < m^2 := by positivity
  -- Choose the axis point whose two pulled-back deficits are opposite.
  obtain ⟨ρ, ρ0, hx, hz, opp⟩ : ∃ ρ : ℚ, 0 < ρ ∧ (ρ/m)^2 < 1 ∧ ρ^2 < 1 ∧
      (Pure (ρ/m) 0 ↔ ¬ Pure (0/m) ρ) := by
    rcases lt_or_gt_of_ne hm with small | large
    · have a0 : 0 < |m| := abs_pos.mpr mn
      have a1 : |m| < 1 := by
        have : |m|^2 < 1 := by rwa [sq_abs]
        nlinarith [abs_nonneg m]
      obtain ⟨p, q, hp, pq, hμ⟩ := ratio |m| a0 a1
      obtain ⟨t, t0, t1, ht⟩ := axis_parameter p q hp pq
      rw [hμ] at ht
      refine ⟨(abs m)*t, mul_pos a0 t0, ?_, ?_, ?_⟩
      · have e : (|m| * t/m)^2 = t^2 := by
          rw [div_pow, mul_pow, sq_abs]; field_simp
        rw [e]; nlinarith
      · have u0 : 0 < |m| * t := mul_pos a0 t0
        have u1 : |m| * t < 1 := by nlinarith
        nlinarith
      · have hh : Pure (|m| * t/m) 0 ↔ Pure t 0 := pure_congr (by
          rw [div_pow, mul_pow, sq_abs]; field_simp)
        rw [hh, zero_div, ht]
    · have a0 : 0 < |m|⁻¹ := inv_pos.mpr (abs_pos.mpr mn)
      have big : 1 < |m| := by
        have : 1 < |m|^2 := by rwa [sq_abs]
        nlinarith [abs_nonneg m]
      have a1 : |m|⁻¹ < 1 := inv_lt_one_of_one_lt₀ big
      obtain ⟨p, q, hp, pq, hμ⟩ := ratio |m|⁻¹ a0 a1
      obtain ⟨t, t0, t1, ht⟩ := axis_parameter p q hp pq
      rw [hμ] at ht
      refine ⟨t, t0, ?_, by nlinarith, ?_⟩
      · rw [div_pow, div_lt_one m2]
        nlinarith [sq_abs m, abs_nonneg m]
      · have hh : Pure (t/m) 0 ↔ Pure 0 (|m|⁻¹ * t) := pure_congr (by
          rw [div_pow, mul_pow, inv_pow, sq_abs]; field_simp; ring)
        have hv : Pure (0/m) t ↔ Pure t 0 := by
          rw [zero_div]; exact pure_congr (by ring)
        rw [hh, hv]
        constructor
        · intro a b; exact (ht.mp b) a
        · intro a
          by_contra c
          exact a (ht.mpr c)
  refine ⟨ρ, ρ0, hx, hz, by rw [purity_output, purity_output]; ring, ?_⟩
  have hreach : (ρ/m)^2 + 0^2 ≤ 1 := by nlinarith
  have vreach : (0/m)^2 + ρ^2 ≤ 1 := by rw [zero_div]; nlinarith
  have val {X Z : ℚ} {j : ℕ} (h : IsLeast (preparationRanks r k (output X Z)) j) :
      leastPreparationRank r k (output X Z) = j :=
    ((isLeast_preparationRanks_iff _ _ _ _).mp h).2
  by_cases H : Pure (ρ/m) 0
  · exact Or.inl ⟨val (least_one r k ρ 0 hr H), val (least_two r k 0 ρ hr vreach (opp.mp H))⟩
  · exact Or.inr ⟨val (least_two r k ρ 0 hr hreach H),
      val (least_one r k 0 ρ hr (Classical.not_not.mp (fun hn => H (opp.mpr hn))))⟩

/-- At every positive depth, equal purity forces equal least rational preparation rank
on all reachable targets exactly when the retention is zero, one or minus one. -/
theorem purity_determines_least_rank_iff (r : ℚ) (k : ℕ) :
    (∀ N₁ N₂ : State, (preparationRanks r k N₁).Nonempty → (preparationRanks r k N₂).Nonempty →
        (N₁ * N₁).trace = (N₂ * N₂).trace →
          leastPreparationRank r k N₁ = leastPreparationRank r k N₂) ↔
      r = 0 ∨ r = 1 ∨ r = -1 := by
  constructor
  · intro det
    by_contra hne
    push Not at hne
    obtain ⟨h0, h1, h2⟩ := hne
    have hm : (r^(k+1))^2 ≠ 1 := by
      intro e
      rw [← pow_mul, Nat.mul_comm, pow_mul] at e
      have hsq : r^2 = 1 := (pow_eq_one_iff_of_nonneg (sq_nonneg r) (Nat.succ_ne_zero k)).mp e
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h1 h
      · exact h2 h
    obtain ⟨ρ, _, hx, hz, hp, hl⟩ := opposite_axis_least_ranks r k h0 hm
    have reach (X Z : ℚ) (hd : (X / r^(k+1))^2 + Z^2 ≤ 1) :
        (preparationRanks r k (output X Z)).Nonempty :=
      (preparationRanks_nonempty_iff r k _).mpr
        ((two_sheet_reachability r k _).mpr ⟨X, Z, rfl, by simpa [h0] using hd⟩)
    have d := det _ _ (reach ρ 0 (by nlinarith)) (reach 0 ρ (by rw [zero_div]; nlinarith)) hp
    rcases hl with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  · intro hr N₁ N₂ e₁ e₂ hp
    rcases hr with rfl | hr
    · -- Zero retention: every reachable output has a rank-one preparation.
      rw [((isLeast_preparationRanks_iff _ _ _ _).mp (least_zero e₁)).2,
        ((isLeast_preparationRanks_iff _ _ _ _).mp (least_zero e₂)).2]
    · -- Unit retention: the pulled-back deficit is a function of the purity.
      have r0 : r ≠ 0 := by rcases hr with rfl | rfl <;> norm_num
      have m2 : (r^(k+1))^2 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        rcases hr with rfl | rfl <;> norm_num
      have pull (X Z : ℚ) : (X / r^(k+1))^2 + Z^2 = X^2 + Z^2 := by
        rw [div_pow, m2, div_one]
      obtain ⟨X₁, Z₁, rfl, d₁⟩ := reachable_output r0 ((preparationRanks_nonempty_iff r k _).mp e₁)
      obtain ⟨X₂, Z₂, rfl, d₂⟩ := reachable_output r0 ((preparationRanks_nonempty_iff r k _).mp e₂)
      rw [purity_output, purity_output] at hp
      have hsum : X₁^2 + Z₁^2 = X₂^2 + Z₂^2 := by linarith only [hp]
      have same : Pure (X₁ / r^(k+1)) Z₁ ↔ Pure (X₂ / r^(k+1)) Z₂ := by
        rw [pure_congr (pull X₁ Z₁), pure_congr (pull X₂ Z₂), pure_congr hsum]
      have val {X Z : ℚ} {j : ℕ} (h : IsLeast (preparationRanks r k (output X Z)) j) :
          leastPreparationRank r k (output X Z) = j :=
        ((isLeast_preparationRanks_iff _ _ _ _).mp h).2
      by_cases h : Pure (X₁ / r^(k+1)) Z₁
      · rw [val (least_one r k X₁ Z₁ r0 h), val (least_one r k X₂ Z₂ r0 (same.mp h))]
      · rw [val (least_two r k X₁ Z₁ r0 d₁ h),
          val (least_two r k X₂ Z₂ r0 d₂ (fun h' => h (same.mpr h')))]

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64ExactPurityRank
