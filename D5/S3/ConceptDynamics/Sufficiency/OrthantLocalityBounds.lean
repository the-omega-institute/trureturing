/- GID: D5/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/OrthantLocalityBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hole minimax brackets the orthant locality radius by sign-matrix games. -/

/-
admission_basis: escape-witness.
escape_witness: pairBound_le_localityRadius, localityRadius_even_bounds and localityRadius_two
  are themselves the witnesses: corner holes, the reflection of sign rows and the central
  observers compute distance identities not available from the hole criterion by binding.
delta_isGreatest: proof_shape: bind-only (definition of the game unfolded; finite suprema and
  infima are attained by Mathlib); consumer: OrthantLocalityValues.le_delta_iff, delta_le_iff.
eps_isGreatest: proof_shape: bind-only (definition of the game unfolded; finite suprema and
  infima are attained by Mathlib); consumer: OrthantLocalityValues.le_eps_iff, eps_le_iff.
pairBound_le_localityRadius: proof_shape: content; consumer: OrthantLocalityValues
  (localityRadius_eq_pairBound_iff, localityRadius_sub_pairBound).
localityRadius_even_bounds: proof_shape: content; consumer: OrthantLocalityValues.
localityRadius_two: proof_shape: content; consumer: OrthantLocalityValues
  (localityRadius_even_values at n = 2).
Every private helper lies on the live path of one of these theorems.
Direct dependencies: OrthantLocality.holeRadius_iff_localityRadius_le of this delivery and
  pinned Mathlib.
-/

module

public import D5.S3.ConceptDynamics.Sufficiency.OrthantLocality
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Write a cell of block `0` as `p` and put `s = 2p - (n-1)`. A hole at a corner of the
neighbour block `e_i`, with coordinate `2n-1` on axis `i` and `0` or `n-1` elsewhere, gives
`2 dist(p, h) = (d+2)(n-1) + 2 + (A s)_i` for a sign row `A_i` with `A_ii = -1`, and for even `n`
the vectors `s` range over the odd integer vectors with `|s_k| ≤ n-1`. This turns the hole
condition into the sign games `δ_n(d)` and `ε(d)`.

`pairBound_le_localityRadius` gives `r(n,d) ≥ ⌈(d+2)(n-1)/2⌉ + 1` with equality for odd `n`.
`localityRadius_even_bounds` brackets `r(n,d)` for even `n` between `L + δ_n(d)/2` and
`L + max(δ_2(d), d-2n)/2`, where `L = (d+2)(n-1)/2 + 1`. `localityRadius_two` gives the exact
value `2 r(2,d) = d + 4 + ε(d)`. `delta_isGreatest` and `eps_isGreatest` state the two games as
largest thresholds. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds

open D5.S3.ConceptDynamics.Sufficiency.OrthantLocality

variable {n d : ℕ}

/-- The pair bound `P(n,d) = ⌈(d+2)(n-1)/2⌉ + 1`. -/
def pairBound (n d : ℕ) : ℕ := ((d + 2) * (n - 1) + 1) / 2 + 1

/-- The box `Ω_n` of integer vectors with odd entries and `|s_k| ≤ n - 1`. -/
def oddBox (n d : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => (Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1)).filter Odd

/-- `max_i (A s)_i` for a sign matrix `A ∈ {±1}^{d×d}`. -/
noncomputable def rowMax (A : Fin d → Fin d → ℤˣ) (s : Fin d → ℤ) : ℤ :=
  ⨆ i, ∑ k, (A i k : ℤ) * s k

/-- The sign game `δ_n(d) = max_A min_{s ∈ Ω_n} max_i (A s)_i`, over all sign matrices
`A ∈ {±1}^{d×d}`. It is meaningful for `n ≥ 2` and `d ≥ 1`; for `n ≤ 1` and `d ≥ 1` the box `Ω_n`
is empty, and the value is `0` by the convention for an empty infimum. -/
noncomputable def delta (n d : ℕ) : ℤ :=
  ⨆ A : Fin d → Fin d → ℤˣ, ⨅ s : oddBox n d, rowMax A s

/-- The punctured sign game `ε(d) = max_{A,σ} min_{s ∈ {±1}^d} max(max_i (A s)_i, ⟨σ,s⟩ - 4)`,
over all sign matrices `A ∈ {±1}^{d×d}` and sign vectors `σ ∈ {±1}^d`. It is meaningful for
`d ≥ 1`. -/
noncomputable def eps (d : ℕ) : ℤ :=
  ⨆ A : Fin d → Fin d → ℤˣ, ⨆ σ : Fin d → ℤˣ, ⨅ s : oddBox 2 d,
    max (rowMax A s) (∑ k, (σ k : ℤ) * (s : Fin d → ℤ) k - 4)

section MinMax

variable {ι : Type*} [Finite ι] [Nonempty ι]

private theorem le_iSup_fin (f : ι → ℤ) (k : ℤ) : k ≤ ⨆ i, f i ↔ ∃ i, k ≤ f i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := f)
    exact ⟨i, hi ▸ h⟩
  · rintro ⟨i, hi⟩
    exact hi.trans (le_ciSup (Set.finite_range f).bddAbove i)

private theorem iSup_le_fin (f : ι → ℤ) (k : ℤ) : (⨆ i, f i) ≤ k ↔ ∀ i, f i ≤ k :=
  ciSup_le_iff (Set.finite_range f).bddAbove

private theorem le_iInf_fin (f : ι → ℤ) (k : ℤ) : k ≤ ⨅ i, f i ↔ ∀ i, k ≤ f i :=
  le_ciInf_iff (Set.finite_range f).bddBelow

private theorem iInf_le_fin (f : ι → ℤ) (k : ℤ) : (⨅ i, f i) ≤ k ↔ ∃ i, f i ≤ k := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := f)
    exact ⟨i, hi ▸ h⟩
  · rintro ⟨i, hi⟩
    exact (ciInf_le (Set.finite_range f).bddBelow i).trans hi

end MinMax

private theorem mem_oddBox {s : Fin d → ℤ} :
    s ∈ oddBox n d ↔ ∀ k, Odd (s k) ∧ |s k| ≤ (n : ℤ) - 1 := by
  simp only [oddBox, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc]
  refine forall_congr' fun k => ?_
  rw [abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, by linarith, h2⟩
  · rintro ⟨h3, h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h3⟩

/-- `Ω_2 = {±1}^d`. -/
private theorem mem_oddBox_two {s : Fin d → ℤ} : s ∈ oddBox 2 d ↔ ∀ k, s k = 1 ∨ s k = -1 := by
  rw [mem_oddBox]
  refine forall_congr' fun k => ?_
  constructor
  · rintro ⟨hodd, hab⟩
    rw [Int.odd_iff] at hodd
    rw [abs_le] at hab
    push_cast at hab
    omega
  · rintro (h | h) <;> rw [h] <;> refine ⟨by decide, by norm_num⟩

private theorem one_mem_oddBox (hn : 2 ≤ n) : (fun _ => (1 : ℤ)) ∈ oddBox n d := by
  rw [mem_oddBox]
  intro k
  refine ⟨by decide, ?_⟩
  have : (2 : ℤ) ≤ n := by exact_mod_cast hn
  rw [abs_one]; linarith

/-- `δ_n(d) ≥ k` exactly when some sign matrix forces `max_i (A s)_i ≥ k` on all of `Ω_n`. -/
private theorem le_delta_iff (hn : 2 ≤ n) (hd : 0 < d) (k : ℤ) :
    k ≤ delta n d ↔
      ∃ A : Fin d → Fin d → ℤˣ, ∀ s ∈ oddBox n d, ∃ i, k ≤ ∑ j, (A i j : ℤ) * s j := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (oddBox n d) := ⟨⟨_, one_mem_oddBox hn⟩⟩
  unfold delta rowMax
  rw [le_iSup_fin]
  simp only [le_iInf_fin, le_iSup_fin, Subtype.forall]

/-- `δ_n(d) ≤ k` exactly when every sign matrix has some `s ∈ Ω_n` with `max_i (A s)_i ≤ k`. -/
private theorem delta_le_iff (hn : 2 ≤ n) (hd : 0 < d) (k : ℤ) :
    delta n d ≤ k ↔
      ∀ A : Fin d → Fin d → ℤˣ, ∃ s ∈ oddBox n d, ∀ i, ∑ j, (A i j : ℤ) * s j ≤ k := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (oddBox n d) := ⟨⟨_, one_mem_oddBox hn⟩⟩
  unfold delta rowMax
  rw [iSup_le_fin]
  simp only [iInf_le_fin, iSup_le_fin, Subtype.exists, exists_prop]

private theorem le_eps_iff (hd : 0 < d) (k : ℤ) :
    k ≤ eps d ↔ ∃ (A : Fin d → Fin d → ℤˣ) (σ : Fin d → ℤˣ), ∀ s ∈ oddBox 2 d,
      (∃ i, k ≤ ∑ j, (A i j : ℤ) * s j) ∨ k ≤ ∑ j, (σ j : ℤ) * s j - 4 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (oddBox 2 d) := ⟨⟨_, one_mem_oddBox le_rfl⟩⟩
  unfold eps rowMax
  simp only [le_iSup_fin, le_iInf_fin, le_max_iff, Subtype.forall]

private theorem eps_le_iff (hd : 0 < d) (k : ℤ) :
    eps d ≤ k ↔ ∀ (A : Fin d → Fin d → ℤˣ) (σ : Fin d → ℤˣ), ∃ s ∈ oddBox 2 d,
      (∀ i, ∑ j, (A i j : ℤ) * s j ≤ k) ∧ ∑ j, (σ j : ℤ) * s j - 4 ≤ k := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (oddBox 2 d) := ⟨⟨_, one_mem_oddBox le_rfl⟩⟩
  unfold eps rowMax
  simp only [iSup_le_fin, iInf_le_fin, max_le_iff, Subtype.exists, exists_prop]

/-- **Max-min value of the sign game.** For `n ≥ 2` and `d ≥ 1`, `δ_n(d)` is the largest `k`
for which some sign matrix `A ∈ {±1}^{d×d}` gives every odd integer vector `s` with
`|s_j| ≤ n - 1` a row `i` with `k ≤ (A s)_i`. -/
theorem delta_isGreatest (hn : 2 ≤ n) (hd : 0 < d) :
    IsGreatest {k : ℤ | ∃ A : Fin d → Fin d → ℤˣ, ∀ s : Fin d → ℤ,
      (∀ j, Odd (s j) ∧ |s j| ≤ (n : ℤ) - 1) → ∃ i, k ≤ ∑ j, (A i j : ℤ) * s j} (delta n d) := by
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨A, hA⟩ := (le_delta_iff hn hd (delta n d)).mp le_rfl
    exact ⟨A, fun s hs => hA s (mem_oddBox.mpr hs)⟩
  · obtain ⟨A, hA⟩ := hk
    exact (le_delta_iff hn hd k).mpr ⟨A, fun s hs => hA s (mem_oddBox.mp hs)⟩

/-- **Max-min value of the punctured sign game.** For `d ≥ 1`, `ε(d)` is the largest `k` for
which some sign matrix `A` and sign vector `σ` give every `s ∈ {±1}^d` either a row `i` with
`k ≤ (A s)_i` or `k ≤ ⟨σ, s⟩ - 4`. -/
theorem eps_isGreatest (hd : 0 < d) :
    IsGreatest {k : ℤ | ∃ (A : Fin d → Fin d → ℤˣ) (σ : Fin d → ℤˣ), ∀ s : Fin d → ℤ,
      (∀ j, s j = 1 ∨ s j = -1) →
        (∃ i, k ≤ ∑ j, (A i j : ℤ) * s j) ∨ k ≤ ∑ j, (σ j : ℤ) * s j - 4} (eps d) := by
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨A, σ, hA⟩ := (le_eps_iff hd (eps d)).mp le_rfl
    exact ⟨A, σ, fun s hs => hA s (mem_oddBox_two.mpr hs)⟩
  · obtain ⟨A, σ, hA⟩ := hk
    exact (le_eps_iff hd k).mpr ⟨A, σ, fun s hs => hA s (mem_oddBox_two.mp hs)⟩

/-! ## Corner holes -/

private theorem units_cases (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private theorem units_ne : (-1 : ℤˣ) ≠ 1 := by decide

private theorem blockOf_unit {q : Cell n d} {i : Fin d} (h : blockOf q = unitLabel i) (k : Fin d) :
    n ≤ (q k).val ↔ k = i := by
  have := congrFun h k
  simp only [blockOf, unitLabel] at this
  exact decide_eq_decide.mp this

/-- The corner hole of row `i`: `2n-1` on the axis `i`, and `0` or `n-1` elsewhere by the sign
of `A i k`. -/
private def cornerHole (hn : 0 < n) (A : Fin d → Fin d → ℤˣ) (i : Fin d) : Cell n d :=
  fun k => if k = i then ⟨2 * n - 1, by omega⟩ else if A i k = 1 then ⟨0, by omega⟩
    else ⟨n - 1, by omega⟩

/-- The target hole of a sign vector: `0` or `n-1` by the sign of `σ k`. -/
private def targetHole (hn : 0 < n) (σ : Fin d → ℤˣ) : Cell n d :=
  fun k => if σ k = 1 then ⟨0, by omega⟩ else ⟨n - 1, by omega⟩

private theorem cornerHole_block (hn : 0 < n) (A : Fin d → Fin d → ℤˣ) (i : Fin d) :
    blockOf (cornerHole hn A i) = unitLabel i := by
  funext k
  simp only [blockOf, cornerHole, unitLabel]
  by_cases hk : k = i
  · subst hk; simp; omega
  · simp only [hk, ↓reduceIte, decide_false]
    split <;> simp <;> omega

private theorem targetHole_block (hn : 0 < n) (σ : Fin d → ℤˣ) (k : Fin d) :
    (targetHole hn σ k).val < n := by
  simp only [targetHole]
  split <;> simp <;> omega

private theorem corner_coord (hn : 0 < n) (A : Fin d → Fin d → ℤˣ) (i k : Fin d) (a : ℕ)
    (ha : a < n) :
    2 * (Nat.dist a (cornerHole hn A i k).val : ℤ) =
      ((n : ℤ) - 1) + (if k = i then 2 * ((n : ℤ) - 1) + 2 else 0) +
        (if k = i then -1 else (A i k : ℤ)) * (2 * (a : ℤ) - ((n : ℤ) - 1)) := by
  unfold cornerHole
  rcases Int.units_eq_one_or (A i k) with h | h <;> by_cases hk : k = i <;>
    simp only [hk, h, units_ne, ↓reduceIte, Fin.val_mk, Units.val_one,
      Units.val_neg, Nat.dist] <;> omega

private theorem target_coord (hn : 0 < n) (σ : Fin d → ℤˣ) (k : Fin d) (a : ℕ) (ha : a < n) :
    2 * (Nat.dist a (targetHole hn σ k).val : ℤ) =
      ((n : ℤ) - 1) + (σ k : ℤ) * (2 * (a : ℤ) - ((n : ℤ) - 1)) := by
  unfold targetHole
  rcases Int.units_eq_one_or (σ k) with h | h <;>
    simp only [h, units_ne, ↓reduceIte, Fin.val_mk, Units.val_one,
      Units.val_neg, Nat.dist] <;> omega

private theorem two_dist (p q : Cell n d) :
    2 * (dist p q : ℤ) = ∑ k, 2 * (Nat.dist (p k).val (q k).val : ℤ) := by
  unfold OrthantLocality.dist; push_cast; rw [Finset.mul_sum]

/-- Exact distance to a corner hole: `2 D_i(p) = (d+2)(n-1) + 2 + (A s)_i` with the diagonal of
`A` replaced by `-1`. -/
private theorem corner_dist (hn : 0 < n) (A : Fin d → Fin d → ℤˣ) (i : Fin d) (p : Cell n d)
    (hp : ∀ k, (p k).val < n) :
    2 * (dist p (cornerHole hn A i) : ℤ) = ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 +
      ∑ k, (if k = i then -1 else (A i k : ℤ)) * (2 * ((p k).val : ℤ) - ((n : ℤ) - 1)) := by
  rw [two_dist, Finset.sum_congr rfl fun k _ => corner_coord hn A i k _ (hp k),
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem target_dist (hn : 0 < n) (σ : Fin d → ℤˣ) (p : Cell n d)
    (hp : ∀ k, (p k).val < n) :
    2 * (dist p (targetHole hn σ) : ℤ) = (d : ℤ) * ((n : ℤ) - 1) +
      ∑ k, (σ k : ℤ) * (2 * ((p k).val : ℤ) - ((n : ℤ) - 1)) := by
  rw [two_dist, Finset.sum_congr rfl fun k _ => target_coord hn σ k _ (hp k),
    Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Theorem A -/

/-- Two holes on adjacent blocks force `r(n,d) ≥ ⌈(d+2)(n-1)/2⌉ + 1`. -/
private theorem pairBound_le (hn : 0 < n) (hd : 2 ≤ d) : pairBound n d ≤ localityRadius n d := by
  have hR := (holeRadius_iff_localityRadius_le (n := n) (d := d) _).mpr le_rfl
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let A : Fin d → Fin d → ℤˣ := fun i k => if i = i1 ∧ k ≠ i0 then -1 else 1
  obtain ⟨p, hp, -, hpd⟩ := hR (targetHole hn fun _ => 1) (cornerHole hn A)
    (targetHole_block hn _) (cornerHole_block hn A)
  have hp' := hp
  have e0 := corner_dist hn A i0 p hp'
  have e1 := corner_dist hn A i1 p hp'
  have hsum : (∑ k, (if k = i0 then -1 else (A i0 k : ℤ)) *
        (2 * ((p k).val : ℤ) - ((n : ℤ) - 1))) +
      ∑ k, (if k = i1 then -1 else (A i1 k : ℤ)) * (2 * ((p k).val : ℤ) - ((n : ℤ) - 1)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k = i0
    · subst hk0; simp [A, h01]
    · by_cases hk1 : k = i1
      · subst hk1; simp [A, hk0, h01]
      · simp [A, hk0, hk1, h01]
  have d0 : (dist p (cornerHole hn A i0) : ℤ) ≤ localityRadius n d := by exact_mod_cast hpd i0
  have d1 : (dist p (cornerHole hn A i1) : ℤ) ≤ localityRadius n d := by exact_mod_cast hpd i1
  have hN : (((d + 2) * (n - 1) : ℕ) : ℤ) = ((d : ℤ) + 2) * ((n : ℤ) - 1) := by
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring
  unfold pairBound
  generalize ((d : ℤ) + 2) * ((n : ℤ) - 1) = X at e0 e1 hN
  generalize (d + 2) * (n - 1) = Pn at hN ⊢
  omega

/-- The central cell covers every hole tuple at radius `(d+2)m + 1` when `n = 2m + 1`. -/
private theorem odd_holeRadius (m : ℕ) : HoleRadius (2 * m + 1) d ((d + 2) * m + 1) := by
  intro h₀ hh hb₀ hb
  let c : Cell (2 * m + 1) d := fun _ => ⟨m, by omega⟩
  refine ⟨c, fun k => by show m < 2 * m + 1; omega, ?_, fun i => ?_⟩
  · have h0 := hb₀
    unfold OrthantLocality.dist
    calc _ ≤ ∑ _k : Fin d, m := Finset.sum_le_sum fun k _ => by
            have := h0 k; show Nat.dist m (h₀ k).val ≤ m; unfold Nat.dist; omega
      _ = d * m := by simp
      _ ≤ (d + 2) * m + 1 := by nlinarith
  · have hi := blockOf_unit (hb i)
    unfold OrthantLocality.dist
    calc _ ≤ ∑ k : Fin d, (m + if k = i then 2 * m + 1 else 0) :=
          Finset.sum_le_sum fun k _ => by
            have hlt := (hh i k).isLt
            by_cases hk : k = i
            · have h1 := (hi k).mpr hk
              rw [ite_eq_left hk]; show Nat.dist m (hh i k).val ≤ _; unfold Nat.dist; omega
            · have h1 : ¬ 2 * m + 1 ≤ (hh i k).val := fun h => hk ((hi k).mp h)
              rw [ite_eq_right hk]; show Nat.dist m (hh i k).val ≤ _; unfold Nat.dist; omega
      _ = (d + 2) * m + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Finset.mem_univ, ↓reduceIte]
          ring

private theorem odd_eq (hn : Odd n) (hd : 2 ≤ d) : localityRadius n d = pairBound n d := by
  obtain ⟨m, rfl⟩ := hn
  apply le_antisymm
  · have h := (holeRadius_iff_localityRadius_le _).mp (odd_holeRadius (d := d) m)
    have hP : pairBound (2 * m + 1) d = (d + 2) * m + 1 := by
      unfold pairBound
      have : (d + 2) * (2 * m + 1 - 1) + 1 = 2 * ((d + 2) * m) + 1 := by
        rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring
      rw [this]; omega
    omega
  · exact pairBound_le (by omega) hd

/-- **Pair bound.** For `n ≥ 1` and `d ≥ 2`, `r(n,d) ≥ ⌈(d+2)(n-1)/2⌉ + 1`, with equality
for every odd `n`. -/
theorem pairBound_le_localityRadius (hn : 0 < n) (hd : 2 ≤ d) :
    pairBound n d ≤ localityRadius n d ∧ (Odd n → localityRadius n d = pairBound n d) :=
  ⟨pairBound_le hn hd, fun ho => odd_eq ho hd⟩

/-! ## Corner holes for even width -/

/-- Corner holes from an optimal sign matrix: `(d+2)(n-1) + 2 + δ_n(d) ≤ 2 r(n,d)`. -/
private theorem delta_le (hn : Even n) (hn0 : 0 < n) (hd : 0 < d) :
    ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + delta n d ≤ 2 * (localityRadius n d : ℤ) := by
  have hn2 : 2 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  obtain ⟨A, hA⟩ := (le_delta_iff hn2 hd (delta n d)).mp le_rfl
  let A' : Fin d → Fin d → ℤˣ := fun i j => A i j * -A j j
  have hR := (holeRadius_iff_localityRadius_le (n := n) (d := d) _).mpr le_rfl
  obtain ⟨p, hp, -, hpd⟩ := hR (targetHole hn0 fun _ => 1) (cornerHole hn0 A')
    (targetHole_block hn0 _) (cornerHole_block hn0 A')
  have hp' := hp
  let t : Fin d → ℤ := fun j => -(A j j : ℤ) * (2 * ((p j).val : ℤ) - ((n : ℤ) - 1))
  have ht : t ∈ oddBox n d := by
    rw [mem_oddBox]
    intro j
    have := hp' j
    obtain ⟨m, hm⟩ := hn
    rcases units_cases (A j j) with h | h <;> simp only [t, h, Int.odd_iff, abs_le] <;>
      refine ⟨?_, ?_, ?_⟩ <;> omega
  obtain ⟨i, hi⟩ := hA t ht
  have key : ∑ j, (A i j : ℤ) * t j = ∑ j, (if j = i then -1 else (A' i j : ℤ)) *
      (2 * ((p j).val : ℤ) - ((n : ℤ) - 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte, t]; rcases units_cases (A j j) with h | h <;> rw [h] <;> ring
    · simp only [hj, ↓reduceIte, A', t, Units.val_mul, Units.val_neg]; ring
  have e := corner_dist hn0 A' i p hp'
  have h3 : (dist p (cornerHole hn0 A' i) : ℤ) ≤ localityRadius n d := by exact_mod_cast hpd i
  linarith

/-! ## Central cells -/

/-- The sign of a hole coordinate relative to the two central values `m - 1, m`. -/
private def holeSign (m : ℕ) (q : Cell n d) (k : Fin d) : ℤˣ := if (q k).val < m then 1 else -1

/-- The central cell of a sign vector: `m` where `s_k = 1` and `m - 1` where `s_k = -1`. -/
private def central (m : ℕ) (hm : n = 2 * m) (hm0 : 0 < m) (s : Fin d → ℤ) : Cell n d :=
  fun k => if s k = 1 then ⟨m, by omega⟩ else ⟨m - 1, by omega⟩

private theorem coord_bound (m a p : ℕ) (c : Prop) [Decidable c] (s : ℤ) (hm0 : 0 < m)
    (ha : a < 4 * m) (hb : 2 * m ≤ a ↔ c) (hs : (s = 1 ∧ p = m) ∨ (s = -1 ∧ p = m - 1)) :
    2 * (Nat.dist p a : ℤ) ≤ (2 * (m : ℤ) - 1) + (if c then 2 * (2 * (m : ℤ) - 1) + 2 else 0) +
      (if a < m then 1 else -1) * s := by
  by_cases hc : c <;> by_cases hlt : a < m <;>
    simp only [hc, hlt, ↓reduceIte, iff_false, iff_true, not_le] at hb ⊢ <;>
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Nat.dist] <;> omega

private theorem central_coord {m : ℕ} (hm : n = 2 * m) (hm0 : 0 < m) (s : Fin d → ℤ)
    (hs : s ∈ oddBox 2 d) (q : Cell n d) (k : Fin d) (c : Prop) [Decidable c]
    (hb : n ≤ (q k).val ↔ c) :
    2 * (Nat.dist (central m hm hm0 s k).val (q k).val : ℤ) ≤ ((n : ℤ) - 1) +
      (if c then 2 * ((n : ℤ) - 1) + 2 else 0) + (holeSign m q k : ℤ) * s k := by
  have hq := (q k).isLt
  have hsign : (holeSign m q k : ℤ) = if (q k).val < m then 1 else -1 := by
    unfold holeSign; by_cases h : (q k).val < m <;> simp [h]
  have hcast : ((n : ℕ) : ℤ) = 2 * (m : ℤ) := by rw [hm]; push_cast; ring
  rw [hsign, hcast]
  refine coord_bound m (q k).val _ c (s k) hm0 (by omega)
    (by rw [← hb]; exact ⟨fun h => by omega, fun h => by omega⟩) ?_
  rcases (mem_oddBox_two.mp hs) k with h | h
  · left; exact ⟨h, by simp [central, h]⟩
  · right; exact ⟨h, by simp [central, h]⟩

private theorem central_block {m : ℕ} (hm : n = 2 * m) (hm0 : 0 < m) (s : Fin d → ℤ) (k : Fin d) :
    (central m hm hm0 s k).val < n := by
  unfold central; split <;> simp <;> omega

/-- For central cells, the distance to a neighbour hole is bounded through the sign pattern of
the hole. -/
private theorem central_corner {m : ℕ} (hm : n = 2 * m) (hm0 : 0 < m) (s : Fin d → ℤ)
    (hs : s ∈ oddBox 2 d) (q : Cell n d) (i : Fin d) (hq : blockOf q = unitLabel i) :
    2 * (dist (central m hm hm0 s) q : ℤ) ≤ ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 +
      ∑ k, (holeSign m q k : ℤ) * s k := by
  rw [two_dist]
  calc _ ≤ ∑ k, (((n : ℤ) - 1) + (if k = i then 2 * ((n : ℤ) - 1) + 2 else 0) +
          (holeSign m q k : ℤ) * s k) :=
        Finset.sum_le_sum fun k _ => central_coord hm hm0 s hs q k (k = i) (blockOf_unit hq k)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem central_target {m : ℕ} (hm : n = 2 * m) (hm0 : 0 < m) (s : Fin d → ℤ)
    (hs : s ∈ oddBox 2 d) (q : Cell n d) (hq : ∀ k, (q k).val < n) :
    2 * (dist (central m hm hm0 s) q : ℤ) ≤ (d : ℤ) * ((n : ℤ) - 1) +
      ∑ k, (holeSign m q k : ℤ) * s k := by
  have hq' := hq
  rw [two_dist]
  calc _ ≤ ∑ k, (((n : ℤ) - 1) + (if False then 2 * ((n : ℤ) - 1) + 2 else 0) +
          (holeSign m q k : ℤ) * s k) :=
        Finset.sum_le_sum fun k _ => central_coord hm hm0 s hs q k False
          (by have := hq' k; simp only [iff_false, not_le]; exact this)
    _ = _ := by
        simp only [↓reduceIte, add_zero]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem sign_sum_le (σ : Fin d → ℤˣ) (s : Fin d → ℤ) (hs : s ∈ oddBox 2 d) :
    ∑ k, (σ k : ℤ) * s k ≤ d := by
  calc _ ≤ ∑ _k : Fin d, (1 : ℤ) := Finset.sum_le_sum fun k _ => by
          rcases units_cases (σ k) with h | h <;> rcases (mem_oddBox_two.mp hs) k with h' | h' <;>
            rw [h, h'] <;> norm_num
    _ = d := by simp

/-- Central cells: `2 r(n,d) ≤ (d+2)(n-1) + 2 + max(δ_2(d), d - 2n)`. -/
private theorem le_delta (hn : Even n) (hn0 : 0 < n) (hd : 0 < d) :
    2 * (localityRadius n d : ℤ) ≤
      ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + max (delta 2 d) ((d : ℤ) - 2 * n) := by
  obtain ⟨m, hm⟩ := hn
  have hm' : n = 2 * m := by omega
  have hm0 : 0 < m := by omega
  have hmax1 := le_max_left (delta 2 d) ((d : ℤ) - 2 * n)
  have hmax2 := le_max_right (delta 2 d) ((d : ℤ) - 2 * n)
  generalize max (delta 2 d) ((d : ℤ) - 2 * n) = M at hmax1 hmax2 ⊢
  have hdn : (0 : ℤ) ≤ (d : ℤ) * n := by positivity
  have hE : 0 ≤ ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + M := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + M :=
    ⟨_, Int.toNat_of_nonneg hE⟩
  have hR : HoleRadius n d (N / 2) := by
    intro h₀ hh hb₀ hb
    obtain ⟨s, hs, hsA⟩ := (delta_le_iff (n := 2) le_rfl hd (delta 2 d)).mp le_rfl
      (fun i => holeSign m (hh i))
    refine ⟨central m hm' hm0 s, central_block hm' hm0 s, ?_, fun i => ?_⟩
    · have h1 := central_target hm' hm0 s hs h₀ hb₀
      have h2 := sign_sum_le (holeSign m h₀) s hs
      have : 2 * (dist (central m hm' hm0 s) h₀ : ℤ) ≤ N := by linarith
      omega
    · have h1 := central_corner hm' hm0 s hs (hh i) i (hb i)
      have : 2 * (dist (central m hm' hm0 s) (hh i) : ℤ) ≤ N := by linarith [hsA i]
      omega
  have := (holeRadius_iff_localityRadius_le _).mp hR
  omega

/-- **Balancing bounds.** For even `n` and `d ≥ 1`, with `L = (d+2)(n-1)/2 + 1`,
`L + δ_n(d)/2 ≤ r(n,d) ≤ L + max(δ_2(d), d - 2n)/2`. Hence `r(n,d) = L + δ_n(d)/2` whenever
`d ≤ 2n + δ_2(d)` and `δ_n(d) = δ_2(d)`. -/
theorem localityRadius_even_bounds (hn : Even n) (hn0 : 0 < n) (hd : 0 < d) :
    ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + delta n d ≤ 2 * (localityRadius n d : ℤ) ∧
      2 * (localityRadius n d : ℤ) ≤
        ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + max (delta 2 d) ((d : ℤ) - 2 * n) ∧
      ((d : ℤ) ≤ 2 * n + delta 2 d → delta n d = delta 2 d →
        2 * (localityRadius n d : ℤ) = ((d : ℤ) + 2) * ((n : ℤ) - 1) + 2 + delta n d) := by
  refine ⟨delta_le hn hn0 hd, le_delta hn hn0 hd, fun h1 h2 => ?_⟩
  have hl := delta_le hn hn0 hd
  have hu := le_delta hn hn0 hd
  rw [max_eq_left (by linarith)] at hu
  rw [h2] at hl ⊢
  exact le_antisymm hu hl

/-! ## Width two -/

/-- **Width two.** For `n = 2` every cell of block `0` is central and every hole coordinate off
its own axis is extreme, so `2 r(2,d) = d + 4 + ε(d)` in every dimension `d ≥ 1`. -/
theorem localityRadius_two (hd : 0 < d) : 2 * (localityRadius 2 d : ℤ) = d + 4 + eps d := by
  apply le_antisymm
  · -- central cells
    have hE : 0 ≤ (d : ℤ) + 4 + eps d := by
      obtain ⟨s, hs, -, h2⟩ := (eps_le_iff hd (eps d)).mp le_rfl (fun _ _ => 1) (fun _ => -1)
      have h3 := sign_sum_le (fun _ => (1 : ℤˣ)) s hs
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, Finset.sum_neg_distrib] at h2 h3
      linarith
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = (d : ℤ) + 4 + eps d := ⟨_, Int.toNat_of_nonneg hE⟩
    have hR : HoleRadius 2 d (N / 2) := by
      intro h₀ hh hb₀ hb
      obtain ⟨s, hs, hsA, hsσ⟩ := (eps_le_iff hd (eps d)).mp le_rfl
        (fun i => holeSign 1 (hh i)) (holeSign 1 h₀)
      refine ⟨central 1 rfl one_pos s, central_block rfl one_pos s, ?_, fun i => ?_⟩
      · have h1 := central_target (n := 2) (m := 1) rfl one_pos s hs h₀ hb₀
        have : 2 * (dist (central 1 rfl one_pos s) h₀ : ℤ) ≤ N := by
          push_cast at h1; linarith
        omega
      · have h1 := central_corner (n := 2) (m := 1) rfl one_pos s hs (hh i) i (hb i)
        have : 2 * (dist (central 1 rfl one_pos s) (hh i) : ℤ) ≤ N := by
          push_cast at h1; linarith [hsA i]
        omega
    have := (holeRadius_iff_localityRadius_le _).mp hR
    omega
  · -- corner holes
    obtain ⟨A, σ, hA⟩ := (le_eps_iff hd (eps d)).mp le_rfl
    let A' : Fin d → Fin d → ℤˣ := fun i j => A i j * -A j j
    let σ' : Fin d → ℤˣ := fun j => σ j * -A j j
    have hR := (holeRadius_iff_localityRadius_le (n := 2) (d := d) _).mpr le_rfl
    obtain ⟨p, hp, hp0, hpd⟩ := hR (targetHole two_pos σ') (cornerHole two_pos A')
      (targetHole_block two_pos σ') (cornerHole_block two_pos A')
    have hp' := hp
    let t : Fin d → ℤ := fun j => -(A j j : ℤ) * (2 * ((p j).val : ℤ) - (((2 : ℕ) : ℤ) - 1))
    have ht : t ∈ oddBox 2 d := by
      rw [mem_oddBox_two]
      intro j
      have := hp' j
      rcases units_cases (A j j) with h | h <;> simp only [t, h] <;> omega
    rcases hA t ht with ⟨i, hi⟩ | hσ
    · have key : ∑ j, (A i j : ℤ) * t j = ∑ j, (if j = i then -1 else (A' i j : ℤ)) *
          (2 * ((p j).val : ℤ) - (((2 : ℕ) : ℤ) - 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj; simp only [↓reduceIte, t]
          rcases units_cases (A j j) with h | h <;> rw [h] <;> ring
        · simp only [hj, ↓reduceIte, A', t, Units.val_mul, Units.val_neg]; ring
      have e := corner_dist two_pos A' i p hp'
      have h3 : (dist p (cornerHole two_pos A' i) : ℤ) ≤ localityRadius 2 d := by
        exact_mod_cast hpd i
      push_cast at e key
      linarith
    · have key : ∑ j, (σ j : ℤ) * t j = ∑ j, (σ' j : ℤ) *
          (2 * ((p j).val : ℤ) - (((2 : ℕ) : ℤ) - 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [σ', t, Units.val_mul, Units.val_neg]; ring
      have e := target_dist two_pos σ' p hp'
      have h3 : (dist p (targetHole two_pos σ') : ℤ) ≤ localityRadius 2 d := by
        exact_mod_cast hp0
      push_cast at e key
      linarith

end D5.S3.ConceptDynamics.Sufficiency.OrthantLocalityBounds
