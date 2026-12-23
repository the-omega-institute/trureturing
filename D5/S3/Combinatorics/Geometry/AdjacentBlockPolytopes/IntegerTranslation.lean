/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A reduced-capacity residue test characterizes integer-dilate translation. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.RetainedEdges
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.ZMod.Basic

/-! Integer-dilate interior translation for positive rational adjacent block-sum bounds. -/

set_option autoImplicit false

open Set Filter
open scoped BigOperators Pointwise Topology

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {m a : ℕ}

def latticeCast (x : Fin (m * a) → ℤ) : Fin (m * a) → ℝ := fun i => x i

/-- Pointwise membership form of equality between the interior and translated lattice sets. -/
def IntegerTranslation (g : Shape m) (b : Fin m → ℝ) (c : ℕ)
    (z : Fin (m * a) → ℤ) : Prop :=
  ∀ n : ℕ, ∀ x : Fin (m * a) → ℤ,
    latticeCast x ∈ interior (((n + c : ℕ) : ℝ) • polytope g b a) ↔
      latticeCast (x - z) ∈ (n : ℝ) • polytope g b a

private theorem edgeSum_cast (x : Fin (m * a) → ℤ) (e : Fin m) :
    edgeSum (latticeCast x) e = ((edgeSum x e : ℤ) : ℝ) := by
  simp [edgeSum, latticeCast]

private theorem edgeSum_add {R : Type*} [AddCommMonoid R]
    (x y : Fin (m * a) → R) (e : Fin m) :
    edgeSum (x + y) e = edgeSum x e + edgeSum y e := by
  simp [edgeSum, Finset.sum_add_distrib]

private theorem edgeSum_one (g : Shape m) (e : Fin m) :
    edgeSum (1 : Fin (m * a) → ℤ) e = 2 * a := by
  change edgeSum (fun _ : Fin (m * a) => (1 : ℤ)) e = _
  simpa using edgeSum_const g a (1 : ℤ) e

private theorem eventually_lt_mul {r : ℝ} (hr : 0 < r) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B < (n : ℝ) * r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B / r)
  refine eventually_atTop.mpr ⟨N, fun n hn => (div_lt_iff₀ hr).mp ?_⟩
  exact hN.trans_le (by exact_mod_cast hn)

private theorem rounded_edge_point (g : Shape m) (ha : 0 < a)
    {b : Fin m → ℝ} (hb : ∀ e, g.Active e → 0 < b e) {e : Fin m}
    (he : Retained g b e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ,
      (n : ℝ) * b e - 1 ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) * b e →
      ∃ y : Fin (m * a) → ℤ, (∀ i, 0 < y i) ∧ edgeSum y e = k ∧
        ∀ f, g.Active f → f ≠ e → ((edgeSum y f : ℤ) : ℝ) < (n : ℝ) * b f := by
  classical
  obtain ⟨x, hx, hxe, hxf⟩ := (retained_iff_strict_edge_point g ha hb he.1).mp he
  let K : ℝ := 2 * (a : ℝ) + 2
  have hcoords : ∀ᶠ n : ℕ in atTop, ∀ i, K < (n : ℝ) * x i :=
    eventually_all.mpr fun i => eventually_lt_mul (hx i) K
  have hedges : ∀ᶠ n : ℕ in atTop, ∀ f, g.Active f → f ≠ e →
      (2 * a : ℝ) * K < (n : ℝ) * (b f - edgeSum x f) := by
    apply eventually_all.mpr
    intro f
    by_cases h : g.Active f ∧ f ≠ e
    · filter_upwards [eventually_lt_mul (sub_pos.mpr (hxf f h.1 h.2)) ((2 * a : ℝ) * K)]
        with n hn _ _
      exact hn
    · exact Eventually.of_forall fun _ hf hfe => (h ⟨hf, hfe⟩).elim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcoords.and hedges)
  have hcard (f : Fin m) : (edgeCoords a f).card = 2 * a := edgeCoords_card g a f
  have hne : (edgeCoords a e).Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j, hj⟩ := hne
  refine ⟨N, fun n hn k hk₀ hk₁ => ?_⟩
  obtain ⟨hnx, hnb⟩ := hN n hn
  let d : Fin (m * a) → ℤ := fun i => ⌊(n : ℝ) * x i⌋
  have hd₀ (i) : (n : ℝ) * x i - 1 < (d i : ℝ) := Int.sub_one_lt_floor _
  have hd₁ (i) : (d i : ℝ) ≤ (n : ℝ) * x i := Int.floor_le _
  unfold edgeSum at hxe
  have hds₀ : (n : ℝ) * b e - (2 * a : ℝ) ≤ ((edgeSum d e : ℤ) : ℝ) := by
    have hs := Finset.sum_le_sum (s := edgeCoords a e) (fun i _ => (hd₀ i).le)
    simpa [edgeSum, Finset.sum_sub_distrib, ← Finset.mul_sum, hxe, hcard] using hs
  have hds₁ : ((edgeSum d e : ℤ) : ℝ) ≤ (n : ℝ) * b e := by
    have hs := Finset.sum_le_sum (s := edgeCoords a e) (fun i _ => hd₁ i)
    simpa [edgeSum, ← Finset.mul_sum, hxe] using hs
  let Δ := k - edgeSum d e
  have hΔ₀ : (-1 : ℝ) ≤ (Δ : ℝ) := by dsimp [Δ]; push_cast; linarith
  have hΔ₁ : (Δ : ℝ) ≤ (2 * a : ℝ) := by dsimp [Δ]; push_cast; linarith
  let y : Fin (m * a) → ℤ := fun i => d i + if i = j then Δ else 0
  have hy₀ (i) : (n : ℝ) * x i - K ≤ (y i : ℝ) := by
    have hk : (2 : ℝ) ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) a]
    simp only [y, Int.cast_add, apply_ite, Int.cast_zero]
    split_ifs <;> linarith [hd₀ i]
  have hy₁ (i) : (y i : ℝ) ≤ (n : ℝ) * x i + K := by
    have hk : (0 : ℝ) ≤ K := by positivity
    simp only [y, Int.cast_add, apply_ite, Int.cast_zero]
    split_ifs <;> dsimp [K] at * <;> linarith [hd₁ i]
  refine ⟨y, fun i => Int.cast_pos.mp ((sub_pos.mpr (hnx i)).trans_le (hy₀ i)), ?_, ?_⟩
  · simp [edgeSum, y, Finset.sum_add_distrib, Finset.sum_ite_eq', hj, Δ]
  · intro f hf hfe
    have hs := Finset.sum_le_sum (s := edgeCoords a f) (fun i _ => hy₁ i)
    have hsy : ((edgeSum y f : ℤ) : ℝ) ≤ (n : ℝ) * edgeSum x f + (2 * a : ℝ) * K := by
      simpa [edgeSum, Finset.sum_add_distrib, ← Finset.mul_sum, hcard, nsmul_eq_mul] using hs
    linarith [hnb f hf hfe]

private theorem eventual_edge_maxima (g : Shape m) (ha : 0 < a)
    {b : Fin m → ℝ} (hb : ∀ e, g.Active e → 0 < b e) {e : Fin m}
    (he : Retained g b e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∃ y : Fin (m * a) → ℤ, latticeCast y ∈ (n : ℝ) • polytope g b a ∧
        edgeSum y e = ⌊(n : ℝ) * b e⌋) ∧
      (∃ y : Fin (m * a) → ℤ, latticeCast y ∈ interior ((n : ℝ) • polytope g b a) ∧
        edgeSum y e = ⌈(n : ℝ) * b e⌉ - 1) := by
  obtain ⟨N, hN⟩ := rounded_edge_point g ha hb he
  refine ⟨max N 1, fun n hn => ?_⟩
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let t : ℝ := (n : ℝ) * b e
  have hfloor := Int.floor_le t
  have hceil : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by rw [← Int.lt_ceil]; omega
  obtain ⟨x, hx, hxe, hxf⟩ := hN n hNn ⌊t⌋ (Int.sub_one_lt_floor t).le hfloor
  obtain ⟨y, hy, hye, hyf⟩ :=
    hN n hNn (⌈t⌉ - 1) (by push_cast; linarith [Int.le_ceil t]) hceil.le
  refine ⟨⟨x, (mem_scaled_iff g hb hnR.le _).mpr ⟨fun i => by
    exact Int.cast_nonneg (hx i).le, ?_⟩, hxe⟩, ⟨y,
    (mem_interior_scaled_iff g ha hb hnR _).mpr ⟨fun i => by
      exact Int.cast_pos.mpr (hy i), ?_⟩, hye⟩⟩
  · intro f hf
    rw [edgeSum_cast]
    by_cases h : f = e
    · simpa only [h, hxe] using hfloor
    · exact (hxf f hf.1 h).le
  · intro f hf
    rw [edgeSum_cast]
    by_cases h : f = e
    · simpa only [h, hye] using hceil
    · exact hyf f hf.1 h

private theorem all_ones_interior (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {t : ℝ} (ht : 0 < t) :
    (∃ x : Fin (m * a) → ℤ, latticeCast x ∈ interior (t • polytope g b a)) ↔
      ∀ e, Retained g b e → (2 * a : ℝ) < t * b e := by
  constructor
  · rintro ⟨x, hx⟩ e he
    obtain ⟨hx₀, hx₁⟩ := (mem_interior_scaled_iff g ha hb ht _).mp hx
    have hi (i) : (1 : ℝ) ≤ latticeCast x i := by
      have hpos : (0 : ℤ) < x i := Int.cast_pos.mp (hx₀ i)
      change (1 : ℝ) ≤ (x i : ℝ)
      exact_mod_cast (show (1 : ℤ) ≤ x i by omega)
    have hs := Finset.sum_le_sum (s := edgeCoords a e) (fun i _ => hi i)
    have hc : edgeSum (fun _ : Fin (m * a) => (1 : ℝ)) e = (2 * a : ℝ) := by
      rw [edgeSum_const g, nsmul_eq_mul]
      push_cast
      ring
    rw [← hc]
    exact hs.trans_lt (hx₁ e he)
  · intro h
    refine ⟨1, (mem_interior_scaled_iff g ha hb ht _).mpr ⟨by simp [latticeCast], ?_⟩⟩
    intro e he
    rw [edgeSum_cast, edgeSum_one g]
    push_cast
    exact h e he

private theorem translation_center (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {c : ℕ} (hc : 0 < c)
    {z : Fin (m * a) → ℤ} (h : IntegerTranslation g b c z) : z = 1 := by
  have hzero : (0 : Fin (m * a) → ℝ) ∈ polytope g b a :=
    ⟨fun _ => le_rfl, fun e he => by simpa [edgeSum] using (hb e he).le⟩
  have hq : (0 : ℝ) < c := by exact_mod_cast hc
  have h0 (x : Fin (m * a) → ℤ) :
      latticeCast x ∈ interior ((c : ℝ) • polytope g b a) ↔ x = z := by
    have h0 := h 0 x
    rw [Nat.zero_add, Nat.cast_zero, Set.zero_smul_set ⟨0, hzero⟩] at h0
    change _ ↔ latticeCast (x - z) ∈ ({0} : Set (Fin (m * a) → ℝ)) at h0
    rw [Set.mem_singleton_iff] at h0
    exact h0.trans ((AlternatingAdjacentSumGorenstein.coe_eq_zero (x - z)).trans sub_eq_zero)
  have hmin := (all_ones_interior g ha hb hq).mp ⟨z, (h0 z).mpr rfl⟩
  symm
  apply (h0 1).mp
  refine (mem_interior_scaled_iff g ha hb hq _).mpr ⟨by simp [latticeCast], ?_⟩
  intro e he
  rw [edgeSum_cast, edgeSum_one g]
  push_cast
  exact hmin e he

private theorem edge_maxima_shift (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {c : ℕ} (hc : 0 < c)
    (h : IntegerTranslation (a := a) g b c 1) {e : Fin m} (he : Retained g b e) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ⌈((n + c : ℕ) : ℝ) * b e⌉ - 1 = ⌊(n : ℝ) * b e⌋ + 2 * a := by
  obtain ⟨N, hN⟩ := eventual_edge_maxima g ha hb he
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨x, hx, hxe⟩ := (hN n hn).1
  obtain ⟨y, hy, hye⟩ := (hN (n + c) (by omega)).2
  have ht : (0 : ℝ) < (n + c : ℕ) := by exact_mod_cast (show 0 < n + c by omega)
  have hx' : latticeCast (x + 1) ∈ interior (((n + c : ℕ) : ℝ) • polytope g b a) :=
    (h n (x + 1)).mpr (by simpa using hx)
  have hsx := ((mem_interior_scaled_iff g ha hb ht _).mp hx').2 e he
  rw [edgeSum_cast, edgeSum_add, hxe, edgeSum_one g, ← Int.lt_ceil] at hsx
  have hy' := ((mem_scaled_iff g hb (Nat.cast_nonneg n) _).mp ((h n y).mp hy)).2 e he
  rw [edgeSum_cast, ← Int.le_floor] at hy'
  have hs := edgeSum_add (y - 1) (1 : Fin (m * a) → ℤ) e
  rw [sub_add_cancel, hye, edgeSum_one g] at hs
  omega

private theorem occurs_residue {u v : ℕ} (hcop : u.Coprime v) (hv : 0 < v)
    (N r : ℕ) (hr : r < v) : ∃ n : ℕ, N ≤ n ∧ n * u % v = r := by
  have : NeZero v := ⟨hv.ne'⟩
  let s : ZMod v := (r : ZMod v) * (u : ZMod v)⁻¹
  refine ⟨N * v + s.val, Nat.le_add_right_of_le (by nlinarith), ?_⟩
  have hcast : (((N * v + s.val) * u : ℕ) : ZMod v) = (r : ZMod v) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val]
    dsimp [s]
    calc
      (r : ZMod v) * (u : ZMod v)⁻¹ * u =
          r * ((u : ZMod v) * (u : ZMod v)⁻¹) := by ring
      _ = (r : ZMod v) := by rw [ZMod.coe_mul_inv_eq_one _ hcop, mul_one]
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast).trans (Nat.mod_eq_of_lt hr)

private theorem residue_test (b : ℚ) (hb : 0 < b) (a c N : ℕ)
    (h : ∀ n : ℕ, N ≤ n →
      ⌈((n + c : ℕ) : ℝ) * (b : ℝ)⌉ - 1 = ⌊(n : ℝ) * (b : ℝ)⌋ + 2 * a) :
    (c : ℤ) * b.num = 2 * a * b.den + 1 := by
  let u := b.num.natAbs
  let v := b.den
  have hu : (u : ℤ) = b.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hb).le
  have hv : 0 < v := b.pos
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hbR : (b : ℝ) = (u : ℝ) / v := by
    rw [Rat.cast_def, ← hu, Int.cast_natCast]
  have bound (r : ℕ) (hr : r < v) :
      (2 * a * v : ℕ) < r + c * u ∧ r + c * u ≤ (2 * a + 1) * v := by
    obtain ⟨n, hn, hnr⟩ := occurs_residue b.reduced hv N r hr
    let d := n * u / v
    have hdiv : r + v * d = n * u := hnr ▸ Nat.mod_add_div (n * u) v
    have hdivR : (r : ℝ) + (v : ℝ) * d = (n : ℝ) * u := by exact_mod_cast hdiv
    have hnR : (n : ℝ) * (b : ℝ) = (d : ℝ) + (r : ℝ) / v := by
      rw [hbR]
      field_simp
      linarith
    have hncR : ((n + c : ℕ) : ℝ) * (b : ℝ) =
        (d : ℝ) + ((r : ℝ) + (c : ℝ) * u) / v := by
      rw [Nat.cast_add, add_mul, hnR, hbR]
      ring
    have hfloor : ⌊(n : ℝ) * (b : ℝ)⌋ = (d : ℤ) := by
      rw [Int.floor_eq_iff, hnR]
      push_cast
      have hr₁ : (r : ℝ) / v < 1 := (div_lt_one hvR).mpr (by exact_mod_cast hr)
      have hr₀ : 0 ≤ (r : ℝ) / v := by positivity
      constructor <;> linarith
    have hceil := h n hn
    rw [hfloor] at hceil
    have hceil' : ⌈((n + c : ℕ) : ℝ) * (b : ℝ)⌉ = (d : ℤ) + 2 * a + 1 := by omega
    apply Int.ceil_eq_iff.mp at hceil'
    rw [hncR] at hceil'
    push_cast at hceil'
    have hl : (2 * a : ℝ) < ((r : ℝ) + (c : ℝ) * u) / v := by linarith [hceil'.1]
    have hh : ((r : ℝ) + (c : ℝ) * u) / v ≤ (2 * a + 1 : ℝ) := by linarith [hceil'.2]
    rw [lt_div_iff₀ hvR] at hl
    rw [div_le_iff₀ hvR] at hh
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩
  have hlo := (bound 0 hv).1
  have hhi := (bound (v - 1) (by omega)).2
  rw [← hu]
  have heq : c * u = 2 * a * v + 1 := by
    rw [Nat.add_mul, one_mul] at hhi
    omega
  exact_mod_cast heq

/-- On all integer dilates, the only translation vector is the all-ones point.
The equalities use the numerator and denominator of each retained rational capacity. -/
theorem integerTranslation_iff (g : Shape m) (ha : 0 < a) (b : Fin m → ℚ)
    (hb : ∀ e, g.Active e → 0 < b e) {c : ℕ} (hc : 0 < c) (z : Fin (m * a) → ℤ) :
    IntegerTranslation g (fun e => (b e : ℝ)) c z ↔
      z = 1 ∧ ∀ e, Retained g (fun f => (b f : ℝ)) e →
        (c : ℤ) * (b e).num = 2 * a * (b e).den + 1 := by
  have hbR (e) (he : g.Active e) : (0 : ℝ) < (b e : ℝ) := by exact_mod_cast hb e he
  constructor
  · intro h
    have hz := translation_center g ha hbR hc h
    subst z
    refine ⟨rfl, fun e he => ?_⟩
    obtain ⟨N, hN⟩ := edge_maxima_shift g ha hbR hc h he
    exact residue_test (b e) (hb e he.1) a c N hN
  · rintro ⟨rfl, h⟩ n x
    have ht : (0 : ℝ) < (n + c : ℕ) := by exact_mod_cast (show 0 < n + c by omega)
    rw [mem_interior_scaled_iff g ha hbR ht, mem_scaled_iff g hbR (Nat.cast_nonneg n)]
    apply and_congr
    · apply forall_congr'
      intro i
      change (0 : ℝ) < (x i : ℝ) ↔ (0 : ℝ) ≤ ((x i - 1 : ℤ) : ℝ)
      rw [Int.cast_pos, Int.cast_nonneg_iff]
      omega
    · apply forall_congr'
      intro e
      apply imp_congr_right
      intro he
      have hp := (b e).pos
      have hvR : (0 : ℝ) < (b e).den := by exact_mod_cast hp
      have huR := congrArg (fun x : ℤ => (x : ℝ)) (h e he)
      push_cast at huR
      have hs := edgeSum_add (x - 1) (1 : Fin (m * a) → ℤ) e
      rw [sub_add_cancel, edgeSum_one g] at hs
      rw [edgeSum_cast, edgeSum_cast, hs, Rat.cast_def, Nat.cast_add]
      push_cast
      simp only [← mul_div_assoc, lt_div_iff₀ hvR, le_div_iff₀ hvR]
      have hrewrite :
          ((((edgeSum (x - 1) e : ℤ) : ℝ) + 2 * a) * (b e).den <
            ((n : ℝ) + c) * (b e).num) ↔
          ((edgeSum (x - 1) e : ℤ) : ℝ) * (b e).den < (n : ℝ) * (b e).num + 1 := by
        constructor <;> intro hh <;> nlinarith
      rw [hrewrite]
      norm_cast
      omega

/-- The least positive integral scale with a lattice point in its ambient interior. -/
theorem codegree_eq (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {e : Fin m}
    (he : Retained g b e) (hmin : ∀ f, g.Active f → b e ≤ b f) :
    IsLeast {n : ℕ | 0 < n ∧
      ∃ x : Fin (m * a) → ℤ, latticeCast x ∈ interior ((n : ℝ) • polytope g b a)}
      (⌊(2 * a : ℝ) / b e⌋₊ + 1) := by
  have hpos := hb e he.1
  have hr : 0 ≤ (2 * a : ℝ) / b e := by positivity
  have hmember (n : ℕ) : (0 < n ∧
      ∃ x : Fin (m * a) → ℤ, latticeCast x ∈ interior ((n : ℝ) • polytope g b a)) ↔
      ⌊(2 * a : ℝ) / b e⌋₊ < n := by
    constructor
    · rintro ⟨hn, hx⟩
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      apply (Nat.floor_lt hr).mpr
      apply (div_lt_iff₀ hpos).mpr
      exact ((all_ones_interior g ha hb hnR).mp hx) e he
    · intro hn
      have hn₀ : 0 < n := by omega
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hb₀ := (div_lt_iff₀ hpos).mp ((Nat.floor_lt hr).mp hn)
      refine ⟨hn₀, (all_ones_interior g ha hb hnR).mpr ?_⟩
      intro f hf
      exact hb₀.trans_le (mul_le_mul_of_nonneg_left (hmin f hf.1) hnR.le)
  exact ⟨(hmember _).mpr (Nat.lt_succ_self _), fun n hn => (hmember n).mp hn⟩

theorem translation_is_codegree (g : Shape m) (ha : 0 < a) (b : Fin m → ℚ)
    (hb : ∀ e, g.Active e → 0 < b e) {c : ℕ} (hc : 0 < c) {z : Fin (m * a) → ℤ}
    (h : IntegerTranslation g (fun e => (b e : ℝ)) c z) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ x : Fin (m * a) → ℤ, latticeCast x ∈
      interior ((n : ℝ) • polytope g (fun e => (b e : ℝ)) a)} c := by
  have hbR (e) (he : g.Active e) : (0 : ℝ) < (b e : ℝ) := by exact_mod_cast hb e he
  obtain ⟨e, he, _⟩ := exists_retained_minimum g hbR
  have hq := ((integerTranslation_iff g ha b hb hc z).mp h).2 e he
  have hz : (0 : Fin (m * a) → ℝ) ∈ polytope g (fun f => (b f : ℝ)) a :=
    ⟨fun _ => le_rfl, fun f hf => by simpa [edgeSum] using (hbR f hf).le⟩
  refine ⟨⟨hc, z, ?_⟩, ?_⟩
  · have h0 := h 0 z
    rw [Nat.zero_add, Nat.cast_zero, Set.zero_smul_set ⟨0, hz⟩] at h0
    apply h0.mpr
    change latticeCast (z - z) = 0
    exact (AlternatingAdjacentSumGorenstein.coe_eq_zero _).mpr (sub_self z)
  · rintro n ⟨hn, hx⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hint := ((all_ones_interior g ha hbR hnR).mp hx) e he
    have hvR : (0 : ℝ) < (b e).den := by exact_mod_cast (b e).pos
    rw [Rat.cast_def, ← mul_div_assoc, lt_div_iff₀ hvR] at hint
    have hi : (2 * a * (b e).den : ℤ) < (n : ℤ) * (b e).num := by exact_mod_cast hint
    have hle : (c : ℤ) * (b e).num ≤ (n : ℤ) * (b e).num := by omega
    have hnum := Rat.num_pos.mpr (hb e he.1)
    exact_mod_cast le_of_mul_le_mul_right hle hnum

/-- For integral input, existence of a shift is equivalent to one common
retained capacity dividing the translated primitive height. -/
theorem integralCapacity_translation_iff (g : Shape m) (ha : 0 < a) (b : Fin m → ℕ)
    (hb : ∀ e, g.Active e → 0 < b e) :
    (∃ c : ℕ, 0 < c ∧ ∃ z : Fin (m * a) → ℤ,
      IntegerTranslation g (fun e => (b e : ℝ)) c z) ↔
      ∃ B : ℕ, 0 < B ∧ B ∣ (2 * a + 1) ∧
        ∀ e, Retained g (fun f => (b f : ℝ)) e → b e = B := by
  have hbR (e) (he : g.Active e) : (0 : ℝ) < (b e : ℝ) := by exact_mod_cast hb e he
  have hbQ (e) (he : g.Active e) : (0 : ℚ) < (b e : ℚ) := by exact_mod_cast hb e he
  have criterion (c : ℕ) (hc : 0 < c) (z : Fin (m * a) → ℤ) :
      IntegerTranslation g (fun e => (b e : ℝ)) c z ↔
      z = 1 ∧ ∀ e, Retained g (fun f => (b f : ℝ)) e → c * b e = 2 * a + 1 := by
    have hq := integerTranslation_iff g ha (fun e => (b e : ℚ)) hbQ hc z
    simp only [Rat.cast_natCast, Rat.num_natCast, Rat.den_natCast, Int.natCast_one,
      mul_one] at hq
    refine hq.trans (and_congr_right fun _ => forall_congr' fun e => imp_congr_right fun _ => ?_)
    exact_mod_cast (Iff.rfl : c * b e = 2 * a + 1 ↔ c * b e = 2 * a + 1)
  constructor
  · rintro ⟨c, hc, z, hz⟩
    obtain ⟨e, he, _⟩ := exists_retained_minimum g hbR
    have h := ((criterion c hc z).mp hz).2
    refine ⟨b e, hb e he.1, ⟨c, by simpa [Nat.mul_comm] using (h e he).symm⟩, ?_⟩
    intro f hf
    exact Nat.eq_of_mul_eq_mul_left hc ((h f hf).trans (h e he).symm)
  · rintro ⟨B, hB, ⟨c, hBc⟩, h⟩
    have hc : 0 < c := by
      by_contra! hn
      have hz : c = 0 := by omega
      rw [hz, mul_zero] at hBc
      omega
    refine ⟨c, hc, 1, (criterion c hc 1).mpr ⟨rfl, fun e he => ?_⟩⟩
    rw [h e he, Nat.mul_comm, ← hBc]

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
