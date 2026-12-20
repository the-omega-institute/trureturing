/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least lattice dilation is the retained denominator lcm or twice that lcm. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.TightHeights
import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.IntegerTranslation
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Algebra.GCDMonoid.Finset

/-! The exact denominator of a rational adjacent-block polytope. -/

set_option autoImplicit false

open Set
open scoped BigOperators Pointwise

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {m a : ℕ}

/-- A lattice dilation has integral coordinates at every extreme point. -/
def LatticeAt (g : Shape m) (b : Fin m → ℝ) (a d : ℕ) : Prop :=
  ∀ x ∈ ((d : ℝ) • polytope g b a).extremePoints ℝ, ∀ i, Integral (x i)

private theorem scaled_box (g : Shape m) {b : Fin m → ℝ} (d : ℕ)
    {x : Fin (m * a) → ℝ} (hx : x ∈ (d : ℝ) • polytope g b a) :
    x ∈ Icc 0 (fun _ => (d : ℝ) * ∑ e, |b e|) := by
  classical
  obtain ⟨y, hy, rfl⟩ := hx
  have hnon : ∀ i, 0 ≤ y i := hy.1
  have hed : ∀ e, g.Active e → edgeSum y e ≤ b e := hy.2
  constructor
  · intro i
    exact mul_nonneg (Nat.cast_nonneg d) (hnon i)
  · intro i
    change (d : ℝ) * y i ≤ (d : ℝ) * ∑ e, |b e|
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    obtain ⟨⟨v, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hbound (e : Fin m) (he : g.Active e) (hv : v ∈ ({e, next e} : Finset (Fin m))) :
        y (finProdFinEquiv (v, k)) ≤ ∑ f, |b f| := by
      have hmem : finProdFinEquiv (v, k) ∈ edgeCoords a e := Finset.mem_map.mpr
        ⟨(v, k), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩
      exact ((Finset.single_le_sum (fun j _ => hnon j) hmem).trans (hed e he)).trans
        ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (b j))
          (Finset.mem_univ e)))
    rcases incident g v with hv | hv
    · exact hbound v hv (by simp)
    · exact hbound (prev v) hv (by simp)

private theorem scaled_compact (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (d : ℕ) : IsCompact ((d : ℝ) • polytope g b a) := by
  have heq : (d : ℝ) • polytope g b a =
      (⋂ i : Fin (m * a), {x | 0 ≤ x i}) ∩
      ⋂ e : Fin m, ⋂ _ : Retained g b e, {x | edgeForm e x ≤ (d : ℝ) * b e} := by
    ext x
    rw [mem_scaled_iff g hb (Nat.cast_nonneg d)]
    simp [edgeForm_apply]
  refine isCompact_Icc.of_isClosed_subset ?_ (fun _ hx => scaled_box g d hx)
  rw [heq]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_le (edgeForm (a := a) e).continuous continuous_const)

private theorem scaled_convex (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (d : ℕ) : Convex ℝ ((d : ℝ) • polytope g b a) := by
  intro x hx y hy s t hs ht _
  obtain ⟨hx₀, hxE⟩ := (mem_scaled_iff g hb (Nat.cast_nonneg d) x).mp hx
  obtain ⟨hy₀, hyE⟩ := (mem_scaled_iff g hb (Nat.cast_nonneg d) y).mp hy
  apply (mem_scaled_iff g hb (Nat.cast_nonneg d) _).mpr
  refine ⟨fun i => add_nonneg (mul_nonneg hs (hx₀ i)) (mul_nonneg ht (hy₀ i)), ?_⟩
  intro e he
  simp only [← edgeForm_apply, map_add, map_smul, smul_eq_mul] at hxE hyE ⊢
  calc
    s * edgeForm e x + t * edgeForm e y ≤ s * ((d : ℝ) * b e) + t * ((d : ℝ) * b e) :=
      add_le_add (mul_le_mul_of_nonneg_left (hxE e he) hs) (mul_le_mul_of_nonneg_left (hyE e he) ht)
    _ = _ := by rw [← add_mul, ‹s + t = 1›, one_mul]

/-- The vertex definition agrees with being the convex hull of finitely many
lattice points for these bounded polytopes. -/
theorem latticeAt_iff_convexHull (g : Shape m) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) (d : ℕ) :
    LatticeAt g b a d ↔ ∃ Q : Finset (Fin (m * a) → ℤ),
      (d : ℝ) • polytope g b a = convexHull ℝ ((fun (z : Fin (m * a) → ℤ) i => (z i : ℝ)) '' ↑Q) := by
  classical
  let P := (d : ℝ) • polytope g b a
  let cast : (Fin (m * a) → ℤ) → (Fin (m * a) → ℝ) := fun z i => z i
  constructor
  · intro h
    let M := ⌈(d : ℝ) * ∑ e, |b e|⌉
    let Q : Set (Fin (m * a) → ℤ) := {z ∈ Icc 0 (fun _ => M) | cast z ∈ P.extremePoints ℝ}
    have hfin : Q.Finite :=
      (Set.Finite.pi' fun _ : Fin (m * a) => Set.finite_Icc (0 : ℤ) M).subset
        (fun z hz i => ⟨hz.1.1 i, hz.1.2 i⟩)
    have himage : cast '' Q = P.extremePoints ℝ := by
      refine Subset.antisymm (fun _ ⟨z, hz, hEq⟩ => hEq ▸ hz.2) ?_
      intro x hx
      choose z hz using h x hx
      have hbox := scaled_box g d hx.1
      refine ⟨z, ⟨⟨?_, ?_⟩, ?_⟩, funext hz⟩
      · intro i
        apply (Int.cast_nonneg_iff (R := ℝ)).mp
        rw [hz i]
        exact hbox.1 i
      · intro i
        apply (Int.cast_le (R := ℝ)).mp
        rw [hz i]
        exact (hbox.2 i).trans (Int.le_ceil _)
      · change cast z ∈ P.extremePoints ℝ
        rw [show cast z = x from funext hz]
        exact hx
    refine ⟨hfin.toFinset, ?_⟩
    change P = convexHull ℝ (cast '' (↑hfin.toFinset : Set _))
    rw [Set.Finite.coe_toFinset, himage]
    have hclosed := (hfin.image cast).isClosed_convexHull (𝕜 := ℝ)
    rw [himage] at hclosed
    rw [← hclosed.closure_eq, closure_convexHull_extremePoints
      (scaled_compact g hb d) (scaled_convex g hb d)]
  · rintro ⟨Q, hQ⟩ x hx i
    rw [hQ] at hx
    obtain ⟨z, _, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨z i, rfl⟩

private theorem retained_bound_integral (g : Shape m) (ha : 0 < a) {b : Fin m → ℝ}
    (hb : ∀ e, g.Active e → 0 < b e) {d : ℕ} (hd : LatticeAt g b a d)
    {e : Fin m} (he : Retained g b e) : Integral ((d : ℝ) * b e) := by
  let P := (d : ℝ) • polytope g b a
  let F := {x ∈ P | edgeForm e x = (d : ℝ) * b e}
  obtain ⟨z, hz₀, hz, hze⟩ := (retained_iff_strict_edge_point g ha hb he.1).mp he
  have hzP : z ∈ polytope g b a := by
    refine ⟨fun i => (hz₀ i).le, fun f hf => ?_⟩
    by_cases h : f = e
    · subst f
      exact hz.le
    · exact (hze f hf h).le
  have hdz : (d : ℝ) • z ∈ P := ⟨z, hzP, rfl⟩
  have hzEq : edgeForm e ((d : ℝ) • z) = (d : ℝ) * b e := by
    rw [map_smul, smul_eq_mul, edgeForm_apply, hz]
  have hF : IsExposed ℝ P F := by
    intro _
    refine ⟨edgeForm e, ?_⟩
    ext x
    change x ∈ P ∧ edgeForm e x = _ ↔ x ∈ P ∧ ∀ y ∈ P, edgeForm e y ≤ edgeForm e x
    have hbound (y) (hy : y ∈ P) : edgeForm e y ≤ (d : ℝ) * b e := by
      rw [edgeForm_apply]
      exact ((mem_scaled_iff g hb (Nat.cast_nonneg d) y).mp hy).2 e he
    refine ⟨fun ⟨hx, hxe⟩ => ⟨hx, fun y hy => hxe ▸ hbound y hy⟩, ?_⟩
    rintro ⟨hx, hmax⟩
    exact ⟨hx, le_antisymm (hbound x hx) (hzEq ▸ hmax _ hdz)⟩
  have hnon : F.Nonempty := ⟨_, hdz, hzEq⟩
  obtain ⟨x, hx⟩ := (hF.isCompact (scaled_compact g hb d)).extremePoints_nonempty hnon
  choose z hz using hd x (hF.isExtreme.extremePoints_subset_extremePoints hx)
  refine ⟨∑ i ∈ edgeCoords a e, z i, ?_⟩
  have hxe : edgeForm e x = (d : ℝ) * b e := hx.1.2
  simpa [edgeForm_apply, edgeSum, hz] using hxe

private theorem retained_scale_lattice_iff (g : Shape m) (ha : 0 < a)
    {b : Fin m → ℝ} (hb : ∀ e, g.Active e → 0 < b e) (d : ℕ)
    (B : Fin m → ℤ) (hB : ∀ e, Retained g b e → (B e : ℝ) = (d : ℝ) * b e) :
    LatticeAt g b a d ↔ ¬ (Odd m ∧ Odd (∑ e, B e) ∧
      ∃ h : Fin m → ℝ, (∀ v, 0 ≤ h v) ∧ ∀ e, Tight g b (fun i => (B i : ℝ)) h e) := by
  classical
  have hreg : heightRegion g b (fun e => (d : ℝ) * b e) =
      heightRegion g b (fun e => (B e : ℝ)) := by
    ext h
    change (_ ∧ ∀ e, Retained g b e → _ ≤ (d : ℝ) * b e) ↔
      (_ ∧ ∀ e, Retained g b e → _ ≤ (B e : ℝ))
    exact and_congr_right fun _ => forall_congr' fun e => imp_congr_right fun he => by rw [hB e he]
  constructor
  · rintro hd ⟨hm, hodd, h, hpos, ht⟩
    let slot : Fin m → Fin a := fun _ => ⟨0, ha⟩
    let x := placeHeights slot h
    have hs : blockSums a x = h := blockSums_placeHeights slot h
    have hx : x ∈ ((d : ℝ) • polytope g b a).extremePoints ℝ :=
      (extreme_scaled_iff g ha hb (Nat.cast_nonneg d) x).mpr
        ⟨slot, by rw [hs], by rw [hs, hreg]; exact all_tight_odd_extreme g hm hpos ht⟩
    let v : Fin m := ⟨0, by have := g.two_le; omega⟩
    have hv : Integral (h v) := by simpa [x] using hd x hx (finProdFinEquiv (v, slot v))
    exact (Int.not_even_iff_odd.mpr hodd) (((all_tight_odd_parity g B hm ht).2 v).mp hv)
  · intro hn x hx i
    obtain ⟨slot, hslot, hh⟩ := (extreme_scaled_iff g ha hb (Nat.cast_nonneg d) x).mp hx
    rw [hreg] at hh
    let h := blockSums a x
    obtain ⟨⟨v, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [hslot, placeHeights_apply]
    split_ifs
    · by_contra hv
      obtain ⟨hm, ht⟩ := all_tight_odd_of_nonintegral g B hh hv
      have hodd := Int.not_even_iff_odd.mp (fun he => hv (((all_tight_odd_parity g B hm ht).2 v).mpr he))
      exact hn ⟨hm, hodd, h, hh.1.1, ht⟩
    · exact ⟨0, Int.cast_zero⟩

/-- The lcm only includes denominators on retained edges. -/
noncomputable def retainedDenominator (g : Shape m) (b : Fin m → ℚ) : ℕ := by
  classical
  exact (Finset.univ.filter (Retained g (fun e => (b e : ℝ)))).lcm (fun e => (b e).den)

/-- Integral upper bounds at the scale which clears all retained denominators. -/
noncomputable def clearedCapacity (g : Shape m) (b : Fin m → ℚ) (e : Fin m) : ℤ :=
  (retainedDenominator g b / (b e).den : ℕ) * (b e).num

private theorem retainedDenominator_pos (g : Shape m) (b : Fin m → ℚ) :
    0 < retainedDenominator g b := by
  classical
  unfold retainedDenominator
  exact Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun e _ => (b e).den_nz))

private theorem retainedDenominator_dvd (g : Shape m) (b : Fin m → ℚ) (d : ℕ) :
    retainedDenominator g b ∣ d ↔
      ∀ e, Retained g (fun i => (b i : ℝ)) e → (b e).den ∣ d := by
  classical
  simp [retainedDenominator, Finset.lcm_dvd_iff]

private theorem cleared_eq (g : Shape m) (b : Fin m → ℚ) (e : Fin m)
    (he : Retained g (fun i => (b i : ℝ)) e) :
    (clearedCapacity g b e : ℝ) = (retainedDenominator g b : ℝ) * (b e : ℝ) := by
  have h := (retainedDenominator_dvd g b _).mp dvd_rfl e he
  have hz : (0 : ℝ) < (b e).den := by exact_mod_cast (b e).pos
  have hdiv := congrArg (fun n : ℕ => (n : ℝ)) (Nat.div_mul_cancel h)
  push_cast at hdiv
  rw [clearedCapacity, Int.cast_mul, Int.cast_natCast, Rat.cast_def, ← mul_div_assoc, eq_div_iff hz.ne']
  rw [mul_right_comm, hdiv]

private theorem den_dvd_of_integral (q : ℚ) (d : ℕ) (h : Integral ((d : ℝ) * (q : ℝ))) :
    q.den ∣ d := by
  obtain ⟨z, hz⟩ := h
  have hp : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  rw [Rat.cast_def, ← mul_div_assoc, eq_div_iff hp.ne'] at hz
  have hmul : z * (q.den : ℤ) = (d : ℤ) * q.num := by exact_mod_cast hz
  have hcop : Int.gcd (q.den : ℤ) q.num = 1 := by
    simpa [Int.gcd, Nat.coprime_comm] using q.reduced
  exact Int.natCast_dvd_natCast.mp (Int.dvd_of_dvd_mul_left_of_gcd_one
    ⟨z, by simpa [mul_comm] using hmul.symm⟩ hcop)

/-- The doubling obstruction at the retained denominator lcm. All edges,
including the wraparound edge, must be retained and tight at a feasible height. -/
def OddDenominatorObstruction (g : Shape m) (b : Fin m → ℚ) : Prop :=
  Odd m ∧ Odd (∑ e, clearedCapacity g b e) ∧
    ∃ h : Fin m → ℝ, (∀ v, 0 ≤ h v) ∧
      ∀ e, Tight g (fun i => (b i : ℝ)) (fun i => (clearedCapacity g b i : ℝ)) h e

/-- The vertex denominator is the retained lcm, doubled precisely in the
feasible all-retained odd-cycle case with odd total scaled capacity. -/
noncomputable def vertexDenominator (g : Shape m) (b : Fin m → ℚ) : ℕ := by
  classical
  exact if OddDenominatorObstruction g b then 2 * retainedDenominator g b
    else retainedDenominator g b

/-- A positive integral dilation is lattice exactly at multiples of the stated
denominator, so the denominator is the least such dilation. -/
theorem latticeAt_iff_denominator_dvd (g : Shape m) (ha : 0 < a) (b : Fin m → ℚ)
    (hb : ∀ e, g.Active e → 0 < b e) {d : ℕ} (hd : 0 < d) :
    LatticeAt g (fun e => (b e : ℝ)) a d ↔ vertexDenominator g b ∣ d := by
  classical
  let D := retainedDenominator g b
  let B := clearedCapacity g b
  let bR : Fin m → ℝ := fun e => b e
  have hbR (e) (he : g.Active e) : 0 < bR e := by
    change (0 : ℝ) < (b e : ℝ)
    exact_mod_cast hb e he
  have hD : 0 < D := retainedDenominator_pos g b
  by_cases hdD : D ∣ d
  · obtain ⟨k, hk⟩ := hdD
    have hk₀ : 0 < k := by
      by_contra! hn
      have hz : k = 0 := by omega
      simp [hz] at hk
      omega
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk₀
    have hscaled (e) (he : Retained g bR e) :
        (((k : ℤ) * B e : ℤ) : ℝ) = (d : ℝ) * bR e := by
      rw [Int.cast_mul, Int.cast_natCast, show (B e : ℝ) = (D : ℝ) * bR e from cleared_eq g b e he,
        hk, Nat.cast_mul]
      ring
    have htight :
        (∃ h : Fin m → ℝ, (∀ v, 0 ≤ h v) ∧
          ∀ e, Tight g bR (fun i => (((k : ℤ) * B i : ℤ) : ℝ)) h e) ↔
        (∃ h : Fin m → ℝ, (∀ v, 0 ≤ h v) ∧ ∀ e, Tight g bR (fun i => (B i : ℝ)) h e) := by
      constructor
      · rintro ⟨h, hn, ht⟩
        refine ⟨fun v => h v / k, fun v => div_nonneg (hn v) hkR.le, fun e => ⟨(ht e).1, ?_⟩⟩
        change h e / (k : ℝ) + h (next e) / (k : ℝ) = (B e : ℝ)
        rw [← add_div, div_eq_iff hkR.ne']
        have he := (ht e).2
        push_cast at he
        linarith
      · rintro ⟨h, hn, ht⟩
        refine ⟨fun v => (k : ℝ) * h v, fun v => mul_nonneg hkR.le (hn v),
          fun e => ⟨(ht e).1, ?_⟩⟩
        change (k : ℝ) * h e + (k : ℝ) * h (next e) = _
        rw [← mul_add]
        have he : h e + h (next e) = (B e : ℝ) := (ht e).2
        rw [he]
        push_cast
        rfl

    have hodd : Odd (∑ e, (k : ℤ) * B e) ↔ Odd k ∧ Odd (∑ e, B e) := by
      rw [← Finset.mul_sum, Int.odd_mul]
      norm_cast
    have hpar : (¬ Odd k) ↔ 2 ∣ k := Nat.not_odd_iff_even.trans even_iff_two_dvd
    rw [retained_scale_lattice_iff g ha hbR d _ hscaled, hodd, htight]
    by_cases ho : OddDenominatorObstruction g b
    · have ho' : Odd m ∧ Odd (∑ e, B e) ∧
          ∃ h : Fin m → ℝ, (∀ v, 0 ≤ h v) ∧ ∀ e, Tight g bR (fun i => (B i : ℝ)) h e := ho
      rw [vertexDenominator, ite_eq_left ho, hk, mul_comm 2 (retainedDenominator g b)]
      change (¬ (Odd m ∧ (Odd k ∧ Odd (∑ e, B e)) ∧ _)) ↔ D * 2 ∣ D * k
      rw [Nat.mul_dvd_mul_iff_left hD, ← hpar]
      exact not_congr ⟨fun h => h.2.1.1, fun h => ⟨ho'.1, ⟨h, ho'.2.1⟩, ho'.2.2⟩⟩
    · have hol : ¬ (Odd m ∧ (Odd k ∧ Odd (∑ e, B e)) ∧
          ∃ h : Fin m → ℝ, (∀ v, 0 ≤ h v) ∧ ∀ e, Tight g bR (fun i => (B i : ℝ)) h e) :=
        fun h => ho ⟨h.1, h.2.1.2, h.2.2⟩
      rw [vertexDenominator, ite_eq_right ho]
      exact iff_of_true hol ⟨k, hk⟩
  · have hnlat : ¬ LatticeAt g bR a d := fun h =>
      hdD ((retainedDenominator_dvd g b d).mpr (fun e he =>
        den_dvd_of_integral (b e) d (retained_bound_integral g ha hbR h he)))
    have hdiv : D ∣ vertexDenominator g b := by
      rw [vertexDenominator]
      split_ifs <;> simp [D]
    exact iff_of_false hnlat (fun h => hdD (hdiv.trans h))

private theorem all_retained_cyclic (g : Shape m) {b : Fin m → ℝ}
    (h : ∀ e, Retained g b e) : g.cyclic = true := by
  let e : Fin m := ⟨m - 1, by have := g.two_le; omega⟩
  exact ((h e).1 : g.cyclic = true ∨ e.val + 1 < m).resolve_right
    (by dsimp [e]; have := g.two_le; omega)

/-- Ordinary lattice Gorensteinness uses the integer-dilate interior translate
criterion on a polytope with integral vertices. -/
def LatticeGorenstein (g : Shape m) (b : Fin m → ℝ) (a : ℕ) : Prop :=
  LatticeAt g b a 1 ∧ ∃ c : ℕ, 0 < c ∧ ∃ z : Fin (m * a) → ℤ, IntegerTranslation g b c z

/-- Positive rational capacities give an ordinary lattice Gorenstein polytope
exactly when the retained capacities are one positive divisor of the block
constant and the retained graph is not an odd cycle. -/
theorem latticeGorenstein_iff (g : Shape m) (ha : 0 < a) (b : Fin m → ℚ)
    (hb : ∀ e, g.Active e → 0 < b e) :
    LatticeGorenstein g (fun e => (b e : ℝ)) a ↔
      (∃ B : ℕ, 0 < B ∧ B ∣ (2 * a + 1) ∧
        ∀ e, Retained g (fun i => (b i : ℝ)) e → b e = B) ∧
      ¬ (g.cyclic = true ∧ Odd m ∧ ∀ e, Retained g (fun i => (b i : ℝ)) e) := by
  let bR : Fin m → ℝ := fun e => b e
  have hbR (e) (he : g.Active e) : 0 < bR e := by
    change (0 : ℝ) < (b e : ℝ)
    exact_mod_cast hb e he
  have odd_nat (B : ℕ) (hB : B ∣ 2 * a + 1) : Odd B := by
    obtain ⟨k, hk⟩ := hB
    exact (Nat.odd_mul.mp (hk ▸ (show Odd (2 * a + 1) from ⟨a, rfl⟩))).1
  have constant_lattice (B : ℕ) (hdiv : B ∣ 2 * a + 1)
      (hB : ∀ e, Retained g bR e → b e = B) :
      LatticeAt g bR a 1 ↔ ¬ (g.cyclic = true ∧ Odd m ∧ ∀ e, Retained g bR e) := by
    have hcast (e) (he : Retained g bR e) : ((B : ℤ) : ℝ) = ((1 : ℕ) : ℝ) * bR e := by
      change ((B : ℤ) : ℝ) = ((1 : ℕ) : ℝ) * (b e : ℝ)
      simp [hB e he]
    rw [retained_scale_lattice_iff g ha hbR 1 (fun _ => (B : ℤ)) hcast]
    apply not_congr
    constructor
    · rintro ⟨hm, _, h, _, ht⟩
      exact ⟨all_retained_cyclic g (fun e => (ht e).1), hm, fun e => (ht e).1⟩
    · rintro ⟨_, hm, hr⟩
      refine ⟨hm, ?_, fun _ => (B : ℝ) / 2, fun _ => by positivity, fun e => ⟨hr e, ?_⟩⟩
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact Int.odd_mul.mpr ⟨by exact_mod_cast hm, by exact_mod_cast odd_nat B hdiv⟩
      · push_cast
        ring
  constructor
  · rintro ⟨hlat, c, hc, z, hz⟩
    have hden (e) (he : Retained g bR e) : (b e).den = 1 := by
      apply Nat.dvd_one.mp
      exact den_dvd_of_integral (b e) 1 (retained_bound_integral g ha hbR hlat he)
    have hu (e) (he : Retained g bR e) : 0 < (b e).num := Rat.num_pos.mpr (hb e he.1)
    have hnum (e) (he : Retained g bR e) : b e = ((b e).num.toNat : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hu e he).le]
      exact (Rat.den_eq_one_iff _ |>.mp (hden e he)).symm
    have hshift := ((integerTranslation_iff g ha b hb hc z).mp hz).2
    have heq (e) (he : Retained g bR e) : c * (b e).num.toNat = 2 * a + 1 := by
      have h := hshift e he
      rw [hden e he, Int.natCast_one, mul_one] at h
      exact_mod_cast (show (c : ℤ) * (((b e).num.toNat : ℕ) : ℤ) = (2 * a + 1 : ℕ) by
        simpa [Int.toNat_of_nonneg (hu e he).le] using h)
    obtain ⟨e, he, _⟩ := exists_retained_minimum g hbR
    let B := (b e).num.toNat
    have hdiv : B ∣ 2 * a + 1 := ⟨c, by simpa [B, Nat.mul_comm] using (heq e he).symm⟩
    have hB (f) (hf : Retained g bR f) : b f = B := by
      rw [hnum f hf, Nat.eq_of_mul_eq_mul_left hc ((heq f hf).trans (heq e he).symm)]
    exact ⟨⟨B, by dsimp [B]; have := hu e he; omega, hdiv, hB⟩, (constant_lattice B hdiv hB).mp hlat⟩
  · rintro ⟨⟨B, _, hdiv, hB⟩, hno⟩
    refine ⟨(constant_lattice B hdiv hB).mpr hno, ?_⟩
    obtain ⟨c, hc⟩ := hdiv
    have hc₀ : 0 < c := by
      by_contra! hn
      have hz : c = 0 := by omega
      simp [hz] at hc
    refine ⟨c, hc₀, 1, (integerTranslation_iff g ha b hb hc₀ 1).mpr ⟨rfl, fun e he => ?_⟩⟩
    rw [hB e he, Rat.num_natCast, Rat.den_natCast, Int.natCast_one, mul_one]
    exact_mod_cast (show c * B = 2 * a + 1 by rw [Nat.mul_comm, ← hc])

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
