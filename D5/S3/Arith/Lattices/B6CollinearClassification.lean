/- GID: D5/S3/Arith/Lattices/B6CollinearClassification
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/B6CollinearClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Collinearity and interior counts for lattice triangles with six boundary points. -/

import D5.S3.Arith.Lattices.LatticeTriangleCount
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.IntervalCases

/-!
# Collinearity with six boundary lattice points

Adjacent edge contents constrain the possible interior counts. Explicit triangles
realize each feasible count, and two infinite families give noncollinear witnesses
for every feasible count above two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Lattices.B6CollinearClassification

/-! ## Signed side determinants and explicit small witnesses -/

private abbrev Point := ℤ × ℤ

structure Triangle where
  a : Point
  b : Point
  c : Point
  nondegenerate :
    (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0

private abbrev Δ (T : Triangle) : ℤ :=
  (T.b.1 - T.a.1) * (T.c.2 - T.a.2) - (T.b.2 - T.a.2) * (T.c.1 - T.a.1)

private def sideDet (p q r : Point) : ℤ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def interior (T : Triangle) : Set Point := {p |
  (0 < Δ T ∧ 0 < sideDet T.a T.b p ∧ 0 < sideDet T.b T.c p ∧
      0 < sideDet T.c T.a p) ∨
  (Δ T < 0 ∧ sideDet T.a T.b p < 0 ∧ sideDet T.b T.c p < 0 ∧
      sideDet T.c T.a p < 0)}

private def boundary (T : Triangle) : Set Point := {p |
  (0 < Δ T ∧ 0 ≤ sideDet T.a T.b p ∧ 0 ≤ sideDet T.b T.c p ∧
      0 ≤ sideDet T.c T.a p ∧
      (sideDet T.a T.b p = 0 ∨ sideDet T.b T.c p = 0 ∨ sideDet T.c T.a p = 0)) ∨
  (Δ T < 0 ∧ sideDet T.a T.b p ≤ 0 ∧ sideDet T.b T.c p ≤ 0 ∧
      sideDet T.c T.a p ≤ 0 ∧
      (sideDet T.a T.b p = 0 ∨ sideDet T.b T.c p = 0 ∨ sideDet T.c T.a p = 0))}

private noncomputable def I (T : Triangle) : ℕ := (interior T).ncard
private noncomputable def B (T : Triangle) : ℕ := (boundary T).ncard

private def CollinearSet (s : Set Point) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
    (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1) = 0

private def SideB6Collinear (k : ℕ) : Prop :=
  ∃ T : Triangle, B T = 6 ∧ I T = k ∧
    ∀ U : Triangle, B U = 6 → I U = k → CollinearSet (interior U)

private abbrev T₁ : Triangle :=
  { a := (0, 0), b := (3, 0), c := (2, 2), nondegenerate := by norm_num [Δ] }

private abbrev T₂ : Triangle :=
  { a := (0, 0), b := (4, 0), c := (3, 2), nondegenerate := by norm_num [Δ] }

private lemma T₁_interior_set : interior T₁ = ({(2, 1)} : Set Point) := by
  ext ⟨x, y⟩
  simp [interior, Δ, sideDet, Prod.mk.injEq]
  omega

private lemma T₁_boundary_set : boundary T₁ =
    ({(0, 0), (1, 0), (2, 0), (3, 0), (1, 1), (2, 2)} : Set Point) := by
  ext ⟨x, y⟩
  simp [boundary, Δ, sideDet, Prod.mk.injEq]
  omega

private lemma T₂_interior_set : interior T₂ = ({(2, 1), (3, 1)} : Set Point) := by
  ext ⟨x, y⟩
  simp [interior, Δ, sideDet, Prod.mk.injEq]
  omega

private lemma T₂_boundary_set : boundary T₂ =
    ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (3, 2)} : Set Point) := by
  ext ⟨x, y⟩
  simp [boundary, Δ, sideDet, Prod.mk.injEq]
  omega

private lemma T₁_counts : B T₁ = 6 ∧ I T₁ = 1 := by
  norm_num [B, I, T₁_boundary_set, T₁_interior_set, Set.ncard_insert_of_notMem,
    Prod.mk.injEq]

private lemma T₂_counts : B T₂ = 6 ∧ I T₂ = 2 := by
  norm_num [B, I, T₂_boundary_set, T₂_interior_set, Set.ncard_insert_of_notMem,
    Prod.mk.injEq]

private lemma collinear_of_ncard_le_two {s : Set Point} (hs : s.Finite) (hc : s.ncard ≤ 2) :
    CollinearSet s := by
  intro x hx y hy z hz
  by_cases hxy : x = y
  · subst y
    simp
  by_cases hxz : x = z
  · subst z
    simp
  by_cases hyz : y = z
  · subst z
    ring
  have h := (Set.two_lt_ncard hs).2 ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
  omega

private lemma one_b6_collinear : SideB6Collinear 1 := by
  refine ⟨T₁, T₁_counts.1, T₁_counts.2, ?_⟩
  intro U _ hI
  apply collinear_of_ncard_le_two
  · apply Set.finite_of_ncard_ne_zero
    change I U ≠ 0
    omega
  · change I U ≤ 2
    omega

private lemma two_b6_collinear : SideB6Collinear 2 := by
  refine ⟨T₂, T₂_counts.1, T₂_counts.2, ?_⟩
  intro U _ hI
  apply collinear_of_ncard_le_two
  · apply Set.finite_of_ncard_ne_zero
    change I U ≠ 0
    omega
  · change I U ≤ 2
    omega

/-! ## Noncollinear witness families -/

private def horizontalTriangle (b a h : ℤ) (hb : 0 < b) (hh : 0 < h) : Triangle where
  a := (0, 0)
  b := (b, 0)
  c := (a, h)
  nondegenerate := by
    simp only [sub_zero, zero_mul]
    exact ne_of_gt (mul_pos hb hh)

private lemma horizontalTriangle_det (b a h : ℤ) (hb : 0 < b) (hh : 0 < h) :
    Δ (horizontalTriangle b a h hb hh) = b * h := by
  simp [horizontalTriangle, Δ]

private lemma horizontalTriangle_mem_interior (b a h : ℤ) (hb : 0 < b) (hh : 0 < h)
    (x y : ℤ) :
    (x, y) ∈ interior (horizontalTriangle b a h hb hh) ↔
      0 < y ∧ a * y < h * x ∧ h * x < a * y + b * (h - y) := by
  have hd := mul_pos hb hh
  simp only [interior, horizontalTriangle, Δ, sideDet, Set.mem_ofPred_eq, sub_zero,
    zero_sub, zero_mul, sub_zero, hd, not_lt_of_gt hd, true_and, false_and, or_false,
    mul_pos_iff_of_pos_left hb]
  constructor
  · rintro ⟨hy, hbc, hca⟩
    refine ⟨hy, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hy, hca, hbc⟩
    refine ⟨hy, ?_, ?_⟩ <;> nlinarith

private def edgeContent (p q : Point) : ℕ :=
  Int.gcd (q.1 - p.1) (q.2 - p.2)

private lemma even_family_witness (a h : ℤ) (hh : 3 ≤ h) :
    let T := horizontalTriangle 4 a h (by decide) (by omega)
    let P : Point := (a / h + 1, 1)
    let Q : Point := (a / h + 2, 1)
    let R : Point := ((2 * a) / h + 1, 2)
    P ∈ interior T ∧ Q ∈ interior T ∧ R ∈ interior T ∧ sideDet P Q R = 1 := by
  dsimp only
  have hh' : 0 < h := by omega
  have a_nonneg := Int.emod_nonneg a (ne_of_gt hh')
  have a_lt := Int.emod_lt_of_pos a hh'
  have a_eq := Int.emod_add_mul_ediv a h
  have two_nonneg := Int.emod_nonneg (2 * a) (ne_of_gt hh')
  have two_lt := Int.emod_lt_of_pos (2 * a) hh'
  have two_eq := Int.emod_add_mul_ediv (2 * a) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [horizontalTriangle_mem_interior]
    refine ⟨by decide, ?_, ?_⟩ <;> nlinarith
  · rw [horizontalTriangle_mem_interior]
    refine ⟨by decide, ?_, ?_⟩ <;> nlinarith
  · rw [horizontalTriangle_mem_interior]
    refine ⟨by decide, ?_, ?_⟩ <;> nlinarith
  · unfold sideDet
    ring

private lemma residue_family_witness (h : ℤ) (hh : 2 ≤ h) :
    let T := horizontalTriangle 3 2 (2 * h) (by decide) (by omega)
    (1, 1) ∈ interior T ∧ (2, 1) ∈ interior T ∧ (2, 2) ∈ interior T ∧
      sideDet (1, 1) (2, 1) (2, 2) = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide⟩
  all_goals
    rw [horizontalTriangle_mem_interior]
    norm_num
    omega

private lemma not_collinear_of_det_one {T : Triangle} {p q r : Point}
    (hp : p ∈ interior T) (hq : q ∈ interior T) (hr : r ∈ interior T)
    (hd : sideDet p q r = 1) : ¬ CollinearSet (interior T) := by
  intro hc
  have hz : sideDet p q r = 0 := hc p hp q hq r hr
  omega

private lemma even_family_not_collinear (a h : ℤ) (hh : 3 ≤ h) :
    ¬ CollinearSet (interior (horizontalTriangle 4 a h (by decide) (by omega))) := by
  obtain ⟨hp, hq, hr, hd⟩ := even_family_witness a h hh
  exact not_collinear_of_det_one hp hq hr hd

private lemma residue_family_not_collinear (h : ℤ) (hh : 2 ≤ h) :
    ¬ CollinearSet (interior (horizontalTriangle 3 2 (2 * h) (by decide) (by omega))) := by
  obtain ⟨hp, hq, hr, hd⟩ := residue_family_witness h hh
  exact not_collinear_of_det_one hp hq hr hd

private lemma residue_family_contents (h : ℤ) (hh : 2 ≤ h) :
    let T := horizontalTriangle 3 2 (2 * h) (by decide) (by omega)
    edgeContent T.a T.b = 3 ∧ edgeContent T.b T.c = 1 ∧ edgeContent T.c T.a = 2 := by
  dsimp [horizontalTriangle, edgeContent]
  norm_num

private lemma gcd_eq_one_of_linear_combination (a b u v : ℤ) (h : 1 = a * u + b * v) :
    Int.gcd a b = 1 := by
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  exact ⟨u, v, h⟩

private lemma odd_part_primitive (m s : ℕ) (hm : Odd m) :
    Int.gcd ((m : ℤ) + 2) ((2 ^ s * m : ℕ) : ℤ) = 1 ∧
    Int.gcd ((m : ℤ) - 2) ((2 ^ s * m : ℕ) : ℤ) = 1 := by
  obtain ⟨t, ht⟩ := hm
  have ht' : (m : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  have hp2 : Int.gcd ((m : ℤ) + 2) 2 = 1 :=
    gcd_eq_one_of_linear_combination _ _ 1 (-(t : ℤ) - 1) (by linarith)
  have hm2 : Int.gcd ((m : ℤ) - 2) 2 = 1 :=
    gcd_eq_one_of_linear_combination _ _ 1 (1 - (t : ℤ)) (by linarith)
  have hpm : Int.gcd ((m : ℤ) + 2) m = 1 :=
    gcd_eq_one_of_linear_combination _ _ (-(t : ℤ)) ((t : ℤ) + 1) (by nlinarith)
  have hmm : Int.gcd ((m : ℤ) - 2) m = 1 :=
    gcd_eq_one_of_linear_combination _ _ (t : ℤ) (1 - (t : ℤ)) (by nlinarith)
  simp only [Int.gcd_def, Int.natAbs_natCast] at hpm hmm ⊢
  change Nat.Coprime ((m : ℤ) + 2).natAbs 2 at hp2
  change Nat.Coprime ((m : ℤ) - 2).natAbs 2 at hm2
  exact ⟨(hp2.pow_right s).mul_right hpm, (hm2.pow_right s).mul_right hmm⟩

private lemma even_family_contents (m s : ℕ) (hm : Odd m) (hh : 3 ≤ 2 ^ s * m) :
    let T := horizontalTriangle 4 ((m : ℤ) + 2) ((2 ^ s * m : ℕ) : ℤ)
      (by decide) (by exact_mod_cast (show 0 < 2 ^ s * m by omega))
    edgeContent T.a T.b = 4 ∧ edgeContent T.b T.c = 1 ∧ edgeContent T.c T.a = 1 := by
  have hp := odd_part_primitive m s hm
  dsimp only [horizontalTriangle, edgeContent]
  refine ⟨by decide, ?_, ?_⟩
  · rw [show (m : ℤ) + 2 - 4 = (m : ℤ) - 2 by ring, sub_zero]
    exact hp.2
  · simp only [zero_sub, Int.gcd_def, Int.natAbs_neg]
    exact hp.1

/-! ## Realization of the two arithmetic classes -/

/-- The boundary count premise for the actual signed-side boundary set. -/
private def BoundaryCount : Prop :=
  ∀ T : Triangle, B T = edgeContent T.a T.b + edgeContent T.b T.c + edgeContent T.c T.a

/-- The triangular Pick identity for the actual interior and boundary sets. -/
private def TrianglePick : Prop :=
  ∀ T : Triangle, (Δ T).natAbs + 2 = 2 * I T + B T

private lemma even_count_witness (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (k : ℕ) (hk : 4 ≤ k) (he : k % 2 = 0) :
    ∃ T : Triangle, B T = 6 ∧ I T = k ∧ ¬ CollinearSet (interior T) := by
  let h := (k + 2) / 2
  have hh : 3 ≤ h := by dsimp [h]; omega
  have heq : 2 * h = k + 2 := by dsimp [h]; omega
  obtain ⟨s, m, hm, hms⟩ := Nat.exists_eq_two_pow_mul_odd (show h ≠ 0 by omega)
  have hmsh : 3 ≤ 2 ^ s * m := hms ▸ hh
  let T := horizontalTriangle 4 ((m : ℤ) + 2) ((2 ^ s * m : ℕ) : ℤ)
    (by decide) (by exact_mod_cast (show 0 < 2 ^ s * m by omega))
  have hc : edgeContent T.a T.b = 4 ∧ edgeContent T.b T.c = 1 ∧
      edgeContent T.c T.a = 1 := even_family_contents m s hm hmsh
  have hb : B T = 6 := by
    rw [boundaryCount T, hc.1, hc.2.1, hc.2.2]
  have hd : (Δ T).natAbs = 4 * h := by
    dsimp only [T]
    rw [horizontalTriangle_det]
    simp [Int.natAbs_mul, ← hms]
  have hi := pick T
  refine ⟨T, hb, by omega, ?_⟩
  apply even_family_not_collinear
  exact_mod_cast hmsh

private lemma residue_count_witness (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (k : ℕ) (hk : 4 ≤ k) (he : k % 3 = 1) :
    ∃ T : Triangle, B T = 6 ∧ I T = k ∧ ¬ CollinearSet (interior T) := by
  let h := (k + 2) / 3
  have hh : 2 ≤ h := by dsimp [h]; omega
  have heq : 3 * h = k + 2 := by dsimp [h]; omega
  have hpos : 0 < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
  let T := horizontalTriangle 3 2 (2 * (h : ℤ)) (by decide)
    (by omega)
  have hh' : 2 ≤ (h : ℤ) := by exact_mod_cast hh
  have hc : edgeContent T.a T.b = 3 ∧ edgeContent T.b T.c = 1 ∧
      edgeContent T.c T.a = 2 := residue_family_contents (h : ℤ) hh'
  have hb : B T = 6 := by
    rw [boundaryCount T, hc.1, hc.2.1, hc.2.2]
  have hd : (Δ T).natAbs = 6 * h := by
    dsimp only [T]
    rw [horizontalTriangle_det]
    simp [Int.natAbs_mul]
    omega
  have hi := pick T
  exact ⟨T, hb, by omega, residue_family_not_collinear (h : ℤ) hh'⟩

/-! ## Necessity and signed-side classification -/

private lemma sideDet_cycle (a b c : Point) : sideDet b c a = sideDet a b c := by
  unfold sideDet
  ring

private lemma edgeContent_pos_of_det_ne_zero (a b c : Point) (hd : sideDet a b c ≠ 0) :
    0 < edgeContent a b := by
  by_contra! h
  have hz : edgeContent a b = 0 := Nat.eq_zero_of_le_zero h
  have ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp hz
  apply hd
  unfold sideDet
  rw [hx, hy]
  ring

private lemma consecutive_contents_dvd_det (a b c : Point) :
    edgeContent a b * edgeContent b c ∣ (sideDet a b c).natAbs := by
  obtain ⟨u, hu⟩ := Int.gcd_dvd_left (b.1 - a.1) (b.2 - a.2)
  obtain ⟨v, hv⟩ := Int.gcd_dvd_right (b.1 - a.1) (b.2 - a.2)
  obtain ⟨w, hw⟩ := Int.gcd_dvd_left (c.1 - b.1) (c.2 - b.2)
  obtain ⟨z, hz⟩ := Int.gcd_dvd_right (c.1 - b.1) (c.2 - b.2)
  have h : (↑(edgeContent a b * edgeContent b c) : ℤ) ∣ sideDet a b c := by
    refine ⟨u * z - v * w, ?_⟩
    rw [Int.natCast_mul]
    calc
      sideDet a b c = (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) := by
        unfold sideDet
        ring
      _ = ((edgeContent a b : ℤ) * u) * ((edgeContent b c : ℤ) * z) -
          ((edgeContent a b : ℤ) * v) * ((edgeContent b c : ℤ) * w) :=
        congrArg₂ (· - ·) (congrArg₂ (· * ·) hu hz) (congrArg₂ (· * ·) hv hw)
      _ = _ := by ring
  have hh := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at hh
  exact hh

private lemma six_edge_divisibility (x y z D : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x + y + z = 6)
    (hxy : x * y ∣ D) (hyz : y * z ∣ D) (hzx : z * x ∣ D) :
    4 ∣ D ∨ 6 ∣ D := by
  have hx' : x ≤ 4 := by omega
  have hy' : y ≤ 4 := by omega
  have hz' : z ≤ 4 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num at *
  all_goals
    first
    | exact Or.inl hxy
    | exact Or.inl hyz
    | exact Or.inr hxy
    | exact Or.inr hyz
    | exact Or.inr hzx

private lemma feasible_residue (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (T : Triangle) (hb : B T = 6) :
    I T % 2 = 0 ∨ I T % 3 = 1 := by
  let x := edgeContent T.a T.b
  let y := edgeContent T.b T.c
  let z := edgeContent T.c T.a
  have hD : sideDet T.a T.b T.c ≠ 0 := T.nondegenerate
  have hx : 0 < x := edgeContent_pos_of_det_ne_zero _ _ _ hD
  have hcy : sideDet T.b T.c T.a = sideDet T.a T.b T.c := sideDet_cycle _ _ _
  have hcz : sideDet T.c T.a T.b = sideDet T.a T.b T.c :=
    (sideDet_cycle _ _ _).trans hcy
  have hy : 0 < y := edgeContent_pos_of_det_ne_zero _ _ _ (hcy ▸ hD)
  have hz : 0 < z := edgeContent_pos_of_det_ne_zero _ _ _ (hcz ▸ hD)
  have hs : x + y + z = 6 := (boundaryCount T).symm.trans hb
  have hxy : x * y ∣ (Δ T).natAbs := consecutive_contents_dvd_det _ _ _
  have hyz : y * z ∣ (Δ T).natAbs := by
    change y * z ∣ (sideDet T.a T.b T.c).natAbs
    rw [← hcy]
    exact consecutive_contents_dvd_det _ _ _
  have hzx : z * x ∣ (Δ T).natAbs := by
    change z * x ∣ (sideDet T.a T.b T.c).natAbs
    rw [← hcz]
    exact consecutive_contents_dvd_det _ _ _
  have hp := pick T
  have hd4 : 4 ∣ (Δ T).natAbs → I T % 2 = 0 := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  have hd6 : 6 ∣ (Δ T).natAbs → I T % 3 = 1 := by
    intro h
    have hh := Nat.mod_eq_zero_of_dvd h
    omega
  rcases six_edge_divisibility x y z (Δ T).natAbs hx hy hz hs hxy hyz hzx with h | h
  · exact Or.inl (hd4 h)
  · exact Or.inr (hd6 h)

private theorem feasible_b6_iff (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (k : ℕ) (hk : 0 < k) :
    (∃ T : Triangle, B T = 6 ∧ I T = k) ↔ k % 2 = 0 ∨ k % 3 = 1 := by
  constructor
  · rintro ⟨T, hb, hi⟩
    rw [← hi]
    exact feasible_residue boundaryCount pick T hb
  · intro he
    by_cases h1 : k = 1
    · subst k
      exact ⟨T₁, T₁_counts⟩
    by_cases h2 : k = 2
    · subst k
      exact ⟨T₂, T₂_counts⟩
    have h4 : 4 ≤ k := by omega
    rcases he with h | h
    · obtain ⟨T, hb, hi, _⟩ := even_count_witness boundaryCount pick k h4 h
      exact ⟨T, hb, hi⟩
    · obtain ⟨T, hb, hi, _⟩ := residue_count_witness boundaryCount pick k h4 h
      exact ⟨T, hb, hi⟩

private theorem b6_collinear_iff (boundaryCount : BoundaryCount) (pick : TrianglePick)
    (k : ℕ) (hk : 0 < k) :
    SideB6Collinear k ↔ k = 1 ∨ k = 2 := by
  constructor
  · rintro ⟨T, hb, hi, hc⟩
    have he := (feasible_b6_iff boundaryCount pick k hk).mp ⟨T, hb, hi⟩
    by_contra! hn
    have h4 : 4 ≤ k := by omega
    rcases he with h | h
    · obtain ⟨U, hB, hI, hnc⟩ := even_count_witness boundaryCount pick k h4 h
      exact hnc (hc U hB hI)
    · obtain ⟨U, hB, hI, hnc⟩ := residue_count_witness boundaryCount pick k h4 h
      exact hnc (hc U hB hI)
  · rintro (rfl | rfl)
    · exact one_b6_collinear
    · exact two_b6_collinear

/-! ## Euclidean interpretation -/

open D5.S3.Arith.Lattices.LatticeTriangle (coords det embed)

private theorem triangle_det (T : Triangle) : det (T.b - T.a) (T.c - T.a) = Δ T :=
  rfl

private theorem triangle_det_ne_zero (T : Triangle) : det (T.b - T.a) (T.c - T.a) ≠ 0 :=
  T.nondegenerate

private theorem lattice_edgeContent (p q : Point) :
    LatticeTriangle.edgeContent (q - p) = edgeContent p q :=
  rfl

private theorem det_embed_int (u v : Point) : det (embed u) (embed v) = ((det u v : ℤ) : ℝ) := by
  simp only [det, embed, Int.cast_sub, Int.cast_mul]

private theorem barycentric_side_ratios (T : Triangle) (p : Point) :
    let q := coords (T.b - T.a) (T.c - T.a) (embed (p - T.a))
    q.1 = (sideDet T.c T.a p : ℝ) / (Δ T : ℝ) ∧
      q.2 = (sideDet T.a T.b p : ℝ) / (Δ T : ℝ) ∧
      1 - (q.1 + q.2) = (sideDet T.b T.c p : ℝ) / (Δ T : ℝ) := by
  dsimp only [coords]
  simp only [det_embed_int, triangle_det]
  have hca : det (p - T.a) (T.c - T.a) = sideDet T.c T.a p := by
    simp only [det, sideDet, Prod.fst_sub, Prod.snd_sub]
    ring
  have hsum : Δ T - (sideDet T.c T.a p + sideDet T.a T.b p) = sideDet T.b T.c p := by
    unfold Δ sideDet
    ring
  have hd : (Δ T : ℝ) ≠ 0 := Int.cast_ne_zero.mpr T.nondegenerate
  rw [hca]
  change (sideDet T.c T.a p : ℝ) / (Δ T : ℝ) = _ ∧
    (sideDet T.a T.b p : ℝ) / (Δ T : ℝ) = _ ∧ _
  refine ⟨rfl, rfl, ?_⟩
  rw [← add_div, ← div_self hd, ← sub_div]
  exact congrArg (fun x : ℝ => x / (Δ T : ℝ)) (by exact_mod_cast hsum)

private theorem side_interior_eq (T : Triangle) :
    interior T = LatticeTriangle.interiorPoints T.a T.b T.c := by
  ext p
  let q := coords (T.b - T.a) (T.c - T.a) (embed (p - T.a))
  obtain ⟨h₁, h₂, h₀⟩ := barycentric_side_ratios T p
  have hsum : q.1 + q.2 < 1 ↔ 0 < 1 - (q.1 + q.2) := sub_pos.symm
  change (_ ∨ _) ↔ 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1
  rw [hsum, h₀, h₁, h₂]
  simp only [div_pos_iff, Int.cast_pos, Int.cast_lt_zero]
  rcases lt_or_gt_of_ne T.nondegenerate with hd | hd
  · simp only [hd, not_lt_of_ge hd.le, false_and, and_false, false_or]
    tauto
  · simp only [hd, not_lt_of_ge hd.le, false_and, and_false, or_false]
    tauto

private theorem side_boundary_eq (T : Triangle) :
    boundary T = LatticeTriangle.boundaryPoints T.a T.b T.c := by
  ext p
  let q := coords (T.b - T.a) (T.c - T.a) (embed (p - T.a))
  obtain ⟨h₁, h₂, h₀⟩ := barycentric_side_ratios T p
  have hweak : q.1 + q.2 ≤ 1 ↔ 0 ≤ 1 - (q.1 + q.2) := sub_nonneg.symm
  have hstrict : q.1 + q.2 < 1 ↔ 0 < 1 - (q.1 + q.2) := sub_pos.symm
  change (_ ∨ _) ↔ (0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1) ∧
    ¬(0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1)
  rw [hweak, hstrict, h₀, h₁, h₂]
  simp only [div_nonneg_iff, div_pos_iff, Int.cast_nonneg_iff, Int.cast_nonpos, Int.cast_pos,
    Int.cast_lt_zero]
  rcases lt_or_gt_of_ne T.nondegenerate with hd | hd
  · simp only [hd, hd.le, not_le_of_gt hd, not_lt_of_ge hd.le, false_and, and_false,
      false_or, and_true]
    simp only [true_and, not_and_or, not_lt]
    omega
  · simp only [hd, hd.le, not_le_of_gt hd, not_lt_of_ge hd.le, false_and, and_false,
      or_false, and_true]
    simp only [true_and, not_and_or, not_lt]
    omega

private theorem side_interior_eq_preimage (T : Triangle) :
    interior T = embed ⁻¹' _root_.interior (LatticeTriangle.triangle T.a T.b T.c) :=
  (side_interior_eq T).trans
    (LatticeTriangle.count_and_geometry (triangle_det_ne_zero T)).1

private theorem side_boundary_eq_preimage (T : Triangle) :
    boundary T = embed ⁻¹' frontier (LatticeTriangle.triangle T.a T.b T.c) :=
  (side_boundary_eq T).trans
    (LatticeTriangle.count_and_geometry (triangle_det_ne_zero T)).2.1

private theorem actual_boundary_count : BoundaryCount := by
  intro T
  simpa only [B, side_boundary_eq T, lattice_edgeContent] using
    (LatticeTriangle.count_and_geometry (triangle_det_ne_zero T)).2.2.2

private theorem actual_triangle_pick : TrianglePick := by
  intro T
  simpa only [I, B, side_interior_eq T, side_boundary_eq T, triangle_det] using
    (LatticeTriangle.count_and_geometry (triangle_det_ne_zero T)).2.2.1.2.2

/-- The convex hull in the real plane of the three lattice vertices. -/
def Triangle.region (T : Triangle) : Set (ℝ × ℝ) :=
  LatticeTriangle.triangle T.a T.b T.c

/-- The number of integer points in the Euclidean frontier. -/
noncomputable def Triangle.boundaryCount (T : Triangle) : ℕ :=
  (embed ⁻¹' frontier T.region).ncard

/-- The number of integer points in the Euclidean interior. -/
noncomputable def Triangle.interiorCount (T : Triangle) : ℕ :=
  (embed ⁻¹' _root_.interior T.region).ncard

/-- The realizing triangle exists, and all realizing triangles have collinear interior
lattice points. Positivity of the count is supplied by the classification theorem. -/
def B6Collinear (k : ℕ) : Prop :=
  ∃ T : Triangle, T.boundaryCount = 6 ∧ T.interiorCount = k ∧
    ∀ U : Triangle, U.boundaryCount = 6 → U.interiorCount = k →
      Collinear ℝ (embed '' (embed ⁻¹' _root_.interior U.region))

private theorem boundaryCount_eq (T : Triangle) : T.boundaryCount = B T :=
  congrArg Set.ncard (side_boundary_eq_preimage T).symm

private theorem interiorCount_eq (T : Triangle) : T.interiorCount = I T :=
  congrArg Set.ncard (side_interior_eq_preimage T).symm

private theorem embed_sub (p q : Point) : embed (p - q) = embed p - embed q := by
  ext <;> simp [embed]

private theorem embed_injective : Function.Injective embed := by
  intro p q h
  exact Prod.ext (Int.cast_inj.mp (congrArg Prod.fst h)) (Int.cast_inj.mp (congrArg Prod.snd h))

private theorem real_collinear_iff (s : Set Point) :
    Collinear ℝ (embed '' s) ↔ CollinearSet s := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  have det_zero_iff (x y z : Point) :
      det (embed y - embed x) (embed z - embed x) = 0 ↔
      (y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1) = 0 := by
    rw [← embed_sub, ← embed_sub, det_embed_int]
    exact Int.cast_eq_zero
  constructor
  · rintro ⟨p, v, h⟩ x hx y hy z hz
    obtain ⟨a, ha⟩ := h (embed x) ⟨x, hx, rfl⟩
    obtain ⟨b, hb⟩ := h (embed y) ⟨y, hy, rfl⟩
    obtain ⟨c, hc⟩ := h (embed z) ⟨z, hz, rfl⟩
    apply (det_zero_iff x y z).mp
    rw [ha, hb, hc]
    simp only [vadd_eq_add, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro h
    by_cases pair : ∃ x ∈ s, ∃ y ∈ s, x ≠ y
    · obtain ⟨x, hx, y, hy, hxy⟩ := pair
      refine ⟨embed x, embed y - embed x, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hd := (det_zero_iff x y z).mpr (h x hx y hy z hz)
      let u := embed y - embed x
      let w := embed z - embed x
      have hu : u ≠ 0 := sub_ne_zero.mpr (fun e => hxy (embed_injective e.symm))
      change u.1 * w.2 - u.2 * w.1 = 0 at hd
      have proportional : ∃ r : ℝ, w = r • u := by
        by_cases h₁ : u.1 = 0
        · have h₂ : u.2 ≠ 0 := fun h₂ => hu (Prod.ext h₁ h₂)
          have hw : w.1 = 0 := by
            rw [h₁, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
            exact hd.resolve_left h₂
          refine ⟨w.2 / u.2, Prod.ext ?_ ?_⟩
          · simp [hw, h₁]
          · exact (div_mul_cancel₀ _ h₂).symm
        · refine ⟨w.1 / u.1, Prod.ext ?_ ?_⟩
          · exact (div_mul_cancel₀ _ h₁).symm
          · change w.2 = w.1 / u.1 * u.2
            rw [div_mul_eq_mul_div, eq_div_iff h₁, mul_comm w.2, mul_comm w.1]
            exact sub_eq_zero.mp hd
      obtain ⟨r, hr⟩ := proportional
      exact ⟨r, by simpa only [w, vadd_eq_add] using (sub_eq_iff_eq_add.mp hr)⟩
    · by_cases empty : s = ∅
      · simp [empty]
      · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
        refine ⟨embed x, 0, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        have hxy : x = y := by
          by_contra hxy
          exact pair ⟨x, hx, y, hy, hxy⟩
        exact ⟨0, by simp [hxy]⟩

private theorem b6_collinear_eq_signed (k : ℕ) : B6Collinear k ↔ SideB6Collinear k := by
  simp only [B6Collinear, SideB6Collinear, boundaryCount_eq, interiorCount_eq, Triangle.region,
    ← side_interior_eq_preimage, real_collinear_iff]

/-- A positive integer is B6-collinear exactly when it is one or two. -/
theorem b6_collinear_iff_unconditional (k : ℕ) (hk : 0 < k) :
    B6Collinear k ↔ k = 1 ∨ k = 2 :=
  (b6_collinear_eq_signed k).trans
    (b6_collinear_iff actual_boundary_count actual_triangle_pick k hk)

/-- A positive interior count is realized with six boundary points exactly in the
even class or the class one modulo three. -/
theorem b6_interior_count_exists_iff_unconditional (k : ℕ) (hk : 0 < k) :
    (∃ T : Triangle, T.boundaryCount = 6 ∧ T.interiorCount = k) ↔ k % 2 = 0 ∨ k % 3 = 1 := by
  simpa only [boundaryCount_eq, interiorCount_eq] using
    feasible_b6_iff actual_boundary_count actual_triangle_pick k hk

end D5.S3.Arith.Lattices.B6CollinearClassification
