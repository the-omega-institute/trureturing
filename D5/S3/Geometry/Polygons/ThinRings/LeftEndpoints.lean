/- GID: D5/S3/Geometry/Polygons/ThinRings/LeftEndpoints
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/LeftEndpoints
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integral generator representations of the rounded left endpoints. -/

module

public import D5.S3.Geometry.Polygons.MehrdadThinRing
import all D5.S3.Geometry.Polygons.ThinRings.FacetProfiles
import all D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows
import all D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk
import all D5.S3.Geometry.Polygons.ThinRings.VertexCounts
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-! Integral generator representations of the rounded left endpoints. -/

open scoped BigOperators Pointwise

namespace MehrdadAllRadii
open MehrdadThinRing
abbrev P := ℤ × ℤ
abbrev R := ℝ × ℝ

def dot (u v : P) : ℤ := u.1 * v.1 + u.2 * v.2
def eval (u : P) (z : R) : ℝ := (u.1 : ℝ) * z.1 + (u.2 : ℝ) * z.2

theorem eval_embed (u v : P) : eval u (embed v) = (dot u v : ℝ) := by
  simp [eval, dot, embed]

theorem eval_add (u : P) (x y : R) : eval u (x + y) = eval u x + eval u y := by
  dsimp [eval]
  ring

theorem eval_smul (u : P) (t : ℝ) (z : R) : eval u (t • z) = t * eval u z := by
  simp [eval, smul_eq_mul]
  ring

theorem eval_sum (u : P) (s : Finset P) (z : P → R) :
    eval u (∑ d ∈ s, z d) = ∑ d ∈ s, eval u (z d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval]
  | insert d s hd ih => simp [Finset.sum_insert hd, eval_add, ih]

theorem embed_add (x y : P) : embed (x + y) = embed x + embed y := by
  ext <;> simp [embed]

theorem embed_smul (a : ℤ) (d : P) : embed (a • d) = (a : ℝ) • embed d := by
  ext <;> simp [embed, smul_eq_mul]

theorem embed_sum (s : Finset P) (f : P → P) :
    embed (∑ d ∈ s, f d) = ∑ d ∈ s, embed (f d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embed]
  | insert d s hd ih => simp [Finset.sum_insert hd, embed_add, ih]

theorem real_coefficients {n : ℕ} {z : R} (hz : z ∈ hull n) :
    ∃ c : P → ℝ, (∀ d ∈ directions n, 0 ≤ c d ∧ c d ≤ capacity n d) ∧
      z = embed (origin n) + ∑ d ∈ directions n, c d • embed d := by
  change z ∈ {embed (origin n)} + ∑ d ∈ directions n,
    segment ℝ 0 (embed (capacity n d • d)) at hz
  obtain ⟨o, ho, v, hv, rfl⟩ := Set.mem_add.mp hz
  change o = embed (origin n) at ho
  subst o
  obtain ⟨g, hg, rfl⟩ := (Set.mem_finsetSum _ _ _).mp hv
  have exists_t (d : P) (hd : d ∈ directions n) :
      ∃ t ∈ Set.Icc (0 : ℝ) 1, g d = t • ((capacity n d : ℝ) • embed d) := by
    have h := hg hd
    rw [segment_eq_image' ℝ] at h
    obtain ⟨t, ht, ht'⟩ := h
    refine ⟨t, ht, ?_⟩
    rw [← ht']
    rw [show (capacity n d • d : P) = ((capacity n d : ℕ) : ℤ) • d by rfl, embed_smul]
    simp
  classical
  choose t ht he using exists_t
  let c (d : P) := if hd : d ∈ directions n then t d hd * (capacity n d : ℝ) else 0
  refine ⟨c, fun d hd => ?_, ?_⟩
  · dsimp only [c]
    rw [dite_eq_left hd]
    exact ⟨mul_nonneg (ht d hd).1 (Nat.cast_nonneg _),
      mul_le_of_le_one_left (Nat.cast_nonneg _) (ht d hd).2⟩
  · congr 1
    apply Finset.sum_congr rfl
    intro d hd
    dsimp only [c]
    rw [he d hd, dite_eq_left hd, mul_smul]

def support (n : ℕ) (u : P) : ℤ :=
  dot u (origin n) + ∑ d ∈ directions n, max 0 ((capacity n d : ℤ) * dot u d)

theorem summand_bound {n : ℕ} {d u : P} {t : ℝ} (ht : 0 ≤ t ∧ t ≤ capacity n d) :
    t * (dot u d : ℝ) ≤ (max 0 ((capacity n d : ℤ) * dot u d) : ℤ) := by
  push_cast
  by_cases h : 0 ≤ (dot u d : ℝ)
  · exact (mul_le_mul_of_nonneg_right ht.2 h).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos ht.1 (le_of_not_ge h)).trans (le_max_left _ _)

theorem eval_coefficients (n : ℕ) (u : P) (c : P → ℝ) :
    eval u (embed (origin n) + ∑ d ∈ directions n, c d • embed d) =
      (dot u (origin n) : ℝ) + ∑ d ∈ directions n, c d * (dot u d : ℝ) := by
  simp only [eval_add, eval_sum, eval_embed, eval_smul]

theorem support_bound {n : ℕ} {z : R} (hz : z ∈ hull n) (u : P) :
    eval u z ≤ (support n u : ℝ) := by
  obtain ⟨c, hc, rfl⟩ := real_coefficients hz
  rw [eval_coefficients]
  unfold support
  push_cast
  apply add_le_add_right
  exact Finset.sum_le_sum fun d hd => by exact_mod_cast summand_bound (u := u) (hc d hd)

def endpointCoeff (n : ℕ) (u d : P) : ℤ :=
  if 0 < dot u d ∨ (dot u d = 0 ∧ d.2 < 0) then capacity n d else 0

def point (n : ℕ) (c : P → ℤ) : P := origin n + ∑ d ∈ directions n, c d • d

theorem point_rep {n : ℕ} {c : P → ℤ}
    (hc : ∀ d ∈ directions n, 0 ≤ c d ∧ c d ≤ capacity n d) :
    IntegralRepresentation n (point n c) := ⟨c, hc, rfl⟩

theorem endpointCoeff_bounds (n : ℕ) (u d : P) :
    0 ≤ endpointCoeff n u d ∧ endpointCoeff n u d ≤ capacity n d := by
  unfold endpointCoeff
  split <;> omega

theorem endpointCoeff_eval (n : ℕ) (u d : P) :
    endpointCoeff n u d * dot u d = max 0 ((capacity n d : ℤ) * dot u d) := by
  unfold endpointCoeff
  split
  · rename_i h
    rcases h with h | ⟨h, _⟩
    · exact (max_eq_right (mul_nonneg (Int.natCast_nonneg _) h.le)).symm
    · simp [h]
  · rename_i h
    have hle : dot u d ≤ 0 := le_of_not_gt (fun h' => h (Or.inl h'))
    simp [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hle)]

theorem endpoint_support (n : ℕ) (u : P) :
    eval u (embed (point n (endpointCoeff n u))) = (support n u : ℝ) := by
  simp only [point, embed_add, embed_sum, embed_smul, eval_coefficients, support, Int.cast_add,
    Int.cast_sum, ← Int.cast_mul, endpointCoeff_eval]

theorem endpoint_mem (n : ℕ) (u : P) : embed (point n (endpointCoeff n u)) ∈ hull n :=
  integralRepresentation_mem_hull (point_rep fun d _ => endpointCoeff_bounds n u d)

theorem mem_directions {n : ℕ} {d : P} :
    d ∈ directions n ↔ (0 ≤ d.1 ∧ d.1 ≤ n) ∧ (-(n : ℤ) ≤ d.2 ∧ d.2 ≤ n) ∧
      (0 < d.1 ∨ 0 < d.2) ∧ d.1.natAbs.Coprime d.2.natAbs := by
  simp [directions, and_assoc]

open MehrdadZonotopeRows MehrdadFacets in
theorem walk_left_support {n : ℕ} (hn : 1 ≤ n) {d : Direction} (hd : d ∈ generators n)
    {y : ℝ} (hy : prefixHeight n (cost d) ≤ y) (hy' : y ≤ throughHeight n (cost d)) :
    eval (-(d.2 : ℤ), d.1) (walkLine n (cost d) y, y) =
      (support n (-(d.2 : ℤ), d.1) : ℝ) := by
  let u : P := (-(d.2 : ℤ), d.1)
  have hmem : (walkLine n (cost d) y, y) ∈ hull n := (left_walk_edge hn hy hy').1
  apply le_antisymm (support_bound hmem u)
  let A := embed (point n (endpointCoeff n u))
  have hA := endpoint_mem n u
  have he := endpoint_support n u
  change eval u A = _ at he
  rw [← he]
  have h := ((mem_hull_iff_walk_halfplanes hn A.1 A.2).mp hA).2 d hd |>.1
  have hb : (0 : ℝ) < d.2 := by exact_mod_cast (mem_generators.mp hd).2.2.1
  have hs : (cost d - 1) * (d.2 : ℝ) = d.1 := by
    unfold cost
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_left h hb.le
  simp only [eval, u, Int.cast_neg, Int.cast_natCast]
  unfold walkLine at hmul ⊢
  linear_combination hmul - (A.2 - y) * hs

private theorem coefficients_at_support {n : ℕ} {u : P} {z : R}
    (hz : z ∈ hull n) (hs : eval u z = (support n u : ℝ)) :
    ∃ c : P → ℝ, (∀ d ∈ directions n, 0 ≤ c d ∧ c d ≤ capacity n d) ∧
      z = embed (origin n) + ∑ d ∈ directions n, c d • embed d ∧
      ∀ d ∈ directions n, dot u d ≠ 0 → c d = endpointCoeff n u d := by
  obtain ⟨c, hc, hrep⟩ := real_coefficients hz
  refine ⟨c, hc, hrep, ?_⟩
  rw [hrep, eval_coefficients, support] at hs
  push_cast at hs
  have hs' : (∑ d ∈ directions n, c d * (dot u d : ℝ)) =
      ∑ d ∈ directions n, max 0 ((capacity n d : ℝ) * (dot u d : ℝ)) := add_left_cancel hs
  have hb : ∀ d ∈ directions n,
      c d * (dot u d : ℝ) ≤ max 0 ((capacity n d : ℝ) * (dot u d : ℝ)) := by
    intro d hd
    exact_mod_cast summand_bound (u := u) (hc d hd)
  intro d hd hne
  have he := (Finset.sum_eq_sum_iff_of_le hb).mp hs' d hd
  have hn : (dot u d : ℝ) ≠ 0 := by exact_mod_cast hne
  rcases lt_or_gt_of_ne hne with hn' | hp'
  · have hn'' : (dot u d : ℝ) < 0 := by exact_mod_cast hn'
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn''.le)] at he
    have hc0 := (mul_eq_zero.mp he).resolve_right hn
    simp [endpointCoeff, not_lt.mpr hn'.le, hne, hc0]
  · have hp'' : 0 < (dot u d : ℝ) := by exact_mod_cast hp'
    rw [max_eq_right (mul_nonneg (Nat.cast_nonneg _) hp''.le)] at he
    simp [endpointCoeff, hp', mul_right_cancel₀ hn he]

private theorem primitive_parallel {v j : P} (hv : 0 < v.2)
    (hvg : v.1.natAbs.Coprime v.2.natAbs) (hjg : j.1.natAbs.Coprime j.2.natAbs)
    (h : dot (-v.2,v.1) j = 0) : j = v ∨ j = -v := by
  have h₁ : v.2 * j.1 = j.2 * v.1 := by
    simp [dot] at h
    linarith only [h]
  have h₂ : v.2 * j.2 = j.2 * v.2 := mul_comm _ _
  have hg := congrArg₂ Int.gcd h₁ h₂
  rw [Int.gcd_mul_left, Int.gcd_mul_left] at hg
  simp only [Int.gcd_eq_natAbs, hvg.gcd_eq_one, hjg.gcd_eq_one, mul_one] at hg
  have habs : v.2.natAbs = j.2.natAbs := hg
  have hcases : j.2 = v.2 ∨ j.2 = -v.2 := by omega
  rcases hcases with hc | hc
  · left
    apply Prod.ext _ hc
    rw [hc] at h₁
    exact mul_left_cancel₀ hv.ne' h₁
  · right
    apply Prod.ext _ hc
    rw [hc, neg_mul, ← mul_neg] at h₁
    exact mul_left_cancel₀ hv.ne' h₁

private theorem directions_ne_neg {n : ℕ} {i j : P}
    (hi : i ∈ directions n) (hj : j ∈ directions n) : i ≠ -j := by
  intro h
  subst i
  have ha := mem_directions.mp hi
  have hb := mem_directions.mp hj
  simp only [Prod.fst_neg, Prod.snd_neg] at ha
  omega

private theorem update_point {n : ℕ} {c : P → ℤ} {j : P} (hj : j ∈ directions n) (t : ℤ) :
    point n (Function.update c j (c j + t)) = point n c + t • j := by
  unfold point
  rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj]
  have he : (∑ d ∈ (directions n).erase j, Function.update c j (c j + t) d • d) =
      ∑ d ∈ (directions n).erase j, c d • d := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Function.update_of_ne (Finset.mem_erase.mp hd).1]
  rw [he, Function.update_self, add_zsmul]
  abel

private theorem endpoint_line {n : ℕ} {v j : P} (hv : 0 < v.2) (hj : j ∈ directions n)
    (hor : j = v ∨ j = -v) {z : R} (hz : z ∈ hull n)
    (hs : eval (-v.2,v.1) z = (support n (-v.2,v.1) : ℝ)) :
    let u : P := (-v.2,v.1)
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ capacity n j ∧
      z = embed (point n (endpointCoeff n u)) + t • embed v := by
  let u : P := (-v.2,v.1)
  obtain ⟨c, hc, hrep, hfixed⟩ := coefficients_at_support hz hs
  have hjg := (mem_directions.mp hj).2.2.2
  have hvg : v.1.natAbs.Coprime v.2.natAbs := by
    rcases hor with h | h <;> simpa [h] using hjg
  have others : ∀ d ∈ (directions n).erase j, c d = endpointCoeff n u d := by
    intro d hd
    obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hd
    apply hfixed d hd
    intro h0
    rcases primitive_parallel hv hvg (mem_directions.mp hd).2.2.2 h0 with h | h <;>
      rcases hor with hjv | hjv
    · exact hne (h.trans hjv.symm)
    · apply directions_ne_neg hd hj
      rw [h, hjv, neg_neg]
    · apply directions_ne_neg hd hj
      rw [h, hjv]
    · exact hne (h.trans hjv.symm)
  rw [hrep]
  simp only [point, embed_add, embed_sum, embed_smul]
  rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj]
  have hsum : (∑ d ∈ (directions n).erase j, c d • embed d) =
      ∑ d ∈ (directions n).erase j, (endpointCoeff n u d : ℝ) • embed d :=
    Finset.sum_congr rfl (fun d hd => by rw [others d hd])
  rw [hsum]
  have hzero : dot u j = 0 := by
    rcases hor with h | h <;> rw [h] <;> simp [dot, u] <;> ring
  by_cases h : j.2 < 0
  · have hjv : j = -v := hor.resolve_left (fun he => by rw [he] at h; omega)
    have hc' := hc j hj
    have he : endpointCoeff n u j = capacity n j := by simp [endpointCoeff, hzero, h]
    refine ⟨(capacity n j : ℝ) - c j, sub_nonneg.mpr hc'.2, sub_le_self _ hc'.1, ?_⟩
    rw [he]
    have hneg : embed j = -embed v := by rw [hjv]; ext <;> simp [embed]
    simp only [hneg, Int.cast_natCast, smul_neg, sub_smul]
    abel
  · have hjv : j = v := hor.resolve_right (fun he => by rw [he] at h; simp at h; omega)
    have he : endpointCoeff n u j = 0 := by simp [endpointCoeff, hzero, h]
    refine ⟨c j, (hc j hj).1, (hc j hj).2, ?_⟩
    rw [he, Int.cast_zero, zero_smul, add_zero, hjv]
    abel

open MehrdadFacets in
private theorem canonical_upward {n : ℕ} {d : Direction} (hd : d ∈ generators n) :
    ∃ j ∈ directions n, j = (d.1, (d.2 : ℤ)) ∨ j = -(d.1, (d.2 : ℤ)) := by
  obtain ⟨ha, hb, hc, he, hg⟩ := mem_generators.mp hd
  by_cases h : 0 ≤ d.1
  · refine ⟨(d.1,(d.2 : ℤ)), mem_directions.mpr ?_, Or.inl rfl⟩
    exact ⟨⟨h, hb⟩, ⟨by omega, by omega⟩, Or.inr (by omega), by simpa using hg⟩
  · refine ⟨(-d.1,-(d.2 : ℤ)), mem_directions.mpr ?_, Or.inr rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl (by omega), by simpa using hg⟩

private theorem rounded_residue {n : ℕ} {v : P} (hv : 0 < v.2)
    (hvx : -(n : ℤ) ≤ v.1 ∧ v.1 ≤ n) (hvy : v.2 ≤ n)
    (hvg : v.1.natAbs.Coprime v.2.natAbs) {t : ℝ} (ht : 0 ≤ t ∧ t < 1)
    {y : ℤ} (hy : (y : ℝ) = t * (v.2 : ℝ)) :
    let r : P := (⌈t * (v.1 : ℝ)⌉, y)
    let u : P := (-v.2,v.1)
    r = 0 ∨ ∃ d ∈ directions n, ∃ b : ℤ,
      0 < b.natAbs ∧ b.natAbs ≤ capacity n d ∧ dot u d ≠ 0 ∧
      (b > 0 ↔ dot u d < 0) ∧ r = b • d := by
  let r : P := (⌈t * (v.1 : ℝ)⌉, y)
  let u : P := (-v.2,v.1)
  have hvr : (0 : ℝ) < v.2 := by exact_mod_cast hv
  have h₀ : 0 ≤ y := by exact_mod_cast (hy ▸ mul_nonneg ht.1 hvr.le : 0 ≤ (y : ℝ))
  have h₁ : y < v.2 := by
    have : (y : ℝ) < (v.2 : ℝ) := by
      rw [hy]
      simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 hvr
    exact_mod_cast this
  by_cases h : y = 0
  · left
    have ht0 : t = 0 := by
      have hh : t * (v.2 : ℝ) = 0 := by simpa [h] using hy.symm
      exact (mul_eq_zero.mp hh).resolve_right hvr.ne'
    simp [ht0, h]
  right
  have hypos : 0 < y := lt_of_le_of_ne h₀ (Ne.symm h)
  have hx : -(n : ℤ) ≤ r.1 ∧ r.1 ≤ n := by
    have hleft : (-(n : ℤ) : ℝ) ≤ t * (v.1 : ℝ) := by
      have hneg : (-(n : ℤ) : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast hvx.1
      have hn : (-(n : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show -(n : ℤ) ≤ 0 by omega)
      calc
        _ ≤ t * (-(n : ℤ) : ℝ) := by
          simpa using (mul_le_mul_of_nonpos_right ht.2.le hn)
        _ ≤ _ := mul_le_mul_of_nonneg_left hneg ht.1
    have hright : t * (v.1 : ℝ) ≤ (n : ℝ) := by
      calc
        _ ≤ t * (n : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hvx.2) ht.1
        _ ≤ _ := by simpa using (mul_le_mul_of_nonneg_right ht.2.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
    refine ⟨?_, Int.ceil_le.mpr hright⟩
    exact_mod_cast (hleft.trans (Int.le_ceil _))
  have hdet : dot u r ≤ 0 := by
    have hc := mul_le_mul_of_nonneg_left (Int.le_ceil (t * (v.1 : ℝ))) hvr.le
    have hr : (dot u r : ℝ) ≤ 0 := by
      simp [dot, u, r, hy]
      nlinarith only [hc]
    exact_mod_cast hr
  have hgy : 0 < Int.gcd r.1 y := by
    apply Nat.pos_of_ne_zero
    intro hzero
    exact hypos.ne' (Int.gcd_eq_zero_iff.mp hzero).2
  obtain ⟨k, a, b, hk, hab, ha, hb⟩ := Int.exists_gcd_one' hgy
  let e : P := (a,b)
  have hkI : (0 : ℤ) < k := by exact_mod_cast hk
  have hbpos : 0 < b := pos_of_mul_pos_left (hb ▸ hypos) hkI.le
  have he : r = (k : ℤ) • e := Prod.ext (by simpa [e, mul_comm] using ha)
    (by simpa [e, r, mul_comm] using hb)
  have hg : e.1.natAbs.Coprime e.2.natAbs := hab
  have hdetmul : dot u r = (k : ℤ) * dot u e := by rw [he]; simp [dot]; ring
  have hdet' : dot u e < 0 := by
    have hle : dot u e ≤ 0 := by
      by_contra hh
      have hh' : 0 < (k : ℤ) * dot u e := mul_pos hkI (lt_of_not_ge hh)
      omega
    refine lt_of_le_of_ne hle ?_
    intro hz
    rcases primitive_parallel (v := v) (j := e) hv hvg hg hz with hv' | hv'
    · have hbv : b = v.2 := congrArg Prod.snd hv'
      have hge := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k by omega) hbpos.le
      rw [mul_one, ← hb] at hge
      omega
    · have hbv : b = -v.2 := congrArg Prod.snd hv'
      omega
  have hka : k * a.natAbs ≤ n := by
    have hh := congrArg Int.natAbs ha
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at hh
    omega
  have hkb : k * b.natAbs ≤ n := by
    have hh := congrArg Int.natAbs hb
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at hh
    omega
  have han : a.natAbs ≤ n := (by simpa using Nat.mul_le_mul_right a.natAbs hk : a.natAbs ≤ k * a.natAbs).trans hka
  have hbn : b.natAbs ≤ n := (by simpa using Nat.mul_le_mul_right b.natAbs hk : b.natAbs ≤ k * b.natAbs).trans hkb
  have hm : k ≤ n / max a.natAbs b.natAbs := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    rcases le_total a.natAbs b.natAbs with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  by_cases ha' : 0 ≤ a
  · have hd : e ∈ directions n := mem_directions.mpr (by
      change (0 ≤ a ∧ a ≤ n) ∧ (-(n : ℤ) ≤ b ∧ b ≤ n) ∧ (0 < a ∨ 0 < b) ∧ _
      exact ⟨⟨ha', by omega⟩, ⟨by omega, by omega⟩, Or.inr hbpos, hg⟩)
    exact ⟨e, hd, (k : ℤ), by simpa using hk, by simpa [e, capacity] using hm,
      hdet'.ne, iff_of_true hkI hdet', he⟩
  · have hd : -e ∈ directions n := mem_directions.mpr (by
      simp only [e, Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Or.inl (by omega), hab⟩)
    have hpos : 0 < dot u (-e) := by
      have hneg : dot u (-e) = -dot u e := by simp [dot]; ring
      omega
    exact ⟨-e, hd, -(k : ℤ), by simpa using hk, by simpa [e, capacity] using hm,
      hpos.ne', iff_of_false (by omega) (not_lt.mpr hpos.le), by simpa using he⟩

private theorem add_upward_steps {n : ℕ} {v j : P} (hv : 0 < v.2)
    (hj : j ∈ directions n) (hor : j = v ∨ j = -v)
    {k : ℤ} (hk : 0 ≤ k ∧ k ≤ capacity n j) :
    let u : P := (-v.2,v.1)
    let A := point n (endpointCoeff n u)
    ∃ c : P → ℤ, (∀ d ∈ directions n, 0 ≤ c d ∧ c d ≤ capacity n d) ∧
      point n c = A + k • v ∧
      ∀ d, dot u d ≠ 0 → c d = endpointCoeff n u d := by
  let u : P := (-v.2,v.1)
  have hz : dot u j = 0 := by
    rcases hor with he | he <;> rw [he] <;> simp [dot, u] <;> ring
  suffices ∃ l : ℤ, l • j = k • v ∧
      (0 ≤ endpointCoeff n u j + l ∧ endpointCoeff n u j + l ≤ capacity n j) by
    obtain ⟨l, hl, hb⟩ := this
    refine ⟨Function.update (endpointCoeff n u) j (endpointCoeff n u j + l), ?_, ?_, ?_⟩
    · intro d hd
      by_cases h : d = j
      · subst d
        simpa using hb
      · simpa [Function.update_of_ne h] using endpointCoeff_bounds n u d
    · rw [update_point hj, hl]
    · intro d hd
      apply Function.update_of_ne
      intro he
      exact hd (by subst d; exact hz)
  rcases hor with h | h
  · have hnon : ¬ j.2 < 0 := by rw [h]; omega
    refine ⟨k, by rw [h], ?_⟩
    simpa [endpointCoeff, hz, hnon] using hk
  · have hneg : j.2 < 0 := by rw [h]; simp; omega
    refine ⟨-k, by simp [h], ?_⟩
    simp [endpointCoeff, hz, hneg]
    omega

private theorem add_residue {n : ℕ} {u d : P} {c : P → ℤ} (hd : d ∈ directions n)
    (hc : ∀ e ∈ directions n, 0 ≤ c e ∧ c e ≤ capacity n e)
    (he : c d = endpointCoeff n u d) {b : ℤ}
    (_hb : 0 < b.natAbs) (hb' : b.natAbs ≤ capacity n d)
    (hnz : dot u d ≠ 0) (hsign : b > 0 ↔ dot u d < 0) :
    IntegralRepresentation n (point n c + b • d) := by
  rw [← update_point hd]
  apply point_rep
  intro e he'
  by_cases h : e = d
  · subst e
    rw [Function.update_self, he]
    rcases lt_or_gt_of_ne hnz with hneg | hpos
    · have hbp := hsign.mpr hneg
      simp [endpointCoeff, hnz, not_lt.mpr hneg.le]
      omega
    · have hbp : ¬ 0 < b := by
        intro hh
        exact hpos.not_gt (hsign.mp hh)
      simp [endpointCoeff, hpos]
      omega
  · simpa [Function.update_of_ne h] using hc e he'

open MehrdadFacets in
/-- The rounded leftmost lattice point on each integer row admits integral generator
coefficients. Round down the edge coefficient, then use the primitive direction of
the rounded residue on the inward side of the supporting line. -/
theorem left_endpoint_integral {n : ℕ} (hn : 1 ≤ n) {y : ℤ}
    (hy : 0 ≤ y) (hy' : y ≤ width n) :
    IntegralRepresentation n (row n (diagonalLevel n) y, y) := by
  have hyR : 0 ≤ (y : ℝ) := by exact_mod_cast hy
  have hyR' : (y : ℝ) ≤ width n := by exact_mod_cast hy'
  obtain ⟨d, hd, hd₀, hd₁⟩ := MehrdadZonotopeRows.left_walk_covers hn hyR hyR'
  obtain ⟨j, hj, hor⟩ := canonical_upward hd
  let v : P := (d.1,d.2)
  let x : ℝ := MehrdadZonotopeRows.walkLine n (cost d) y
  have hv : 0 < v.2 := by
    change 0 < (d.2 : ℤ)
    exact_mod_cast (Nat.zero_lt_of_lt (mem_generators.mp hd).2.2.1)
  have hz : (x, (y : ℝ)) ∈ hull n := (MehrdadZonotopeRows.left_walk_edge hn hd₀ hd₁).1
  obtain ⟨t, ht0, ht1, hline⟩ := endpoint_line hv hj hor hz (walk_left_support hn hd hd₀ hd₁)
  let k : ℤ := ⌊t⌋
  let t' : ℝ := t - k
  have hk : 0 ≤ k ∧ k ≤ capacity n j := by
    refine ⟨Int.floor_nonneg.mpr ht0, ?_⟩
    exact_mod_cast ((Int.floor_le t).trans ht1)
  have ht' : 0 ≤ t' ∧ t' < 1 := ⟨sub_nonneg.mpr (Int.floor_le t), by
    have h := Int.lt_floor_add_one t
    dsimp [t']; linarith⟩
  obtain ⟨c, hc, hpoint, hfixed⟩ := add_upward_steps (v := v) hv hj hor hk
  have hline' : (x, (y : ℝ)) = embed (point n c) + t' • embed v := by
    rw [hpoint, embed_add, embed_smul, hline]
    dsimp [t']
    rw [sub_smul]
    abel
  have hxy := congrArg Prod.fst hline'
  have hyy := congrArg Prod.snd hline'
  change x = ((point n c).1 : ℝ) + t' * (v.1 : ℝ) at hxy
  change (y : ℝ) = ((point n c).2 : ℝ) + t' * (v.2 : ℝ) at hyy
  have hres : ((y - (point n c).2 : ℤ) : ℝ) = t' * (v.2 : ℝ) := by
    push_cast
    linarith only [hyy]
  have hround : (⌈x⌉, y) = point n c + (⌈t' * (v.1 : ℝ)⌉, y - (point n c).2) := by
    apply Prod.ext
    · change ⌈x⌉ = (point n c).1 + ⌈t' * (v.1 : ℝ)⌉
      rw [hxy, Int.ceil_intCast_add]
    · change y = (point n c).2 + (y - (point n c).2)
      omega
  have hrow : row n (diagonalLevel n) y = ⌈x⌉ := by
    obtain ⟨hmem, hmin⟩ := MehrdadZonotopeRows.left_boundary hn ⟨hyR, hyR'⟩
    have hx : x = MehrdadZonotopeRows.supportLevel n - y + excess n y := by
      apply le_antisymm ((MehrdadZonotopeRows.left_walk_edge hn hd₀ hd₁).2 _ hmem) (hmin _ hz)
    rw [hx, MehrdadZonotopeRows.supportLevel_eq hn]
    unfold row
    rw [← Int.cast_sub, Int.ceil_intCast_add]
  obtain ⟨ha, hb, _, hdN, hg⟩ := mem_generators.mp hd
  have hvN : v.2 ≤ (n : ℤ) := by
    change (d.2 : ℤ) ≤ (n : ℤ)
    exact_mod_cast hdN
  have hvg : v.1.natAbs.Coprime v.2.natAbs := by simpa [v] using hg
  rw [hrow, hround]
  rcases rounded_residue hv ⟨ha,hb⟩ hvN hvg ht' hres with he | ⟨e, he, b, hb0, hbN, hnz, hsign, hrep⟩
  · rw [he, add_zero]
    exact point_rep hc
  · rw [hrep]
    exact add_residue he hc (hfixed e hnz) hb0 hbN hnz hsign

end MehrdadAllRadii
