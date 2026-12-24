/- GID: D5/S3/Geometry/Polygons/WeightedReflexivity/MarginInequalities
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Feasible integer quadratic inequalities preserve determinant signs and leftmost margins. -/

import D5.S3.Geometry.Polygons.WeightedReflexivity.FiniteGrid
import D5.S3.Geometry.Polygons.WeightedReflexivity.Polygonalization
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Feasible integer quadratic inequalities preserve determinant signs and leftmost margins. -/

section

namespace ReflexivityWalk

open Finset

def leftmostZero {m : ℕ} (p : Fin (m+1) → Pt66) : Prop :=
  ∀ i : Fin (m+1), i.val ≠ 0 → (p 0).1 < (p i).1

def orientationLaw (m : ℕ) : Prop :=
  ∀ p : Fin (m+1) → Pt66, general66 p → leftmostZero p →
    ∀ σ : Equiv.Perm (Fin (m+1)), simple66 (p ∘ σ) →
      twiceArea66 (p ∘ σ) ≠ 0 ∧
        (atLeftTurnsPositive (realSigns p) σ ↔ 0 < twiceArea66 (p ∘ σ))

def boundedUnitMargins (m R : ℕ) : Prop :=
  ∀ p : Fin (m+1) → Pt66, general66 p → leftmostZero p →
    ∃ q : Fin (m+1) → Pt66,
      realSigns q = realSigns p ∧
      (∀ i, |(q i).1| ≤ (R : ℝ) ∧ |(q i).2| ≤ (R : ℝ)) ∧
      (∀ i j, i.val = 0 → j.val ≠ 0 → (q i).1 + 1 ≤ (q j).1) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → 1 ≤ |turn66 (q i) (q j) (q k)|)

theorem grid_leftmost {m w : ℕ} (q : Fin (m+1) → Grid66 w)
    (hq : valid66 q = true) : leftmostZero (gridInReal ∘ q) := by
  intro i hi
  have hh := (decide_eq_true_eq.mp hq).1 0 i rfl hi
  change ((q 0).1.val : ℝ) < ((q i).1.val : ℝ)
  exact_mod_cast hh

theorem general_parabola (n : ℕ) :
    general66 (fun i : Fin n => ((i.val : ℝ), (i.val : ℝ)^2)) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    have hh : (i.val : ℝ) = (j.val : ℝ) := congrArg Prod.fst h
    exact Fin.ext (by exact_mod_cast hh)
  intro i j k hij hik hjk
  have hreal {a b : Fin n} (h : a ≠ b) : (a.val : ℝ) ≠ (b.val : ℝ) := by
    intro hh
    exact h (Fin.ext (by exact_mod_cast hh))
  have he : turn66 ((i.val : ℝ), (i.val : ℝ)^2)
    ((j.val : ℝ), (j.val : ℝ)^2) ((k.val : ℝ), (k.val : ℝ)^2) =
    ((j.val : ℝ) - i.val) * ((k.val : ℝ) - i.val) * ((k.val : ℝ) - j.val) := by
    unfold turn66
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hreal (Ne.symm hij)))
    (sub_ne_zero.mpr (hreal (Ne.symm hik)))) (sub_ne_zero.mpr (hreal (Ne.symm hjk)))

theorem grid_represents_minimum (m R : ℕ) (hm : 2 ≤ m) (hR : 1 ≤ R)
    (orient : orientationLaw m) (bounded : boundedUnitMargins m R)
    (p : Fin (m+1) → Pt66) (hp : general66 p) :
    ∃ q : Fin (m+1) → Grid66 (128*R^2), valid66 q = true ∧
      ∀ l, isMinimum (gridInReal ∘ q) l → isMinimum p l := by
  obtain ⟨t,ht⟩ := exists_distinct_horizontal p hp.1
  let p' := shear t ∘ p
  have hp' : general66 p' := general_shear p hp t
  obtain ⟨ρ,hρ⟩ := reindex_leftmost p' ht
  let r := p' ∘ ρ
  have hr : general66 r := by
    refine ⟨hp'.1.comp ρ.injective, ?_⟩
    intro i j k hij hik hjk
    exact hp'.2 _ _ _ (ρ.injective.ne hij) (ρ.injective.ne hik) (ρ.injective.ne hjk)
  have hleft : leftmostZero r := hρ
  obtain ⟨s,hsg,hbound,hgap,hmargin⟩ := bounded r hr hleft
  let q : Fin (m+1) → Grid66 (128*R^2) := fun i => roundGrid R (s i) (hbound i)
  have checked := valid_roundGrid hR s hbound hgap hmargin
  have hq : valid66 q = true := checked.1
  refine ⟨q,hq,fun l hl => ?_⟩
  have hqgen := grid_general (by omega : 3 ≤ m+1) q hq
  have hqleft := grid_leftmost q hq
  have hs : realSigns (gridInReal ∘ q) = realSigns r :=
    (gridInReal_signs q).trans (checked.2.trans hsg)
  apply (minimum_shear p t).mp
  apply (minimum_reindex p' ρ).mp
  exact minimum_under_same_signs (by omega) _ _ hqgen hr hs
    (fun u hu => by rcases hu with rfl | rfl; exacts [orient _ hqgen hqleft, orient _ hr hleft])
    (polygonalize_general hm r hr) hl

theorem grid_case_of_geometry (m R : ℕ) (hm : 2 ≤ m) (hR : 1 ≤ R)
    (orient : orientationLaw m) (bounded : boundedUnitMargins m R) :
    let n := m+1
    let w := 128*R^2
    upper66 n (scan66 n w) ∧ lower66 n (scan66 n w) := by
  classical
  dsimp
  let w := 128*R^2
  have hm' : 3 ≤ m+1 := by omega
  have represent := grid_represents_minimum m R hm hR orient bounded
  obtain ⟨q,hq,_⟩ := represent _ (general_parabola (m+1))
  have hex (r : Fin (m+1) → Grid66 w) (hr : valid66 r = true) :=
    polygonalize_general hm _ (grid_general hm' r hr)
  let score (r : Fin (m+1) → Grid66 w) : ℕ :=
    if h : valid66 r = true then Classical.choose (minimum_exists _ (hex r h)) else 0
  have hscore (r : Fin (m+1) → Grid66 w) (hr : valid66 r = true) :
      isMinimum (gridInReal ∘ r) (score r) := by
    simpa only [score,dite_eq_left hr] using Classical.choose_spec (minimum_exists _ (hex r hr))
  let candidates := (univ : Finset (Fin (m+1) → Grid66 w)).filter fun q => valid66 q = true
  have hcand : candidates.Nonempty := ⟨q, mem_filter.mpr ⟨mem_univ _,hq⟩⟩
  obtain ⟨best,hbest,hmax⟩ := exists_max_image candidates score hcand
  have hv := (mem_filter.mp hbest).2
  have hlocal (r : Fin (m+1) → Grid66 w) (hr : valid66 r = true) (l : ℕ)
      (hl : isMinimum (gridInReal ∘ r) l) : l ≤ score best := by
    rw [minimum_unique hl (hscore r hr)]
    exact hmax r (mem_filter.mpr ⟨mem_univ _,hr⟩)
  have he := scan_achieves_grid_max m w hm' (score best) hex
    (fun r hr => orient _ (grid_general hm' r hr) (grid_leftmost r hr)) hlocal
    ⟨best,hv,hscore best hv⟩
  change upper66 (m+1) (scan66 (m+1) w) ∧ lower66 (m+1) (scan66 (m+1) w)
  rw [he]
  exact bounds_of_grid_max represent
    (fun r hr => ⟨score r,hlocal r hr _ (hscore r hr),hscore r hr⟩)
    ⟨best,hv,grid_general hm' best hv,hscore best hv⟩

end ReflexivityWalk

end

section

namespace ReflexivityWalk

open MvPolynomial

abbrev PointVariables (n : ℕ) := Fin n × Bool
abbrev MarginIndex (n : ℕ) := Fin n × Fin n × Fin n

noncomputable def xVar {n : ℕ} (i : Fin n) : MvPolynomial (PointVariables n) ℤ := X (i,false)
noncomputable def yVar {n : ℕ} (i : Fin n) : MvPolynomial (PointVariables n) ℤ := X (i,true)

noncomputable def turnPolynomial {n : ℕ} (i j k : Fin n) : MvPolynomial (PointVariables n) ℤ :=
  (xVar j - xVar i) * (yVar k - yVar i) - (yVar j - yVar i) * (xVar k - xVar i)

def coordinates {n : ℕ} (p : Fin n → Pt66) (ij : PointVariables n) : ℝ :=
  if ij.2 then (p ij.1).2 else (p ij.1).1

def polynomialValue {n : ℕ} (p : Fin n → Pt66) :
    MvPolynomial (PointVariables n) ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) (coordinates p)

@[simp] theorem polynomialValue_turn {n : ℕ} (p : Fin n → Pt66) (i j k : Fin n) :
    polynomialValue p (turnPolynomial i j k) = turn66 (p i) (p j) (p k) := by
  simp [polynomialValue, turnPolynomial, turn66, xVar, yVar, coordinates]

noncomputable def marginPolynomial {m : ℕ} (s : Signs66 (m+1)) (a : MarginIndex (m+1)) :
    MvPolynomial (PointVariables (m+1)) ℤ :=
  if a.1 = a.2.1 then
    if a.1 = 0 ∧ a.2.2 ≠ 0 then xVar a.2.2 - xVar 0 - 1 else 0
  else if a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2 then
    if s a.1 a.2.1 a.2.2 then turnPolynomial a.1 a.2.1 a.2.2 - 1
    else -turnPolynomial a.1 a.2.1 a.2.2 - 1
  else 0

theorem marginPolynomial_degree {m : ℕ} (s : Signs66 (m+1)) (a : MarginIndex (m+1)) :
    (marginPolynomial s a).totalDegree ≤ 2 := by
  have bound {i j : PointVariables (m+1)} :
      (X i - X j : MvPolynomial (PointVariables (m+1)) ℤ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (by simp)
  have hturn {i j k : Fin (m+1)} : (turnPolynomial i j k).totalDegree ≤ 2 := by
    unfold turnPolynomial
    apply (totalDegree_sub _ _).trans
    apply max_le
    all_goals
      apply (totalDegree_mul _ _).trans
      exact Nat.add_le_add bound bound
  unfold marginPolynomial
  split_ifs
  · apply (totalDegree_sub _ _).trans
    rw [totalDegree_one, max_zero]
    exact bound.trans (by decide)
  · simp
  · apply (totalDegree_sub _ _).trans
    simpa only [totalDegree_one, max_zero] using (hturn (i := a.1) (j := a.2.1) (k := a.2.2))
  · apply (totalDegree_sub _ _).trans
    simpa only [totalDegree_one, max_zero, totalDegree_neg] using
      (hturn (i := a.1) (j := a.2.1) (k := a.2.2))
  · simp

theorem marginPolynomial_values {m : ℕ} (s : Signs66 (m+1)) (p : Fin (m+1) → Pt66) :
    (∀ a, 0 ≤ polynomialValue p (marginPolynomial s a)) ↔
    (∀ j, j ≠ (0 : Fin (m+1)) → (p 0).1 + 1 ≤ (p j).1) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      if s i j k then 1 ≤ turn66 (p i) (p j) (p k) else turn66 (p i) (p j) (p k) ≤ -1) := by
  classical
  have xVal (i : Fin (m+1)) : polynomialValue p (xVar i) = (p i).1 := by
    simp [polynomialValue, xVar, coordinates]
  constructor
  · intro h
    constructor
    · intro j hj
      have hj' := h (0,0,j)
      simp [marginPolynomial, hj, map_sub, xVal] at hj'
      linarith
    · intro i j k hij hik hjk
      have h' := h (i,j,k)
      cases hsign : s i j k <;>
        simp [marginPolynomial, hij,hik,hjk, hsign] at h' ⊢ <;> linarith
  · rintro ⟨hx,ht⟩ ⟨i,j,k⟩
    unfold marginPolynomial
    dsimp
    split_ifs with h1 h2 h3 h4
    · have hp := hx k h2.2
      simp only [map_sub,map_one,xVal]
      linarith
    · simp
    · have hp := ht i j k h1 h3.1 h3.2
      simp only [h4, ite_true] at hp
      simp only [map_sub,map_one,polynomialValue_turn]
      linarith
    · have hp := ht i j k h1 h3.1 h3.2
      simp [h4] at hp
      simp only [map_sub,map_neg,map_one,polynomialValue_turn]
      linarith
    · simp


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open MvPolynomial

private theorem coeff_X_abs {ι : Type*} [DecidableEq ι] (v : ι) (m : ι →₀ ℕ) :
    |(X v : MvPolynomial ι ℤ).coeff m| ≤ 1 := by
  rw [coeff_X]
  split_ifs <;> norm_num

private theorem coeff_XX_abs {ι : Type*} [DecidableEq ι] (v w : ι) (m : ι →₀ ℕ) :
    |(X v * X w : MvPolynomial ι ℤ).coeff m| ≤ 1 := by
  unfold X
  rw [monomial_mul_monomial, coeff_monomial]
  split_ifs <;> norm_num

private theorem coeff_one_abs {ι : Type*} [DecidableEq ι] (m : ι →₀ ℕ) :
    |(1 : MvPolynomial ι ℤ).coeff m| ≤ 1 := by
  rw [coeff_one]
  split_ifs <;> norm_num

private theorem coeff_turn_abs {n : ℕ} (i j k : Fin n) (m : PointVariables n →₀ ℕ) :
    |(turnPolynomial i j k).coeff m| ≤ 8 := by
  unfold turnPolynomial xVar yVar
  simp only [sub_mul, mul_sub, coeff_sub]
  have h1 := coeff_XX_abs (j,false) (k,true) m
  have h2 := coeff_XX_abs (j,false) (i,true) m
  have h3 := coeff_XX_abs (i,false) (k,true) m
  have h4 := coeff_XX_abs (i,false) (i,true) m
  have h5 := coeff_XX_abs (j,true) (k,false) m
  have h6 := coeff_XX_abs (j,true) (i,false) m
  have h7 := coeff_XX_abs (i,true) (k,false) m
  have h8 := coeff_XX_abs (i,true) (i,false) m
  rw [abs_le] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  constructor <;> linarith

theorem marginPolynomial_coeff {m : ℕ} (s : Signs66 (m+1)) (a : MarginIndex (m+1))
    (u : PointVariables (m+1) →₀ ℕ) : |(marginPolynomial s a).coeff u| ≤ 9 := by
  unfold marginPolynomial
  split_ifs
  · unfold xVar
    have h1 := coeff_X_abs (a.2.2,false) u
    have h2 := coeff_X_abs (0,false) u
    have h3 := coeff_one_abs u
    simp only [coeff_sub]
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  · simp
  · have h := coeff_turn_abs a.1 a.2.1 a.2.2 u
    have h1 := coeff_one_abs u
    rw [coeff_sub, abs_le]
    rw [abs_le] at h h1
    constructor <;> linarith
  · have h := coeff_turn_abs a.1 a.2.1 a.2.2 u
    have h1 := coeff_one_abs u
    rw [coeff_sub, coeff_neg, abs_le]
    rw [abs_le] at h h1
    constructor <;> linarith
  · simp


end ReflexivityWalk

end

section

namespace ReflexivityWalk

open MvPolynomial

def weakEffectiveBound (m R : ℕ) : Prop :=
  ∀ family : MarginIndex (m+1) → MvPolynomial (PointVariables (m+1)) ℤ,
    (∀ a, (family a).totalDegree ≤ 2) →
    (∀ a u, |(family a).coeff u| ≤ 9) →
    ∀ p : Fin (m+1) → Pt66,
      (∀ a, 0 ≤ polynomialValue p (family a)) →
      ∃ q : Fin (m+1) → Pt66,
        (∀ i, |(q i).1| ≤ (R : ℝ) ∧ |(q i).2| ≤ (R : ℝ)) ∧
        ∀ a, 0 ≤ polynomialValue q (family a)

theorem bounded_from_weak_effective (m R : ℕ) (h : weakEffectiveBound m R) :
    boundedUnitMargins m R := by
  intro p hp hl
  obtain ⟨scale,_,hg,ht,hs⟩ := unit_margin_scale p hp hl
  let r : Fin (m+1) → Pt66 := fun i => scale • p i
  let poly := marginPolynomial (realSigns p)
  have hreal : ∀ a, 0 ≤ polynomialValue r (poly a) := by
    apply (marginPolynomial_values (realSigns p) r).2
    refine ⟨fun j hj => hg 0 j rfl (fun e => hj (Fin.ext e)), ?_⟩
    intro i j k hij hik hjk
    have hm := ht i j k hij hik hjk
    have hsign := congrFun (congrFun (congrFun hs i) j) k
    unfold realSigns at hsign
    change decide (0 < turn66 (r i) (r j) (r k)) = (realSigns p) i j k at hsign
    rw [← hsign]
    by_cases hh : 0 < turn66 (r i) (r j) (r k)
    · rw [abs_of_pos hh] at hm
      simp [hh, hm]
    · rw [abs_of_nonpos (le_of_not_gt hh)] at hm
      have hh' : turn66 (r i) (r j) (r k) ≤ -1 := by linarith
      simp [hh, hh']
  obtain ⟨q,hbox,hq⟩ := h poly (marginPolynomial_degree _) (marginPolynomial_coeff _) r hreal
  obtain ⟨hx,ht⟩ := (marginPolynomial_values (realSigns p) q).mp hq
  refine ⟨q, ?_, hbox, ?_, ?_⟩
  · funext i j k
    apply Bool.eq_iff_iff.mpr
    simp only [realSigns, decide_eq_true_eq]
    by_cases hij : i = j
    · subst j; simp [turn66]
    by_cases hik : i = k
    · subst k; simp [turn66]
    by_cases hjk : j = k
    · subst k; simp [turn66, mul_comm]
    have h := ht i j k hij hik hjk
    change (if decide (0 < turn66 (p i) (p j) (p k)) = true then
      1 ≤ turn66 (q i) (q j) (q k) else turn66 (q i) (q j) (q k) ≤ -1) at h
    by_cases hp' : 0 < turn66 (p i) (p j) (p k) <;> simp [hp'] at h ⊢ <;> linarith
  · intro i j hi hj
    have hi' : i = 0 := Fin.ext hi
    rw [hi']
    exact hx j (fun h => hj (congrArg Fin.val h))
  · intro i j k hij hik hjk
    have h := ht i j k hij hik hjk
    split_ifs at h
    · exact h.trans (le_abs_self _)
    · exact (show 1 ≤ -(turn66 (q i) (q j) (q k)) by linarith).trans (neg_le_abs _)

end ReflexivityWalk

end
