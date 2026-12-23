/- GID: D5/S3/Combinatorics/Polycubes/ConvexFillRate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ConvexFillRate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Convex-hull distance determines the limiting cooperative full-block fill rate. -/
import D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ConvexFillRate

open scoped BigOperators
open Set
open Filter Topology

def l1Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ∑ i, |v i|

private theorem norm_toLp_one {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 1 v‖ = l1Norm v := by
  rw [PiLp.norm_eq_of_L1]
  simp [l1Norm, Real.norm_eq_abs]

private theorem l1Norm_continuous {ι : Type*} [Fintype ι] :
    Continuous (l1Norm (ι := ι)) := by
  have he := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι => ℝ)).symm.continuous.norm
  exact he.congr (fun z => norm_toLp_one z)

private theorem dual_on_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : StrongDual ℝ (ι → ℝ)) (v : ι → ℝ) :
    f v = ∑ i, f (Pi.single i (1 : ℝ)) * v i := by
  calc
    f v = f (∑ i, Pi.single i (v i)) := congrArg f (Finset.univ_sum_single v).symm
    _ = ∑ i, f (Pi.single i (v i)) := map_sum f _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hsingle : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
        funext j
        by_cases hj : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne hj]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]

private theorem max_dual_on_open_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : StrongDual ℝ (ι → ℝ)) {δ u : ℝ} (hδ : 0 < δ)
    (hu : ∀ v : ι → ℝ, l1Norm v < δ → f v < u) :
    ∀ i, δ * |f (Pi.single i (1 : ℝ))| ≤ u := by
  intro i
  let a := f (Pi.single i (1 : ℝ))
  have hpos : 0 < u := by simpa [l1Norm] using hu 0 (by simpa [l1Norm] using hδ)
  by_cases ha : a = 0
  · simp [a, ha, hpos.le]
  · have hap : 0 < |a| := abs_pos.mpr ha
    by_contra! hb
    let r := (u/|a|+δ)/2
    have hur : u/|a| < r := by
      have : u/|a| < δ := (div_lt_iff₀ hap).mpr (by simpa [a, mul_comm] using hb)
      dsimp [r]; linarith
    have hrδ : r < δ := by dsimp [r] at hur ⊢; linarith
    have hr0 : 0 < r := lt_trans (div_pos hpos hap) hur
    have huu : u < r*|a| := (div_lt_iff₀ hap).mp hur
    let c := if 0 ≤ a then r else -r
    have hc : |c| = r := by
      unfold c
      split <;> simp [abs_of_pos hr0]
    have hsingle : Pi.single i c = c • Pi.single i (1 : ℝ) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single_eq_of_ne hj]
    have hs : l1Norm (Pi.single i c) = r := by
      unfold l1Norm
      rw [Finset.sum_eq_single i]
      · simpa using hc
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    have hf : f (Pi.single i c) = r*|a| := by
      rw [hsingle, map_smul, smul_eq_mul]
      change c*a = r*|a|
      unfold c
      split
      · rename_i ha0; rw [abs_of_nonneg ha0]
      · rename_i ha0; rw [abs_of_neg (lt_of_not_ge ha0), neg_mul, mul_neg]
    have hbad := hu (Pi.single i c) (hs.trans_lt hrδ)
    rw [hf] at hbad
    linarith

/-- A supporting functional for a finite convex hull at its positive L1 distance from zero. -/
private theorem convex_distance_support {ι : Type*} [Fintype ι]
    (F : Set (ι → ℝ)) (hF : F.Finite) (hne : F.Nonempty) :
    ∃ v ∈ convexHull ℝ F, ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧
      (∀ y ∈ convexHull ℝ F, l1Norm v ≤ l1Norm y) ∧
      (∀ y ∈ convexHull ℝ F, l1Norm v ≤ ∑ i, x i * y i) := by
  classical
  let Q := convexHull ℝ F
  have hQ : Convex ℝ Q := convex_convexHull _ _
  have hQne : Q.Nonempty := hne.mono (subset_convexHull _ _)
  obtain ⟨v,hv,hmin⟩ := (hF.isCompact_convexHull ℝ).exists_isMinOn hQne l1Norm_continuous.continuousOn
  have hmin' : ∀ y ∈ Q, l1Norm v ≤ l1Norm y := fun y hy => hmin hy
  let δ := l1Norm v
  have hδ : 0 ≤ δ := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  by_cases hz : δ = 0
  · refine ⟨v,hv,fun _ => 0,by simp,hmin',?_⟩
    intro y hy
    change δ ≤ _
    simp [hz]
  have hδp := lt_of_le_of_ne hδ (Ne.symm hz)
  let U : Set (ι → ℝ) := {z | l1Norm z < δ}
  have hU : Convex ℝ U := by
    let e := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι => ℝ)).symm
    have hpre := (convex_ball (0 : PiLp 1 (fun _ : ι => ℝ)) δ).linear_preimage e.toLinearMap
    convert hpre using 1
    ext z
    change l1Norm z < δ ↔ dist (WithLp.toLp 1 z) 0 < δ
    rw [dist_zero_right, norm_toLp_one]
  have hOpen : IsOpen U := isOpen_lt l1Norm_continuous continuous_const
  have hDisj : Disjoint U Q := Set.disjoint_left.mpr fun x hx hxQ => not_lt_of_ge (hmin' x hxQ) hx
  obtain ⟨f,u,hu,hbound⟩ := geometric_hahn_banach_open hU hOpen hQ hDisj
  have hu0 : 0 < u := by simpa [U,l1Norm] using hu 0 (by simpa [U,l1Norm] using hδp)
  let x : ι → ℝ := fun i => δ/u*f (Pi.single i (1 : ℝ))
  refine ⟨v,hv,x,?_,hmin',?_⟩
  · intro i
    have hb := max_dual_on_open_ball f hδp (u := u) (fun z hz => hu z hz) i
    unfold x
    rw [abs_mul, abs_of_nonneg (div_nonneg hδ hu0.le)]
    calc
      δ/u*|f (Pi.single i (1 : ℝ))| = (δ*|f (Pi.single i (1 : ℝ))|)/u := by ring
      _ ≤ 1 := (div_le_iff₀ hu0).mpr (by simpa using hb)
  · intro y hy
    have hb := hbound y hy
    change δ ≤ ∑ i, (δ/u*f (Pi.single i (1 : ℝ))) * y i
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← dual_on_basis f y]
    calc
      δ = δ/u*u := by field_simp
      _ ≤ δ/u*f y := mul_le_mul_of_nonneg_left hb (div_nonneg hδ hu0.le)

private theorem centeredGridApproximation (w : ℕ) (_hw : 0 < w) (x : ℝ)
    (hx : |x| ≤ (w : ℝ)-1) :
    ∃ t : Fin w, |(2 : ℝ)*(t.val : ℝ)-((w : ℝ)-1)-x| ≤ 1 := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hx
  let y := (x+(w : ℝ))/2
  let z := ⌊y⌋
  have hfloor : (z : ℝ) ≤ y := Int.floor_le y
  have hceil : y < (z : ℝ)+1 := Int.lt_floor_add_one y
  have hz0 : 0 ≤ z := Int.floor_nonneg.mpr (by dsimp [y]; linarith)
  have hzw : z < (w : ℤ) := by
    exact_mod_cast (show (z : ℝ) < (w : ℝ) by dsimp [y] at hfloor; linarith)
  have hcast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  have hnat : z.toNat < w := by omega
  refine ⟨⟨z.toNat,hnat⟩,abs_le.mpr ?_⟩
  have hcast' : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast hcast
  change -(1 : ℝ) ≤ 2*(z.toNat : ℝ)-((w : ℝ)-1)-x ∧
    2*(z.toNat : ℝ)-((w : ℝ)-1)-x ≤ 1
  rw [hcast']
  dsimp [y] at hfloor hceil
  constructor <;> linarith

private def centered (w : ℕ) (t : Fin w) : ℝ := 2*(t.val : ℝ)-((w : ℝ)-1)

private theorem centered_bound {w : ℕ} (t : Fin w) : |centered w t| ≤ (w : ℝ)-1 := by
  have ht : (t.val : ℝ)+1 ≤ w := by exact_mod_cast t.isLt
  have h0 : (0 : ℝ) ≤ t.val := Nat.cast_nonneg _
  unfold centered
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem linear_dot {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    IsLinearMap ℝ (fun y : ι → ℝ => ∑ i, z i*y i) where
  map_add := by
    intro a b
    simp [mul_add, Finset.sum_add_distrib]
  map_smul := by
    intro c a
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem lower_dot_bound {ι : Type*} [Fintype ι] (z v : ι → ℝ) (r : ℝ)
    (hz : ∀ i, |z i| ≤ r) : -(r*l1Norm v) ≤ ∑ i, z i*v i := by
  unfold l1Norm
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  calc
    -(r*|v i|) ≤ -(|z i| * |v i|) := neg_le_neg (mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _))
    _ = -|z i*v i| := by rw [abs_mul]
    _ ≤ z i*v i := neg_abs_le _

/-- The continuous L1 distance determines the discrete support up to one unit per coordinate. -/
private theorem grid_support {ι : Type*} [Fintype ι] (F : Set (ι → ℝ))
    (hF : F.Finite) (hne : F.Nonempty) (hsign : ∀ σ ∈ F, ∀ i, |σ i| ≤ 1)
    (w : ℕ) (hw : 0 < w) :
    ∃ v ∈ convexHull ℝ F,
    (∀ y ∈ convexHull ℝ F, l1Norm v ≤ l1Norm y) ∧
    (∀ t : ι → Fin w, ∃ σ ∈ F, -(((w : ℝ)-1)*l1Norm v) ≤ ∑ i, centered w (t i)*σ i) ∧
    (∃ t : ι → Fin w, ∀ σ ∈ F,
      ∑ i, centered w (t i)*σ i ≤ -(((w : ℝ)-1)*l1Norm v)+(Fintype.card ι : ℝ)) := by
  classical
  obtain ⟨v,hv,x,hx,hmin,hdual⟩ := convex_distance_support F hF hne
  let r := (w : ℝ)-1
  have hr : 0 ≤ r := by
    have h : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w from hw)
    dsimp [r]
    linarith
  refine ⟨v,hv,hmin,?_,?_⟩
  · intro t
    by_contra! hcontra
    let z : ι → ℝ := fun i => centered w (t i)
    have hsubset : F ⊆ {y | (∑ i, z i*y i) < -(r*l1Norm v)} := fun y hy => hcontra y hy
    have hconv := convex_halfSpace_lt (linear_dot z) (-(r*l1Norm v))
    have hvbad := convexHull_min hsubset hconv hv
    exact (not_lt_of_ge (lower_dot_bound z v r (fun i => centered_bound (t i)))) hvbad
  · have happ (i : ι) : ∃ t : Fin w, |centered w t-(-r*x i)| ≤ 1 := by
      apply centeredGridApproximation w hw
      rw [abs_mul, abs_neg, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr (hx i)
    choose t ht using happ
    refine ⟨t,fun σ hσ => ?_⟩
    have hpoint (i : ι) : centered w (t i)*σ i ≤ (-r*x i)*σ i+1 := by
      have e : (centered w (t i)-(-r*x i))*σ i ≤ 1 := by
        calc
          _ ≤ |(centered w (t i)-(-r*x i))*σ i| := le_abs_self _
          _ = |centered w (t i)-(-r*x i)| * |σ i| := abs_mul _ _
          _ ≤ 1*1 := mul_le_mul (ht i) (hsign σ hσ i) (abs_nonneg _) (by norm_num)
          _ = 1 := one_mul _
      nlinarith
    calc
      _ ≤ ∑ i, ((-r*x i)*σ i+1) := Finset.sum_le_sum fun i _ => hpoint i
      _ = -r*(∑ i, x i*σ i)+(Fintype.card ι : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const]
        simp_rw [mul_assoc]
        rw [← Finset.mul_sum]
        simp
      _ ≤ -(r*l1Norm v)+(Fintype.card ι : ℝ) := by
        have hu := hdual σ (subset_convexHull ℝ F hσ)
        have hprod := mul_le_mul_of_nonneg_left hu hr
        linarith

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open scoped BigOperators

variable {d : ℕ}

abbrev Axis (left right : Fin d → ℕ) := {i : Fin d // i ∈ bilateralAxes left right}

def signVector (left right : Fin d → ℕ) (σ : Fin d → Bool) : Axis left right → ℝ :=
  fun i => if σ i.val then 1 else -1

def feasibleVectors (left right : Fin d → ℕ) (D : ℕ) : Set (Axis left right → ℝ) :=
  {v | ∃ σ, feasible left right D σ ∧ v = signVector left right σ}

private theorem vectors_finite (left right : Fin d → ℕ) (D : ℕ) : (feasibleVectors left right D).Finite := by
  apply (Set.finite_range (signVector left right)).subset
  rintro v ⟨σ,_,rfl⟩
  exact ⟨σ,rfl⟩

private theorem sign_abs (left right : Fin d → ℕ) (σ : Fin d → Bool) (i : Axis left right) :
    |signVector left right σ i| ≤ 1 := by
  unfold signVector
  split <;> norm_num

private theorem sign_savings {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ) (σ : Fin d → Bool)
    (t : Point d w) :
    (2 : ℝ)*(∑ i ∈ bilateralAxes left right, probeValue σ t i : ℕ) =
      (bilateralAxes left right).card*((w : ℝ)-1) +
        ∑ i : Axis left right, centered w (t i.val)*signVector left right σ i := by
  classical
  have hsum : (∑ i : Axis left right, (probeValue σ t i.val : ℝ)) =
      (∑ i ∈ bilateralAxes left right, probeValue σ t i : ℕ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_coe_sort (bilateralAxes left right) (fun i => (probeValue σ t i : ℝ))
  rw [← hsum, Finset.mul_sum]
  have heq : (∑ i : Axis left right, 2*(probeValue σ t i.val : ℝ)) =
      ∑ i : Axis left right, ((w : ℝ)-1 + centered w (t i.val)*signVector left right σ i) := by
    apply Finset.sum_congr rfl
    intro i _
    have ht : (t i.val).val < w := (t i.val).isLt
    by_cases hσ : σ i.val = true
    · simp [probeValue, signVector, hσ, centered]
    · have hh : (t i.val).val ≤ w-1 := by omega
      have hw' : 1 ≤ w := hw
      simp [probeValue, signVector, hσ, centered, Nat.cast_sub hh, Nat.cast_sub hw']
      ring
  rw [heq, Finset.sum_add_distrib]
  simp
  ring

private def extendProbe {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ)
    (t : Axis left right → Fin w) : Point d w :=
  fun i => if hi : i ∈ bilateralAxes left right then t ⟨i,hi⟩ else ⟨0,hw⟩

private theorem extendProbe_restrict {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ)
    (t : Axis left right → Fin w) (i : Axis left right) : extendProbe hw left right t i.val = t i := by
  simp [extendProbe, i.property]

def AttainableBy (left right : Fin d → ℕ) (w D n : ℕ) : Prop :=
  ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧ FullAfter left right w S n

private theorem timing_real {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ) (D n : ℕ)
    (hk : (bilateralAxes left right).card ≤ D) : AttainableBy left right w D n ↔
      ∀ t : Axis left right → Fin w, ∃ v ∈ feasibleVectors left right D,
        (2 : ℝ)*((w:ℝ)*D-(n:ℝ)) ≤ (bilateralAxes left right).card*((w : ℝ)-1) +
          ∑ i, centered w (t i)*v i := by
  classical
  constructor
  · intro h t
    let t' := extendProbe hw left right t
    obtain ⟨σ, hσ, hsave⟩ := (timing_criterion hw left right D n hk).mp h t'
    refine ⟨signVector left right σ,⟨σ,hσ,rfl⟩,?_⟩
    have hs := sign_savings hw left right σ t'
    simp only [t', extendProbe_restrict] at hs
    have hreal : (w : ℝ)*D ≤ (n : ℝ)+(∑ i ∈ bilateralAxes left right, probeValue σ t' i : ℕ) := by exact_mod_cast hsave
    linarith
  · intro h
    apply (timing_criterion hw left right D n hk).mpr
    intro t
    obtain ⟨v,⟨σ,hσ,rfl⟩,hs⟩ := h (fun i => t i.val)
    refine ⟨σ,hσ,?_⟩
    have ht := sign_savings hw left right σ t
    have hreal : (w : ℝ)*D ≤ (n : ℝ)+(∑ i ∈ bilateralAxes left right, probeValue σ t i : ℕ) := by linarith
    exact_mod_cast hreal


private noncomputable def balance (left right : Fin d → ℕ) (D : ℕ) (v : Axis left right → ℝ) (w : ℕ) : ℝ :=
  (w : ℝ)*D - (bilateralAxes left right).card*((w : ℝ)-1)/2 + ((w : ℝ)-1)*l1Norm v/2

private theorem optimal_tick_convex_bound {w : ℕ} (hw : 0 < w) (left right : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes left right).card ≤ D) (hne : (feasibleVectors left right D).Nonempty) :
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ y ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm y) ∧
      ∃ n : ℕ, AttainableBy left right w D n ∧ (∀ m : ℕ, AttainableBy left right w D m → n ≤ m) ∧
        balance left right D v w-(bilateralAxes left right).card/2 ≤ (n : ℝ) ∧
        (n : ℝ) ≤ balance left right D v w := by
  classical
  let F := feasibleVectors left right D
  let k := (bilateralAxes left right).card
  have hsign : ∀ σ ∈ F, ∀ i, |σ i| ≤ 1 := by
    rintro v ⟨σ,_,rfl⟩ i
    exact sign_abs left right σ i
  obtain ⟨v,hv,hmin,hlo,thi,hhi⟩ := grid_support F (vectors_finite left right D) hne hsign w hw
  let B := balance left right D v w
  have hB : 0 ≤ B := by
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w from hw)
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    have hk' : (k : ℝ) ≤ D := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hδ : 0 ≤ l1Norm v := Finset.sum_nonneg fun i _ => abs_nonneg _
    change 0 ≤ (w : ℝ)*D - k*((w : ℝ)-1)/2 + ((w : ℝ)-1)*l1Norm v/2
    nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hk'), mul_nonneg (sub_nonneg.mpr hw1) hδ,
      mul_nonneg hw0 hk0]
  let n0 : ℕ := ⌊B⌋₊
  have hfull : AttainableBy left right w D n0 := by
    apply (timing_criterion hw left right D n0 hk).mpr
    intro t
    obtain ⟨v',⟨σ,hσ,rfl⟩,hl⟩ := hlo (fun i => t i.val)
    have hs := sign_savings hw left right σ t
    let S := ∑ i ∈ bilateralAxes left right, probeValue σ t i
    have hu : (w : ℝ)*D-(S:ℝ) ≤ B := by
      change (2 : ℝ)*(S:ℝ) = k*((w : ℝ)-1)+_ at hs
      change -(((w : ℝ)-1)*l1Norm v) ≤ _ at hl
      change _ ≤ (w : ℝ)*D - k*((w : ℝ)-1)/2 + ((w : ℝ)-1)*l1Norm v/2
      linarith
    refine ⟨σ,hσ,?_⟩
    change w*D ≤ n0+S
    by_cases hle : S ≤ w*D
    · have hfloor : w*D-S ≤ n0 := by
        apply (Nat.le_floor_iff hB).mpr
        rw [Nat.cast_sub hle, Nat.cast_mul]
        exact hu
      omega
    · omega
  have hex : ∃ n, AttainableBy left right w D n := ⟨n0,hfull⟩
  let n := Nat.find hex
  have hactual := Nat.find_spec hex
  have hleast : ∀ m, AttainableBy left right w D m → n ≤ m := fun _ hm => Nat.find_min' hex hm
  refine ⟨v,hv,hmin,n,hactual,hleast,?_,?_⟩
  · obtain ⟨σ,hσ,ht⟩ := (timing_real hw left right D n hk).mp hactual thi
    have hi := hhi σ hσ
    have hc : Fintype.card (Axis left right) = k := by simp [Axis, k]
    rw [hc] at hi
    change (w : ℝ)*D - k*((w : ℝ)-1)/2 + ((w : ℝ)-1)*l1Norm v/2-(k:ℝ)/2 ≤ n
    linarith
  · have hn : n ≤ n0 := hleast n0 hfull
    have hn' : (n : ℝ) ≤ n0 := by exact_mod_cast hn
    exact hn'.trans (Nat.floor_le hB)

#print axioms optimal_tick_convex_bound

private theorem opposite_vector (left right : Fin d → ℕ) (σ : Fin d → Bool) :
    signVector left right (opposite σ) = -signVector left right σ := by
  funext i
  unfold signVector opposite
  cases hσ : σ i.val <;> simp [hσ]

private theorem capacity_difference (left right : Fin d → ℕ) (σ : Fin d → Bool) :
    ((∑ i, orientedCapacity left right σ i : ℕ) : ℝ) -
      ((∑ i, orientedCapacity left right (opposite σ) i : ℕ) : ℝ) =
      ∑ i : Axis left right, ((right i.val : ℝ)-(left i.val : ℝ))*signVector left right σ i := by
  classical
  push_cast
  rw [← Finset.sum_sub_distrib]
  let B := bilateralAxes left right
  have heq : (∑ i, ((orientedCapacity left right σ i : ℝ) - orientedCapacity left right (opposite σ) i)) =
      ∑ i ∈ B, ((orientedCapacity left right σ i : ℝ) - orientedCapacity left right (opposite σ) i) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ B)
    intro i _ hi
    simp [orientedCapacity, B] at hi ⊢
    by_cases hbi : i ∈ bilateralAxes left right
    · exact (hi hbi).elim
    · simp [hbi]
  rw [heq]
  have hsum : (∑ i : Axis left right, ((orientedCapacity left right σ i.val : ℝ) - orientedCapacity left right (opposite σ) i.val)) =
      ∑ i ∈ B, ((orientedCapacity left right σ i : ℝ) - orientedCapacity left right (opposite σ) i) :=
    Finset.sum_coe_sort B (fun i => ((orientedCapacity left right σ i : ℝ) - orientedCapacity left right (opposite σ) i))
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [orientedCapacity, i.property, ite_true, signVector, opposite]
  by_cases hσ : σ i.val = true
  · simp [hσ]
  · have hf : σ i.val = false := Bool.eq_false_iff.mpr hσ
    simp [hf]

theorem complementary_iff_origin (left right : Fin d → ℕ) (D : ℕ) :
    Complementary left right D ↔ (0 : Axis left right → ℝ) ∈ convexHull ℝ (feasibleVectors left right D) := by
  classical
  constructor
  · rintro ⟨σ,hs,ho⟩
    have h1 : signVector left right σ ∈ convexHull ℝ (feasibleVectors left right D) :=
      subset_convexHull ℝ _ ⟨σ,hs,rfl⟩
    have h2 : signVector left right (opposite σ) ∈ convexHull ℝ (feasibleVectors left right D) :=
      subset_convexHull ℝ _ ⟨opposite σ,ho,rfl⟩
    have hm := (convex_convexHull ℝ (feasibleVectors left right D)) h1 h2
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (1:ℝ)/2+1/2=1)
    rw [opposite_vector, smul_neg, add_neg_cancel] at hm
    exact hm
  · intro hz
    by_contra hc
    let F := feasibleVectors left right D
    let z : Axis left right → ℝ := fun i => (right i.val : ℝ)-(left i.val : ℝ)
    have hsub : F ⊆ {v | (1:ℝ) ≤ ∑ i, z i*v i} := by
      rintro v ⟨σ,hs,rfl⟩
      have hn : ¬ feasible left right D (opposite σ) := fun ho => hc ⟨σ,hs,ho⟩
      unfold feasible at hs hn
      have hstrict : (∑ i, orientedCapacity left right (opposite σ) i) + 1 ≤
          ∑ i, orientedCapacity left right σ i := by omega
      have hreal : ((∑ i, orientedCapacity left right (opposite σ) i : ℕ) : ℝ)+1 ≤
          ((∑ i, orientedCapacity left right σ i : ℕ) : ℝ) := by exact_mod_cast hstrict
      change (1:ℝ) ≤ ∑ i : Axis left right, z i*signVector left right σ i
      rw [← capacity_difference]
      linarith
    have hConv := convex_halfSpace_ge (linear_dot z) (1:ℝ)
    have hbad := convexHull_min hsub hConv hz
    have hzero : (1:ℝ) ≤ 0 := by simpa using hbad
    norm_num at hzero

#print axioms complementary_iff_origin

private theorem width_independent_error (left right : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes left right).card ≤ D) (hne : (feasibleVectors left right D).Nonempty) :
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ y ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm y) ∧
      (Complementary left right D ↔ l1Norm v = 0) ∧
      (∀ w : ℕ, 0 < w → ∃ n : ℕ, AttainableBy left right w D n ∧
        (∀ m : ℕ, AttainableBy left right w D m → n ≤ m) ∧
        (w : ℝ)*(D-(bilateralAxes left right).card/2+l1Norm v/2)-l1Norm v/2 ≤ (n : ℝ) ∧
        (n : ℝ) ≤ (w : ℝ)*(D-(bilateralAxes left right).card/2+l1Norm v/2)+
          ((bilateralAxes left right).card-l1Norm v)/2) := by
  classical
  let F := feasibleVectors left right D
  obtain ⟨v,hv,_,_,hmin,_⟩ := convex_distance_support F (vectors_finite left right D) hne
  have hv0 : 0 ≤ l1Norm v := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨v,hv,hmin,?_,?_⟩
  · rw [complementary_iff_origin]
    constructor
    · intro hzero
      have hz := hmin 0 hzero
      have hz0 : l1Norm (0 : Axis left right → ℝ) = 0 := by simp [l1Norm]
      rw [hz0] at hz
      exact le_antisymm hz hv0
    · intro hzero
      have heq : v = 0 := by
        funext i
        have hle : |v i| ≤ l1Norm v :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
        have hi : |v i| = 0 := le_antisymm (hzero ▸ hle) (abs_nonneg _)
        exact abs_eq_zero.mp hi
      exact heq ▸ hv
  · intro w hw
    obtain ⟨u,hu,hmin',n,hn,hnmin,hlo,hhi⟩ := optimal_tick_convex_bound hw left right D hk hne
    have heq : l1Norm v = l1Norm u := le_antisymm (hmin u hu) (hmin' v hv)
    dsimp [balance] at hlo hhi
    rw [← heq] at hlo hhi
    refine ⟨n,hn,hnmin,?_,?_⟩
    · linarith
    · linarith

#print axioms width_independent_error
variable {d : ℕ}

/-- A single point of minimum L1 norm in the feasible-sign convex hull controls the optimal tick at every width. -/
theorem optimal_fill_rate (left right : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes left right).card ≤ D) (hne : (feasibleVectors left right D).Nonempty) :
    ∃ v ∈ convexHull ℝ (feasibleVectors left right D),
      (∀ y ∈ convexHull ℝ (feasibleVectors left right D), l1Norm v ≤ l1Norm y) ∧
      (Complementary left right D ↔ l1Norm v = 0) ∧
      ∃ N : ℕ → ℕ,
        (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
          (∀ m, AttainableBy left right w D m → N w ≤ m) ∧
          (w : ℝ)*(D-(bilateralAxes left right).card/2+l1Norm v/2)-l1Norm v/2 ≤ (N w : ℝ) ∧
          (N w : ℝ) ≤ (w : ℝ)*(D-(bilateralAxes left right).card/2+l1Norm v/2)+
            ((bilateralAxes left right).card-l1Norm v)/2) ∧
        Tendsto (fun w : ℕ => (N w : ℝ)/(w : ℝ)) atTop
          (𝓝 ((D : ℝ)-(bilateralAxes left right).card/2+l1Norm v/2)) := by
  classical
  obtain ⟨v,hv,hmin,hcomp,h⟩ := width_independent_error left right D hk hne
  let δ := l1Norm v
  choose n hn using h
  let N : ℕ → ℕ := fun w => if hw : 0 < w then n w hw else 0
  let k := (bilateralAxes left right).card
  let r := (D : ℝ)-k/2+δ/2
  refine ⟨v,hv,hmin,hcomp,N,?_,?_⟩
  · intro w hw
    simpa [N, hw] using hn w hw
  · change Tendsto (fun w => (N w : ℝ)/(w : ℝ)) atTop (𝓝 r)
    have hl : Tendsto (fun w : ℕ => r-(δ/2)/(w : ℝ)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub (tendsto_const_div_atTop_nhds_zero_nat (δ/2))
    have hu : Tendsto (fun w : ℕ => r+((k:ℝ)-δ)/2/(w : ℝ)) atTop (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add (tendsto_const_div_atTop_nhds_zero_nat (((k:ℝ)-δ)/2))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with w hw
      have hwN : 0 < w := hw
      have hwR : (0 : ℝ) < w := by exact_mod_cast hwN
      have hlo := (hn w hwN).2.2.1
      simp only [N, dite_eq_left hwN]
      apply (le_div_iff₀ hwR).mpr
      have he : (r-(δ/2)/(w:ℝ))*(w:ℝ) = (w:ℝ)*r-δ/2 := by field_simp
      rw [he]
      exact hlo
    · filter_upwards [eventually_ge_atTop (1:ℕ)] with w hw
      have hwN : 0 < w := hw
      have hwR : (0 : ℝ) < w := by exact_mod_cast hwN
      have hhi := (hn w hwN).2.2.2
      simp only [N, dite_eq_left hwN]
      apply (div_le_iff₀ hwR).mpr
      have he : (r+((k:ℝ)-δ)/2/(w:ℝ))*(w:ℝ) = (w:ℝ)*r+((k:ℝ)-δ)/2 := by field_simp
      rw [he]
      exact hhi

#print axioms optimal_fill_rate
end D5.S3.Combinatorics.Polycubes.ConvexFillRate
