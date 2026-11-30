/- GID: D5/S3/Analytic/SphereSixShotObstruction
   generality: G
   mirror-B: D5/B/S3/Analytic/SphereSixShotObstruction
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: bound the rank of six preset binary sphere measurements -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Analytic.SphereSixShotObstruction

open Submodule
open scoped BigOperators

structure SpherePoint where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2 + y^2 + z^2 = 1

abbrev FunSpace := SpherePoint → ℝ
abbrev Exp := ℕ × ℕ × ℕ

def mono (e : Exp) (p : SpherePoint) : ℝ := p.x^e.1 * p.y^e.2.1 * p.z^e.2.2

def degree (e : Exp) := e.1 + e.2.1 + e.2.2

/-- Restrictions to the sphere of all real polynomials of total degree at most d. -/
def polys (d : ℕ) : Submodule ℝ FunSpace :=
  span ℝ (mono '' {e | degree e ≤ d})

abbrev BoundedExp := Fin 5 × Fin 5 × Fin 2
def naturalExp (e : BoundedExp) : Exp := (e.1.val, e.2.1.val, e.2.2.val)
abbrev Reduced := {e : BoundedExp // degree (naturalExp e) ≤ 4}
abbrev Nonconstant := {e : Reduced // naturalExp e.val ≠ (0,0,0)}

theorem reduced_count : Fintype.card Reduced = 25 ∧ Fintype.card Nonconstant = 24 := by
  decide +kernel

def normalMonomial (e : Reduced) := mono (naturalExp e.val)

private theorem reduced_mem {x y z : ℕ} (hd : x+y+z ≤ 4) (hz : z < 2) :
    mono (x,y,z) ∈ span ℝ (Set.range normalMonomial) := by
  let e : Reduced := ⟨(⟨x,by omega⟩,⟨y,by omega⟩,⟨z,hz⟩), hd⟩
  exact subset_span ⟨e,rfl⟩

private theorem reduce_mono (z : ℕ) : ∀ x y, x+y+z ≤ 4 →
    mono (x,y,z) ∈ span ℝ (Set.range normalMonomial) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro x y hd
    match z with
    | 0 => exact reduced_mem hd (by decide)
    | 1 => exact reduced_mem hd (by decide)
    | z+2 =>
      have h₀ := ih z (by omega) x y (by omega)
      have h₁ := ih z (by omega) (x+2) y (by omega)
      have h₂ := ih z (by omega) x (y+2) (by omega)
      have eq : mono (x,y,z+2) =
          mono (x,y,z) - mono (x+2,y,z) - mono (x,y+2,z) := by
        funext p
        change p.x^x * p.y^y * p.z^(z+2) =
          p.x^x * p.y^y * p.z^z - p.x^(x+2) * p.y^y * p.z^z -
          p.x^x * p.y^(y+2) * p.z^z
        rw [pow_add, pow_add, pow_add]
        have hz : p.z^2 = 1 - p.x^2 - p.y^2 := by linarith [p.unit]
        rw [hz]
        ring
      rw [eq]
      exact sub_mem (sub_mem h₀ h₁) h₂

theorem quartic_reduction : polys 4 = span ℝ (Set.range normalMonomial) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨x,y,z⟩,hd,rfl⟩
    exact reduce_mono z x y hd
  · apply span_le.mpr
    rintro _ ⟨e,rfl⟩
    exact subset_span ⟨_,e.property,rfl⟩

theorem quartic_dimension : Module.finrank ℝ (polys 4) ≤ 25 := by
  rw [quartic_reduction, ← reduced_count.1]
  exact finrank_range_le_card normalMonomial

structure Analyzer where
  x : ℝ
  y : ℝ
  z : ℝ

def linearRead (a : Analyzer) (p : SpherePoint) : ℝ := a.x*p.x + a.y*p.y + a.z*p.z

private theorem mul_read_mem (d : ℕ) (a : Analyzer) {f : FunSpace} (hf : f ∈ polys d) :
    (fun p => f p * linearRead a p) ∈ polys (d+1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨x,y,z⟩,hd,rfl⟩ := hg
    change x+y+z ≤ d at hd
    have h₁ : mono (x+1,y,z) ∈ polys (d+1) := subset_span ⟨_,(by change x+1+y+z ≤ d+1; omega),rfl⟩
    have h₂ : mono (x,y+1,z) ∈ polys (d+1) := subset_span ⟨_,(by change x+(y+1)+z ≤ d+1; omega),rfl⟩
    have h₃ : mono (x,y,z+1) ∈ polys (d+1) := subset_span ⟨_,(by change x+y+(z+1) ≤ d+1; omega),rfl⟩
    have eq : (fun p => mono (x,y,z) p * linearRead a p) =
        a.x • mono (x+1,y,z) + a.y • mono (x,y+1,z) + a.z • mono (x,y,z+1) := by
      funext p
      simp [mono,linearRead,pow_succ]
      ring
    rw [eq]
    exact add_mem (add_mem (smul_mem _ _ h₁) (smul_mem _ _ h₂)) (smul_mem _ _ h₃)
  | zero =>
    convert (polys (d+1)).zero_mem using 1
    funext p
    simp
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    funext p
    simp [add_mul]
  | smul r f _ hf =>
    convert smul_mem (polys (d+1)) r hf using 1
    funext p
    simp [mul_assoc]

def moment (a : Fin 6 → Analyzer) (S : Finset (Fin 6)) (p : SpherePoint) :=
  ∏ j ∈ S, linearRead (a j) p

theorem moment_degree (a : Fin 6 → Analyzer) (S : Finset (Fin 6)) :
    moment a S ∈ polys S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h : mono (0,0,0) ∈ polys 0 := subset_span ⟨_,show degree (0,0,0) ≤ 0 by decide,rfl⟩
    rw [Finset.card_empty]
    convert h using 1
    funext p
    simp [moment,mono]
  | @insert j S hj ih =>
    rw [Finset.card_insert_of_notMem hj]
    have h := mul_read_mem S.card (a j) ih
    convert h using 1
    funext p
    simp [moment, Finset.prod_insert hj, mul_comm]

abbrev High := {S : Finset (Fin 6) // 4 < S.card}
abbrev Feature := Nonconstant ⊕ High

theorem feature_count : Fintype.card Feature = 31 := by
  rw [Fintype.card_sum, reduced_count.2]
  decide +kernel

def feature (a : Fin 6 → Analyzer) : Feature → FunSpace
  | .inl e => normalMonomial e.val
  | .inr S => moment a S.val

def pairDiff (u v : Fin 32 → SpherePoint) : FunSpace →ₗ[ℝ] (Fin 32 → ℝ) where
  toFun f j := f (u j) - f (v j)
  map_add' f g := by funext j; change (f (u j) + g (u j)) - (f (v j) + g (v j)) = (f (u j) - f (v j)) + (g (u j) - g (v j)); ring
  map_smul' r f := by funext j; change r * f (u j) - r * f (v j) = r * (f (u j) - f (v j)); ring

def featureSpace (a : Fin 6 → Analyzer) (u v : Fin 32 → SpherePoint) :=
  span ℝ (Set.range (fun i => pairDiff u v (feature a i)))

private theorem diff_moment_mem (a : Fin 6 → Analyzer) (u v : Fin 32 → SpherePoint)
    (S : Finset (Fin 6)) : pairDiff u v (moment a S) ∈ featureSpace a u v := by
  by_cases hs : 4 < S.card
  · exact subset_span ⟨Sum.inr ⟨S,hs⟩,rfl⟩
  have incl : polys S.card ≤ polys 4 := span_mono (Set.image_mono (by
    intro e he
    exact le_trans he (Nat.le_of_not_gt hs)))
  have h := incl (moment_degree a S)
  rw [quartic_reduction] at h
  generalize hh : moment a S = f at h ⊢
  clear hh
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨e,rfl⟩ := hg
    by_cases hc : naturalExp e.val = (0,0,0)
    · have he : pairDiff u v (normalMonomial e) = 0 := by
        funext j
        change mono (naturalExp e.val) (u j) - mono (naturalExp e.val) (v j) = 0
        rw [hc]
        simp [mono]
      rw [he]
      exact zero_mem _
    · exact subset_span ⟨Sum.inl ⟨e,hc⟩,rfl⟩
  | zero => simp
  | add f g _ _ hf hg => simpa only [map_add] using add_mem hf hg
  | smul r f _ hf => simpa only [map_smul] using smul_mem _ r hf

/-- Probability of a signed outcome string for conditionally independent binary measurements. -/
noncomputable def likelihood (a : Fin 6 → Analyzer) (bits : Fin 6 → Bool) (p : SpherePoint) : ℝ :=
  (∏ j : Fin 6, (1 + (if bits j then (1:ℝ) else -1) * linearRead (a j) p)) / 64

noncomputable def weight (bits : Fin 6 → Bool) (S : Finset (Fin 6)) : ℝ :=
  (∏ j ∈ S, if bits j then (1:ℝ) else -1) / 64

theorem binary_expansion (a : Fin 6 → Analyzer) (b : Fin 6 → Bool) :
    likelihood a b = ∑ S : Finset (Fin 6), weight b S • moment a S := by
  funext p
  simp only [likelihood, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weight, moment]
  rw [Finset.prod_one_add, div_eq_mul_inv, Finset.sum_mul]
  simp only [Finset.powerset_univ, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem six_shot_row_dimension (a : Fin 6 → Analyzer) (u v : Fin 32 → SpherePoint) :
    Module.finrank ℝ (span ℝ (Set.range (fun b => pairDiff u v (likelihood a b)))) ≤ 31 := by
  have incl : span ℝ (Set.range (fun b => pairDiff u v (likelihood a b))) ≤ featureSpace a u v := by
    apply span_le.mpr
    rintro _ ⟨b,rfl⟩
    change pairDiff u v (likelihood a b) ∈ featureSpace a u v
    rw [binary_expansion, map_sum]
    apply Submodule.sum_mem
    intro S _
    rw [map_smul]
    exact smul_mem _ _ (diff_moment_mem a u v S)
  have B : Module.finrank ℝ (featureSpace a u v) ≤ Fintype.card Feature :=
    finrank_range_le_card _
  exact (Submodule.finrank_mono incl).trans (B.trans_eq feature_count)

noncomputable def experiment (a : Fin 6 → Analyzer) (u v : Fin 32 → SpherePoint) :
    Matrix (Fin 6 → Bool) (Fin 32) ℝ := fun b => pairDiff u v (likelihood a b)

theorem six_shot_rank (a : Fin 6 → Analyzer) (u v : Fin 32 → SpherePoint) :
    (experiment a u v).rank ≤ 31 := by
  rw [Matrix.rank_eq_finrank_span_row]
  exact six_shot_row_dimension a u v

theorem invisible_difference (a : Fin 6 → Analyzer) (u v : Fin 32 → SpherePoint) :
    ∃ d : Fin 32 → ℝ, d ≠ 0 ∧ (experiment a u v).mulVec d = 0 := by
  by_contra! h
  let F := (experiment a u v).mulVecLin
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro d hd
    by_contra hn
    exact h d hn hd
  have hn := LinearMap.finrank_range_of_inj hinj
  have hb := six_shot_rank a u v
  change Module.finrank ℝ (LinearMap.range F) ≤ 31 at hb
  rw [hn] at hb
  norm_num at hb

noncomputable def mixture (a : Fin 6 → Analyzer) (u v : Fin 32 → SpherePoint)
    (p q : Fin 32 → ℝ) (b : Fin 6 → Bool) : ℝ :=
  ∑ j, (p j * likelihood a b (u j) + q j * likelihood a b (v j))

/-- A strictly positive prior on both sides of all pairs can hide its asymmetry. -/
theorem positive_invisible_prior (a : Fin 6 → Analyzer) (u v : Fin 32 → SpherePoint) :
    ∃ p q : Fin 32 → ℝ, (∀ j, 0 < p j ∧ 0 < q j) ∧ (∑ j, (p j + q j)) = 1 ∧
      p ≠ q ∧ mixture a u v p q = mixture a u v q p := by
  obtain ⟨d, hd, hk⟩ := invisible_difference a u v
  let T : ℝ := ∑ j, |d j|
  have ht : 0 ≤ T := Finset.sum_nonneg (fun j _ => abs_nonneg (d j))
  let t : ℝ := 1 / (128 * (T + 1))
  have htp : 0 < t := by dsimp [t]; positivity
  have hscale : t * (T+1) = 1/128 := by
    dsimp [t]
    field_simp [(by linarith : T+1 ≠ 0)]
  let p : Fin 32 → ℝ := fun j => 1/64 + t*d j
  let q : Fin 32 → ℝ := fun j => 1/64 - t*d j
  refine ⟨p,q,?_,?_,?_,?_⟩
  · intro j
    have hT : |d j| ≤ T := Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ j)
    have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self (d j)).trans hT) htp.le
    have h₂ := mul_le_mul_of_nonneg_left ((neg_le_abs (d j)).trans hT) htp.le
    dsimp [p,q]
    constructor <;> nlinarith
  · have hsum (j : Fin 32) : p j + q j = 1/32 := by dsimp [p,q]; ring
    simp_rw [hsum]
    norm_num
  · intro he
    apply hd
    funext j
    have hj := congrFun he j
    change 1/64 + t*d j = 1/64 - t*d j at hj
    have h : t*d j = 0 := by linarith
    exact (mul_eq_zero.mp h).resolve_left htp.ne'
  · funext b
    have h := congrFun hk b
    change (∑ j, (likelihood a b (u j) - likelihood a b (v j)) * d j) = 0 at h
    apply sub_eq_zero.mp
    unfold mixture
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ j, (2*t)*((likelihood a b (u j) - likelihood a b (v j))*d j) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [p,q]
        ring
      _ = 0 := by rw [← Finset.mul_sum,h,mul_zero]

end D5.S3.Analytic.SphereSixShotObstruction
