/- GID: D5/S3/Combinatorics/Polycubes/ParityScoreRounding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ParityScoreRounding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform parity rounding for a finite family of signed affine scores. -/
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! Omega original. An extremal box optimizer rounds to a common parity grid for all score rows. -/

set_option autoImplicit false

open Finset Set

namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The coordinate box together with an objective below all affine row scores.
The `none` coordinate is the objective, and `some i` gives coordinate `i`. -/
def boundedScore (lo hi : ι → ℝ) (a : κ → ι → ℝ) (c : κ → ℝ) :
    Set (Option ι → ℝ) :=
  {x | (∀ i, x (some i) ∈ Set.Icc (lo i) (hi i)) ∧
    ∀ j, x none ≤ c j + ∑ i, a j i * x (some i)}

private abbrev interiorAxes (lo hi : ι → ℝ) (x : Option ι → ℝ) :=
  {i : ι // x (some i) ∈ Set.Ioo (lo i) (hi i)}

private noncomputable def extendInterior (lo hi : ι → ℝ) (x : Option ι → ℝ) :
    (Option (interiorAxes lo hi x) → ℝ) →ₗ[ℝ] (Option ι → ℝ) :=
  letI := Classical.propDecidable
  { toFun v := fun
      | none => v none
      | some i => if h : x (some i) ∈ Set.Ioo (lo i) (hi i) then v (some ⟨i,h⟩) else 0
    map_add' v w := by
      ext i
      cases i with
      | none => rfl
      | some i =>
        dsimp only
        by_cases h : x (some i) ∈ Set.Ioo (lo i) (hi i)
        · simp only [dite_eq_left h, Pi.add_apply]
        · simp only [Pi.add_apply, dite_eq_right h, add_zero]
    map_smul' a v := by
      ext i
      cases i with
      | none => rfl
      | some i =>
        dsimp only
        by_cases h : x (some i) ∈ Set.Ioo (lo i) (hi i)
        · simp only [dite_eq_left h, Pi.smul_apply, RingHom.id_apply]
        · simp only [Pi.smul_apply, dite_eq_right h, smul_zero] }

omit [Fintype ι] in
private theorem extendInterior_injective (lo hi : ι → ℝ) (x : Option ι → ℝ) :
    Function.Injective (extendInterior lo hi x) := by
  intro v w h
  funext i
  cases i with
  | none => exact congrFun h none
  | some i =>
    have hcoord := congrFun h (some i.val)
    simpa only [extendInterior, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left i.property] using hcoord

private noncomputable def scoreRows (a : κ → ι → ℝ) :
    (Option ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun v j := v none - ∑ i, a j i * v (some i)
  map_add' v w := by
    ext j
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    abel
  map_smul' b v := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

private theorem vertex_interior_card
    (lo hi : ι → ℝ) (a : κ → ι → ℝ) (c : κ → ℝ) (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore lo hi a c).extremePoints ℝ) :
    Fintype.card (interiorAxes lo hi x) + 1 ≤ Fintype.card κ := by
  classical
  let B := extendInterior lo hi x
  let A := (scoreRows a).comp B
  have hxlaw := mem_extremePoints_iff_left.mp hx
  have hker (v : Option (interiorAxes lo hi x) → ℝ) (hv : A v = 0) : v = 0 := by
    let d := B v
    have hrow (j : κ) : d none = ∑ i, a j i * d (some i) := by
      have hh := congrFun hv j
      change d none - ∑ i, a j i * d (some i) = 0 at hh
      exact sub_eq_zero.mp hh
    let neighborhood : Set ℝ :=
      ⋂ i : interiorAxes lo hi x, {s : ℝ |
        x (some i.val) + s * d (some i.val) ∈ Set.Ioo (lo i.val) (hi i.val)}
    have hopen : IsOpen neighborhood := by
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_Ioo.preimage (by fun_prop)
    have hzero : (0 : ℝ) ∈ neighborhood := by
      simp [neighborhood]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
    have hfeasible (s : ℝ) (hs : s ∈ Metric.ball (0 : ℝ) ε) :
        x + s • d ∈ boundedScore lo hi a c := by
      have hsset := Set.mem_iInter.mp (hball hs)
      refine ⟨?_, ?_⟩
      · intro i
        by_cases hi : x (some i) ∈ Set.Ioo (lo i) (hi i)
        · have hh := hsset ⟨i,hi⟩
          exact Ioo_subset_Icc_self hh
        · have hz : d (some i) = 0 := by
            simp only [d, B, extendInterior, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right hi]
          simpa only [Pi.add_apply, Pi.smul_apply, hz, smul_zero, add_zero] using hxlaw.1.1 i
      · intro j
        have hsum : (∑ i, a j i * (x + s • d) (some i)) =
            (∑ i, a j i * x (some i)) + s * (∑ i, a j i * d (some i)) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib,
            mul_sum]
          congr 1
          apply sum_congr rfl
          intro i _
          ring
        rw [hsum]
        have hbase := hxlaw.1.2 j
        change x none + s * d none ≤ _
        rw [hrow]
        linarith only [hbase]
    let s := ε/2
    have hs : 0 < s := half_pos hε
    have hsε : s < ε := by dsimp [s]; linarith
    have hp := hfeasible s (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hs]; exact hsε)
    have hn := hfeasible (-s) (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos hs]; exact hsε)
    have hmid : x ∈ openSegment ℝ (x+s•d) (x+(-s)•d) := by
      have hm : midpoint ℝ (x+s•d) (x+(-s)•d) = x := by
        ext i
        simp [midpoint_eq_smul_add, invOf_eq_inv]
        ring
      simpa only [hm] using midpoint_mem_openSegment (𝕜 := ℝ) (x+s•d) (x+(-s)•d)
    have he := hxlaw.2 _ hp _ hn hmid
    have hd : d = 0 := by
      ext i
      have hh := congrFun he i
      change x i + s * d i = x i at hh
      exact (mul_eq_zero.mp (show s*d i = 0 by linarith)).resolve_left hs.ne'
    apply extendInterior_injective lo hi x
    change d = B 0
    simpa only [map_zero] using hd
  have hinj : Function.Injective A := by
    intro v w hvw
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hvw, sub_self]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_option] using hdim

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding


set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

/-- Round to the nearest lattice point within an interval with endpoints of
the same parity. At an endpoint the rounded value is forced. -/
private theorem nearest_parity (l u : ℤ) (h : (u-l) % 2 = 0)
    (x : ℝ) (hl : (l : ℝ) ≤ x) (hu : x ≤ u) :
    ∃ z : ℤ, l ≤ z ∧ z ≤ u ∧ (z-l) % 2 = 0 ∧ |(z : ℝ) - x| ≤ 1 := by
  let n := (u-l)/2
  have hn : u = l + 2*n := by dsimp [n]; omega
  let y := (x - l + 1) / 2
  let k := ⌊y⌋
  let z := l + 2*k
  have hFloor := Int.floor_le y
  have hNext := Int.lt_floor_add_one y
  have hFloorN : (0 : ℤ) ≤ k := by
    change (0 : ℤ) ≤ ⌊y⌋
    apply Int.le_floor.mpr
    dsimp [y]
    norm_num
    linarith
  have hFloorUp : k ≤ n := by
    change ⌊y⌋ ≤ n
    apply Int.floor_le_iff.mpr
    dsimp [y]
    have hnR : (u : ℝ) = (l : ℝ) + 2*(n : ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨z, by dsimp [z]; omega, by dsimp [z]; omega, by dsimp [z]; omega, ?_⟩
  apply abs_le.mpr
  have hFloor' : (k : ℝ) ≤ (x - l + 1) / 2 := hFloor
  have hNext' : (x - l + 1) / 2 < (k : ℝ) + 1 := hNext
  have hz : (z : ℝ) = (l : ℝ) + 2*(k : ℝ) := by exact_mod_cast (rfl : z = l + 2*k)
  rw [hz]
  constructor <;> linarith only [hFloor', hNext']

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding

namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

open Finset Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One rounding of the vertex attains the uniform loss bound on all rows. -/
private theorem round_vertex (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hp : ∀ i, (u i-l i) % 2 = 0) (ha : ∀ j i, |a j i| ≤ 1)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ) :
    ∃ z : ι → ℤ, (∀ i, l i ≤ z i ∧ z i ≤ u i ∧ (z i-l i) % 2 = 0) ∧
      ∀ j, x none - (min (Fintype.card ι) (Fintype.card κ-1) : ℕ) ≤
        c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  have hxbox := (mem_extremePoints_iff_left.mp hx).1.1
  have hxscore := (mem_extremePoints_iff_left.mp hx).1.2
  let openAxis (i : ι) := (l i : ℝ) < x (some i) ∧ x (some i) < u i
  have snap (i : ι) :
      ∃ z : ℤ, (l i ≤ z ∧ z ≤ u i ∧ (z - l i) % 2 = 0) ∧
        |(z : ℝ) - x (some i)| ≤ if openAxis i then 1 else 0 := by
    have hlo := (hxbox i).1
    have hhi := (hxbox i).2
    change (l i : ℝ) ≤ x (some i) at hlo
    change x (some i) ≤ (u i : ℝ) at hhi
    by_cases h : openAxis i
    · obtain ⟨z, hzlo, hzhi, hzpar, hz⟩ := nearest_parity (l i) (u i) (hp i) (x (some i)) hlo hhi
      exact ⟨z, ⟨hzlo, hzhi, hzpar⟩, by simpa only [ite_eq_left h] using hz⟩
    · have hb : l i ≤ u i := by exact_mod_cast hlo.trans hhi
      have he : x (some i) = l i ∨ x (some i) = u i := by
        dsimp [openAxis] at h
        exact (not_and_or.mp h).imp (fun t => hlo.antisymm' (le_of_not_gt t))
          (fun t => hhi.antisymm (le_of_not_gt t))
      rcases he with he | he
      · exact ⟨l i, ⟨le_rfl, hb, by simp⟩, by simp only [he, sub_self, abs_zero, ite_eq_right h, le_rfl]⟩
      · exact ⟨u i, ⟨hb, le_rfl, hp i⟩, by simp only [he, sub_self, abs_zero, ite_eq_right h, le_rfl]⟩
  choose z hz using snap
  refine ⟨z, fun i => (hz i).1, fun j => ?_⟩
  let I := univ.filter openAxis
  have hIc : I.card + 1 ≤ Fintype.card κ := by
    have hd := vertex_interior_card (fun i => l i) (fun i => u i) a c x hx
    have hc : Fintype.card (interiorAxes (fun i => l i) (fun i => u i) x) = I.card := by
      exact Fintype.card_ofFinset I (by intro i; change i ∈ I ↔ openAxis i; simp [I])
    exact hc ▸ hd
  have hIt : I.card ≤ Fintype.card ι := card_le_univ I
  have hI : I.card ≤ min (Fintype.card ι) (Fintype.card κ-1) := le_min hIt (by omega)
  have hterm (i : ι) : a j i * (x (some i) - z i) ≤ if openAxis i then 1 else 0 := by
    calc
      _ ≤ |a j i * (x (some i) - z i)| := le_abs_self _
      _ = |a j i| * |(z i : ℝ) - x (some i)| := by rw [abs_mul, abs_sub_comm (x (some i))]
      _ ≤ 1 * |(z i : ℝ) - x (some i)| := mul_le_mul_of_nonneg_right (ha j i) (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using (hz i).2
  have hsum : (∑ i, a j i * (x (some i) - z i)) ≤ (I.card : ℝ) := by
    apply (sum_le_sum (fun i _ => hterm i)).trans
    rw [← sum_filter]
    simp [I]
  simp only [mul_sub, sum_sub_distrib] at hsum
  have hCast : (I.card : ℝ) ≤ (min (Fintype.card ι) (Fintype.card κ-1) : ℕ) := by exact_mod_cast hI
  linarith only [hCast, hsum, hxscore j]

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding


namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

open Finset Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

omit [Fintype κ] in
/-- A greatest feasible objective value occurs at an extreme point of the
score constraints on a bounded coordinate box. -/
private theorem best_score_vertex (lo hi : ι → ℝ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hne : (boundedScore lo hi a c).Nonempty) :
    ∃ x ∈ (boundedScore lo hi a c).extremePoints ℝ,
      ∀ y ∈ boundedScore lo hi a c, y none ≤ x none := by
  classical
  let K := boundedScore lo hi a c
  obtain ⟨anchor, ha⟩ := hne
  let Q := K ∩ {x | anchor none ≤ x none}
  have hs (x : Option ι → ℝ) :
      x ∈ K ↔ (∀ i, lo i ≤ x (some i) ∧ x (some i) ≤ hi i) ∧
        ∀ j, x none ≤ c j + ∑ i, a j i * x (some i) := Iff.rfl
  let j : κ := Classical.choice inferInstance
  let C := c j + ∑ i, |a j i| * max |lo i| |hi i|
  have hC (x : Option ι → ℝ) (hx : x ∈ K) : x none ≤ C := by
    apply ((hs x).mp hx).2 j |>.trans
    apply add_le_add_right
    apply sum_le_sum
    intro i _
    have hxi := ((hs x).mp hx).1 i
    have habs : |x (some i)| ≤ max |lo i| |hi i| := by
      apply abs_le.mpr
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (lo i)).trans hxi.1),
        hxi.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left habs (abs_nonneg _))
  have hKclosed : IsClosed K := by
    have hform : K =
        (⋂ i, {x | lo i ≤ x (some i) ∧ x (some i) ≤ hi i}) ∩
        (⋂ j, {x | x none ≤ c j + ∑ i, a j i * x (some i)}) := by
      ext x
      simp [hs]
    rw [hform]
    refine (isClosed_iInter fun i => ?_).inter (isClosed_iInter fun j => ?_)
    · exact (isClosed_le continuous_const (continuous_apply _)).inter
        (isClosed_le (continuous_apply _) continuous_const)
    · exact isClosed_le (continuous_apply _) (by fun_prop)
  let bounds : Option ι → Set ℝ
    | none => Icc (anchor none) C
    | some i => Icc (lo i) (hi i)
  have hQclosed : IsClosed Q := hKclosed.inter (isClosed_le continuous_const (continuous_apply _))
  have hQcompact : IsCompact Q := by
    apply (isCompact_univ_pi (fun i => show IsCompact (bounds i) from by
      cases i <;> exact isCompact_Icc)).of_isClosed_subset hQclosed
    intro x hx i _
    cases i with
    | none => exact ⟨hx.2, hC x hx.1⟩
    | some i => exact ((hs x).mp hx.1).1 i
  obtain ⟨v, hv, hmax⟩ :=
    hQcompact.exists_isMaxOn ⟨anchor, ha, show anchor none ≤ anchor none from le_rfl⟩ (continuous_apply none).continuousOn
  have maxK (y : Option ι → ℝ) (hy : y ∈ K) : y none ≤ v none := by
    by_cases h : anchor none ≤ y none
    · exact hmax ⟨hy,h⟩
    · exact (le_of_not_ge h).trans hv.2
  let face := K ∩ {x | x none = v none}
  have faceCompact : IsCompact face := by
    have he : face = Q ∩ {x | x none = v none} := by
      ext x
      constructor
      · intro hx
        refine ⟨⟨hx.1, ?_⟩, hx.2⟩
        change anchor none ≤ x none
        exact (show anchor none ≤ v none from hv.2).trans_eq hx.2.symm
      · intro hx
        exact ⟨hx.1.1, hx.2⟩
    rw [he]
    exact hQcompact.inter_right (isClosed_eq (continuous_apply _) continuous_const)
  obtain ⟨w, hw⟩ := faceCompact.extremePoints_nonempty ⟨v,hv.1,rfl⟩
  have hwLaw := mem_extremePoints_iff_left.mp hw
  have hwvalue : w none = v none := hwLaw.1.2
  refine ⟨w, mem_extremePoints_iff_left.mpr ⟨hwLaw.1.1, ?_⟩, fun y hy => hwvalue ▸ maxK y hy⟩
  intro p hp q hq hseg
  obtain ⟨α,β,hα,hβ,hsum,he⟩ := hseg
  have hcoord := congrFun he none
  change α*p none + β*q none = w none at hcoord
  rw [hwvalue] at hcoord
  have hposp := mul_nonneg hα.le (sub_nonneg.mpr (maxK p hp))
  have hposq := mul_nonneg hβ.le (sub_nonneg.mpr (maxK q hq))
  have hab : α*(v none-p none)+β*(v none-q none)=0 := by
    linear_combination v none * hsum - hcoord
  have hpEq : p none = v none := by
    have hz : α*(v none-p none) = 0 := by linarith only [hposp,hposq,hab]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hα.ne')).symm
  have hqEq : q none = v none := by
    have hz : β*(v none-q none) = 0 := by linarith only [hposp,hposq,hab]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hβ.ne')).symm
  exact hwLaw.2 p ⟨hp,hpEq⟩ q ⟨hq,hqEq⟩ ⟨α,β,hα,hβ,hsum,he⟩

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding


namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

/-- The closest parity point determines a direction and an error of at most one.
At positive error the other neighboring parity point is always available. -/
private theorem neighboring_parity_points (l u : ℤ) (h : (u-l) % 2 = 0)
    (x : ℝ) (hl : (l : ℝ) ≤ x) (hu : x ≤ u) :
    ∃ z : ℤ, ∃ direction : ℤ, ∃ error : ℝ,
      (direction = 1 ∨ direction = -1) ∧
      0 ≤ error ∧ error ≤ 1 ∧
      l ≤ z ∧ z ≤ u ∧ (z-l) % 2 = 0 ∧
      (z : ℝ) - x = direction * error ∧
      (0 < error →
        l ≤ z-2*direction ∧ z-2*direction ≤ u ∧
        (z-2*direction-l) % 2 = 0 ∧
        ((z-2*direction : ℤ) : ℝ) - x = direction * (error-2)) := by
  obtain ⟨z, hzlo, hzhi, hz, hdist⟩ := nearest_parity l u h x hl hu
  by_cases hSide : x ≤ (z : ℝ)
  · refine ⟨z, 1, (z : ℝ)-x, Or.inl rfl, by linarith, ?_, hzlo, hzhi, hz, by simp, ?_⟩
    · exact (le_abs_self _).trans hdist
    · intro he
      have hlt : l < z := by exact_mod_cast (show (l : ℝ) < z by linarith)
      refine ⟨by omega, by omega, by omega, ?_⟩
      push_cast
      ring
  · refine ⟨z, -1, x-(z : ℝ), Or.inr rfl, by linarith, ?_, hzlo, hzhi, hz, by push_cast; ring, ?_⟩
    · rw [abs_sub_comm] at hdist
      exact (le_abs_self _).trans hdist
    · intro he
      have hlt : z < u := by exact_mod_cast (show (z : ℝ) < u by linarith)
      refine ⟨by omega, by omega, by omega, ?_⟩
      push_cast
      ring

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding

namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private def roundingError (x : ℝ) (flip : Bool) : ℝ := if flip then x - 2 else x

private def scoreChange (p : Bool × Bool) (x y : ℝ) : ℝ :=
  (if p.1 then x else -x) + (if p.2 then y else -y)

private theorem flip_pair_bound (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hab : 1 ≤ a+b) (missing p : Bool × Bool)
    (hne : p ≠ missing) :
    -1 ≤ scoreChange p (roundingError a missing.1) (roundingError b missing.2) := by
  rcases missing with ⟨m₁,m₂⟩
  rcases p with ⟨p₁,p₂⟩
  cases m₁ <;> cases m₂ <;> cases p₁ <;> cases p₂ <;>
    simp [scoreChange, roundingError] at hne ⊢ <;> linarith

private theorem three_rows_rounding (R : Finset (Bool × Bool)) (hR : R.card ≤ 3)
    (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    ∃ choice : Bool × Bool, ∀ p ∈ R,
      -1 ≤ scoreChange p (roundingError a choice.1) (roundingError b choice.2) := by
  by_cases h : a + b ≤ 1
  · refine ⟨(false,false), fun ⟨p,q⟩ _ => ?_⟩
    cases p <;> cases q <;> simp [scoreChange, roundingError] <;> linarith
  · have hex : ∃ missing : Bool × Bool, missing ∉ R := by
      by_contra! hh
      have heq : R = Finset.univ := Finset.eq_univ_of_forall hh
      rw [heq, Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at hR
      omega
    obtain ⟨missing, hmiss⟩ := hex
    refine ⟨missing, fun p hp => flip_pair_bound a b ha ha' hb hb' (by linarith) missing p ?_⟩
    rintro rfl
    exact hmiss hp

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding

namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private def reorient (d : ℤ) (p : Bool) : Bool := if d = 1 then p else !p

private def parityOK (l u z : ℤ) : Prop :=
  l ≤ z ∧ z ≤ u ∧ (z-l) % 2 = 0

private lemma orient_change (d : ℤ) (hd : d = 1 ∨ d = -1) (p : Bool) (z : ℝ) :
    (if p then (d : ℝ)*z else -((d : ℝ)*z)) =
      if reorient d p then z else -z := by
  rcases hd with rfl | rfl <;> cases p <;> norm_num [reorient]

private theorem two_free_parity (R : Finset (Bool × Bool)) (hR : R.card ≤ 3)
    (l₁ u₁ l₂ u₂ : ℤ) (h₁ : (u₁-l₁) % 2 = 0) (h₂ : (u₂-l₂) % 2 = 0)
    (x₁ x₂ : ℝ) (hl₁ : (l₁ : ℝ) ≤ x₁) (hu₁ : x₁ ≤ u₁)
    (hl₂ : (l₂ : ℝ) ≤ x₂) (hu₂ : x₂ ≤ u₂) :
    ∃ z₁ z₂ : ℤ, parityOK l₁ u₁ z₁ ∧ parityOK l₂ u₂ z₂ ∧
      ∀ p ∈ R, scoreChange p x₁ x₂ - 1 ≤ scoreChange p z₁ z₂ := by
  obtain ⟨z₁,d₁,e₁,hd₁,he₁,he₁',a₁,b₁,c₁,hn₁,hf₁⟩ :=
    neighboring_parity_points l₁ u₁ h₁ x₁ hl₁ hu₁
  obtain ⟨z₂,d₂,e₂,hd₂,he₂,he₂',a₂,b₂,c₂,hn₂,hf₂⟩ :=
    neighboring_parity_points l₂ u₂ h₂ x₂ hl₂ hu₂
  let orient (p : Bool × Bool) := (reorient d₁ p.1, reorient d₂ p.2)
  have hchange (p : Bool × Bool) (v₁ v₂ g₁ g₂ : ℝ)
      (hg₁ : v₁-x₁ = (d₁ : ℝ)*g₁) (hg₂ : v₂-x₂ = (d₂ : ℝ)*g₂) :
      scoreChange p v₁ v₂ - scoreChange p x₁ x₂ = scoreChange (orient p) g₁ g₂ := by
    have hx₁ := orient_change d₁ hd₁ p.1 g₁
    have hx₂ := orient_change d₂ hd₂ p.2 g₂
    rw [← hg₁] at hx₁
    rw [← hg₂] at hx₂
    rcases p with ⟨p,q⟩
    cases p <;> cases q <;> simp [scoreChange, orient] at hx₁ hx₂ ⊢ <;> linarith only [hx₁,hx₂]
  by_cases hnear : e₁ + e₂ ≤ 1
  · refine ⟨z₁,z₂,⟨a₁,b₁,c₁⟩,⟨a₂,b₂,c₂⟩,fun p _ => ?_⟩
    have hb : -1 ≤ scoreChange (orient p) e₁ e₂ := by
      generalize orient p = q
      rcases q with ⟨q₁,q₂⟩
      cases q₁ <;> cases q₂ <;> simp [scoreChange] <;> linarith
    rw [← hchange p z₁ z₂ e₁ e₂ hn₁ hn₂] at hb
    linarith
  · let P := R.image orient
    have hP : P.card ≤ 3 := Finset.card_image_le.trans hR
    obtain ⟨flip,hflip⟩ := three_rows_rounding P hP e₁ e₂ he₁ he₁' he₂ he₂'
    obtain ⟨fa₁,fb₁,fc₁,fd₁⟩ := hf₁ (by linarith)
    obtain ⟨fa₂,fb₂,fc₂,fd₂⟩ := hf₂ (by linarith)
    let y₁ := if flip.1 then z₁-2*d₁ else z₁
    let y₂ := if flip.2 then z₂-2*d₂ else z₂
    have hv₁ : parityOK l₁ u₁ y₁ := by
      dsimp [y₁, parityOK]
      split
      · exact ⟨fa₁,fb₁,fc₁⟩
      · exact ⟨a₁,b₁,c₁⟩
    have hv₂ : parityOK l₂ u₂ y₂ := by
      dsimp [y₂, parityOK]
      split
      · exact ⟨fa₂,fb₂,fc₂⟩
      · exact ⟨a₂,b₂,c₂⟩
    have hy₁ : (y₁ : ℝ)-x₁ = d₁*roundingError e₁ flip.1 := by
      cases h : flip.1
      · simpa [y₁,roundingError,h] using hn₁
      · simpa [y₁,roundingError,h] using fd₁
    have hy₂ : (y₂ : ℝ)-x₂ = d₂*roundingError e₂ flip.2 := by
      cases h : flip.2
      · simpa [y₂,roundingError,h] using hn₂
      · simpa [y₂,roundingError,h] using fd₂
    refine ⟨y₁,y₂,hv₁,hv₂,fun p hp => ?_⟩
    have hb := hflip (orient p) (Finset.mem_image_of_mem _ hp)
    rw [← hchange p y₁ y₂ _ _ hy₁ hy₂] at hb
    linarith

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding


namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

open Finset Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

omit [Nonempty κ] in
private theorem round_three_vertex (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hκ : Fintype.card κ = 3)
    (hp : ∀ i, (u i-l i) % 2 = 0) (ha : ∀ j i, a j i = 1 ∨ a j i = -1)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ) :
    ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
      ∀ j, x none - 1 ≤ c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  have hbox := (mem_extremePoints_iff_left.mp hx).1.1
  have hscore := (mem_extremePoints_iff_left.mp hx).1.2
  let I := Finset.univ.filter (fun i : ι => (l i : ℝ) < x (some i) ∧ x (some i) < u i)
  have hIc : I.card ≤ 2 := by
    have hv := vertex_interior_card (fun i => l i) (fun i => u i) a c x hx
    have hc : Fintype.card (interiorAxes (fun i => l i) (fun i => u i) x) = I.card := by
      exact Fintype.card_ofFinset I (by
        intro i
        change i ∈ I ↔ (l i : ℝ) < x (some i) ∧ x (some i) < u i
        simp [I])
    rw [hc,hκ] at hv
    omega
  have hlo (i : ι) : (l i : ℝ) ≤ x (some i) := (hbox i).1
  have hhi (i : ι) : x (some i) ≤ (u i : ℝ) := (hbox i).2
  have hBounds (i : ι) : l i ≤ u i := by exact_mod_cast (hlo i).trans (hhi i)
  have outside (i : ι) (hi : i ∉ I) :
      ∃ z : ℤ, parityOK (l i) (u i) z ∧ (z : ℝ) = x (some i) := by
    simp only [I,mem_filter,Finset.mem_univ,true_and] at hi
    rcases not_and_or.mp hi with hl|hu
    · exact ⟨l i, ⟨le_rfl,hBounds i, by simp⟩, (hlo i).antisymm (le_of_not_gt hl)⟩
    · exact ⟨u i, ⟨hBounds i,le_rfl,hp i⟩, (hhi i).antisymm (le_of_not_gt hu) |>.symm⟩
  have chooseInside :
      ∃ z : I → ℤ, (∀ i, parityOK (l i.val) (u i.val) (z i)) ∧
        ∀ j, (∑ i : I, a j i.val * x (some i.val)) - 1 ≤ ∑ i : I, a j i.val * (z i : ℝ) := by
    by_cases ht : I.card = 2
    · obtain ⟨i₁,i₂,hi12,hI⟩ := card_eq_two.mp ht
      have hI₁ : i₁ ∈ I := by simp [hI]
      have hI₂ : i₂ ∈ I := by simp [hI]
      let s (j : κ) := (decide (a j i₁ = 1), decide (a j i₂ = 1))
      let rows := Finset.univ.image s
      have hRows : rows.card ≤ 3 := card_image_le.trans (by simp [hκ])
      obtain ⟨z₁,z₂,hz₁,hz₂,hrows⟩ := two_free_parity rows hRows
        (l i₁) (u i₁) (l i₂) (u i₂) (hp i₁) (hp i₂)
        (x (some i₁)) (x (some i₂)) (hlo i₁) (hhi i₁) (hlo i₂) (hhi i₂)
      let z (i : I) := if i.val = i₁ then z₁ else z₂
      have hmem (i : I) : i.val = i₁ ∨ i.val = i₂ := by
        have hi : i.val ∈ ({i₁,i₂} : Finset ι) := hI ▸ i.property
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
      refine ⟨z, ?_, fun j => ?_⟩
      · intro i
        rcases hmem i with hi|hi
        · simpa [z,hi] using hz₁
        · simpa [z,hi,hi12.symm] using hz₂
      · let J : I := ⟨i₁,hI₁⟩
        let K : I := ⟨i₂,hI₂⟩
        have hJK : J ≠ K := fun he => hi12 (congrArg Subtype.val he)
        have hUniv : (univ : Finset I) = {J,K} := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact (hmem i).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
        rw [hUniv, sum_insert (by simpa using hJK), sum_insert (by simpa using hJK),
          sum_singleton, sum_singleton]
        change a j i₁ * x (some i₁) + a j i₂ * x (some i₂) - 1 ≤
          a j i₁ * (z J : ℝ) + a j i₂ * (z K : ℝ)
        have hrow := hrows (s j) (mem_image_of_mem _ (Finset.mem_univ j))
        rcases ha j i₁ with h₁|h₁ <;> rcases ha j i₂ with h₂|h₂ <;>
          norm_num [s,scoreChange,z,J,K,hi12.symm,h₁,h₂] at hrow ⊢ <;>
          linarith only [hrow]
    · have ht' : I.card ≤ 1 := by omega
      have round (i : I) :
          ∃ z : ℤ, parityOK (l i.val) (u i.val) z ∧ |(z : ℝ)-x (some i.val)| ≤ 1 := by
        obtain ⟨z,hz₁,hz₂,hz₃,hz₄⟩ := nearest_parity _ _ (hp i.val) _ (hlo i.val) (hhi i.val)
        exact ⟨z,⟨hz₁,hz₂,hz₃⟩,hz₄⟩
      choose z hz using round
      refine ⟨z,fun i => (hz i).1,fun j => ?_⟩
      have hb : (∑ i : I, a j i.val * (x (some i.val) - z i)) ≤ ∑ _ : I, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        have hi := abs_le.mp (hz i).2
        rcases ha j i.val with h|h <;> rw [h] <;> linarith
      simp only [mul_sub,sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, mul_one] at hb
      have htR : (I.card : ℝ) ≤ 1 := by exact_mod_cast ht'
      linarith only [hb,htR]
  obtain ⟨w,hw,hrows⟩ := chooseInside
  have roundedOutside (i : ι) : ∃ z : ℤ, parityOK (l i) (u i) z ∧
      (i ∉ I → (z : ℝ) = x (some i)) := by
    by_cases h : i ∈ I
    · exact ⟨l i,⟨le_rfl,hBounds i,by simp⟩,fun hh => (hh h).elim⟩
    · obtain ⟨z,hz,hx⟩ := outside i h
      exact ⟨z,hz,fun _ => hx⟩
  choose f hf using roundedOutside
  let z (i : ι) := if h : i ∈ I then w ⟨i,h⟩ else f i
  refine ⟨z,fun i => ?_,fun j => ?_⟩
  · by_cases h : i ∈ I
    · simpa only [z,dite_eq_left h] using hw ⟨i,h⟩
    · simpa only [z,dite_eq_right h] using (hf i).1
  · have hsplit (g : ι → ℝ) : ∑ i, g i = (∑ i : I, g i.val) + ∑ i ∈ univ \ I, g i := by
      rw [sum_coe_sort, add_comm, sum_sdiff (subset_univ I)]
    have hout : ∑ i ∈ univ \ I, a j i * (z i : ℝ) =
        ∑ i ∈ univ \ I, a j i * x (some i) := by
      refine sum_congr rfl (fun i hi => ?_)
      have hn := (mem_sdiff.mp hi).2
      rw [show z i = f i from dite_eq_right hn, (hf i).2 hn]
    have hin : ∑ i : I, a j i.val * (z i.val : ℝ) = ∑ i : I, a j i.val * (w i : ℝ) := by
      apply sum_congr rfl
      intro i _
      simp only [z,dite_eq_left i.property]
    rw [hsplit,hin,hout]
    have hbase := hscore j
    rw [hsplit] at hbase
    linarith only [hbase,hrows j]

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding


namespace D5.S3.Combinatorics.Polycubes.ParityScoreRounding

open Finset Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]

private theorem parity_score_approximation (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hlu : ∀ i, l i ≤ u i) (hp : ∀ i, (u i-l i) % 2 = 0) (ha : ∀ j i, |a j i| ≤ 1) :
    ∃ x ∈ boundedScore (fun i => l i) (fun i => u i) a c,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, l i ≤ z i ∧ z i ≤ u i ∧ (z i-l i) % 2 = 0) ∧
        ∀ j, x none - (min (Fintype.card ι) (Fintype.card κ-1) : ℕ) ≤
          c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  let y : Option ι → ℝ := fun
    | none => ∑ j, -|c j + ∑ i, a j i * (l i : ℝ)|
    | some i => l i
  have hY : y ∈ boundedScore (fun i => l i) (fun i => u i) a c := by
    refine ⟨fun i => ⟨le_rfl, ?_⟩, fun j => ?_⟩
    · change (l i : ℝ) ≤ (u i : ℝ)
      exact_mod_cast hlu i
    · let s : κ → ℝ := fun j => -|c j + ∑ i, a j i * (l i : ℝ)|
      change (∑ k, s k) ≤ c j + ∑ i, a j i * (l i : ℝ)
      have hsj : s j ≤ c j + ∑ i, a j i * (l i : ℝ) := neg_abs_le _
      have hrest : (∑ k ∈ univ.erase j, s k) ≤ 0 :=
        sum_nonpos (fun k _ => neg_nonpos.mpr (abs_nonneg _))
      rw [← sum_erase_add univ s (mem_univ j)]
      linarith
  obtain ⟨x,hx,hmax⟩ := best_score_vertex _ _ a c ⟨y,hY⟩
  exact ⟨x,(mem_extremePoints_iff_left.mp hx).1,hmax,round_vertex l u a c hp ha x hx⟩

/-- Round one attained continuous optimum to the step-two grid with a common loss
bound for all signed rows. With three rows, one unit suffices even when the
optimizer has two strictly interior coordinates. -/
theorem signed_parity_approximation (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hlu : ∀ i, l i ≤ u i) (hp : ∀ i, (u i-l i) % 2 = 0) (ha : ∀ j i, a j i = 1 ∨ a j i = -1) :
    let loss := min (Fintype.card ι) (if Fintype.card κ = 3 then 1 else Fintype.card κ-1)
    ∃ x ∈ boundedScore (fun i => l i) (fun i => u i) a c,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
        ∀ j, x none - (loss : ℝ) ≤ c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  intro loss
  by_cases hcase : Fintype.card κ = 3 ∧ 2 ≤ Fintype.card ι
  · have hne : (boundedScore (fun i => l i) (fun i => u i) a c).Nonempty := by
      obtain ⟨x, hx, _⟩ := parity_score_approximation l u a c hlu hp
        (fun j i => by rcases ha j i with h|h <;> rw [h] <;> norm_num)
      exact ⟨x,hx⟩
    obtain ⟨x,hx,hmax⟩ := best_score_vertex _ _ a c hne
    have hLoss : loss = 1 := by
      dsimp [loss]
      rw [ite_eq_left hcase.1, min_eq_right (by omega)]
    rw [hLoss]
    refine ⟨x,(mem_extremePoints_iff_left.mp hx).1,hmax,?_⟩
    simpa only [Nat.cast_one] using round_three_vertex l u a c hcase.1 hp ha x hx
  · have hLoss : loss = min (Fintype.card ι) (Fintype.card κ-1) := by
      dsimp [loss]
      by_cases h : Fintype.card κ = 3
      · have hc : Fintype.card ι ≤ 1 := by
          have hn : ¬ 2 ≤ Fintype.card ι := fun hh => hcase ⟨h,hh⟩
          omega
        rw [ite_eq_left h, h, min_eq_left hc, min_eq_left (by omega)]
      · rw [ite_eq_right h]
    rw [hLoss]
    exact parity_score_approximation l u a c hlu hp
      (fun j i => by rcases ha j i with h|h <;> rw [h] <;> norm_num)

end D5.S3.Combinatorics.Polycubes.ParityScoreRounding
