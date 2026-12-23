/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/CubicalSlice
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cubical integration transfers finite correlation to real order slices. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.FiniteSliceCorrelation
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Cubical integration and continuous correlation -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace AiresKahn

noncomputable section

section Grid

variable {ι : Type*}

/-- The half-open unit cube, partitioned by the grid cells below. -/
def unitCube : Set (ι → ℝ) := Set.pi univ (fun _ => Ico 0 1)

private theorem denominator_pos (n : ℕ) : 0 < (n + 1 : ℝ) := by positivity

/-- Index of the half-open interval containing a point of `[0,1)`. -/
def gridIndex (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  ⟨min n ⌊(n + 1 : ℝ) * x⌋₊, Nat.lt_succ_of_le (min_le_left ..)⟩

/-- The left endpoint of a grid interval. -/
def gridPoint (n : ℕ) (j : Fin (n + 1)) : ℝ := (j.val : ℝ) / (n + 1)

private theorem gridPoint_strictMono (n : ℕ) : StrictMono (gridPoint n) := by
  intro j k hjk
  exact div_lt_div_of_pos_right (by exact_mod_cast hjk) (denominator_pos n)

private theorem gridPoint_mem (n : ℕ) (j : Fin (n + 1)) : gridPoint n j ∈ Ico 0 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (denominator_pos n).le, ?_⟩
  apply (div_lt_iff₀ (denominator_pos n)).2
  rw [one_mul]
  exact_mod_cast j.isLt

private def gridCell (n : ℕ) (u : ι → Fin (n + 1)) : Set (ι → ℝ) :=
  Set.pi univ fun i => Ico (gridPoint n (u i)) (((u i).val + 1 : ℝ) / (n + 1))

private theorem mem_interval_gridIndex (n : ℕ) {x : ℝ} (hx : x ∈ Ico 0 1) :
    x ∈ Ico (gridPoint n (gridIndex n x)) (((gridIndex n x).val + 1 : ℝ) / (n + 1)) := by
  have hp := denominator_pos n
  have hnonneg : 0 ≤ (n + 1 : ℝ) * x := mul_nonneg hp.le hx.1
  have hlt : ⌊(n + 1 : ℝ) * x⌋₊ < n + 1 := by
    apply (Nat.floor_lt hnonneg).2
    push_cast
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx.2 hp
  have hindex : (gridIndex n x).val = ⌊(n + 1 : ℝ) * x⌋₊ :=
    min_eq_right (Nat.le_of_lt_succ hlt)
  refine ⟨(div_le_iff₀ hp).2 ?_, (lt_div_iff₀ hp).2 ?_⟩
  · rw [hindex, mul_comm x]
    exact Nat.floor_le hnonneg
  · rw [hindex, mul_comm]
    exact Nat.lt_floor_add_one _

private theorem gridIndex_eq_of_mem (n : ℕ) (j : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Ico (gridPoint n j) ((j.val + 1 : ℝ) / (n + 1))) :
    gridIndex n x = j := by
  have hp := denominator_pos n
  have hx₀ : (j.val : ℝ) ≤ (n + 1 : ℝ) * x := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).1 hx.1
  have hx₁ : (n + 1 : ℝ) * x < (j.val + 1 : ℝ) := by
    rw [mul_comm]
    exact (lt_div_iff₀ hp).1 hx.2
  apply Fin.ext
  change min n ⌊(n + 1 : ℝ) * x⌋₊ = j.val
  have hfloor : ⌊(n + 1 : ℝ) * x⌋₊ = j.val :=
    Nat.floor_eq_on_Ico j.val _ ⟨hx₀, hx₁⟩
  rw [hfloor, min_eq_right (Nat.le_of_lt_succ j.isLt)]

private theorem gridCell_subset_cube (n : ℕ) (u : ι → Fin (n + 1)) :
    gridCell n u ⊆ unitCube := by
  intro z hz i hi
  have hzi := hz i hi
  refine ⟨(gridPoint_mem n (u i)).1.trans hzi.1, hzi.2.trans_le ?_⟩
  apply (div_le_iff₀ (denominator_pos n)).2
  rw [one_mul]
  exact_mod_cast Nat.succ_le_of_lt (u i).isLt

private theorem cube_eq_iUnion_gridCell (n : ℕ) :
    (unitCube : Set (ι → ℝ)) = ⋃ u, gridCell n u := by
  ext z
  simp only [mem_iUnion]
  constructor
  · intro hz
    exact ⟨fun i => gridIndex n (z i), fun i hi => mem_interval_gridIndex n (hz i hi)⟩
  · rintro ⟨u, hu⟩
    exact gridCell_subset_cube n u hu

private theorem disjoint_gridCell (n : ℕ) : Pairwise (fun u v : ι → Fin (n + 1) =>
    Disjoint (gridCell n u) (gridCell n v)) := by
  intro u v huv
  apply Set.disjoint_left.2
  intro z hzu hzv
  apply huv
  funext i
  exact (gridIndex_eq_of_mem n (u i) (hzu i (mem_univ _))).symm.trans
    (gridIndex_eq_of_mem n (v i) (hzv i (mem_univ _)))

variable [Fintype ι]

private theorem measurableSet_gridCell (n : ℕ) (u : ι → Fin (n + 1)) :
    MeasurableSet (gridCell n u) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

private theorem volume_gridCell (n : ℕ) (u : ι → Fin (n + 1)) :
    volume.real (gridCell n u) = (1 / (n + 1 : ℝ)) ^ Fintype.card ι := by
  unfold gridCell
  rw [measureReal_def, Real.volume_pi_Ico_toReal]
  · have h (i : ι) : ((u i).val + 1 : ℝ) / (n + 1) - gridPoint n (u i) =
        1 / (n + 1 : ℝ) := by
      unfold gridPoint
      rw [← sub_div, add_sub_cancel_left]
    simp only [h, Finset.prod_const, Finset.card_univ]
  · intro i
    apply div_le_div_of_nonneg_right _ (denominator_pos n).le
    exact le_add_of_nonneg_right zero_le_one

omit [Fintype ι] in
private theorem gridIndex_eq_on_cell (n : ℕ) (h : (ι → Fin (n + 1)) → ℝ)
    (u : ι → Fin (n + 1)) :
    EqOn (fun z : ι → ℝ => h (fun i => gridIndex n (z i))) (fun _ => h u) (gridCell n u) := by
  intro z hz
  change h (fun i => gridIndex n (z i)) = h u
  apply congrArg h
  funext i
  exact gridIndex_eq_of_mem n (u i) (hz i (mem_univ _))

private theorem integrableOn_gridCell (n : ℕ) (h : (ι → Fin (n + 1)) → ℝ)
    (u : ι → Fin (n + 1)) :
    IntegrableOn (fun z : ι → ℝ => h (fun i => gridIndex n (z i))) (gridCell n u) := by
  have hfin : volume (gridCell n u) ≠ ∞ := by
    unfold gridCell
    rw [Real.volume_pi_Ico]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  exact (integrableOn_const (C := h u) hfin).congr_fun
    (gridIndex_eq_on_cell n h u).symm (measurableSet_gridCell n u)

private theorem integrableOn_gridIndex (n : ℕ) (h : (ι → Fin (n + 1)) → ℝ) :
    IntegrableOn (fun z : ι → ℝ => h (fun i => gridIndex n (z i))) unitCube := by
  classical
  rw [cube_eq_iUnion_gridCell n]
  have heq : (⋃ u, gridCell n u : Set (ι → ℝ)) =
      ⋃ u ∈ (Finset.univ : Finset (ι → Fin (n + 1))), gridCell n u := by simp
  rw [heq]
  exact integrableOn_finset_iUnion.2 fun u _ => integrableOn_gridCell n h u

/-- Integrating a function constant on each half-open cubical cell amounts to a
uniform finite sum, including when the coordinate set is empty. -/
theorem integral_gridIndex [DecidableEq ι] (n : ℕ) (h : (ι → Fin (n + 1)) → ℝ) :
    (∫ z in unitCube, h (fun i => gridIndex n (z i))) =
      (1 / (n + 1 : ℝ)) ^ Fintype.card ι * ∑ u, h u := by
  rw [cube_eq_iUnion_gridCell n,
    integral_iUnion_fintype (measurableSet_gridCell n) (disjoint_gridCell n) (integrableOn_gridCell n h),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [setIntegral_congr_fun (measurableSet_gridCell n u) (gridIndex_eq_on_cell n h u),
    setIntegral_const, volume_gridCell, smul_eq_mul]

private theorem gridIndex_monotone (n : ℕ) : Monotone (gridIndex n) :=
  fun _ _ h => min_le_min_left n (Nat.floor_mono (mul_le_mul_of_nonneg_left h (denominator_pos n).le))

private theorem tendsto_gridPoint {t : ℝ} (ht : t ∈ Icc 0 1) :
    Tendsto (fun n => gridPoint n (gridIndex n t)) atTop (𝓝 t) := by
  have hdist (n : ℕ) : dist (gridPoint n (gridIndex n t)) t ≤ 1 / (n + 1 : ℝ) := by
    have hp := denominator_pos n
    have hbounds : gridPoint n (gridIndex n t) ≤ t ∧
        t ≤ ((gridIndex n t).val + 1 : ℝ) / (n + 1) := by
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · have h := mem_interval_gridIndex n ⟨ht.1, hlt⟩
        exact ⟨h.1, h.2.le⟩
      · have hindex : (gridIndex n 1).val = n := by
          change min n ⌊(n + 1 : ℝ) * 1⌋₊ = n
          rw [mul_one, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast, min_eq_left]
          exact Nat.le_succ _
        refine ⟨(gridPoint_mem n _).2.le, ?_⟩
        rw [hindex, div_self hp.ne']
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hbounds.1)]
    have hsplit : ((gridIndex n t).val + 1 : ℝ) / (n + 1) =
        gridPoint n (gridIndex n t) + 1 / (n + 1 : ℝ) := by
      rw [gridPoint, add_div]
    rw [hsplit] at hbounds
    linarith only [hbounds.2]
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hev := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε
  exact eventually_atTop.1 (hev.mono fun n hn => (hdist n).trans_lt hn)

private theorem eventually_le_iff_of_ne {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (hab : a ≠ b) :
    ∀ᶠ n in atTop, f n ≤ g n ↔ a ≤ b := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact (hf.eventually_lt hg h).mono fun _ hn => iff_of_true hn.le h.le
  · exact (hg.eventually_lt hf h).mono fun _ hn => iff_of_false hn.not_ge h.not_ge

private theorem ae_coords_ne [DecidableEq ι] (i j : ι) (hij : i ≠ j) :
    ∀ᵐ z : ι → ℝ ∂volume, z i ≠ z j := by
  let l : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j
  have hp : LinearMap.ker l ≠ ⊤ := by
    intro h
    have hmem : (Pi.single i (1 : ℝ)) ∈ LinearMap.ker l := by rw [h]; trivial
    simp [l, LinearMap.mem_ker, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hmem
  have hnull := Measure.addHaar_submodule (volume : Measure (ι → ℝ)) (LinearMap.ker l) hp
  have heq : (LinearMap.ker l : Set (ι → ℝ)) = {z | z i = z j} := by
    ext z
    simp [l, LinearMap.mem_ker, sub_eq_zero]
  rw [heq] at hnull
  exact ae_iff.2 (by simpa using hnull)

private theorem ae_coord_ne (i : ι) (t : ℝ) :
    ∀ᵐ z : ι → ℝ ∂volume, z i ≠ t := by
  rw [volume_pi]
  exact Measure.ae_eval_ne (fun _ : ι => (volume : Measure ℝ)) i t

omit [Fintype ι] in
private theorem measurableSet_unitCube [Countable ι] : MeasurableSet (unitCube : Set (ι → ℝ)) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

private theorem finiteMeasure_unitCube :
    IsFiniteMeasure (volume.restrict (unitCube : Set (ι → ℝ))) := by
  apply isFiniteMeasure_restrict.2
  unfold unitCube
  rw [Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

omit [Fintype ι] in
private theorem gridTuple_mem_box (n : ℕ) (u : ι → Fin (n + 1)) :
    (fun i => gridPoint n (u i)) ∈ Icc (0 : ι → ℝ) 1 :=
  ⟨fun i => (gridPoint_mem n (u i)).1, fun i => (gridPoint_mem n (u i)).2.le⟩

open scoped Classical in
private theorem tendsto_integral_gridPoint {f : (ι → ℝ) → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) ^ Fintype.card ι *
      ∑ u : ι → Fin (n + 1), f (fun i => gridPoint n (u i))) atTop
        (𝓝 (∫ z in Icc 0 1, f z)) := by
  classical
  let μ := volume.restrict (unitCube : Set (ι → ℝ))
  let : IsFiniteMeasure μ := finiteMeasure_unitCube
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).bddAbove_image hf.norm
  have hae : (unitCube : Set (ι → ℝ)) =ᵐ[volume] Icc 0 1 := by
    rw [volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc
  rw [← Measure.restrict_congr_set hae]
  simp_rw [← integral_gridIndex]
  refine tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => C)
    (fun n => (integrableOn_gridIndex n (fun u =>
      f (fun i => gridPoint n (u i)))).aestronglyMeasurable)
    (integrable_const C) (fun n => ?_) ?_
  · exact Eventually.of_forall fun _ => hC ⟨_, gridTuple_mem_box n _, rfl⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_unitCube (ι := ι))]
      with z hz
    have hz' : z ∈ Icc (0 : ι → ℝ) 1 :=
      ⟨fun i => (hz i (mem_univ _)).1, fun i => (hz i (mem_univ _)).2.le⟩
    refine (hf z hz').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact tendsto_pi_nhds.2 fun i => tendsto_gridPoint (Ico_subset_Icc_self (hz i (mem_univ _)))
    · exact Eventually.of_forall fun n => gridTuple_mem_box n _

/-- Finite FKG passes to Lebesgue integrals on a closed unit cube for
continuous weights and observables. Compactness supplies the common bounds. -/
theorem integral_unitCube_fkg {w f g : (ι → ℝ) → ℝ}
    (hw : ContinuousOn w (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1))
    (hw₀ : ∀ x ∈ Icc 0 1, 0 ≤ w x) (hf₀ : ∀ x ∈ Icc 0 1, 0 ≤ f x)
    (hg₀ : ∀ x ∈ Icc 0 1, 0 ≤ g x) (hfm : MonotoneOn f (Icc 0 1))
    (hgm : MonotoneOn g (Icc 0 1))
    (hwlat : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, w x * w y ≤ w (x ⊓ y) * w (x ⊔ y)) :
    (∫ x in Icc 0 1, w x * f x) * (∫ x in Icc 0 1, w x * g x) ≤
      (∫ x in Icc 0 1, w x) * (∫ x in Icc 0 1, w x * (f x * g x)) := by
  classical
  refine le_of_tendsto_of_tendsto
    ((tendsto_integral_gridPoint (hw.mul hf)).mul (tendsto_integral_gridPoint (hw.mul hg)))
    ((tendsto_integral_gridPoint hw).mul (tendsto_integral_gridPoint (hw.mul (hf.mul hg)))) ?_
  refine Eventually.of_forall fun n => ?_
  let p (u : ι → Fin (n + 1)) (i : ι) := gridPoint n (u i)
  have hp (u : ι → Fin (n + 1)) := gridTuple_mem_box n u
  have hpmono : Monotone p := fun _ _ huv i => (gridPoint_strictMono n).monotone (huv i)
  have hinf (u v) : p (u ⊓ v) = p u ⊓ p v := by
    funext i
    exact (gridPoint_strictMono n).monotone.map_min
  have hsup (u v) : p (u ⊔ v) = p u ⊔ p v := by
    funext i
    exact (gridPoint_strictMono n).monotone.map_max
  have hgrid := fkg (f ∘ p) (g ∘ p) (w ∘ p)
    (fun u => hw₀ _ (hp u)) (fun u => hf₀ _ (hp u)) (fun u => hg₀ _ (hp u))
    (fun u v huv => hfm (hp u) (hp v) (hpmono huv))
    (fun u v huv => hgm (hp u) (hp v) (hpmono huv))
    (fun u v => by simpa only [Function.comp_apply, hinf, hsup] using hwlat _ (hp u) _ (hp v))
  let scale : ℝ := (1 / (n + 1 : ℝ)) ^ Fintype.card ι
  change (scale * _) * (scale * _) ≤ (scale * _) * (scale * _)
  simp only [mul_mul_mul_comm scale]
  exact mul_le_mul_of_nonneg_left hgrid (mul_self_nonneg scale)

section Ordered

variable [Preorder ι]

private theorem eventually_gridSlice_iff (below above : Set ι)
    {z : ι → ℝ} {mark cap : ℝ} (hz : z ∈ unitCube) (hm : mark ∈ Icc 0 1)
    (hc : cap ∈ Icc 0 1) (hdiag : ∀ i j, i ≠ j → z i ≠ z j)
    (hmark : ∀ i, z i ≠ mark) (hcap : ∀ i, z i ≠ cap) :
    ∀ᶠ n in atTop,
      (fun i => gridIndex n (z i)) ∈ orderSlice below above (gridIndex n mark) (gridIndex n cap)
        ↔ z ∈ orderSlice below above mark cap := by
  let zp (n : ℕ) (i : ι) := gridPoint n (gridIndex n (z i))
  have hzlim (i : ι) : Tendsto (fun n => zp n i) atTop (𝓝 (z i)) :=
    tendsto_gridPoint (Ico_subset_Icc_self (hz i (mem_univ _)))
  have hm₁ := tendsto_gridPoint hm
  have hc₁ := tendsto_gridPoint hc
  have hzz : ∀ᶠ n in atTop, ∀ i j, zp n i ≤ zp n j ↔ z i ≤ z j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · subst j
      exact Eventually.of_forall fun _ => iff_of_true le_rfl le_rfl
    · exact eventually_le_iff_of_ne (hzlim i) (hzlim j) (hdiag i j hij)
  have hzm : ∀ᶠ n in atTop, ∀ i, zp n i ≤ gridPoint n (gridIndex n mark) ↔ z i ≤ mark :=
    eventually_all.2 fun i => eventually_le_iff_of_ne (hzlim i) hm₁ (hmark i)
  have hmz : ∀ᶠ n in atTop, ∀ i, gridPoint n (gridIndex n mark) ≤ zp n i ↔ mark ≤ z i :=
    eventually_all.2 fun i => eventually_le_iff_of_ne hm₁ (hzlim i) (hmark i).symm
  have hzc : ∀ᶠ n in atTop, ∀ i, zp n i ≤ gridPoint n (gridIndex n cap) ↔ z i ≤ cap :=
    eventually_all.2 fun i => eventually_le_iff_of_ne (hzlim i) hc₁ (hcap i)
  filter_upwards [hzz, hzm, hmz, hzc] with n hzz hzm hmz hzc
  have hembed (a b : Fin (n + 1)) : a ≤ b ↔ gridPoint n a ≤ gridPoint n b :=
    (gridPoint_strictMono n).le_iff_le.symm
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
      (hembed _ _).trans (hzz i j)
  · exact forall_congr' fun i => imp_congr_right fun _ => (hembed _ _).trans (hzm i)
  · exact forall_congr' fun i => imp_congr_right fun _ => (hembed _ _).trans (hmz i)
  · exact forall_congr' fun i => (hembed _ _).trans (hzc i)


private noncomputable def gridSliceObservable (below above : Set ι) (mark cap : ℝ)
    (f : (ι → ℝ) → ℝ) (n : ℕ) (u : ι → Fin (n + 1)) : ℝ :=
  open Classical in
  if u ∈ orderSlice below above (gridIndex n mark) (gridIndex n cap) then
    f (fun i => gridPoint n (u i))
  else 0

private theorem tendsto_integral_gridSlice [DecidableEq ι] (below above : Set ι)
    {mark cap : ℝ} (hm : mark ∈ Icc 0 1) (hc : cap ∈ Icc 0 1)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ z ∈ unitCube, ‖f z‖ ≤ C) :
    Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) ^ Fintype.card ι *
      ∑ u, gridSliceObservable below above mark cap f n u) atTop
        (𝓝 (∫ z in unitCube, (orderSlice below above mark cap).indicator f z)) := by
  classical
  let μ := volume.restrict (unitCube : Set (ι → ℝ))
  let : IsFiniteMeasure μ := finiteMeasure_unitCube
  let step (n : ℕ) := gridSliceObservable below above mark cap f n
  simp_rw [← integral_gridIndex]
  refine tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => C)
    (fun n => ?_) (integrable_const C) (fun n => ?_) ?_
  · exact (integrableOn_gridIndex n (step n)).aestronglyMeasurable
  · refine Eventually.of_forall fun z => ?_
    change ‖step n (fun i => gridIndex n (z i))‖ ≤ C
    dsimp only [step, gridSliceObservable]
    split_ifs
    · exact hfC _ (fun i _ => gridPoint_mem n _)
    · simpa only [norm_zero] using hC
  · have hdiag : ∀ᵐ z : ι → ℝ ∂μ, ∀ i j, i ≠ j → z i ≠ z j := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      · exact (ae_restrict_of_ae (ae_coords_ne i j hij)).mono fun _ hn _ => hn
    have hm' : ∀ᵐ z : ι → ℝ ∂μ, ∀ i, z i ≠ mark :=
      eventually_all.2 fun i => ae_restrict_of_ae (ae_coord_ne i mark)
    have hc' : ∀ᵐ z : ι → ℝ ∂μ, ∀ i, z i ≠ cap :=
      eventually_all.2 fun i => ae_restrict_of_ae (ae_coord_ne i cap)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_unitCube, hdiag, hm', hc']
      with z hz hdiag hm' hc'
    have hlim : Tendsto (fun n i => gridPoint n (gridIndex n (z i))) atTop (𝓝 z) :=
      tendsto_pi_nhds.2 fun i => tendsto_gridPoint (Ico_subset_Icc_self (hz i (mem_univ _)))
    have hev := eventually_gridSlice_iff below above hz hm hc hdiag hm' hc'
    have heq : (fun n => step n (fun i => gridIndex n (z i))) =ᶠ[atTop]
        fun n => if z ∈ orderSlice below above mark cap then
          f (fun i => gridPoint n (gridIndex n (z i))) else 0 := by
      filter_upwards [hev] with n hn
      simp only [step, gridSliceObservable, hn]
    apply (tendsto_congr' heq).2
    by_cases h : z ∈ orderSlice below above mark cap
    · simp only [ite_eq_left h, Set.indicator_of_mem h]
      exact (hf.tendsto z).comp hlim
    · simp only [ite_eq_right h, Set.indicator_of_notMem h]
      exact tendsto_const_nhds

/-- Continuous FKG truncation on a marked order slice in a unit cube. The
observable need only be nonnegative on the cube. The inequality requires
no positive-volume assumption. -/
theorem integral_orderSlice_truncation (below above : Set ι)
    {mark lo hi : ℝ} (hm : mark ∈ Icc 0 1) (hlo : lo ∈ Icc 0 1)
    (hhi : hi ∈ Icc 0 1) (hle : lo ≤ hi)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f) (hmono : Monotone f)
    (hpos : ∀ z ∈ unitCube, 0 ≤ f z) :
    (∫ z in unitCube, (orderSlice below above mark hi).indicator (fun _ => (1 : ℝ)) z) *
        (∫ z in unitCube, (orderSlice below above mark lo).indicator f z) ≤
      (∫ z in unitCube, (orderSlice below above mark lo).indicator (fun _ => (1 : ℝ)) z) *
        (∫ z in unitCube, (orderSlice below above mark hi).indicator f z) := by
  classical
  obtain ⟨C, hC, hbound⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ unitCube, ‖f z‖ ≤ C := by
    let box : Set (ι → ℝ) := Icc (fun _ => 0) (fun _ => 1)
    have hcomp : IsCompact box := isCompact_Icc
    obtain ⟨B, hB⟩ := (hcomp.bddAbove_image hf.norm.continuousOn)
    refine ⟨max B 0, le_max_right _ _, fun z hz => (hB ?_).trans (le_max_left _ _)⟩
    exact ⟨z, ⟨fun i => (hz i (mem_univ _)).1, fun i => (hz i (mem_univ _)).2.le⟩, rfl⟩
  have h₁ {cap} (hc : cap ∈ Icc 0 1) := tendsto_integral_gridSlice below above hm hc
    (f := fun _ => (1 : ℝ)) continuous_const zero_le_one (fun _ _ => norm_one.le)
  have hf₁ {cap} (hc : cap ∈ Icc 0 1) :=
    tendsto_integral_gridSlice below above hm hc hf hC hbound
  refine le_of_tendsto_of_tendsto ((h₁ hhi).mul (hf₁ hlo)) ((h₁ hlo).mul (hf₁ hhi)) ?_
  refine Eventually.of_forall fun n => ?_
  let k : ℝ := (1 / (n + 1 : ℝ)) ^ Fintype.card ι
  let fgrid : (ι → Fin (n + 1)) → ℝ := fun u => f (fun i => gridPoint n (u i))
  have hgrid := orderSlice_truncation below above (mark := gridIndex n mark) (gridIndex_monotone n hle)
    (f := fgrid) (fun u => hpos _ (fun i _ => gridPoint_mem n (u i)))
    (fun u v huv => hmono (fun i => (gridPoint_strictMono n).monotone (huv i)))
  simp only [gridSliceObservable]
  change (k * _) * (k * _) ≤ (k * _) * (k * _)
  simp only [mul_mul_mul_comm k, mul_le_mul_iff_of_pos_left (show 0 < k * k by
    dsimp [k]
    positivity)]
  exact hgrid

end Ordered
end Grid
end
end AiresKahn
