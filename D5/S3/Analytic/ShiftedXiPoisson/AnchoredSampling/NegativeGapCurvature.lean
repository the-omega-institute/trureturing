/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapCurvature
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.LocalExtr.Basic]
   utility: none
   digest: The attained quadratic-gap coefficient has strictly negative ordinary second derivative at all interior scales. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedRatio
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingLowGapComparison

open Set Filter
open scoped Topology ContDiff

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature

open AnchoredSamplingUniqueness (normalizedCost normalizedCost_strictConvex)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open PositiveScaleAnalytic (optimizer_analytic_at_positive)
open AnchoredSamplingWideGapComparison
  (Cell bound_actual_a bound_actual_b)

private theorem local_min_second_nonneg {f : ℝ → ℝ} {t : ℝ}
    (hmin : IsLocalMin f t) (hc : ContinuousAt f t) :
    0 ≤ deriv (deriv f) t := by
  by_contra! hneg
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_neg
    (f := deriv f) hneg hmin.deriv_eq_zero
  have hnegRight := deriv_neg_right_of_sign_deriv (nhdsWithin_le_nhds hs)
  have hminRight : ∀ᶠ x in 𝓝[>] t, f t ≤ f x := nhdsWithin_le_nhds hmin
  obtain ⟨r, hr, hbound⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (hnegRight.and hminRight)
  have hanti : StrictAntiOn f (Icc t r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with he | hl
      · exact he ▸ hc.continuousWithinAt
      · exact (differentiableAt_of_deriv_ne_zero (hbound ⟨hl,hx.2⟩).1.ne).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      exact (hbound ⟨hx.1,hx.2.le⟩).1
  exact (not_lt_of_ge (hbound ⟨hr,le_rfl⟩).2)
    (hanti ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr)

private theorem second_deriv_le_of_upper_contact {f g : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t)
    (heq : f t = g t) (hle : ∀ᶠ u in 𝓝 t, f u ≤ g u) :
    deriv (deriv f) t ≤ deriv (deriv g) t := by
  have hmin : IsLocalMin (fun u => g u - f u) t := by
    change ∀ᶠ u in 𝓝 t, g t - f t ≤ g u - f u
    rw [heq,sub_self]
    exact hle.mono fun _ => sub_nonneg.mpr
  have hdiff_f := hf.differentiableAt (by norm_num)
  have hdiff_g := hg.differentiableAt (by norm_num)
  have hnonneg := local_min_second_nonneg hmin (hdiff_g.continuousAt.sub hdiff_f.continuousAt)
  have hline : deriv (fun u => g u - f u) =ᶠ[𝓝 t] fun u => deriv g u - deriv f u := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with u hu hv
    exact deriv_sub (hv.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
  rw [hline.deriv_eq] at hnonneg
  change 0 ≤ deriv (deriv g - deriv f) t at hnonneg
  rw [deriv_sub] at hnonneg
  · exact sub_nonneg.mp hnonneg
  · exact (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  · exact (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

open AnchoredSamplingUniqueness (normalizedCost)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open AnchoredSamplingOptimizerPaths (costPair)
open PositiveScaleAnalytic (optimizer_analytic_at_positive)
open ZeroScaleAnalytic (costPair_analytic)

private theorem attained_second_deriv_le_fixed {a b : ℝ → ℝ}
    (ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hne : b t ≠ a t) :
    let K := fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)
    let G := fun u => quadraticGapQuotient (normalizedCost u) (a u) (b t)
    deriv (deriv K) t ≤ deriv (deriv G) t := by
  dsimp only
  let K := fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)
  let G := fun u => quadraticGapQuotient (normalizedCost u) (a u) (b t)
  change deriv (deriv K) t ≤ deriv (deriv G) t
  have ht' : t ∈ Ioc 0 1 := Ioo_subset_Ioc_self ht
  obtain ⟨U, A, B, H, hU, hUt, hA, hB, hH, hresult⟩ := optimizer_analytic_at_positive t ht'
  have hboth : U ∩ Ioc (0 : ℝ) 1 ∈ 𝓝 t :=
    inter_mem (hU.mem_nhds hUt) (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self)
  have heA : A =ᶠ[𝓝 t] a := by
    filter_upwards [hboth] with u hu
    exact ((hresult u hu).2.1 (a u) (b u) (ha u hu.2).1 (hb u hu.2).1
      (ha u hu.2).2 (hb u hu.2).2).1
  have heH : H =ᶠ[𝓝 t] K := by
    filter_upwards [hboth, heA] with u hu heu
    obtain ⟨_, hunique, hvalue⟩ := hresult u hu
    have heB := (hunique (a u) (b u) (ha u hu.2).1 (hb u hu.2).1 (ha u hu.2).2 (hb u hu.2).2).2
    simpa only [K, heu, heB] using hvalue
  have hK : ContDiffAt ℝ 2 K t :=
    ((hH t hUt).contDiffAt.of_le (by simp : (2 : ℕ∞ω) ≤ ω)).congr_of_eventuallyEq heH.symm
  have ha₀ : A t = a t := heA.eq_of_nhds
  have hAm : A t ∈ Ioo 0 1 := ha₀.symm ▸ (ha t ht').1
  have hbm := (hb t ht').1
  have hpositive {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < 1 - t * x :=
    sub_pos.mpr ((mul_le_of_le_one_left hx.1.le ht.2.le).trans_lt hx.2)
  have hAt : ContDiffAt ℝ ω A t := (hA t hUt).contDiffAt
  have hpA : ContDiffAt ℝ ω (fun u => normalizedCost u (A u)) t := by
    change ContDiffAt ℝ ω (costPair ∘ fun u => (u, A u)) t
    exact (costPair_analytic (p := (t, A t)) hAm (hpositive hAm)).comp t (contDiffAt_id.prodMk hAt)
  have hpB : ContDiffAt ℝ ω (fun u => normalizedCost u (b t)) t := by
    change ContDiffAt ℝ ω (costPair ∘ fun u => (u, b t)) t
    exact (costPair_analytic (p := (t, b t)) hbm (hpositive hbm)).comp t
      (contDiffAt_id.prodMk (contDiffAt_const (c := b t)))
  have hne' : b t ≠ A t := by rwa [ha₀]
  have hne'' : (b t - A t)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne')
  have hOff : ∀ᶠ u in 𝓝 t, b t ≠ A u := by
    have hcont : ContinuousAt (fun u => b t - A u) t :=
      continuousAt_const.sub hAt.continuousAt
    have hz : ∀ᶠ u in 𝓝 t, b t - A u ≠ 0 :=
      hcont (isOpen_ne.mem_nhds (sub_ne_zero.mpr hne'))
    exact hz.mono fun _ hu => sub_ne_zero.mp hu
  let Goff := fun u => (normalizedCost u (b t) - normalizedCost u (A u)) / (b t - A u)^2
  have hGoff : ContDiffAt ℝ ω Goff t := by
    unfold Goff
    fun_prop
  have heG : Goff =ᶠ[𝓝 t] G := by
    filter_upwards [heA, hOff] with u haU hU
    simp [Goff, G, quadraticGapQuotient, ← haU, hU]
  have hG : ContDiffAt ℝ 2 G t :=
    (hGoff.of_le (by simp : (2 : ℕ∞ω) ≤ ω)).congr_of_eventuallyEq heG.symm
  have hle : ∀ᶠ u in 𝓝 t, K u ≤ G u := by
    filter_upwards [hboth] with u hu
    exact (hb u hu.2).2 hbm
  exact second_deriv_le_of_upper_contact hK hG rfl hle

private def toWide : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.ProfileExpr → AnchoredSamplingWideGapComparison.ProfileExpr
  | .var i => .var i
  | .rat q => .rat q
  | .add a b => .add (toWide a) (toWide b)
  | .sub a b => .sub (toWide a) (toWide b)
  | .mul a b => .mul (toWide a) (toWide b)
  | .div a b => .div (toWide a) (toWide b)
  | .neg a => .neg (toWide a)
  | .pow a n => .pow (toWide a) n
  | .sqrt a => .sqrt (toWide a)

private theorem eval_toWide (x : Nat → ℝ) (e : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.ProfileExpr) :
    AnchoredSamplingWideGapComparison.ProfileExpr.eval x (toWide e) = D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.eval x e := by
  induction e <;> simp only [toWide, AnchoredSamplingWideGapComparison.ProfileExpr.eval,
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.eval, *]

private theorem same_profile :
    toWide D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.curvatureNumerator = D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedRatio.curvatureNumerator := rfl

private def fromWide (B : AnchoredSamplingWideGapComparison.RationalBox) : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.RationalBox :=
  ⟨B.lo, B.hi⟩

private def cellBox (C : Cell) : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.Box :=
  ![fromWide C.scales, fromWide C.anchors, fromWide C.ratios]

private def boxKey (B : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.Box) : List ℚ :=
  [(B 0).lo, (B 0).hi, (B 1).lo, (B 1).hi, (B 2).lo, (B 2).hi]

private theorem boxKey_injective : Function.Injective boxKey := by
  intro A B h
  simp only [boxKey, List.cons.injEq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have eqBox {p q : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.RationalBox} (hl : p.lo = q.lo) (hh : p.hi = q.hi) :
      p = q := by cases p; cases q; congr
  funext i
  fin_cases i
  · exact eqBox h0 h1
  · exact eqBox h2 h3
  · exact eqBox h4 h5.1

open AnchoredSamplingIntermediateGapComparison
  (Row chainCheck chain_append check lowerRows_verified middleRows_verified)

private def rowsOfChain {first last : ℕ} {rows : List Row}
    (_ : chainCheck last first rows = true) : List Row := rows

private theorem rowsOfChain_checked {first last : ℕ} {rows : List Row}
    (h : chainCheck last first rows = true) :
    chainCheck last first (rowsOfChain h) = true := h

private def baseChain : List Row :=
  rowsOfChain (chain_append AnchoredSamplingLowGapComparison.rows_verified
    (chain_append lowerRows_verified middleRows_verified))

private def midBox (c : Row) : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.Box := cellBox (c.cell c.scales.lo)

private def wideBox (c : AnchoredSamplingWideGapComparison.Row) : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.Box :=
  cellBox c.cell

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem root_keys :
    (D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.allEntries.map Prod.fst).map boxKey =
      (baseChain.map (boxKey ∘ midBox)) ++
        (AnchoredSamplingWideGapComparison.rows.map (boxKey ∘ wideBox)) := by
  decide +kernel

private theorem midBox_mem {r : Row} (hr : r ∈ baseChain) :
    midBox r ∈ D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.allEntries.map Prod.fst := by
  apply (List.mem_map_of_injective boxKey_injective).mp
  rw [root_keys]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

private theorem wideBox_mem {r : AnchoredSamplingWideGapComparison.Row}
    (hr : r ∈ AnchoredSamplingWideGapComparison.rows) :
    wideBox r ∈ D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.allEntries.map Prod.fst := by
  apply (List.mem_map_of_injective boxKey_injective).mp
  rw [root_keys]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)

private theorem fixed_curvature_from_box {B : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.Box}
    (hB : B ∈ D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.allEntries.map Prod.fst) {a : ℝ → ℝ} {t b : ℝ}
    (ht : t ∈ Ioo 0 1)
    (ha : ∀ᶠ u in 𝓝 t, a u ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) (a u))
    (hb : b ∈ Ioo 0 (a t)) (htB : (B 0).Holds t)
    (haB : (B 1).Holds (a t)) (hbB : (B 2).Holds b) :
    deriv (deriv (fun u => (normalizedCost u b - normalizedCost u (a u)) / (a u-b)^2)) t < 0 := by
  let x : Fin 3 → ℝ := ![t,a t,b]
  have hx : ∀ i, (B i).Holds (x i) := by
    intro i
    fin_cases i
    · exact htB
    · exact haB
    · exact hbB
  have hneg := D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.allRoots_negative hB x hx
  change D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.eval (D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.values t (a t) b)
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateCore.curvatureNumerator < 0 at hneg
  have hvalues : D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate.values t (a t) b =
      AnchoredSamplingWideGapComparison.values t (a t) b := by
    funext n
    match n with
    | 0 | 1 | _ + 2 => rfl
  rw [← eval_toWide, same_profile, hvalues,
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedRatio.eval_curvatureNumerator ht ha hb] at hneg
  exact neg_of_mul_neg_right hneg (sq_nonneg _)

private theorem chain_covers {first last : ℕ} {rows : List Row}
    (hc : chainCheck last first rows = true) {t : ℝ}
    (ht : t ∈ Ico ((first : ℝ) / 102400) ((last : ℝ) / 102400)) :
    ∃ row ∈ rows, check row = true ∧ row.tLo < row.tHi ∧ row.scales.Holds t := by
  induction rows generalizing first with
  | nil =>
    have he : first = last := by simpa [chainCheck] using hc
    subst first
    exact False.elim ((not_lt_of_ge ht.1) ht.2)
  | cons row rest ih =>
    simp only [chainCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, hlt⟩, hcheck⟩, hrest⟩ := hc
    by_cases h : t ≤ (row.tHi : ℝ)/102400
    · refine ⟨row, List.mem_cons_self, hcheck, hlt, ?_⟩
      change (↑((row.tLo : ℚ)/102400) : ℝ) ≤ t ∧ t ≤ (↑((row.tHi : ℚ)/102400) : ℝ)
      push_cast
      exact ⟨ht.1, h⟩
    · obtain ⟨r, hr, hcheck, hrow, hs⟩ := ih hrest ⟨(lt_of_not_ge h).le, ht.2⟩
      exact ⟨r, List.mem_cons_of_mem _ hr, hcheck, hrow, hs⟩

private def gridPoint (n : ℕ) : ℝ := (AnchoredSamplingWideGapComparison.endpoint n : ℝ)

private theorem grid_covers {t : ℝ} {n : ℕ} (ht : t ∈ Ico (gridPoint 0) (gridPoint n)) :
    ∃ i < n, t ∈ Icc (gridPoint i) (gridPoint (i + 1)) := by
  induction n with
  | zero => exact False.elim (not_lt_of_ge ht.1 ht.2)
  | succ n ih =>
    by_cases h : t < gridPoint n
    · obtain ⟨i, hi, hit⟩ := ih ⟨ht.1, h⟩
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hit⟩
    · exact ⟨n, Nat.lt_succ_self _, le_of_not_gt h, ht.2.le⟩

private theorem attained_below_fixed {a b : ℝ → ℝ}
    (ha : ∀ u ∈ Ioc (0 : ℝ) 1, a u ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) (a u))
    (hb : ∀ u ∈ Ioc (0 : ℝ) 1, b u ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost u) (a u)) (Ioo 0 1) (b u))
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hba : b t < a t) :
    deriv (deriv (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u))) t ≤
      deriv (deriv (fun u => (normalizedCost u (b t) - normalizedCost u (a u)) / (a u-b t)^2)) t := by
  have h := attained_second_deriv_le_fixed ha hb ht hba.ne
  obtain ⟨U,A,B,K,hU,htU,hA,_,_,hopt⟩ := optimizer_analytic_at_positive t (Ioo_subset_Ioc_self ht)
  have he : a =ᶠ[𝓝 t] A := by
    filter_upwards [hU.mem_nhds htU, isOpen_Ioo.mem_nhds ht] with u hu htu
    have htu' := Ioo_subset_Ioc_self htu
    have hx := (hopt u ⟨hu, htu'⟩).1
    exact (normalizedCost_strictConvex htu').eq_of_isMinOn
      (ha u htu').2 hx.2.2.1 (ha u htu').1 hx.1
  have hc : ContinuousAt a t := ((hA t htU).continuousAt).congr_of_eventuallyEq he
  have hd : ContinuousAt (fun u => b t - a u) t := continuousAt_const.sub hc
  have hn₀ : ∀ᶠ u in 𝓝 t, b t - a u ≠ 0 :=
    hd (isOpen_ne.mem_nhds (sub_ne_zero.mpr hba.ne))
  have hn : ∀ᶠ u in 𝓝 t, b t ≠ a u := hn₀.mono fun _ hu => sub_ne_zero.mp hu
  have heG : (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b t)) =ᶠ[𝓝 t]
      (fun u => (normalizedCost u (b t) - normalizedCost u (a u)) / (a u-b t)^2) := by
    filter_upwards [hn] with u hu
    rw [quadraticGapQuotient, ite_eq_right hu, ← neg_sub (a u) (b t), neg_sq]
  exact h.trans_eq (heG.deriv.deriv_eq)

private theorem global_actual {a b : ℝ → ℝ}
    (ha : ∀ u ∈ Ioc (0 : ℝ) 1, a u ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) (a u))
    (hb : ∀ u ∈ Ioc (0 : ℝ) 1, b u ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (normalizedCost u) (a u)) (Ioo 0 1) (b u))
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (deriv (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u))) t < 0 := by
  have hn : ∀ᶠ u in 𝓝 t, u ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds ht
  have hlocal : ∀ᶠ u in 𝓝 t, a u ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) (a u) :=
    hn.mono fun u hu => ha u (Ioo_subset_Ioc_self hu)
  have hat := ha t (Ioo_subset_Ioc_self ht)
  have hbt := hb t (Ioo_subset_Ioc_self ht)
  by_cases hw : 99 / 100 ≤ t
  · have hzero : gridPoint 0 = 99/100 := by
      change (↑((12672 + (0 : ℕ)) / 12800 : ℚ) : ℝ) = 99/100
      norm_num
    have hone : gridPoint 128 = 1 := by
      change (↑((12672 + (128 : ℕ)) / 12800 : ℚ) : ℝ) = 1
      norm_num
    obtain ⟨i, hi, hit⟩ := grid_covers (n := 128) ⟨hzero.symm ▸ hw, hone.symm ▸ ht.2⟩
    have hi' : i < AnchoredSamplingWideGapComparison.rows.length :=
      AnchoredSamplingWideGapComparison.rows_length.symm ▸ hi
    let c := AnchoredSamplingWideGapComparison.rows[i]
    have hmem : c ∈ AnchoredSamplingWideGapComparison.rows := List.getElem_mem hi'
    have hc := (List.all_eq_true.mp AnchoredSamplingWideGapComparison.rows_check) c hmem
    have hidx : c.index = i := AnchoredSamplingWideGapComparison.get_row_index i hi'
    have htB : c.cell.scales.Holds t := by
      change t ∈ Icc (gridPoint (c.index)) (gridPoint (c.index + 1))
      simpa only [hidx] using hit
    have hv := AnchoredSamplingWideGapComparison.valid_of_check hc
    have hrad {u : ℝ} (hu : c.cell.scales.Holds u) :=
      AnchoredSamplingWideGapComparison.radial_signs hc hu
    have hstat {u v : ℝ} (hu : c.cell.scales.Holds u) (ha' : c.cell.anchors.Holds v) :=
      AnchoredSamplingWideGapComparison.stationary_signs hc hu ha'
    have haB := bound_actual_a hv hrad htB hat.1 hat.2
    have hbB := bound_actual_b hv hrad hstat htB hat.1 hbt.1 hat.2 hbt.2
    have hba := Cell.ratio_lt_anchor hv haB hbB
    exact (attained_below_fixed ha hb ht hba).trans_lt
      (fixed_curvature_from_box (wideBox_mem hmem) ht hlocal ⟨hbt.1.1, hba⟩ htB haB hbB)
  · have hint : t ∈ Ico ((0 : ℕ) / (102400 : ℝ)) ((101376 : ℕ) / (102400 : ℝ)) := by
      norm_num at ⊢
      exact ⟨ht.1.le, by linarith⟩
    have hAll : chainCheck 101376 0 baseChain = true :=
      rowsOfChain_checked (chain_append AnchoredSamplingLowGapComparison.rows_verified
        (chain_append lowerRows_verified middleRows_verified))
    obtain ⟨r, hr, hc, _, hrt⟩ := chain_covers hAll hint
    obtain ⟨q, hq0, hqt⟩ := exists_rat_btwn ht.1
    let floor := max q r.scales.lo
    have hfloor : 0 < floor := (by exact_mod_cast hq0 : 0 < q).trans_le (le_max_left _ _)
    have hfloor_ge : r.scales.lo ≤ floor := le_max_right _ _
    have hfloor_le : (floor : ℝ) ≤ t := by
      dsimp [floor]
      push_cast
      exact max_le hqt.le hrt.1
    let c := r.cell floor
    have hv : c.Valid := AnchoredSamplingIntermediateGapComparison.valid_of_check hc hfloor
    have horiginal {u : ℝ} (hu : c.scales.Holds u) : r.scales.Holds u :=
      ⟨(show (r.scales.lo : ℝ) ≤ floor by exact_mod_cast hfloor_ge).trans hu.1, hu.2⟩
    have htB : c.scales.Holds t := ⟨hfloor_le, hrt.2⟩
    have hrad {u : ℝ} (hu : c.scales.Holds u) :=
      AnchoredSamplingIntermediateGapComparison.radial_signs hc hfloor (horiginal hu)
    have hstat {u v : ℝ} (hu : c.scales.Holds u) (ha' : c.anchors.Holds v) :=
      AnchoredSamplingIntermediateGapComparison.stationary_signs hc hfloor (horiginal hu) ha'
    have haB := bound_actual_a hv hrad htB hat.1 hat.2
    have hbB := bound_actual_b hv hrad hstat htB hat.1 hbt.1 hat.2 hbt.2
    have hba := Cell.ratio_lt_anchor hv haB hbB
    exact (attained_below_fixed ha hb ht hba).trans_lt
      (fixed_curvature_from_box (midBox_mem hr) ht hlocal ⟨hbt.1.1, hba⟩ hrt haB hbB)

theorem attained_gap_deriv2_neg :
    let profile := normalizedCost
    ∀ {a b : ℝ → ℝ} {t : ℝ}, t ∈ Ioo 0 1 →
      (∀ᶠ u in 𝓝 t,
        (a u ∈ Ioo 0 1 ∧ IsMinOn (profile u) (Ioo 0 1) (a u)) ∧
        (b u ∈ Ioo 0 1 ∧ IsMinOn (quadraticGapQuotient (profile u) (a u)) (Ioo 0 1) (b u))) →
      deriv (deriv (fun u => quadraticGapQuotient (profile u) (a u) (b u))) t < 0 := by
  dsimp only
  intro a b t ht hlocal
  have hchoices (u : ℝ) : ∃ x y : ℝ, u ∈ Ioc 0 1 →
      (x ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost u) (Ioo 0 1) x) ∧
      (y ∈ Ioo 0 1 ∧ IsMinOn (quadraticGapQuotient (normalizedCost u) x) (Ioo 0 1) y) := by
    by_cases hu : u ∈ Ioc 0 1
    · obtain ⟨U, A, B, _, _, hU, _, _, _, hbranch⟩ := optimizer_analytic_at_positive u hu
      obtain ⟨hA, hB, hminA, hminB⟩ := (hbranch u ⟨hU, hu⟩).1
      exact ⟨A u, B u, fun _ => ⟨⟨hA, hminA⟩, ⟨hB, hminB⟩⟩⟩
    · exact ⟨0, 0, fun h => (hu h).elim⟩
  choose a₀ b₀ hmin using hchoices
  have hglobal := global_actual
    (a := a₀) (b := b₀) (fun u hu => (hmin u hu).1) (fun u hu => (hmin u hu).2) ht
  have hagree : (fun u => quadraticGapQuotient (normalizedCost u) (a₀ u) (b₀ u)) =ᶠ[𝓝 t]
      (fun u => quadraticGapQuotient (normalizedCost u) (a u) (b u)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht, hlocal] with u hu hopt
    have hu' := Ioo_subset_Ioc_self hu
    obtain ⟨U, A, B, _, _, hU, _, _, _, hbranch⟩ := optimizer_analytic_at_positive u hu'
    have huUnique := (hbranch u ⟨hU, hu'⟩).2.1
    obtain ⟨hA, hB⟩ := huUnique (a u) (b u) hopt.1.1 hopt.2.1 hopt.1.2 hopt.2.2
    have hopt₀ := hmin u hu'
    obtain ⟨hA₀, hB₀⟩ := huUnique (a₀ u) (b₀ u) hopt₀.1.1 hopt₀.2.1 hopt₀.1.2 hopt₀.2.2
    rw [← hA, ← hB, ← hA₀, ← hB₀]
  exact hagree.deriv.deriv_eq ▸ hglobal

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.NegativeGapCurvature
