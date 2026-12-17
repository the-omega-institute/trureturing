/- GID: D5/S3/Combinatorics/Graph/Graphon/DegreeWindow
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Graphon/DegreeWindow
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: A type-measurable early time controls the whole low-degree window. -/

import D5.S3.Combinatorics.Graph.Graphon.DegreeFirstMoment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Data.Nat.Find
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! A type-measurable early time controls the whole low-degree window. -/

section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators Topology

namespace D5.S3.Combinatorics.Graph.Graphon

/-- Graph size is `n + 1`. -/
noncomputable def initialCut (n : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨Real.log (n + 1) / (2 * (n + 1)), by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact ⟨div_nonneg (Real.log_nonneg hn) (by positivity),
      (div_le_iff₀ (by positivity)).mpr (by linarith [Real.log_le_self (by positivity : 0 ≤ (n : ℝ) + 1)])⟩⟩

private theorem size_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem initialCut_tendsto_zero :
    Tendsto (fun n => (initialCut n : ℝ)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 2 0 1 (by norm_num)).comp size_atTop)
  simpa [Function.comp_def, initialCut] using h

theorem initialCut_isolation_lower_bound :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ ((n : ℝ) + 1) * (1 - (initialCut n : ℝ)) ^ n := by
  filter_upwards [initialCut_tendsto_zero.eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num)] with n hn
  let p := (initialCut n : ℝ)
  let s := (n : ℝ) + 1
  have hp : 0 ≤ p := (initialCut n).property.1
  have hs : 0 < s := by dsimp [s]; positivity
  have hp' : 0 < 1 - p := by change p < 1 / 3 at hn; linarith
  have hpdef : p * (2 * s) = Real.log s := by
    dsimp [p, s, initialCut]
    exact div_mul_cancel₀ _ (by positivity)
  have hlower : -(3 / 2 : ℝ) * p ≤ Real.log (1 - p) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp')
    rw [show 1 - (1 - p)⁻¹ = -p / (1 - p) by field_simp; ring]
    apply (le_div_iff₀ hp').mpr
    change p < 1 / 3 at hn
    nlinarith [mul_nonneg hp (show 0 ≤ 1 - 3 * p by linarith)]
  have hlog : Real.log s * (-3 / 4 : ℝ) ≤ (n : ℝ) * Real.log (1 - p) := by
    have h₁ := mul_le_mul_of_nonneg_left hlower (show 0 ≤ (n : ℝ) by positivity)
    nlinarith
  calc
    s ^ (1 / 4 : ℝ) = s * s ^ (-3 / 4 : ℝ) := by
      calc
        _ = s ^ ((1 : ℝ) + (-3 / 4 : ℝ)) := by norm_num
        _ = s ^ (1 : ℝ) * s ^ (-3 / 4 : ℝ) := Real.rpow_add hs _ _
        _ = _ := by rw [Real.rpow_one]
    _ ≤ s * (1 - p)^n := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      rw [Real.rpow_def_of_pos hs, ← Real.exp_log (pow_pos hp' n), Real.log_pow]
      exact Real.exp_le_exp.mpr hlog

private noncomputable def scheduledCut (m : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨(((m : ℝ) + 1) ^ 3)⁻¹, inv_nonneg.mpr (by positivity),
    (inv_le_one₀ (by positivity)).mpr (by
      simpa using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1)
        (le_add_of_nonneg_left (Nat.cast_nonneg m) : (1 : ℝ) ≤ (m : ℝ) + 1) 3)⟩

private theorem scheduledCut_pos (m : ℕ) : 0 < (scheduledCut m : ℝ) := by
  dsimp [scheduledCut]
  positivity

/-- Pick a deterministic stage as large as the available tail bounds allow. -/
theorem exists_slow_cut (A : ℕ → Icc (0 : ℝ) 1 → ℝ)
    (hA0 : ∀ n q, 0 ≤ A n q)
    (hA : ∀ q : Icc (0 : ℝ) 1, 0 < (q : ℝ) → Tendsto (fun n => A n q) atTop (𝓝 0)) :
    ∃ (q : ℕ → Icc (0 : ℝ) 1) (h : ℕ → ℝ),
      (∀ n, 0 < (q n : ℝ)) ∧ Antitone (fun n => (q n : ℝ)) ∧
      (∀ n, 1 ≤ h n) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 0) ∧
      Tendsto h atTop atTop ∧
      Tendsto (fun n => (q n : ℝ) * (h n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => A n (q n)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (initialCut n : ℝ) ≤ q n ∧
        h n ≤ ((n : ℝ) + 1) * (1 - (initialCut n : ℝ)) ^ n) := by
  classical
  let P (n m : ℕ) : Prop := ∀ k ≥ n, A k (scheduledCut m) ≤ ((m : ℝ) + 1)⁻¹ ∧
    (initialCut k : ℝ) ≤ scheduledCut m ∧
    (m : ℝ) + 1 ≤ ((k : ℝ) + 1) * (1 - (initialCut k : ℝ)) ^ k
  have hP (m : ℕ) : ∀ᶠ n in atTop, P n m := by
    rw [eventually_forall_ge_atTop]
    have hPow := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp size_atTop
    filter_upwards [(hA _ (scheduledCut_pos m)).eventually_lt_const
      (show 0 < ((m : ℝ) + 1)⁻¹ by positivity),
      initialCut_tendsto_zero.eventually_lt_const (scheduledCut_pos m),
      hPow.eventually_ge_atTop ((m : ℝ) + 1), initialCut_isolation_lower_bound] with n ha hq hh he
    exact ⟨ha.le, hq.le, hh.trans he⟩
  let m (n : ℕ) := Nat.findGreatest (P n) n
  have hm_mono : Monotone m := by
    intro n k hnk
    exact Nat.findGreatest_mono (fun _ hn j hj => hn j (hnk.trans hj)) hnk
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun j => ?_
    filter_upwards [hP j, eventually_ge_atTop j] with n hj hjn
    exact Nat.le_findGreatest hjn hj
  have hPm : ∀ᶠ n in atTop, P n (m n) := by
    filter_upwards [hP 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn
  let q (n : ℕ) := scheduledCut (m n)
  let h (n : ℕ) := (m n : ℝ) + 1
  have hh : Tendsto h atTop atTop := size_atTop.comp hm
  have hh1 (n : ℕ) : 1 ≤ h n := le_add_of_nonneg_left (Nat.cast_nonneg (m n))
  have hinv := hh.inv_tendsto_atTop
  refine ⟨q, h, fun n => scheduledCut_pos _, ?_, hh1, ?_, hh, ?_, ?_, ?_⟩
  · intro n k hnk
    have hmk : (m n : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm_mono hnk
    change (((m k : ℝ) + 1)^3)⁻¹ ≤ (((m n : ℝ) + 1)^3)⁻¹
    have hbase : (m n : ℝ) + 1 ≤ (m k : ℝ) + 1 := by linarith
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hbase 3)
  · have hq : (fun n => (q n : ℝ)) = fun n => (h n)⁻¹ ^ 3 := by
      funext n
      simp [q, h, scheduledCut, inv_pow]
    rw [hq]
    simpa using hinv.pow 3
  · apply hinv.congr
    intro n
    have hn : h n ≠ 0 := by linarith [hh1 n]
    change (h n)⁻¹ = ((h n)^3)⁻¹ * (h n)^2
    field_simp
  · refine squeeze_zero' (Eventually.of_forall fun n => hA0 n (q n)) ?_ hinv
    filter_upwards [hPm] with n hn
    exact (hn n le_rfl).1
  · filter_upwards [hPm] with n hn
    exact (hn n le_rfl).2

private theorem exists_measurable_crossing {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → ℝ → ℝ) (hF : ∀ t, Measurable (fun x => F x t))
    (hCont : ∀ x, Continuous (F x)) {a b h : ℝ}
    (hab : a ≤ b) (ha : ∀ x, h ≤ F x a) :
    ∃ p : Ω → ℝ, Measurable p ∧ (∀ x, p x ∈ Icc a b) ∧
      (∀ x, F x b ≤ h → F x (p x) = h) ∧ (∀ x, h < F x b → p x = b) := by
  classical
  let S (x : Ω) : Set ℝ := insert a {t | ∃ u : ℚ, (u : ℝ) = t ∧ t ∈ Icc a b ∧ h < F x t}
  let t (x : Ω) := sSup (S x)
  have hSub (x : Ω) : S x ⊆ Icc a b := by
    intro w hw
    rcases mem_insert_iff.mp hw with rfl | ⟨_, _, hw, _⟩
    · exact ⟨le_rfl, hab⟩
    · exact hw
  have hne (x : Ω) : (S x).Nonempty := ⟨a, mem_insert _ _⟩
  have hBdd (x : Ω) : BddAbove (S x) := ⟨b, fun _ hw => (hSub x hw).2⟩
  have ht (x : Ω) : t x ∈ Icc a b :=
    ⟨le_csSup (hBdd x) (mem_insert _ _), csSup_le (hne x) (fun _ hw => (hSub x hw).2)⟩
  have hMeas : Measurable t := by
    apply measurable_of_Ioi
    intro c
    by_cases hc : c < a
    · have heq : t ⁻¹' Ioi c = univ := eq_univ_of_forall fun x => hc.trans_le (ht x).1
      rw [heq]
      exact MeasurableSet.univ
    · have heq : t ⁻¹' Ioi c =
          ⋃ u : ℚ, {x | (u : ℝ) ∈ Icc a b ∧ c < (u : ℝ) ∧ h < F x u} := by
        ext x
        change c < t x ↔ _
        rw [lt_csSup_iff (hBdd x) (hne x), mem_iUnion]
        constructor
        · rintro ⟨w, hw, hcw⟩
          rcases mem_insert_iff.mp hw with rfl | ⟨u, rfl, hw, hF⟩
          · exact (hc hcw).elim
          · exact ⟨u, hw, hcw, hF⟩
        · rintro ⟨u, hu, hcu, hF⟩
          exact ⟨u, mem_insert_of_mem _ ⟨u, rfl, hu, hF⟩, hcu⟩
      rw [heq]
      refine MeasurableSet.iUnion fun u => ?_
      by_cases hcu : (u : ℝ) ∈ Icc a b ∧ c < (u : ℝ)
      · simpa [hcu.1, hcu.2] using measurableSet_lt measurable_const (hF u)
      · have he : {x | (u : ℝ) ∈ Icc a b ∧ c < (u : ℝ) ∧ h < F x u} = ∅ :=
          eq_empty_iff_forall_notMem.mpr (fun _ hx => hcu ⟨hx.1, hx.2.1⟩)
        rw [he]
        exact MeasurableSet.empty
  have hCross (x : Ω) (hb : F x b ≤ h) : F x (t x) = h := by
    apply le_antisymm
    · by_contra! hh
      have htb : t x < b := lt_of_le_of_ne (ht x).2 (fun he => (he ▸ hh).not_ge hb)
      have hNhds : {w | h < F x w} ∈ 𝓝 (t x) :=
        (isOpen_lt continuous_const (hCont x)).mem_nhds hh
      obtain ⟨d, htd, hd⟩ :=
        mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds hNhds)
      have hmin : t x < min d b := lt_min htd htb
      obtain ⟨u, hu, hud⟩ := exists_rat_btwn hmin
      have huS : (u : ℝ) ∈ S x := mem_insert_of_mem _
        ⟨u, rfl, ⟨(ht x).1.trans hu.le, (hud.trans_le (min_le_right _ _)).le⟩,
          hd ⟨hu, hud.trans_le (min_le_left _ _)⟩⟩
      exact hu.not_ge (le_csSup (hBdd x) huS)
    · have hc : IsClosed {w | h ≤ F x w} := isClosed_le continuous_const (hCont x)
      apply closure_minimal (s := S x) _ hc (csSup_mem_closure (hne x) (hBdd x))
      intro w hw
      rcases mem_insert_iff.mp hw with rfl | ⟨_, _, _, hw⟩
      · exact ha x
      · exact hw.le
  let G : Set Ω := {x | F x b ≤ h}
  have hG : MeasurableSet G := measurableSet_le (hF b) measurable_const
  refine ⟨G.piecewise t (fun _ => b), hMeas.piecewise hG measurable_const, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ G
    · rw [piecewise_eq_of_mem G t _ hx]
      exact ht x
    · rw [piecewise_eq_of_notMem G t _ hx]
      exact ⟨hab, le_rfl⟩
  · intro x hx
    rw [piecewise_eq_of_mem G t _ (show x ∈ G from hx)]
    exact hCross x hx
  · intro x hx
    exact piecewise_eq_of_notMem G t _ (show x ∉ G from hx.not_ge)

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (W : X → X → Icc (0 : ℝ) 1)
variable (hSym : ∀ x y, W x y = W y x)
variable (hW : Measurable (Function.uncurry W))

omit [MeasurableSpace X] in
theorem degreeLowMean_nonneg {V : Type*} [Fintype V] (types : V → X) (r : ℕ)
    (q : Icc (0 : ℝ) 1) : 0 ≤ degreeLowMean W hSym types r q :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

include hW in
theorem measurable_degreeLowMean {n : ℕ} (r : ℕ)
    {q : (Fin (n + 1) → X) → Icc (0 : ℝ) 1} (hq : Measurable q) :
    Measurable (fun types => degreeLowMean W hSym types r (q types)) :=
  Finset.measurable_sum _ fun i _ => measurable_degreeLowProb W hSym hW r i hq

omit [MeasurableSpace X] in
theorem continuous_degreeLowMean {n : ℕ} (types : Fin (n + 1) → X) (r : ℕ) :
    Continuous (degreeLowMean W hSym types r) :=
  continuous_finsetSum _ fun i _ => continuous_degreeLowProb W hSym types r i

omit [MeasurableSpace X] in
theorem degreeLowMean_ge_isolation {n : ℕ} (types : Fin (n + 1) → X)
    (r : ℕ) (q : Icc (0 : ℝ) 1) :
    ((n : ℝ) + 1) * (1 - (q : ℝ))^n ≤ degreeLowMean W hSym types r q := by
  classical
  unfold degreeLowMean
  have hsum : (∑ _ : Fin (n + 1), (1 - (q : ℝ))^n) = ((n : ℝ) + 1) * (1 - (q : ℝ))^n := by
    simp [nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ (oneCutLaw W hSym types q).real (incidentPattern i (fun _ => false)) := by
      rw [fixedType_incident_pattern_prob]
      simp only [Bool.false_eq_true, ite_false]
      have hconst : (∏ _ : Fin n, (1 - (q : ℝ))) = (1 - (q : ℝ))^n := by simp
      rw [← hconst]
      refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr q.property.2) fun j _ => ?_
      exact sub_le_sub_left (mul_le_of_le_one_right q.property.1
        (W (types i) (types (i.succAbove j))).property.2) _
    _ ≤ _ := measureReal_mono (incidentPattern_all_false_subset_lowEvent i r)

include hW in
theorem badTypes_mass_le {n : ℕ} (r : ℕ) (q : Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 < h) :
    (Measure.pi fun _ : Fin (n + 1) => μ).real {types | h < degreeLowMean W hSym types r q} ≤
      averagedLowMean μ W hSym (Fin (n + 1)) r q / h := by
  let ν : Measure (Fin (n + 1) → X) := Measure.pi fun _ => μ
  apply (le_div_iff₀ hh).mpr
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hh.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun types =>
      degreeLowMean_nonneg W hSym types r q) ?_ h)
  · intro types ht
    exact (show h < degreeLowMean W hSym types r q from ht).le
  · exact integrable_finsetSum _ (fun i _ => integrable_degreeLowProb μ W hSym hW r i q)

include hW in
/-- The crossing can be selected measurably from the types, with the late cut
as the value on the exceptional types. -/
theorem exists_measurable_early_cut {n : ℕ} (r : ℕ) (q : Icc (0 : ℝ) 1) {h : ℝ}
    (hpq : (initialCut n : ℝ) ≤ q)
    (hEarly : h ≤ ((n : ℝ) + 1) * (1 - (initialCut n : ℝ)) ^ n) :
    ∃ p : (Fin (n + 1) → X) → Icc (0 : ℝ) 1, Measurable p ∧
      (∀ types, (initialCut n : ℝ) ≤ p types ∧ (p types : ℝ) ≤ q) ∧
      (∀ types, degreeLowMean W hSym types r q ≤ h →
        degreeLowMean W hSym types r (p types) = h) ∧
      (∀ types, h < degreeLowMean W hSym types r q → p types = q) := by
  let proj := projIcc (0 : ℝ) 1 zero_le_one
  have hf (t : ℝ) : Measurable (fun types : Fin (n + 1) → X =>
      degreeLowMean W hSym types r (proj t)) := measurable_degreeLowMean W hSym hW r measurable_const
  have hcont (types : Fin (n + 1) → X) :
      Continuous (fun t => degreeLowMean W hSym types r (proj t)) :=
    (continuous_degreeLowMean W hSym types r).comp continuous_projIcc
  have hproj (t : Icc (0 : ℝ) 1) : proj (t : ℝ) = t := projIcc_of_mem _ t.property
  obtain ⟨u, hu, hur, hue, hub⟩ := exists_measurable_crossing
    (fun (types : Fin (n + 1) → X) t => degreeLowMean W hSym types r (proj t))
    hf hcont hpq (fun types => by
      rw [hproj (initialCut n)]
      exact hEarly.trans (degreeLowMean_ge_isolation W hSym types r _))
  let p (types : Fin (n + 1) → X) : Icc (0 : ℝ) 1 :=
    ⟨u types, (Icc_subset_Icc (initialCut n).property.1 q.property.2) (hur types)⟩
  refine ⟨p, hu.subtype_mk, fun types => hur types, ?_, ?_⟩
  · intro types ht
    have he := hue types (by simpa only [hproj q] using ht)
    change degreeLowMean W hSym types r (proj (p types : ℝ)) = h at he
    simpa only [hproj (p types)] using he
  · intro types ht
    exact Subtype.ext (hub types (by simpa only [hproj q] using ht))

include hW in
/-- Under the graphon degree-tail assumption the late mean and the mass of bad
type vectors tend to zero, and every remaining type vector has a crossing. -/
theorem exists_degree_window (r : ℕ)
    (htail : (fun t : ℝ => μ.real {x | typeDegree μ W x ≤ t}) =o[𝓝[>] (0 : ℝ)] fun t => t) :
    ∃ (q : ℕ → Icc (0 : ℝ) 1) (h : ℕ → ℝ),
      (∀ n, 0 < (q n : ℝ)) ∧ Antitone (fun n => (q n : ℝ)) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 0) ∧
      Tendsto h atTop atTop ∧
      Tendsto (fun n => (q n : ℝ) * (h n)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => averagedLowMean μ W hSym (Fin (n + 1)) r (q n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Measure.pi fun _ : Fin (n + 1) => μ).real
        {types | h n < degreeLowMean W hSym types r (q n)}) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (initialCut n : ℝ) ≤ q n ∧
        ∃ p : (Fin (n + 1) → X) → Icc (0 : ℝ) 1, Measurable p ∧
          (∀ types, (initialCut n : ℝ) ≤ p types ∧ (p types : ℝ) ≤ q n) ∧
          (∀ types, degreeLowMean W hSym types r (q n) ≤ h n →
            degreeLowMean W hSym types r (p types) = h n) ∧
          (∀ types, h n < degreeLowMean W hSym types r (q n) → p types = q n)) := by
  obtain ⟨q, h, hqpos, hqAnti, h1, hq, hh, hqh, hMean, hend⟩ := exists_slow_cut
    (fun n => averagedLowMean μ W hSym (Fin (n + 1)) r)
    (fun _ => averagedLowMean_nonneg μ W hSym _ r)
    (fun q hq => tendsto_averagedLowMean μ W hSym hW r q hq htail)
  refine ⟨q, h, hqpos, hqAnti, hq, hh, hqh, hMean, ?_, ?_⟩
  · refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hMean
    have hp : 0 < h n := lt_of_lt_of_le zero_lt_one (h1 n)
    refine (badTypes_mass_le μ W hSym hW r (q n) hp).trans ?_
    apply (div_le_iff₀ hp).mpr
    exact le_mul_of_one_le_right (averagedLowMean_nonneg μ W hSym _ r _) (h1 n)
  · filter_upwards [hend] with n hn
    exact ⟨hn.1, exists_measurable_early_cut W hSym hW r (q n) hn.1 hn.2⟩

end D5.S3.Combinatorics.Graph.Graphon

end

section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics BigOperators ENNReal ProbabilityTheory Topology

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V X : Type*} [Fintype V]

/-- A cut recorded in the one-cut encoding (present: 0, absent: 2). -/
def collapseCut (k : Fin 3) (z : ArrivalSample V) : ArrivalSample V :=
  fun e => if z e < k then 0 else 2

omit [Fintype V] in
theorem cutGraph_collapseCut (k : Fin 3) (z : ArrivalSample V) :
    cutGraph pairStatus 1 (collapseCut k z) = cutGraph pairStatus k z := by
  ext i j
  rw [cutGraph_adj, cutGraph_adj]
  by_cases h : z s(i, j) < k <;> simp [pairStatus, collapseCut, h]

private theorem fixedTypeLaw_eq_pi_map_eval
    (w : Sym2 V → Icc (0 : ℝ) 1) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    fixedTypeLaw w hp hpq hq =
      Measure.pi (fun e => (fixedTypeLaw w hp hpq hq).map (pairStatus e)) := by
  classical
  conv_lhs => unfold fixedTypeLaw
  congr 1
  funext e
  unfold fixedTypeLaw
  rw [show pairStatus e = Function.eval e from rfl, Measure.pi_map_eval]
  simp

private theorem coordinate_zero_one
    (w : Sym2 V → Icc (0 : ℝ) 1) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (e : Sym2 V) :
    let m := (fixedTypeLaw w hp hpq hq).map (pairStatus e)
    m.real {0} = p * w e ∧ m.real {1} = (q - p) * w e := by
  induction e using Sym2.ind with
  | h i j =>
    simp only [Measure.real, Measure.map_apply (measurable_pairStatus _)
      (measurableSet_singleton _)]
    exact ⟨fixedTypeLaw_early_prob w hp hpq hq i j, fixedTypeLaw_late_prob w hp hpq hq i j⟩

private theorem coordinate_mass
    (w : Sym2 V → Icc (0 : ℝ) 1) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (e : Sym2 V) (k : Fin 3) :
    ((fixedTypeLaw w hp hpq hq).map (pairStatus e)).real {k} =
      if k = 0 then p * w e else if k = 1 then (q - p) * w e else 1 - q * w e := by
  let m := (fixedTypeLaw w hp hpq hq).map (pairStatus e)
  let : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff (measurable_pairStatus e).aemeasurable).2 inferInstance
  have h01 := coordinate_zero_one w hp hpq hq e
  fin_cases k
  · exact h01.1
  · exact h01.2
  · change m.real ({2} : Set (Fin 3)) = 1 - q * w e
    have hset : ({2} : Set (Fin 3)) = ({0} ∪ {1})ᶜ := by
      ext k
      fin_cases k <;> norm_num [Fin.lt_def]
    rw [hset, measureReal_compl (MeasurableSet.of_discrete), probReal_univ,
      measureReal_union (disjoint_singleton.2 (by decide)) (measurableSet_singleton _), h01.1, h01.2]
    ring

private theorem fixedType_singleton_mass
    (w : Sym2 V → Icc (0 : ℝ) 1) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (z : ArrivalSample V) :
    fixedTypeLaw w hp hpq hq {z} = ∏ e, ENNReal.ofReal
      (if z e = 0 then p * w e else if z e = 1 then (q - p) * w e else 1 - q * w e) := by
  classical
  conv_lhs => rw [fixedTypeLaw_eq_pi_map_eval, Measure.pi_singleton]
  refine Finset.prod_congr rfl fun e _ => ?_
  let : IsProbabilityMeasure ((fixedTypeLaw w hp hpq hq).map (pairStatus e)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pairStatus e).aemeasurable).2 inferInstance
  rw [← ofReal_measureReal (by finiteness), coordinate_mass]

private theorem coordinate_collapse
    (w : Sym2 V → Icc (0 : ℝ) 1) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (e : Sym2 V) (late : Bool) :
    let t := if late then q else p
    let ht : 0 ≤ t := by
      cases late
      · simpa [t] using hp
      · simpa [t] using hp.trans hpq
    let ht' : t ≤ 1 := by
      cases late
      · simpa [t] using hpq.trans hq
      · simpa [t] using hq
    ((fixedTypeLaw w hp hpq hq).map (pairStatus e)).map
        (fun k : Fin 3 => (if k < (if late then 2 else 1 : Fin 3) then 0 else 2 : Fin 3)) =
      (fixedTypeLaw w ht le_rfl ht').map (pairStatus e) := by
  dsimp only
  let m := (fixedTypeLaw w hp hpq hq).map (pairStatus e)
  let : IsProbabilityMeasure m := (Measure.isProbabilityMeasure_map_iff (measurable_pairStatus e).aemeasurable).2 inferInstance
  have h01 := coordinate_zero_one w hp hpq hq e
  have hd : Disjoint ({0} : Set (Fin 3)) {1} := disjoint_singleton.2 (by decide)
  apply Measure.ext_of_singleton
  intro k
  let : IsProbabilityMeasure (m.map (fun k : Fin 3 =>
      (if k < (if late then 2 else 1 : Fin 3) then 0 else 2 : Fin 3))) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  let t := if late then q else p
  have ht : 0 ≤ t := by cases late <;> simp [t, hp, hp.trans hpq]
  have ht' : t ≤ 1 := by cases late <;> simp [t, hpq.trans hq, hq]
  let : IsProbabilityMeasure ((fixedTypeLaw w ht le_rfl ht').map (pairStatus e)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pairStatus e).aemeasurable).2 inferInstance
  change (m.map _) {k} = ((fixedTypeLaw w ht le_rfl ht').map (pairStatus e)) {k}
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change (m.map _).real {k} = ((fixedTypeLaw w ht le_rfl ht').map (pairStatus e)).real {k}
  rw [coordinate_mass, Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  change m.real _ = _
  have a : (fun k : Fin 3 => if k < 1 then (0 : Fin 3) else 2) ⁻¹' {0} = {0} := by
    ext k
    fin_cases k <;> norm_num [Fin.lt_def]
  have b : (fun k : Fin 3 => if k < 1 then (0 : Fin 3) else 2) ⁻¹' {1} = ∅ := by
    ext k
    fin_cases k <;> norm_num [Fin.lt_def]
  have c : (fun k : Fin 3 => if k < 1 then (0 : Fin 3) else 2) ⁻¹' {2} = {0}ᶜ := by
    ext k
    fin_cases k <;> norm_num [Fin.lt_def]
  have d : (fun k : Fin 3 => if k < 2 then (0 : Fin 3) else 2) ⁻¹' {0} = {0} ∪ {1} := by
    ext k
    fin_cases k <;> norm_num [Fin.lt_def]
  have e' : (fun k : Fin 3 => if k < 2 then (0 : Fin 3) else 2) ⁻¹' {1} = ∅ := by
    ext k
    fin_cases k <;> norm_num [Fin.lt_def]
  have f : (fun k : Fin 3 => if k < 2 then (0 : Fin 3) else 2) ⁻¹' {2} = ({0} ∪ {1})ᶜ := by
    ext k
    fin_cases k <;> norm_num [Fin.lt_def]
  have hc (S : Set (Fin 3)) : m.real Sᶜ = 1 - m.real S :=
    (measureReal_compl (μ := m) (s := S) MeasurableSet.of_discrete).trans (by rw [probReal_univ])
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  cases late
  · simp only [Bool.false_eq_true, ite_false]
    rcases hk with rfl | rfl | rfl
    · change m.real _ = p * w e
      rw [a]
      exact h01.1
    · change m.real _ = (p - p) * w e
      rw [b, measureReal_empty, sub_self, zero_mul]
    · change m.real _ = 1 - p * w e
      rw [c, hc, h01.1]
  · simp only [ite_true]
    rcases hk with rfl | rfl | rfl
    · change m.real _ = q * w e
      rw [d, measureReal_union hd (measurableSet_singleton _), h01.1, h01.2]
      ring
    · change m.real _ = (q - q) * w e
      rw [e', measureReal_empty, sub_self, zero_mul]
    · change m.real _ = 1 - q * w e
      rw [f, hc, measureReal_union hd (measurableSet_singleton _), h01.1, h01.2]
      ring


variable (W : X → X → Icc (0 : ℝ) 1) (hSym : ∀ x y, W x y = W y x)

/-- Both marginal laws are pushforwards of the same fixed-type pair sample. -/
theorem fixedTypeLaw_oneCut_marginals (types : V → X) (p q : Icc (0 : ℝ) 1)
    (hpq : (p : ℝ) ≤ q) :
    let m := fixedTypeLaw (fixedTypeWeights W hSym types) p.property.1 hpq q.property.2
    m.map (collapseCut 1) = oneCutLaw W hSym types p ∧
      m.map (collapseCut 2) = oneCutLaw W hSym types q := by
  let w := fixedTypeWeights W hSym types
  have hm (late : Bool) :
      let t := if late then q else p
      (fixedTypeLaw w p.property.1 hpq q.property.2).map (collapseCut (if late then 2 else 1)) =
        oneCutLaw W hSym types t := by
    let t := if late then q else p
    let c (k : Fin 3) : Fin 3 := if k < (if late then 2 else 1) then 0 else 2
    let m := fixedTypeLaw w p.property.1 hpq q.property.2
    change m.map (fun z e => c (z e)) = fixedTypeLaw w t.property.1 le_rfl t.property.2
    rw [fixedTypeLaw_eq_pi_map_eval w t.property.1 le_rfl t.property.2]
    rw [show m = Measure.pi (fun e => m.map (pairStatus e)) from fixedTypeLaw_eq_pi_map_eval ..]
    let (e : Sym2 V) : IsProbabilityMeasure (m.map (pairStatus e)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pairStatus e).aemeasurable).2 inferInstance
    let (e : Sym2 V) : IsProbabilityMeasure ((m.map (pairStatus e)).map c) :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
    rw [Measure.pi_map_pi (f := fun _ => c) (fun _ => Measurable.of_discrete.aemeasurable)]
    congr 1
    funext e
    cases late
    · exact coordinate_collapse w p.property.1 hpq q.property.2 e false
    · exact coordinate_collapse w p.property.1 hpq q.property.2 e true
  exact ⟨hm false, hm true⟩

end D5.S3.Combinatorics.Graph.Graphon

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V X : Type*} [Fintype V]
variable (W : X → X → Icc (0 : ℝ) 1) (hSym : ∀ x y, W x y = W y x)

private theorem early_mean_eq (types : V → X) (p q : Icc (0 : ℝ) 1) (hpq : (p : ℝ) ≤ q)
    (r : ℕ) :
    lowMean pairStatus (fixedTypeLaw (fixedTypeWeights W hSym types) p.property.1 hpq q.property.2) r =
      degreeLowMean W hSym types r p := by
  classical
  let m := fixedTypeLaw (fixedTypeWeights W hSym types) p.property.1 hpq q.property.2
  unfold lowMean degreeLowMean
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold degreeLowProb Measure.real
  rw [← (fixedTypeLaw_oneCut_marginals W hSym types p q hpq).1,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 2
  ext z
  simp only [mem_preimage, lowEvent, mem_ofPred_eq, cutGraph_collapseCut]

private theorem late_nonempty_prob_le (types : V → X) (p q : Icc (0 : ℝ) 1)
    (hpq : (p : ℝ) ≤ q) (r : ℕ) :
    (fixedTypeLaw (fixedTypeWeights W hSym types) p.property.1 hpq q.property.2).real
        {z | ((cutGraph pairStatus 2 z).lowDegreeVertices r).Nonempty} ≤
      degreeLowMean W hSym types r q := by
  let m := fixedTypeLaw (fixedTypeWeights W hSym types) p.property.1 hpq q.property.2
  let A := {z : ArrivalSample V | ((cutGraph pairStatus 1 z).lowDegreeVertices r).Nonempty}
  have hA : collapseCut 2 ⁻¹' A =
      {z | ((cutGraph pairStatus 2 z).lowDegreeVertices r).Nonempty} := by
    ext z
    simp [A, cutGraph_collapseCut]
  have hU : A = ⋃ i : V, lowEvent pairStatus r i := by
    ext z
    simp [A, lowEvent, Set.Nonempty]
  change m.real _ ≤ _
  rw [← hA, Measure.real, ← Measure.map_apply Measurable.of_discrete
    (MeasurableSet.of_discrete : MeasurableSet A),
    (fixedTypeLaw_oneCut_marginals W hSym types p q hpq).2, ← measureReal_def, hU]
  exact measureReal_iUnion_fintype_le _

variable [MeasurableSpace X]

omit [Fintype V] in
private theorem measurable_fixed_type_weight (hW : Measurable (Function.uncurry W)) (e : Sym2 V) :
    Measurable (fun types : V → X => (fixedTypeWeights W hSym types e : ℝ)) := by
  induction e using Sym2.ind with
  | h i j =>
    change Measurable (fun types : V → X => (W (types i) (types j) : ℝ))
    have hpair : Measurable (fun types : V → X => (types i, types j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact (measurable_subtype_coe.comp hW).comp hpair

/-- The exact conditional product, with the early cut a measurable function of the types. -/
noncomputable def windowKernel (hW : Measurable (Function.uncurry W))
    (p : (V → X) → Icc (0 : ℝ) 1) (hp : Measurable p) (q : Icc (0 : ℝ) 1)
    (hpq : ∀ types, (p types : ℝ) ≤ q) : Kernel (V → X) (ArrivalSample V) where
  toFun types := fixedTypeLaw (fixedTypeWeights W hSym types) (p types).property.1
    (hpq types) q.property.2
  measurable' := by
    classical
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hOne (z : ArrivalSample V) : Measurable (fun types =>
        fixedTypeLaw (fixedTypeWeights W hSym types) (p types).property.1
          (hpq types) q.property.2 {z}) := by
      simp_rw [fixedType_singleton_mass]
      refine Finset.measurable_prod _ fun e _ => ?_
      have hw := measurable_fixed_type_weight W hSym hW e
      have hpr := measurable_subtype_coe.comp hp
      split_ifs <;> exact Measurable.ennreal_ofReal (by fun_prop)
    have hUnion : A = ⋃ z : A, ({(z : ArrivalSample V)} : Set (ArrivalSample V)) := by
      ext z
      simp
    nth_rw 1 [hUnion]
    simp_rw [measure_iUnion (fun i j hij => disjoint_singleton.2 (Subtype.val_injective.ne hij))
      (fun _ => measurableSet_singleton _)]
    exact Measurable.tsum fun z => hOne z

instance windowKernel_isMarkov (hW : Measurable (Function.uncurry W))
    (p : (V → X) → Icc (0 : ℝ) 1) (hp : Measurable p) (q : Icc (0 : ℝ) 1)
    (hpq : ∀ types, (p types : ℝ) ≤ q) :
    IsMarkovKernel (windowKernel W hSym hW p hp q hpq) :=
  ⟨fun types => by unfold windowKernel; exact fixedTypeLaw_isProbabilityMeasure ..⟩

/-- Sample the vertex types, then one common pair-status vector for both cuts. -/
noncomputable def jointWindowLaw (μ : Measure X) (hW : Measurable (Function.uncurry W))
    (p : (V → X) → Icc (0 : ℝ) 1) (hp : Measurable p) (q : Icc (0 : ℝ) 1)
    (hpq : ∀ types, (p types : ℝ) ≤ q) : Measure ((V → X) × ArrivalSample V) :=
  (Measure.pi fun _ : V => μ) ⊗ₘ windowKernel W hSym hW p hp q hpq

instance jointWindowLaw_isProbabilityMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (hW : Measurable (Function.uncurry W)) (p : (V → X) → Icc (0 : ℝ) 1)
    (hp : Measurable p) (q : Icc (0 : ℝ) 1) (hpq : ∀ types, (p types : ℝ) ≤ q) :
    IsProbabilityMeasure (jointWindowLaw W hSym μ hW p hp q hpq) := by
  unfold jointWindowLaw
  infer_instance

/-- Good outcomes for the degree-window part of the deletion bridge. -/
def degreeWindowEvent (r : ℕ) : Set (ArrivalSample V) :=
  {z | let B := (cutGraph pairStatus 1 z).lowDegreeVertices r
       B.Nonempty ∧ B.ncard < Fintype.card V - r ∧
       (cutGraph pairStatus 2 z).lowDegreeVertices r = ∅ ∧ noNewLowEdges pairStatus r z}

omit [MeasurableSpace X] in
private theorem fixedType_early_failure_le (types : V → X) (p q : Icc (0 : ℝ) 1)
    (hpq : (p : ℝ) ≤ q) (hp : (p : ℝ) < 1) (r : ℕ) {h : ℝ} (hh : 0 < h)
    (hsize : 2 * h ≤ ((Fintype.card V - r : ℕ) : ℝ))
    (hmean : degreeLowMean W hSym types r p = h) :
    (fixedTypeLaw (fixedTypeWeights W hSym types) p.property.1 hpq q.property.2).real
        {z | let B := (cutGraph pairStatus 1 z).lowDegreeVertices r
             ¬ (B.Nonempty ∧ B.ncard < Fintype.card V - r)} ≤
      h⁻¹ + (((1 - (p : ℝ))^2)⁻¹ - 1) := by
  classical
  let w := fixedTypeWeights W hSym types
  let m := fixedTypeLaw w p.property.1 hpq q.property.2
  let : IsProbabilityMeasure m := fixedTypeLaw_isProbabilityMeasure ..
  have hm : lowMean pairStatus m r = h :=
    (early_mean_eq W hSym types p q hpq r).trans hmean
  have hbound := lowCount_deviation_prob_le pairStatus measurable_pairStatus
    (iIndepFun_pairStatus w p.property.1 hpq q.property.2) r p.property.1 hp hh
    (fun i j _ => (fixedTypeLaw_early_prob w p.property.1 hpq q.property.2 i j).le.trans
      (mul_le_of_le_one_right p.property.1 (w s(i, j)).property.2))
  change m.real _ ≤ _
  calc
    _ ≤ m.real {z | h ≤ |lowCount pairStatus r z - lowMean pairStatus m r|} := by
      refine measureReal_mono ?_ (measure_ne_top m _)
      intro z hz
      rw [mem_ofPred_eq, hm]
      by_contra! hsmall
      have hlt := abs_lt.mp hsmall
      apply hz
      have hpos : 0 < lowCount pairStatus r z := by linarith [hlt.1]
      have hcard : lowCount pairStatus r z < ((Fintype.card V - r : ℕ) : ℝ) := by
        linarith [hlt.2]
      change 0 < (((cutGraph pairStatus 1 z).lowDegreeVertices r).ncard : ℝ) at hpos
      change (((cutGraph pairStatus 1 z).lowDegreeVertices r).ncard : ℝ) < _ at hcard
      exact ⟨(ncard_pos (Set.toFinite _)).mp (by exact_mod_cast hpos), by exact_mod_cast hcard⟩
    _ ≤ _ := by
      change m.real _ ≤ _ at hbound
      rw [hm] at hbound ⊢
      refine hbound.trans_eq ?_
      field_simp [hh.ne']

omit [MeasurableSpace X] in
private theorem fixedType_edge_failure_le (types : V → X) (p q : Icc (0 : ℝ) 1)
    (hpq : (p : ℝ) ≤ q) (hp : (p : ℝ) < 1) (r : ℕ) {h : ℝ}
    (hmean : degreeLowMean W hSym types r p = h) :
    (fixedTypeLaw (fixedTypeWeights W hSym types) p.property.1 hpq q.property.2).real
        {z | ¬ noNewLowEdges pairStatus r z} ≤
      (q - (p : ℝ)) * h^2 / (2 * (1 - (p : ℝ))^2) := by
  let w := fixedTypeWeights W hSym types
  let m := fixedTypeLaw w p.property.1 hpq q.property.2
  have hm : lowMean pairStatus m r = h :=
    (early_mean_eq W hSym types p q hpq r).trans hmean
  have hbound := fixedTypeLaw_noNewLowEdges_failure_prob_le w p.property.1
    hp hpq q.property.2 r
  change m.real _ ≤ (q - (p : ℝ)) * (lowMean pairStatus m r)^2 /
    (2 * (1 - (p : ℝ))^2) at hbound
  rwa [hm] at hbound

end D5.S3.Combinatorics.Graph.Graphon

namespace D5.S3.Combinatorics.Graph.Graphon

variable {V X : Type*} [Fintype V] [MeasurableSpace X]
variable (W : X → X → Icc (0 : ℝ) 1) (hSym : ∀ x y, W x y = W y x)
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- The graph event together with the type condition on which the selector hits its target. -/
def jointDegreeWindowEvent (r : ℕ) (q : Icc (0 : ℝ) 1) (h : ℝ) :
    Set ((V → X) × ArrivalSample V) :=
  {outcome | degreeLowMean W hSym outcome.1 r q ≤ h ∧ outcome.2 ∈ degreeWindowEvent r}

private theorem real_compProd_apply {A C : Type*} [MeasurableSpace A] [MeasurableSpace C]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A C) [IsMarkovKernel κ]
    {E : Set (A × C)} (hE : MeasurableSet E) :
    (ν ⊗ₘ κ).real E = ∫ x, (κ x).real (Prod.mk x ⁻¹' E) ∂ν := by
  let f x := (κ x).real (Prod.mk x ⁻¹' E)
  have hf : Measurable f := (Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal
  have hi : Integrable f ν := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      change ‖(κ x).real (Prod.mk x ⁻¹' E)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  rw [Measure.real, Measure.compProd_apply hE]
  have heq (x : A) : κ x (Prod.mk x ⁻¹' E) = ENNReal.ofReal (f x) :=
    (ofReal_measureReal (measure_ne_top (κ x) _)).symm
  simp_rw [heq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]

/-- A finite-size failure bound under the true joint law of types and pair statuses. -/
theorem jointDegreeWindow_failure_le (hW : Measurable (Function.uncurry W))
    (r : ℕ) (p : (V → X) → Icc (0 : ℝ) 1) (hp : Measurable p) (q : Icc (0 : ℝ) 1)
    (hpq : ∀ types, (p types : ℝ) ≤ q) (hq : (q : ℝ) < 1) {h : ℝ} (hh : 0 < h)
    (hsize : 2 * h ≤ ((Fintype.card V - r : ℕ) : ℝ))
    (hmean : ∀ types, degreeLowMean W hSym types r q ≤ h →
      degreeLowMean W hSym types r (p types) = h) :
    (jointWindowLaw W hSym μ hW p hp q hpq).real (jointDegreeWindowEvent W hSym r q h)ᶜ ≤
      (Measure.pi fun _ : V => μ).real {types | h < degreeLowMean W hSym types r q} +
      (h⁻¹ + (((1 - (q : ℝ))^2)⁻¹ - 1) + (q : ℝ) * h^2 / (2 * (1 - (q : ℝ))^2)) +
      averagedLowMean μ W hSym V r q := by
  classical
  let ν : Measure (V → X) := Measure.pi fun _ => μ
  let κ := windowKernel W hSym hW p hp q hpq
  let E : Set ((V → X) × ArrivalSample V) := (jointDegreeWindowEvent W hSym r q h)ᶜ
  let bad := {types : V → X | h < degreeLowMean W hSym types r q}
  let M := fun types : V → X => degreeLowMean W hSym types r q
  let C := h⁻¹ + (((1 - (q : ℝ))^2)⁻¹ - 1) + (q : ℝ) * h^2 / (2 * (1 - (q : ℝ))^2)
  have hM : Measurable M :=
    Finset.measurable_sum _ fun i _ => by
      -- For arbitrary finite V, the singleton masses of the kernel give measurability.
      let κq := windowKernel W hSym hW (fun _ : V → X => q) measurable_const q (fun _ => le_rfl)
      exact (κq.measurable_coe (measurableSet_lowEvent pairStatus measurable_pairStatus r i)).ennreal_toReal
  have hMi : Integrable M ν := by
    classical
    apply integrable_finsetSum
    intro i _
    let κq := windowKernel W hSym hW (fun _ : V → X => q) measurable_const q (fun _ => le_rfl)
    have hf : Measurable (fun types => (κq types).real (lowEvent pairStatus r i)) :=
      (κq.measurable_coe (measurableSet_lowEvent pairStatus measurable_pairStatus r i)).ennreal_toReal
    exact (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun types => by
        change ‖(κq types).real (lowEvent pairStatus r i)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const hM
  have hE : MeasurableSet E :=
    ((measurableSet_le hM measurable_const).prod MeasurableSet.of_discrete).compl
  let error (types : V → X) :=
    h⁻¹ + (((1 - (p types : ℝ))^2)⁻¹ - 1) +
      ((q : ℝ) - p types) * h^2 / (2 * (1 - (p types : ℝ))^2)
  have hErrorMeas : Measurable error := by
    have hpReal := measurable_subtype_coe.comp hp
    dsimp [error]
    fun_prop
  have hErrorNonneg (types : V → X) : 0 ≤ error types := by
    have hp' := (hpq types).trans_lt hq
    have hpow : (1 - (p types : ℝ))^2 ≤ 1 := by
      nlinarith [(p types).property.1, (p types).property.2]
    have hinv := (one_le_inv₀ (sq_pos_of_pos (sub_pos.mpr hp'))).2 hpow
    exact add_nonneg (add_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr hinv))
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (hpq types)) (sq_nonneg _)) (by positivity))
  have hErrorLe (types : V → X) : error types ≤ C := by
    have hpow : (1 - (q : ℝ))^2 ≤ (1 - (p types : ℝ))^2 := by gcongr; exact hpq types
    have hpos := sq_pos_of_pos (sub_pos.mpr hq)
    have hinv := inv_anti₀ hpos hpow
    have hdiv : ((q : ℝ) - p types) * h^2 / (2 * (1 - (p types : ℝ))^2) ≤
        (q : ℝ) * h^2 / (2 * (1 - (q : ℝ))^2) :=
      div_le_div₀ (mul_nonneg q.property.1 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (sub_le_self _ (p types).property.1) (sq_nonneg _))
        (mul_pos (by norm_num) hpos) (mul_le_mul_of_nonneg_left hpow (by norm_num))
    exact add_le_add (add_le_add_right (sub_le_sub_right hinv 1) _) hdiv
  let goodError := badᶜ.indicator error
  have hGoodError (types : V → X) : 0 ≤ goodError types ∧ goodError types ≤ C := by
    by_cases ht : types ∈ bad
    · rw [show goodError types = 0 from indicator_of_notMem (by simpa using ht) _]
      exact ⟨le_rfl, (hErrorNonneg types).trans (hErrorLe types)⟩
    · rw [show goodError types = error types from indicator_of_mem ht _]
      exact ⟨hErrorNonneg types, hErrorLe types⟩
  have hGoodInt : Integrable goodError ν :=
    (integrable_const C).mono' (hErrorMeas.indicator hbad.compl).aestronglyMeasurable
      (Eventually.of_forall fun types => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hGoodError types).1]
        exact (hGoodError types).2)
  have hbound (types : V → X) :
      (κ types).real (Prod.mk types ⁻¹' E) ≤ bad.indicator (1 : (V → X) → ℝ) types + goodError types + M types := by
    by_cases hgood : M types ≤ h
    · have hnot : types ∉ bad := not_lt_of_ge hgood
      rw [indicator_of_notMem hnot, zero_add]
      rw [show goodError types = error types from indicator_of_mem hnot _]
      have hs : Prod.mk types ⁻¹' E = (degreeWindowEvent (V := V) r)ᶜ := by
        ext z
        simp [E, jointDegreeWindowEvent, show degreeLowMean W hSym types r q ≤ h from hgood]
      rw [hs]
      let A : Set (ArrivalSample V) :=
        {z | let B := (cutGraph pairStatus 1 z).lowDegreeVertices r
             ¬ (B.Nonempty ∧ B.ncard < Fintype.card V - r)}
      let B : Set (ArrivalSample V) := {z | ¬ noNewLowEdges pairStatus r z}
      let D : Set (ArrivalSample V) :=
        {z | ((cutGraph pairStatus 2 z).lowDegreeVertices r).Nonempty}
      have hsub : (degreeWindowEvent (V := V) r)ᶜ ⊆ (A ∪ B) ∪ D := by
        intro z hz
        by_contra hz'
        change ¬ ((z ∈ A ∨ z ∈ B) ∨ z ∈ D) at hz'
        simp only [not_or] at hz'
        apply hz
        obtain ⟨hne, hcard⟩ := not_not.mp hz'.1.1
        exact ⟨hne, hcard, not_nonempty_iff_eq_empty.mp hz'.2, not_not.mp hz'.1.2⟩
      have hA : (κ types).real A ≤ h⁻¹ + (((1 - (p types : ℝ))^2)⁻¹ - 1) :=
        fixedType_early_failure_le W hSym types (p types) q (hpq types) ((hpq types).trans_lt hq)
          r hh hsize (hmean _ hgood)
      have hB : (κ types).real B ≤ ((q : ℝ) - p types) * h^2 / (2 * (1 - (p types : ℝ))^2) :=
        fixedType_edge_failure_le W hSym types (p types) q (hpq types) ((hpq types).trans_lt hq)
          r (hmean _ hgood)
      have hD : (κ types).real D ≤ M types :=
        late_nonempty_prob_le W hSym types (p types) q (hpq types) r
      calc
        _ ≤ (κ types).real ((A ∪ B) ∪ D) := measureReal_mono hsub
        _ ≤ ((κ types).real A + (κ types).real B) + (κ types).real D :=
          (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
        _ ≤ _ := add_le_add (add_le_add hA hB) hD
    · rw [indicator_of_mem (show types ∈ bad from lt_of_not_ge hgood)]
      exact measureReal_le_one.trans (by
        change (1 : ℝ) ≤ 1 + goodError types + M types
        linarith [(hGoodError types).1, degreeLowMean_nonneg W hSym types r q])
  have hf : Integrable (fun types => (κ types).real (Prod.mk types ⁻¹' E)) ν :=
    (integrable_const (1 : ℝ)).mono'
      (Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one)
  have hi : Integrable (bad.indicator (1 : (V → X) → ℝ)) ν :=
    (integrable_const _).indicator hbad
  change (ν ⊗ₘ κ).real E ≤ ν.real bad + C + ∫ types, M types ∂ν
  rw [real_compProd_apply ν κ hE]
  refine (integral_mono hf ((hi.add hGoodInt).add hMi) hbound).trans ?_
  rw [integral_add' (hi.add hGoodInt) hMi, integral_add' hi hGoodInt, integral_indicator_one hbad]
  have hIntegral : (∫ types, goodError types ∂ν) ≤ C := by
    simpa using integral_mono hGoodInt (integrable_const C) (fun types => (hGoodError types).2)
  exact add_le_add_left (add_le_add_right hIntegral _) _

end D5.S3.Combinatorics.Graph.Graphon

namespace D5.S3.Combinatorics.Graph.Graphon

variable {X : Type*} [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (W : X → X → Icc (0 : ℝ) 1) (hSym : ∀ x y, W x y = W y x)

private theorem eventually_window_size (r : ℕ) (q : ℕ → Icc (0 : ℝ) 1) (h : ℕ → ℝ)
    (hqh : Tendsto (fun n => (q n : ℝ) * (h n)^2) atTop (𝓝 0))
    (hh : Tendsto h atTop atTop) (hpq : ∀ᶠ n in atTop, (initialCut n : ℝ) ≤ q n) :
    ∀ᶠ n in atTop, 2 * h n ≤ (((n + 1 - r : ℕ)) : ℝ) := by
  have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [hpq, hqh.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    hh.eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 2,
    eventually_ge_atTop (2 * r)] with n hn hsmall hlarge hlog hnr
  let N := (n : ℝ) + 1
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hNq : 1 ≤ N * (q n : ℝ) := by
    change Real.log N / (2 * N) ≤ (q n : ℝ) at hn
    have ha := (div_le_iff₀ (by positivity : 0 < 2 * N)).mp hn
    change 2 ≤ Real.log N at hlog
    linarith
  have hh2 : h n ≤ (h n)^2 := by nlinarith
  have hhq : (h n)^2 ≤ N * ((q n : ℝ) * (h n)^2) := by
    nlinarith [mul_le_mul_of_nonneg_right hNq (sq_nonneg (h n))]
  have h4 : 4 * h n ≤ N := by
    have ha := mul_lt_mul_of_pos_left hsmall hNpos
    linarith
  have hrn : r ≤ n + 1 := by omega
  have hnr' : (2 : ℝ) * r ≤ n := by exact_mod_cast hnr
  rw [Nat.cast_sub hrn, Nat.cast_add, Nat.cast_one]
  change 2 * h n ≤ N - r
  dsimp [N] at h4 ⊢
  linarith

/-- A measurable type-dependent early cut and a deterministic late cut give a
single degree-window event whose probability tends to one. The type vectors
have i.i.d. law and both graphs use the same conditional pair sample. -/
theorem exists_joint_degree_window (hW : Measurable (Function.uncurry W)) (r : ℕ)
    (htail : (fun t : ℝ => μ.real {x | typeDegree μ W x ≤ t}) =o[𝓝[>] (0 : ℝ)] fun t => t) :
    ∃ (q : ℕ → Icc (0 : ℝ) 1) (h : ℕ → ℝ)
      (p : ∀ n, (Fin (n + 1) → X) → Icc (0 : ℝ) 1)
      (hp : ∀ n, Measurable (p n)) (hpq : ∀ n types, (p n types : ℝ) ≤ q n),
      (∀ n, 0 < (q n : ℝ)) ∧ Antitone (fun n => (q n : ℝ)) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 0) ∧ Tendsto h atTop atTop ∧
      Tendsto (fun n => (q n : ℝ) * (h n)^2) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (∀ types, (initialCut n : ℝ) ≤ p n types) ∧
        (∀ types, degreeLowMean W hSym types r (q n) ≤ h n →
          degreeLowMean W hSym types r (p n types) = h n) ∧
        (∀ types, h n < degreeLowMean W hSym types r (q n) → p n types = q n)) ∧
      Tendsto (fun n =>
        (jointWindowLaw W hSym μ hW (p n) (hp n) (q n) (hpq n)).real
          (jointDegreeWindowEvent W hSym r (q n) (h n))) atTop (𝓝 1) := by
  classical
  obtain ⟨q, h, hqpos, hqanti, hq0, hh, hqh, hMean, hBad, hselect⟩ :=
    exists_degree_window μ W hSym hW r htail
  let P (n : ℕ) (p : (Fin (n + 1) → X) → Icc (0 : ℝ) 1) :=
    (∀ types, (initialCut n : ℝ) ≤ p types) ∧
    (∀ types, degreeLowMean W hSym types r (q n) ≤ h n →
      degreeLowMean W hSym types r (p types) = h n) ∧
    (∀ types, h n < degreeLowMean W hSym types r (q n) → p types = q n)
  let Q (n : ℕ) (p : (Fin (n + 1) → X) → Icc (0 : ℝ) 1) :=
    Measurable p ∧ (∀ types, (p types : ℝ) ≤ q n)
  have he (n : ℕ) : ∃ p, Q n p ∧ ((∃ p, Q n p ∧ P n p) → P n p) := by
    by_cases hex : ∃ p, Q n p ∧ P n p
    · obtain ⟨p, hq, hp⟩ := hex
      exact ⟨p, hq, fun _ => hp⟩
    · exact ⟨fun _ => q n, ⟨measurable_const, fun _ => le_rfl⟩, fun h => (hex h).elim⟩
  choose p hp' using he
  have hp (n : ℕ) : Measurable (p n) := (hp' n).1.1
  have hpq (n : ℕ) : ∀ types, (p n types : ℝ) ≤ q n := (hp' n).1.2
  have hP : ∀ᶠ n in atTop, P n (p n) := by
    filter_upwards [hselect] with n hn
    obtain ⟨_, p', hm, hrange, hcross, hdefault⟩ := hn
    exact (hp' n).2 ⟨p', ⟨hm, fun x => (hrange x).2⟩, ⟨fun x => (hrange x).1, hcross, hdefault⟩⟩
  refine ⟨q, h, p, hp, hpq, hqpos, hqanti, hq0, hh, hqh, hP, ?_⟩
  let J (n : ℕ) := jointWindowLaw W hSym μ hW (p n) (hp n) (q n) (hpq n)
  let E (n : ℕ) := jointDegreeWindowEvent (V := Fin (n + 1)) W hSym r (q n) (h n)
  have hden : Tendsto (fun n => (1 - (q n : ℝ))^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hq0).pow 2
  have hvar : Tendsto (fun n => (((1 - (q n : ℝ))^2)⁻¹ - 1)) atTop (𝓝 0) := by
    simpa using (hden.inv₀ one_ne_zero).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hedge : Tendsto (fun n => (q n : ℝ) * (h n)^2 / (2 * (1 - (q n : ℝ))^2)) atTop (𝓝 0) := by
    simpa [Pi.div_def] using hqh.div ((tendsto_const_nhds (x := (2 : ℝ))).mul hden) (by norm_num)
  have hsize := eventually_window_size r q h hqh hh (hselect.mono fun _ hn => hn.1)
  have hf : Tendsto (fun n => (J n).real (E n)ᶜ) atTop (𝓝 0) := by
    have hb := (hBad.add ((hh.inv_tendsto_atTop.add hvar).add hedge)).add hMean
    simp only [add_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hb
    filter_upwards [hP, hsize, hh.eventually_gt_atTop 0, hq0.eventually_lt_const zero_lt_one]
      with n hn hs hpos hqlt
    exact jointDegreeWindow_failure_le W hSym μ hW r (p n) (hp n) (q n) (hpq n) hqlt hpos
      (by simpa using hs) hn.2.1
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_le (measurable_degreeLowMean W hSym hW r measurable_const)
      measurable_const).prod MeasurableSet.of_discrete
  have hcomp (n : ℕ) : (J n).real (E n) = 1 - (J n).real (E n)ᶜ := by
    have hs := measureReal_add_measureReal_compl (μ := J n) (hE n)
    rw [probReal_univ] at hs
    linarith
  change Tendsto (fun n => (J n).real (E n)) atTop (𝓝 1)
  simpa only [hcomp, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hf

end D5.S3.Combinatorics.Graph.Graphon

end
