/- GID: D5/S3/Geometry/ProbabilityTransport/OrderedJointQuantization
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/OrderedJointQuantization
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Ordered cells construct a finite coupling on the original readout graph. -/

import D5.S3.Geometry.ProbabilityTransport.GeometricSurvivalQuantization

/-! Select original representatives from ordered time and readout cells. -/

open MeasureTheory Set Filter

namespace CostTransport.OrderedJointQuantization

open CostTransport.GeometricSurvivalQuantization

/-- The coordinate sum is injective on an ordered set of occupied cells. -/
private theorem occupied_card {N M : ℕ} (cells : Finset (Fin N × Fin M))
    (ordered : ∀ x ∈ cells, ∀ y ∈ cells, x.1 < y.1 → x.2 ≤ y.2) :
    cells.card ≤ N + M - 1 := by
  let rank := fun c : Fin N × Fin M => (c.1 : ℕ) + (c.2 : ℕ)
  rw [← Finset.card_range (N + M - 1)]
  apply Finset.card_le_card_of_injOn rank
  · intro c hc
    change rank c ∈ Finset.range (N + M - 1)
    rw [Finset.mem_range]
    have hN := c.1.isLt
    have hM := c.2.isLt
    dsimp [rank]
    omega
  · intro x hx y hy he
    have hx' : x ∈ cells := hx
    have hy' : y ∈ cells := hy
    have he' : (x.1 : ℕ) + (x.2 : ℕ) = (y.1 : ℕ) + (y.2 : ℕ) := he
    have hfst : x.1 = y.1 := by
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · have h₁ : (x.1 : ℕ) < (y.1 : ℕ) := h
        have h₂ : (x.2 : ℕ) ≤ (y.2 : ℕ) := ordered x hx' y hy' h
        omega
      · exact h
      · have h₁ : (y.1 : ℕ) < (x.1 : ℕ) := h
        have h₂ : (y.2 : ℕ) ≤ (x.2 : ℕ) := ordered y hy' x hx' h
        omega
    refine Prod.ext hfst (Fin.ext ?_)
    have hv := congrArg Fin.val hfst
    omega

open Classical in
/-- A measurable finite label admits a representative on each occupied central fibre. -/
private theorem exists_cell_map {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]
    [Fintype K] [MeasurableSingletonClass K] (A : Set X) (hA : MeasurableSet A)
    (labels : X → K) (hlabels : Measurable labels) (anchor : X) :
    ∃ Q : X → X, Measurable Q ∧
      (∀ w ∈ A, Q w ∈ A ∧ labels (Q w) = labels w) ∧
      (∀ x ∈ A, ∀ y ∈ A, labels x = labels y → Q x = Q y) ∧
      (∀ w ∉ A, Q w = anchor) ∧
      ∃ sites : Finset X, Set.range Q ⊆ sites ∧
        sites.card ≤ ((Finset.univ : Finset K).filter fun k => ∃ w ∈ A, labels w = k).card + 1 := by
  classical
  let cells := (Finset.univ : Finset K).filter fun k => ∃ w ∈ A, labels w = k
  let representative (k : K) : X :=
    if hk : ∃ w ∈ A, labels w = k then Classical.choose hk else anchor
  let Q := A.piecewise (representative ∘ labels) (fun _ => anchor)
  have hrep : Measurable representative := measurable_of_finite _
  have hQ : Measurable Q := (hrep.comp hlabels).piecewise hA measurable_const
  have hinside (w : X) (hw : w ∈ A) : Q w = representative (labels w) :=
    Set.piecewise_eq_of_mem _ _ _ hw
  have houtside (w : X) (hw : w ∉ A) : Q w = anchor :=
    Set.piecewise_eq_of_notMem _ _ _ hw
  refine ⟨Q, hQ, ?_, ?_, houtside, insert anchor (cells.image representative), ?_, ?_⟩
  · intro w hw
    have hc : ∃ v ∈ A, labels v = labels w := ⟨w, hw, rfl⟩
    rw [hinside w hw]
    exact (by simpa only [representative, dite_eq_left hc] using Classical.choose_spec hc)
  · intro x hx y hy he
    rw [hinside x hx, hinside y hy, he]
  · rintro v ⟨w, rfl⟩
    by_cases hw : w ∈ A
    · rw [hinside w hw]
      have hc : labels w ∈ cells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc)
    · rw [houtside w hw]
      exact Finset.mem_insert_self _ _
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

private theorem cost_measurable : Measurable (fun z : ℝ × ℝ => cost z.1 z.2) :=
  (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).div
    (measurable_fst.max measurable_snd)

private theorem cost_between {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ cost x y ∧ cost x y ≤ 1 := by
  have hp := hx.trans_le (le_max_left x y)
  refine ⟨div_nonneg (abs_nonneg _) hp.le, (div_le_one hp).mpr ?_⟩
  exact abs_le.mpr ⟨by linarith [le_max_right x y], by linarith [le_max_left x y]⟩

private theorem graph_cost (μ : Measure ℝ) [IsFiniteMeasure μ]
    (Q F : ℝ → ℝ) (hQ : Measurable Q) (hF : Measurable F)
    (hPos : ∀ᵐ x ∂μ, 0 < x ∧ 0 < Q x)
    (A : Set ℝ) (hA : MeasurableSet A)
    (v ρ η : ℝ) (hv : ∀ x ∉ A, Q x = v)
    (hC : ∀ x ∈ A, cost x (Q x) ≤ ρ)
    (hD : ∀ x ∈ A, |F x - F (Q x)| ≤ η)
    (hFi : Integrable F μ) :
    let π := μ.map (fun x => (x, Q x))
    CostTransport.IsCoupling π μ (μ.map Q) ∧
      (∫ z, cost z.1 z.2 ∂π) ≤ ρ * μ.real A + (∫ w in Aᶜ, cost w v ∂μ) ∧
      (∫ z, |F z.1 - F z.2| ∂π) ≤ η * μ.real A + ∫ x in Aᶜ, |F x - F v| ∂μ := by
  dsimp
  let g := fun x => (x, Q x)
  have hg : Measurable g := measurable_id.prodMk hQ
  have first : Prod.fst ∘ g = id := rfl
  have second : Prod.snd ∘ g = Q := rfl
  have hc : CostTransport.IsCoupling (μ.map g) μ (μ.map Q) :=
    ⟨by rw [Measure.map_map measurable_fst hg, first, Measure.map_id],
     by rw [Measure.map_map measurable_snd hg, second]⟩
  refine ⟨hc, ?_, ?_⟩
  · rw [integral_map hg.aemeasurable cost_measurable.aestronglyMeasurable]
    change (∫ w, cost w (Q w) ∂μ) ≤ _
    have hint : Integrable (fun w => cost w (Q w)) μ := by
      apply Integrable.of_bound (cost_measurable.comp hg).aestronglyMeasurable 1
      filter_upwards [hPos] with w hw
      obtain ⟨hn, hl⟩ := cost_between hw.1 hw.2
      change ‖cost w (Q w)‖ ≤ 1
      rwa [Real.norm_of_nonneg hn]
    rw [← integral_add_compl hA hint]
    apply add_le_add
    · have hI : (∫ w in A, cost w (Q w) ∂μ) ≤ ∫ _ in A, ρ ∂μ :=
        setIntegral_mono_on hint.integrableOn (integrable_const _) hA hC
      simpa only [integral_const, MeasureTheory.measureReal_def, Measure.restrict_apply_univ,
      smul_eq_mul, mul_comm] using hI
    · apply le_of_eq
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hA.compl] with w hw
      rw [hv w hw]
  · have hm : Measurable (fun z : ℝ × ℝ => |F z.1 - F z.2|) :=
      continuous_abs.measurable.comp ((hF.comp measurable_fst).sub (hF.comp measurable_snd))
    rw [integral_map hg.aemeasurable hm.aestronglyMeasurable]
    change (∫ w, |F w - F (Q w)| ∂μ) ≤ _
    have hOn : IntegrableOn (fun w => |F w - F (Q w)|) A μ := by
      apply Integrable.of_bound (hm.comp hg).aestronglyMeasurable η
      filter_upwards [ae_restrict_mem hA] with w hw
      change ‖|F w - F (Q w)|‖ ≤ η
      simpa only [Real.norm_eq_abs, abs_abs] using hD w hw
    have hoff : (fun w => |F w - F (Q w)|) =ᵐ[μ.restrict Aᶜ] (fun w => |F w - F v|) := by
      filter_upwards [ae_restrict_mem hA.compl] with w hw
      rw [hv w hw]
    have hOff := ((hFi.sub (integrable_const (F v))).abs.integrableOn).congr hoff.symm
    have htotal : Integrable (fun w => |F w - F (Q w)|) μ := by
      simpa using hOn.union hOff
    rw [← integral_add_compl hA htotal]
    have hI : (∫ w in A, |F w - F (Q w)| ∂μ) ≤ ∫ _ in A, η ∂μ :=
      setIntegral_mono_on hOn (integrable_const _) hA hD
    rw [integral_congr_ae hoff]
    apply add_le_add _ le_rfl
    simpa only [integral_const, MeasureTheory.measureReal_def, Measure.restrict_apply_univ,
      smul_eq_mul, mul_comm] using hI

open Classical in
private theorem exists_ordered_graph {N M : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (S A : Set ℝ) (hA : MeasurableSet A) (hAS : A ⊆ S)
    (hμ : ∀ᵐ w ∂μ, w ∈ S) (hpos : ∀ w ∈ S, 0 < w)
    (F : ℝ → ℝ) (hF : Measurable F) (hFi : Integrable F μ)
    (labels : ℝ → Fin N × Fin M) (hl : Measurable labels)
    (ho : MonotoneOn labels A)
    (v ρ η : ℝ) (hv : v ∈ S)
    (hC : ∀ x ∈ A, ∀ y ∈ A, labels x = labels y → cost x y ≤ ρ)
    (hD : ∀ x ∈ A, ∀ y ∈ A, labels x = labels y → |F x - F y| ≤ η) :
    ∃ Q : ℝ → ℝ, Measurable Q ∧
      (∀ w ∈ A, Q w ∈ A ∧ labels (Q w) = labels w) ∧
      (∀ x ∈ A, ∀ y ∈ A, labels x = labels y → Q x = Q y) ∧
      (∀ w ∉ A, Q w = v) ∧
      (∃ sites : Finset ℝ, Set.range Q ⊆ sites ∧ sites.card ≤ (N + M - 1) + 1) ∧
      let π := μ.map fun w => (w, Q w)
      CostTransport.IsCoupling π μ (μ.map Q) ∧
      (∫ z, cost z.1 z.2 ∂π) ≤ ρ * μ.real A + (∫ w in Aᶜ, cost w v ∂μ) ∧
      (∫ z, |F z.1 - F z.2| ∂π) ≤ η * μ.real A + ∫ w in Aᶜ, |F w - F v| ∂μ := by
  classical
  obtain ⟨Q, hQ, hin, hconstant, hout, sites, hsites, hcard⟩ := exists_cell_map A hA labels hl v
  have hord (c : Fin N × Fin M)
      (hc : c ∈ (Finset.univ : Finset (Fin N × Fin M)).filter fun k => ∃ w ∈ A, labels w = k)
      (d : Fin N × Fin M)
      (hd : d ∈ (Finset.univ : Finset (Fin N × Fin M)).filter fun k => ∃ w ∈ A, labels w = k)
      (hcd : c.1 < d.1) : c.2 ≤ d.2 := by
    obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨y, hy, rfl⟩ := (Finset.mem_filter.mp hd).2
    have hxy : x ≤ y := by
      by_contra! h
      exact (not_lt_of_ge (ho hy hx h.le).1) hcd
    exact (ho hx hy hxy).2
  have hsize := hcard.trans (Nat.add_le_add_right (occupied_card _ hord) 1)
  have hQpos (w : ℝ) : 0 < Q w := by
    by_cases hw : w ∈ A
    · exact hpos _ (hAS (hin w hw).1)
    · rw [hout w hw]
      exact hpos _ hv
  have hPP : ∀ᵐ w ∂μ, 0 < w ∧ 0 < Q w := hμ.mono fun w hw => ⟨hpos w hw, hQpos w⟩
  refine ⟨Q, hQ, hin, hconstant, hout, ⟨sites, hsites, hsize⟩, ?_⟩
  exact graph_cost μ Q F hQ hF hPP A hA v ρ η hout
    (fun w hw => hC w hw (Q w) (hin w hw).1 (hin w hw).2.symm)
    (fun w hw => hD w hw (Q w) (hin w hw).1 (hin w hw).2.symm) hFi

/-- Select the last lower endpoint at or below the input, capped at the last bin. -/
noncomputable def bin (cuts : ℕ → ℝ) (n : ℕ) (x : ℝ) : Fin (n + 1) :=
  ⟨Nat.findGreatest (fun i => cuts i ≤ x) n, Nat.lt_succ_of_le (Nat.findGreatest_le n)⟩

private theorem bin_measurable (cuts : ℕ → ℝ) (n : ℕ) : Measurable (bin cuts n) := by
  have hn : Measurable (fun x : ℝ => Nat.findGreatest (fun i => cuts i ≤ x) n) := by
    apply measurable_findGreatest
    intro k hk
    exact measurableSet_Ici
  apply measurable_to_countable'
  intro i
  have he : (bin cuts n) ⁻¹' {i} =
      (fun x : ℝ => Nat.findGreatest (fun k => cuts k ≤ x) n) ⁻¹' {(i : ℕ)} := by
    ext x
    simp only [Set.mem_preimage, mem_singleton_iff]
    exact ⟨fun h => congrArg Fin.val h, fun h => by apply Fin.ext; exact h⟩
  rw [he]
  exact hn (measurableSet_singleton _)

private theorem bin_monotone (cuts : ℕ → ℝ) (n : ℕ) : Monotone (bin cuts n) := by
  intro x y hxy
  exact Nat.findGreatest_mono_left (fun i hi => hi.trans hxy) n

private theorem bin_bounds (cuts : ℕ → ℝ) (n : ℕ) {x : ℝ}
    (h0 : cuts 0 ≤ x) (hEnd : x ≤ cuts (n + 1)) :
    cuts (bin cuts n x) ≤ x ∧ x ≤ cuts ((bin cuts n x : ℕ) + 1) := by
  let k := Nat.findGreatest (fun i => cuts i ≤ x) n
  change cuts k ≤ x ∧ x ≤ cuts (k + 1)
  have hk : k ≤ n := Nat.findGreatest_le n
  refine ⟨Nat.findGreatest_spec (P := fun i => cuts i ≤ x) (Nat.zero_le n) h0, ?_⟩
  rcases eq_or_lt_of_le hk with he | hl
  · simpa only [he] using hEnd
  · by_contra! h
    have hbad : k + 1 ≤ k := Nat.le_findGreatest (Nat.succ_le_of_lt hl) h.le
    omega

/-- The endpoints of the geometric time cells. -/
def timeCuts (a q : ℝ) (i : ℕ) := a * q ^ (2 * i)
/-- The endpoints of the equally spaced readout cells. -/
def readCuts (b η : ℝ) (i : ℕ) := b + i * η

private theorem time_window_cost {q a x y : ℝ} (hq : 1 ≤ q) (ha : 0 < a) (i : ℕ)
    (hx : x ∈ Icc (timeCuts a q i) (timeCuts a q (i + 1)))
    (hy : y ∈ Icc (timeCuts a q i) (timeCuts a q (i + 1))) :
    cost x y ≤ 1 - 1 / q ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have ha' : 0 < timeCuts a q i := mul_pos ha (pow_pos hq0 _)
  have hq2 : 0 < q ^ 2 := pow_pos hq0 _
  have hstep : timeCuts a q (i + 1) = q ^ 2 * timeCuts a q i := by
    unfold timeCuts
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, pow_add]
    ring
  rcases le_total x y with hxy | hyx
  · have hx0 := ha'.trans_le hx.1
    have hy0 := hx0.trans_le hxy
    have hv : y ≤ q ^ 2 * x := hy.2.trans (hstep.le.trans
      (mul_le_mul_of_nonneg_left hx.1 hq2.le))
    rw [cost, max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
    have hratio : 1 / q ^ 2 ≤ x / y :=
      (div_le_div_iff₀ hq2 hy0).mpr (by simpa only [one_mul, mul_one, mul_comm] using hv)
    rw [sub_div, div_self hy0.ne']
    exact sub_le_sub_left hratio 1
  · have hy0 := ha'.trans_le hy.1
    have hx0 := hy0.trans_le hyx
    have hv : x ≤ q ^ 2 * y := hx.2.trans (hstep.le.trans
      (mul_le_mul_of_nonneg_left hy.1 hq2.le))
    rw [cost, max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    have hratio : 1 / q ^ 2 ≤ y / x :=
      (div_le_div_iff₀ hq2 hx0).mpr (by simpa only [one_mul, mul_one, mul_comm] using hv)
    rw [sub_div, div_self hx0.ne']
    exact sub_le_sub_left hratio 1

private theorem read_window_cost (b η x y : ℝ) (i : ℕ)
    (hx : x ∈ Icc (readCuts b η i) (readCuts b η (i + 1)))
    (hy : y ∈ Icc (readCuts b η i) (readCuts b η (i + 1))) :
    |x - y| ≤ η := by
  have hstep : readCuts b η (i + 1) = readCuts b η i + η := by
    simp [readCuts, Nat.cast_add, add_mul, add_assoc]
  rw [hstep] at hx hy
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- One graph coupling preserves the original readout and controls both distortions. -/
theorem exists_geometric_graph (μ : Measure ℝ) [IsFiniteMeasure μ]
    (S : Set ℝ) (hS : MeasurableSet S) (hμ : ∀ᵐ w ∂μ, w ∈ S)
    (hpos : ∀ w ∈ S, 0 < w) (F : ℝ → ℝ) (hF : Measurable F)
    (hFi : Integrable F μ)
    (a q b η : ℝ) (ha : 0 < a) (hq : 1 ≤ q) (n m : ℕ)
    (v : ℝ) (hv : v ∈ S) :
    let A := S ∩ Icc (timeCuts a q 0) (timeCuts a q (n + 1)) ∩
      F ⁻¹' Icc (readCuts b η 0) (readCuts b η (m + 1))
    (MonotoneOn F A ∨ AntitoneOn F A) →
    ∃ Q : ℝ → ℝ, Measurable Q ∧ (∀ w, Q w ∈ S) ∧
      (∀ w ∈ A, Q w ∈ A ∧
        bin (timeCuts a q) n (Q w) = bin (timeCuts a q) n w ∧
        bin (readCuts b η) m (F (Q w)) = bin (readCuts b η) m (F w)) ∧
      (∀ x ∈ A, ∀ y ∈ A, bin (timeCuts a q) n x = bin (timeCuts a q) n y →
        bin (readCuts b η) m (F x) = bin (readCuts b η) m (F y) → Q x = Q y) ∧
      (∀ w ∉ A, Q w = v) ∧
      (∃ sites : Finset ℝ, Set.range Q ⊆ sites ∧ sites.card ≤ n + m + 2) ∧
      Integrable F (μ.map Q) ∧
      let π := μ.map fun w => (w, Q w)
      CostTransport.IsCoupling π μ (μ.map Q) ∧
      (∫ z, cost z.1 z.2 ∂π) ≤ (1 - 1 / q ^ 2) * μ.real A + (∫ w in Aᶜ, cost w v ∂μ) ∧
      (∫ z, |F z.1 - F z.2| ∂π) ≤ η * μ.real A + ∫ w in Aᶜ, |F w - F v| ∂μ := by
  dsimp
  intro hm
  let A := S ∩ Icc (timeCuts a q 0) (timeCuts a q (n + 1)) ∩
    F ⁻¹' Icc (readCuts b η 0) (readCuts b η (m + 1))
  have hA : MeasurableSet A := (hS.inter measurableSet_Icc).inter (hF measurableSet_Icc)
  have hAS : A ⊆ S := fun _ hw => hw.1.1
  let timeBin := bin (timeCuts a q) n
  let readBin := fun w => bin (readCuts b η) m (F w)
  have hxT {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (he : timeBin x = timeBin y) :
      cost x y ≤ 1 - 1 / q ^ 2 := by
    have bx := bin_bounds (timeCuts a q) n hx.1.2.1 hx.1.2.2
    have by' := bin_bounds (timeCuts a q) n hy.1.2.1 hy.1.2.2
    change bin (timeCuts a q) n x = bin (timeCuts a q) n y at he
    rw [← he] at by'
    exact time_window_cost hq ha (timeBin x) bx by'
  have hxR {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (he : readBin x = readBin y) :
      |F x - F y| ≤ η := by
    have bx := bin_bounds (readCuts b η) m hx.2.1 hx.2.2
    have by' := bin_bounds (readCuts b η) m hy.2.1 hy.2.2
    change bin (readCuts b η) m (F x) = bin (readCuts b η) m (F y) at he
    rw [← he] at by'
    exact read_window_cost b η (F x) (F y) (readBin x) bx by'
  have hTm : Measurable timeBin := bin_measurable _ _
  have hRm : Measurable readBin := (bin_measurable _ _).comp hF
  obtain ⟨encode, hmEnc, hinj, hOrder⟩ :
      ∃ enc : Fin (m + 1) → Fin (m + 1), Measurable enc ∧ Function.Injective enc ∧
        MonotoneOn (enc ∘ readBin) A := by
    rcases hm with hm | hm
    · exact ⟨id, measurable_id, fun _ _ h => h,
        fun x hx y hy hxy => bin_monotone _ _ (hm hx hy hxy)⟩
    · refine ⟨Fin.rev, measurable_of_finite _, Fin.rev_injective, ?_⟩
      intro x hx y hy hxy
      exact Fin.rev_le_rev.mpr (bin_monotone _ _ (hm hx hy hxy))
  let labels := fun w => (timeBin w, encode (readBin w))
  have hlabels : Measurable labels := hTm.prodMk (hmEnc.comp hRm)
  have hord : MonotoneOn labels A := fun x hx y hy hxy =>
    ⟨bin_monotone _ _ hxy, hOrder hx hy hxy⟩
  obtain ⟨Q, hQ, hIn, hSame, hOut, ⟨sites, hCover, hCount⟩, hCosts⟩ :=
    exists_ordered_graph μ S A hA hAS hμ hpos F hF hFi labels hlabels hord
      v (1 - 1 / q ^ 2) η hv
      (fun _ hx _ hy h => hxT hx hy (congrArg Prod.fst h))
      (fun _ hx _ hy h => hxR hx hy (hinj (congrArg Prod.snd h)))
  have hSup (w : ℝ) : Q w ∈ S := by
    by_cases h : w ∈ A
    · exact hAS (hIn w h).1
    · rw [hOut w h]
      exact hv
  have hint : Integrable F (μ.map Q) := by
    apply Integrable.of_bound hF.aestronglyMeasurable (∑ site ∈ sites, |F site|)
    have hsite : ∀ᵐ w ∂μ.map Q, w ∈ sites :=
      (ae_map_iff hQ.aemeasurable sites.finite_toSet.measurableSet).mpr
        (ae_of_all _ fun w => hCover (mem_range_self w))
    filter_upwards [hsite] with w hw
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun site _ => abs_nonneg (F site)) hw
  refine ⟨Q, hQ, hSup, ?_, ?_, hOut, ⟨sites, hCover, by omega⟩, hint, hCosts⟩
  · intro w hw
    obtain ⟨hi, he⟩ := hIn w hw
    exact ⟨hi, congrArg Prod.fst he, hinj (congrArg Prod.snd he)⟩
  · intro x hx y hy ht hr
    exact hSame x hx y hy (Prod.ext ht (congrArg encode hr))

end CostTransport.OrderedJointQuantization
