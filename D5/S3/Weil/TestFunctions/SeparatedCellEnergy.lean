/- GID: D5/S3/Weil/TestFunctions/SeparatedCellEnergy
   generality: I
   mirror-B: D5/B/S3/Weil/TestFunctions/SeparatedCellEnergy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound nonlocal energy on finite separated cells independently of their number. -/

import D5.S3.Weil.TestFunctions.ExteriorDirichletEnergy
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Finite separated support cells give an extended radial Dirichlet-energy floor.
The estimate keeps both support/complement cross sectors and permits singular kernels. -/

open MeasureTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace D5.S3.Weil.TestFunctions.SeparatedCellEnergy

private theorem block_prefix_fraction (K : ℝ → ℝ≥0∞) (r h w b : ℝ)
    (hh : 0 < h) (hw : 0 ≤ w) (hwh : w ≤ h)
    (hstart : r ≤ b - h) (hK : AntitoneOn K (Ici r)) :
    ENNReal.ofReal (1 - w / h) * (∫⁻ t in Ioc (b - h) b, K t) ≤
      ∫⁻ t in Ioc (b - h) (b - w), K t := by
  let q := ENNReal.ofReal (1 - w / h)
  let p := ENNReal.ofReal (w / h)
  have hdiv0 : 0 ≤ w / h := div_nonneg hw hh.le
  have hdiv1 : w / h ≤ 1 := (div_le_one hh).2 hwh
  have hq0 : 0 ≤ 1 - w / h := sub_nonneg.2 hdiv1
  have hpq : q + p = 1 := by
    dsimp [q, p]
    rw [← ENNReal.ofReal_add hq0 hdiv0]
    norm_num
  have hratio : q * ENNReal.ofReal w = p * ENNReal.ofReal (h - w) := by
    dsimp [q, p]
    rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul hdiv0]
    congr 1
    field_simp [hh.ne']
    <;> ring
  have hbp : r ≤ b - w := by linarith
  have hLower : K (b - w) * ENNReal.ofReal (h - w) ≤
      ∫⁻ t in Ioc (b - h) (b - w), K t := by
    calc
      _ = ∫⁻ _t in Ioc (b - h) (b - w), K (b - w) := by
        rw [setLIntegral_const, Real.volume_Ioc]
        congr 2
        ring
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht =>
        hK (show r ≤ t from hstart.trans ht.1.le) hbp ht.2
  have hUpper : (∫⁻ t in Ioc (b - w) b, K t) ≤ K (b - w) * ENNReal.ofReal w := by
    calc
      _ ≤ ∫⁻ _t in Ioc (b - w) b, K (b - w) :=
        setLIntegral_mono' measurableSet_Ioc fun t ht =>
          hK hbp (show r ≤ t from hbp.trans ht.1.le) ht.1.le
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioc]
        congr 2
        ring
  have hCompare : q * (∫⁻ t in Ioc (b - w) b, K t) ≤
      p * (∫⁻ t in Ioc (b - h) (b - w), K t) := by
    calc
      _ ≤ q * (K (b - w) * ENNReal.ofReal w) := mul_le_mul_of_nonneg_left hUpper zero_le
      _ = p * (K (b - w) * ENNReal.ofReal (h - w)) := by
        calc
          _ = K (b - w) * (q * ENNReal.ofReal w) := by ring
          _ = _ := by rw [hratio]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLower zero_le
  have hsplit : (∫⁻ t in Ioc (b - h) b, K t) =
      (∫⁻ t in Ioc (b - h) (b - w), K t) + ∫⁻ t in Ioc (b - w) b, K t := by
    rw [← Ioc_union_Ioc_eq_Ioc (by linarith : b - h ≤ b - w) (by linarith : b - w ≤ b)]
    exact lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)
  change q * _ ≤ _
  rw [hsplit, mul_add]
  calc
    _ ≤ q * (∫⁻ t in Ioc (b - h) (b - w), K t) +
        p * (∫⁻ t in Ioc (b - h) (b - w), K t) := add_le_add le_rfl hCompare
    _ = (q + p) * (∫⁻ t in Ioc (b - h) (b - w), K t) := (add_mul _ _ _).symm
    _ = _ := by rw [hpq, one_mul]

private theorem finite_block_tail (K : ℝ → ℝ≥0∞) (r h w : ℝ)
    (hh : 0 < h) (hw : 0 ≤ w) (hwh : w ≤ h) (B : Finset ℝ)
    (hsep : (B : Set ℝ).Pairwise (fun b c => h ≤ |b - c|))
    (hstart : ∀ b ∈ B, r ≤ b - h) (hK : AntitoneOn K (Ici r)) :
    ENNReal.ofReal (1 - w / h) * (∫⁻ t in Ioi r, K t) ≤
      ∫⁻ t in Ioi r \ (⋃ b ∈ B, Ioc (b - w) b), K t := by
  classical
  let D : Set ℝ := ⋃ b ∈ B, Ioc (b - h) b
  let P : Set ℝ := ⋃ b ∈ B, Ioc (b - h) (b - w)
  let T : Set ℝ := ⋃ b ∈ B, Ioc (b - w) b
  let R : Set ℝ := Ioi r \ D
  let q := ENNReal.ofReal (1 - w / h)
  have hD : MeasurableSet D := B.measurableSet_biUnion fun _ _ => measurableSet_Ioc
  have hP : MeasurableSet P := B.measurableSet_biUnion fun _ _ => measurableSet_Ioc
  have hR : MeasurableSet R := measurableSet_Ioi.diff hD
  have hDsub : D ⊆ Ioi r := by
    rintro t ht
    obtain ⟨b, hb, ht⟩ := mem_iUnion₂.1 ht
    exact lt_of_le_of_lt (hstart b hb) ht.1
  have hPsub : P ⊆ D := by
    rintro t ht
    obtain ⟨b, hb, ht⟩ := mem_iUnion₂.1 ht
    exact mem_iUnion₂.2 ⟨b, hb, ht.1, by have := ht.2; linarith⟩
  have hTsub : T ⊆ D := by
    rintro t ht
    obtain ⟨b, hb, ht⟩ := mem_iUnion₂.1 ht
    exact mem_iUnion₂.2 ⟨b, hb, by have := ht.1; linarith, ht.2⟩
  have hDis : (B : Set ℝ).PairwiseDisjoint (fun b => Ioc (b - h) b) := by
    intro b hb c hc hbc
    rcases le_abs.mp (hsep hb hc hbc) with hbc | hbc
    · exact (Ioc_disjoint_Ioc_of_le (by linarith : c ≤ b - h)).symm
    · exact Ioc_disjoint_Ioc_of_le (by linarith : b ≤ c - h)
  have hPreDis : (B : Set ℝ).PairwiseDisjoint (fun b => Ioc (b - h) (b - w)) := by
    intro b hb c hc hbc
    apply (hDis hb hc hbc).mono
    · intro t ht
      exact ⟨ht.1, by have := ht.2; linarith⟩
    · intro t ht
      exact ⟨ht.1, by have := ht.2; linarith⟩
  have hPT : Disjoint P T := by
    rw [disjoint_left]
    intro t ht hz
    obtain ⟨b, hb, ht⟩ := mem_iUnion₂.1 ht
    obtain ⟨c, hc, hz⟩ := mem_iUnion₂.1 hz
    by_cases hbc : b = c
    · subst c
      have := ht.2
      have := hz.1
      linarith
    · have hd := hDis hb hc hbc
      apply (Set.disjoint_left.1 hd)
      · exact ⟨ht.1, by have := ht.2; linarith⟩
      · exact ⟨by have := hz.1; linarith, hz.2⟩
  have hDR : Disjoint D R := by
    rw [disjoint_left]
    intro t ht hz
    exact hz.2 ht
  have hPR : Disjoint P R := hDR.mono hPsub Subset.rfl
  have hcover : D ∪ R = Ioi r := by
    ext t
    simp only [mem_union, R, mem_sdiff]
    constructor
    · rintro (ht | ht)
      · exact hDsub ht
      · exact ht.1
    · intro ht
      by_cases hd : t ∈ D
      · exact Or.inl hd
      · exact Or.inr ⟨ht, hd⟩
  have hkeep : P ∪ R ⊆ Ioi r \ T := by
    intro t ht
    rcases ht with ht | ht
    · exact ⟨hDsub (hPsub ht), fun hz => Set.disjoint_left.1 hPT ht hz⟩
    · exact ⟨ht.1, fun hz => ht.2 (hTsub hz)⟩
  have hq1 : q ≤ 1 := by
    dsimp [q]
    calc
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by
        have := div_nonneg hw hh.le
        linarith)
      _ = 1 := by norm_num
  have hBlocks : q * (∫⁻ t in D, K t) ≤ ∫⁻ t in P, K t := by
    dsimp only [D, P]
    rw [lintegral_biUnion_finset hDis (fun _ _ => measurableSet_Ioc),
      lintegral_biUnion_finset hPreDis (fun _ _ => measurableSet_Ioc), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    exact block_prefix_fraction K r h w b hh hw hwh (hstart b hb) hK
  calc
    _ = q * ((∫⁻ t in D, K t) + ∫⁻ t in R, K t) := by
      rw [← lintegral_union hR hDR, hcover]
    _ = q * (∫⁻ t in D, K t) + q * (∫⁻ t in R, K t) := mul_add _ _ _
    _ ≤ (∫⁻ t in P, K t) + ∫⁻ t in R, K t :=
      add_le_add hBlocks (by simpa using mul_le_mul_of_nonneg_right hq1 (show (0 : ℝ≥0∞) ≤ ∫⁻ t in R, K t from zero_le))
    _ = ∫⁻ t in P ∪ R, K t := (lintegral_union hR hPR).symm
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono hkeep le_rfl) le_rfl

private theorem tail_split (K : ℝ → ℝ≥0∞) (a b : ℝ) (hab : a ≤ b) :
    (∫⁻ t in Ioi a, K t) =
      (∫⁻ t in Ioc a b, K t) + ∫⁻ t in Ioi b, K t := by
  rw [← Ioc_union_Ioi_eq_Ioi hab]
  exact lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same

private theorem centered_tail_nonneg (κ : ℝ≥0 → ℝ≥0∞) (hκ : Antitone κ)
    (e u : ℝ) (hu : 0 ≤ u) (hue : u ≤ e) :
    2 * (∫⁻ t in Ioi e, κ ‖t‖₊) ≤
      (∫⁻ t in Ioi (e - u), κ ‖t‖₊) + ∫⁻ t in Ioi (e + u), κ ‖t‖₊ := by
  let K : ℝ → ℝ≥0∞ := fun t => κ ‖t‖₊
  have hmove : (∫⁻ t in Ioc e (e + u), K t) =
      ∫⁻ t in Ioc (e - u) e, K (t + u) := by
    rw [← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioc]
    calc
      _ = ∫⁻ t : ℝ, (Ioc e (e + u)).indicator K (t + u) :=
        (lintegral_add_right_eq_self ((Ioc e (e + u)).indicator K) u).symm
      _ = _ := by
        apply lintegral_congr
        intro t
        have hm : t + u ∈ Ioc e (e + u) ↔ t ∈ Ioc (e - u) e := by
          simp only [mem_Ioc]
          constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
        by_cases ht : t ∈ Ioc (e - u) e
        · rw [indicator_of_mem ht, indicator_of_mem (hm.mpr ht)]
        · rw [indicator_of_notMem ht, indicator_of_notMem (fun h => ht (hm.mp h))]
  have hpieces : (∫⁻ t in Ioc e (e + u), K t) ≤
      ∫⁻ t in Ioc (e - u) e, K t := by
    rw [hmove]
    apply setLIntegral_mono' measurableSet_Ioc
    intro t ht
    apply hκ
    change ‖t‖ ≤ ‖t + u‖
    have ht0 : 0 ≤ t := by have := ht.1; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
      abs_of_nonneg (by linarith : 0 ≤ t + u)]
    linarith
  have hleft := tail_split K (e - u) e (by linarith)
  have hright := tail_split K e (e + u) (by linarith)
  change 2 * (∫⁻ t in Ioi e, K t) ≤ _
  calc
    _ = (∫⁻ t in Ioi e, K t) +
        ((∫⁻ t in Ioc e (e + u), K t) + ∫⁻ t in Ioi (e + u), K t) := by
      rw [← hright, two_mul]
    _ ≤ (∫⁻ t in Ioi e, K t) +
        ((∫⁻ t in Ioc (e - u) e, K t) + ∫⁻ t in Ioi (e + u), K t) :=
      add_le_add le_rfl (add_le_add hpieces le_rfl)
    _ = ((∫⁻ t in Ioc (e - u) e, K t) + ∫⁻ t in Ioi e, K t) +
        ∫⁻ t in Ioi (e + u), K t := by ac_rfl
    _ = _ := by rw [← hleft]

private theorem centered_tail (κ : ℝ≥0 → ℝ≥0∞) (hκ : Antitone κ)
    (e s : ℝ) (hs : |s| ≤ e) :
    2 * (∫⁻ t in Ioi e, κ ‖t‖₊) ≤
      (∫⁻ t in Ioi (e - s), κ ‖t‖₊) + ∫⁻ t in Ioi (e + s), κ ‖t‖₊ := by
  by_cases hs0 : 0 ≤ s
  · exact centered_tail_nonneg κ hκ e s hs0 ((le_abs_self s).trans hs)
  · have hsn : 0 ≤ -s := by linarith
    have hsne : -s ≤ e := (neg_le_abs s).trans hs
    have h := centered_tail_nonneg κ hκ e (-s) hsn hsne
    simpa only [sub_neg_eq_add, sub_eq_add_neg, neg_neg, add_comm] using h

private def cells (C : Finset ℝ) (e : ℝ) : Set ℝ :=
  ⋃ c ∈ C, Icc (c - e) (c + e)

private def rightExterior (κ : ℝ≥0 → ℝ≥0∞) (C : Finset ℝ) (e x : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in {t : ℝ | 0 < t ∧ x + t ∉ cells C e}, κ ‖t‖₊

private theorem measurable_cells (C : Finset ℝ) (e : ℝ) : MeasurableSet (cells C e) :=
  C.measurableSet_biUnion fun _ _ => measurableSet_Icc

private theorem mem_cells_neg (C : Finset ℝ) (e y : ℝ) :
    y ∈ cells (C.image (fun c => -c)) e ↔ -y ∈ cells C e := by
  classical
  constructor
  · intro hy
    obtain ⟨d, hd, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
    apply mem_iUnion₂.2
    exact ⟨c, hc, by have := hy.2; linarith, by have := hy.1; linarith⟩
  · intro hy
    obtain ⟨c, hc, hy⟩ := mem_iUnion₂.1 hy
    apply mem_iUnion₂.2
    exact ⟨-c, Finset.mem_image.2 ⟨c,hc,rfl⟩,
      by have := hy.2; linarith, by have := hy.1; linarith⟩

private theorem exterior_eq_right_add_reflected (κ : ℝ≥0 → ℝ≥0∞)
    (C : Finset ℝ) (e x : ℝ) :
    (∫⁻ y in (cells C e)ᶜ, ExteriorDirichletEnergy.radial κ x y) =
      rightExterior κ C e x + rightExterior κ (C.image (fun c => -c)) e (-x) := by
  classical
  let G : ℝ → ℝ≥0∞ := fun t =>
    if x + t ∉ cells C e then κ ‖t‖₊ else 0
  have hfull : (∫⁻ y in (cells C e)ᶜ, ExteriorDirichletEnergy.radial κ x y) =
      ∫⁻ t : ℝ, G t := by
    rw [← lintegral_indicator (measurable_cells C e).compl]
    calc
      _ = ∫⁻ t : ℝ, (cells C e)ᶜ.indicator
          (ExteriorDirichletEnergy.radial κ x) (x + t) :=
        (lintegral_add_left_eq_self ((cells C e)ᶜ.indicator
          (ExteriorDirichletEnergy.radial κ x)) x).symm
      _ = _ := by
        apply lintegral_congr
        intro t
        by_cases ht : x + t ∈ cells C e
        · simp [G, ht]
        · simp [G, ht, ExteriorDirichletEnergy.radial]
  have hright : (∫⁻ t in Ioi (0 : ℝ), G t) = rightExterior κ C e x := by
    let E : Set ℝ := {t : ℝ | 0<t ∧ x + t ∉ cells C e}
    have hE : MeasurableSet E := measurableSet_Ioi.inter
      ((measurable_cells C e).compl.preimage (measurable_const.add measurable_id))
    rw [← lintegral_indicator measurableSet_Ioi]
    change _ = ∫⁻ t in E, κ ‖t‖₊
    rw [← lintegral_indicator hE]
    apply lintegral_congr
    intro t
    by_cases ht0 : 0<t <;> by_cases ht : x + t ∈ cells C e <;>
      simp [G, E, ht0, ht]
  have hleft : (∫⁻ t in Iio (0 : ℝ), G t) =
      rightExterior κ (C.image (fun c => -c)) e (-x) := by
    let E : Set ℝ := {t : ℝ | 0<t ∧ -x + t ∉ cells (C.image (fun c => -c)) e}
    have hE : MeasurableSet E := measurableSet_Ioi.inter
      ((measurable_cells (C.image (fun c => -c)) e).compl.preimage
        (measurable_const.add measurable_id))
    rw [← lintegral_indicator measurableSet_Iio]
    change _ = ∫⁻ t in E, κ ‖t‖₊
    rw [← lintegral_indicator hE]
    calc
      _ = ∫⁻ t : ℝ, (Iio (0 : ℝ)).indicator G (-t) :=
        (lintegral_neg_eq_self ((Iio (0 : ℝ)).indicator G)).symm
      _ = _ := by
        apply lintegral_congr
        intro t
        have hm : -x + t ∈ cells (C.image (fun c => -c)) e ↔ x - t ∈ cells C e := by
          simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using
            mem_cells_neg C e (-x + t)
        by_cases ht0 : 0<t
        · have hnt : -t < 0 := by linarith
          by_cases ht : x - t ∈ cells C e
          · have hmem := hm.mpr ht
            have ht' : x + -t ∈ cells C e := by simpa only [sub_eq_add_neg] using ht
            simp [G, E, ht0, hnt, ht', hmem]
          · have hmem : -x + t ∉ cells (C.image (fun c => -c)) e := fun h => ht (hm.mp h)
            have ht' : x + -t ∉ cells C e := by simpa only [sub_eq_add_neg] using ht
            simp [G, E, ht0, hnt, ht', hmem]
        · have hnt : ¬ -t < 0 := by linarith
          simp [E, ht0, hnt]
  rw [hfull]
  calc
    _ = (∫⁻ t in Ioi (0 : ℝ), G t) + ∫⁻ t in Iic (0 : ℝ), G t := by
      simpa only [compl_Ioi] using (lintegral_add_compl G measurableSet_Ioi).symm
    _ = (∫⁻ t in Ioi (0 : ℝ), G t) + ∫⁻ t in Iio (0 : ℝ), G t := by
      rw [setLIntegral_congr (Iio_ae_eq_Iic (a := (0 : ℝ))).symm]
    _ = _ := by rw [hright, hleft]

private theorem right_exterior_lower (κ : ℝ≥0 → ℝ≥0∞) (hκ : Antitone κ)
    (C : Finset ℝ) (h e : ℝ) (hh : 0 < h) (he : 0 ≤ e) (heh : 2 * e ≤ h)
    (hsep : (C : Set ℝ).Pairwise (fun c d => h ≤ |c - d|))
    (c x : ℝ) (hc : c ∈ C) (hxc : x ∈ Icc (c - e) (c + e)) :
    ENNReal.ofReal (1 - 2 * e / h) * (∫⁻ t in Ioi (c + e - x), κ ‖t‖₊) ≤
      rightExterior κ C e x := by
  classical
  let r := c + e - x
  let B := (C.filter (fun d => c < d)).image (fun d => d + e - x)
  have hr : 0 ≤ r := by dsimp [r]; linarith [hxc.2]
  have hBsep : (B : Set ℝ).Pairwise (fun b d => h ≤ |b - d|) := by
    intro b hb d hd hbd
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.1 hd
    have hne : b' ≠ d' := by intro heq; apply hbd; rw [heq]
    convert hsep (Finset.mem_filter.1 hb').1 (Finset.mem_filter.1 hd').1 hne using 1 <;>
      congr 1 <;> ring
  have hBstart : ∀ b ∈ B, r ≤ b - h := by
    intro b hb
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hdC, hcd⟩ := Finset.mem_filter.1 hd
    have hdsep := hsep hc hdC (ne_of_lt hcd)
    change h ≤ |c - d| at hdsep
    rw [abs_of_neg (sub_neg.mpr hcd)] at hdsep
    dsimp [r]
    linarith
  have hK : AntitoneOn (fun t : ℝ => κ ‖t‖₊) (Ici r) := by
    intro a ha b hb hab
    apply hκ
    change ‖a‖ ≤ ‖b‖
    rw [Real.norm_of_nonneg (hr.trans ha), Real.norm_of_nonneg (hr.trans hb)]
    exact hab
  have hbound := finite_block_tail (fun t : ℝ => κ ‖t‖₊) r h (2 * e)
    hh (by linarith) heh B hBsep hBstart hK
  have hae : (⋃ b ∈ B, Ioc (b - 2 * e) b) =ᵐ[volume] ⋃ b ∈ B, Icc (b - 2 * e) b :=
    ae_eq_set_biUnion B.countable_toSet (fun _ _ => Ioc_ae_eq_Icc)
  have hdiff : Ioi r \ (⋃ b ∈ B, Ioc (b - 2 * e) b) =ᵐ[volume]
      Ioi r \ (⋃ b ∈ B, Icc (b - 2 * e) b) := ae_eq_set_sdiff .rfl hae
  rw [setLIntegral_congr hdiff] at hbound
  apply hbound.trans
  apply lintegral_mono_set
  intro t ht
  refine ⟨lt_of_le_of_lt hr ht.1, ?_⟩
  intro hmem
  obtain ⟨d, hd, hdt⟩ := mem_iUnion₂.1 hmem
  have hcd : c < d := by
    have hxt : c + e < x + t := by have htr : c + e - x < t := ht.1; linarith
    have hde : x + t ≤ d + e := hdt.2
    linarith
  have hdB : d + e - x ∈ B := Finset.mem_image.2 ⟨d, Finset.mem_filter.2 ⟨hd,hcd⟩,rfl⟩
  apply ht.2
  apply mem_iUnion₂.2
  refine ⟨d + e - x, hdB, ?_, ?_⟩ <;> linarith [hdt.1,hdt.2]


private theorem separated_potential_lower (κ : ℝ≥0 → ℝ≥0∞) (hκ : Antitone κ)
    (C : Finset ℝ) (h e : ℝ) (hh : 0 < h) (he : 0 ≤ e) (heh : 2 * e ≤ h)
    (hsep : (C : Set ℝ).Pairwise (fun c d => h ≤ |c - d|))
    (x : ℝ) (hx : x ∈ cells C e) :
    2 * ENNReal.ofReal (1 - 2 * e / h) * (∫⁻ t in Ioi e, κ ‖t‖₊) ≤
      ∫⁻ y in (cells C e)ᶜ, ExteriorDirichletEnergy.radial κ x y := by
  classical
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
  have hs : |x - c| ≤ e := abs_le.2 ⟨by linarith [hxc.1], by linarith [hxc.2]⟩
  have hleft := right_exterior_lower κ hκ C h e hh he heh hsep c x hc hxc
  have hsepN : ((C.image (fun c => -c)) : Set ℝ).Pairwise (fun c d => h ≤ |c - d|) := by
    intro a ha b hb hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    have hne : a' ≠ b' := by intro heq; apply hab; rw [heq]
    simpa only [neg_sub_neg, abs_sub_comm] using hsep ha' hb' hne
  have hcN : -c ∈ C.image (fun c => -c) := Finset.mem_image.2 ⟨c,hc,rfl⟩
  have hxcN : -x ∈ Icc (-c - e) (-c + e) := ⟨by linarith [hxc.2], by linarith [hxc.1]⟩
  have hright := right_exterior_lower κ hκ (C.image (fun c => -c)) h e hh he heh
    hsepN (-c) (-x) hcN hxcN
  have hcTail := centered_tail κ hκ e (x - c) hs
  have h1 : e - (x - c) = c + e - x := by ring
  have h2 : e + (x - c) = -c + e - (-x) := by ring
  rw [h1,h2] at hcTail
  calc
    _ = ENNReal.ofReal (1 - 2 * e / h) *
        (2 * (∫⁻ t in Ioi e, κ ‖t‖₊)) := by ring
    _ ≤ ENNReal.ofReal (1 - 2 * e / h) *
        ((∫⁻ t in Ioi (c + e - x), κ ‖t‖₊) +
          ∫⁻ t in Ioi (-c + e - (-x)), κ ‖t‖₊) := mul_le_mul_of_nonneg_left hcTail zero_le
    _ ≤ rightExterior κ C e x + rightExterior κ (C.image (fun c => -c)) e (-x) := by
      rw [mul_add]
      exact add_le_add hleft hright
    _ = _ := (exterior_eq_right_add_reflected κ C e x).symm

private theorem separated_cell_energy_lower_of_width (κ : ℝ≥0 → ℝ≥0∞) (hκ : Antitone κ)
    (C : Finset ℝ) (h e : ℝ) (hh : 0 < h) (he : 0 ≤ e) (heh : 2 * e ≤ h)
    (hsep : (C : Set ℝ).Pairwise (fun c d => h ≤ |c - d|))
    (f : ℝ → ℂ) (hf : Measurable f)
    (hsupp : ∀ x ∉ (⋃ c ∈ C, Icc (c - e) (c + e)), f x = 0) :
    4 * ENNReal.ofReal (1 - 2 * e / h) * (∫⁻ t in Ioi e, κ ‖t‖₊) *
      ExteriorDirichletEnergy.mass f ≤ ExteriorDirichletEnergy.energy κ f := by
  let S := cells C e
  have hS : MeasurableSet S := C.measurableSet_biUnion fun _ _ => measurableSet_Icc
  have hmass : (∫⁻ x in S, ENNReal.ofReal (Complex.normSq (f x))) =
      ExteriorDirichletEnergy.mass f := by
    unfold ExteriorDirichletEnergy.mass
    rw [← lintegral_indicator hS]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hsupp x hx]
  have hm : Measurable (fun x => ENNReal.ofReal (Complex.normSq (f x))) :=
    (Complex.continuous_normSq.measurable.comp hf).ennreal_ofReal
  let A := 2 * ENNReal.ofReal (1 - 2 * e / h) * (∫⁻ t in Ioi e, κ ‖t‖₊)
  calc
    _ = 2 * (∫⁻ x in S, ENNReal.ofReal (Complex.normSq (f x)) * A) := by
      rw [lintegral_mul_const A hm, hmass]
      dsimp [A]
      ring
    _ ≤ 2 * (∫⁻ x in S, ENNReal.ofReal (Complex.normSq (f x)) *
        ∫⁻ y in Sᶜ, ExteriorDirichletEnergy.radial κ x y) := by
      apply mul_le_mul_of_nonneg_left _ (show (0 : ℝ≥0∞) ≤ 2 from zero_le)
      apply setLIntegral_mono' hS
      intro x hx
      exact mul_le_mul_of_nonneg_left (separated_potential_lower κ hκ C h e hh he heh hsep x hx) zero_le
    _ ≤ _ := ExteriorDirichletEnergy.twice_exterior_le_energy
      κ hκ.measurable f hf S hS hsupp


/-- A finite family of separated cells forces a uniform radial energy floor,
independent of its cardinality and diameter. Singular kernels are admitted.
For negative halfwidth the source vanishes; for overwide cells the coefficient is zero. -/
theorem separated_cell_energy_lower (κ : ℝ≥0 → ℝ≥0∞) (hκ : Antitone κ)
    (C : Finset ℝ) (h e : ℝ) (hh : 0 < h)
    (hsep : (C : Set ℝ).Pairwise (fun c d => h ≤ |c - d|))
    (f : ℝ → ℂ) (hf : Measurable f)
    (hsupp : ∀ x ∉ (⋃ c ∈ C, Icc (c - e) (c + e)), f x = 0) :
    4 * ENNReal.ofReal (1 - 2 * e / h) * (∫⁻ t in Ioi e, κ ‖t‖₊) *
      ExteriorDirichletEnergy.mass f ≤ ExteriorDirichletEnergy.energy κ f := by
  by_cases he : 0 ≤ e
  · by_cases heh : 2 * e ≤ h
    · exact separated_cell_energy_lower_of_width κ hκ C h e hh he heh hsep f hf hsupp
    · have hratio : 1 ≤ 2 * e / h := (le_div_iff₀ hh).2 (by linarith)
      have hz : ENNReal.ofReal (1 - 2 * e / h) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hratio)
      simp only [hz, mul_zero, zero_mul]
      exact bot_le
  · have hfzero : f = fun _ => 0 := by
      funext x
      apply hsupp x
      intro hx
      obtain ⟨c, _hc, hxc⟩ := mem_iUnion₂.1 hx
      linarith [hxc.1, hxc.2]
    have hm : ExteriorDirichletEnergy.mass f = 0 := by
      simp [hfzero, ExteriorDirichletEnergy.mass]
    rw [hm, mul_zero]
    exact bot_le

#print axioms separated_cell_energy_lower

end D5.S3.Weil.TestFunctions.SeparatedCellEnergy
