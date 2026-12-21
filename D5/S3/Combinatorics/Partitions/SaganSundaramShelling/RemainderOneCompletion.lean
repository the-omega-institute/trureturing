/- GID: D5/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCompletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/SaganSundaramShelling/RemainderOneCompletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Remainder-one covers have common covers in the completed poset. -/
import D5.S3.Combinatorics.Partitions.SaganSundaramShelling.RemainderOneCovers

namespace Rossi.RemainderOne
open Finset D5.S3.Combinatorics.Graph.PrefixHamming
variable {n d : ℕ}

private theorem two_d_le_of_dvd {t : ℕ} (ht : d ∣ t) (h : d < t) : 2*d ≤ t := by
  obtain ⟨k, rfl⟩ := ht
  have hk : 2 ≤ k := by
    by_contra! hn
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> simp at h
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left d hk

private theorem overlap_common_cover (p : Partition d n) (hd : 0 < d)
    {i j k : ℕ} (hi : i+d ≤ p.val.separators) (hj : j+d ≤ p.val.separators)
    (hk : k+2*d ≤ p.val.separators) (hl : k ≤ i) (hm : i ≤ j) (hr : j+d ≤ k+2*d) :
    merge p i d hi (dvd_refl d) ⋖ merge p k (2*d) hk (dvd_mul_left d 2) ∧
    merge p j d hj (dvd_refl d) ⋖ merge p k (2*d) hk (dvd_mul_left d 2) := by
  constructor
  · apply covBy_of_drop hd
    · exact merge_le_merge_of_contains p hi hk (dvd_refl d) (dvd_mul_left d 2) hl (by omega)
    · change p.val.separators - 2*d + d = p.val.separators - d
      omega
  · apply covBy_of_drop hd
    · exact merge_le_merge_of_contains p hj hk (dvd_refl d) (dvd_mul_left d 2) (by omega) hr
    · change p.val.separators - 2*d + d = p.val.separators - d
      omega

private theorem overlap_below_partition {p q : Partition d n} (hd : 0 < d) {i j : ℕ}
    (hi : i+d ≤ p.val.separators) (hj : j+d ≤ p.val.separators)
    (hij : i < j) (hov : j ≤ i+d)
    (ha : merge p i d hi (dvd_refl d) ≤ q) (hb : merge p j d hj (dvd_refl d) ≤ q) :
    ∃ (k : ℕ) (hk : k+2*d ≤ p.val.separators),
      merge p i d hi (dvd_refl d) ⋖ merge p k (2*d) hk (dvd_mul_left d 2) ∧
      merge p j d hj (dvd_refl d) ⋖ merge p k (2*d) hk (dvd_mul_left d 2) ∧
      merge p k (2*d) hk (dvd_mul_left d 2) ≤ q := by
  have hpq := (le_merge p i d hi (dvd_refl d)).trans ha
  obtain ⟨f, hm, _, hf⟩ := le_iff.mp hpq
  let a : Fin (p.val.separators+1) := ⟨i, by omega⟩
  let b : Fin (p.val.separators+1) := ⟨j, by omega⟩
  let c : Fin (p.val.separators+1) := ⟨j+d, by omega⟩
  have he₁ : f a = f b := (merge_le_iff hi (dvd_refl d) hpq hf).mp ha a b
    (by change i ≤ i; omega) (by change i ≤ i+d; omega) (by change i ≤ j; omega) hov
  have he₂ : f b = f c := (merge_le_iff hj (dvd_refl d) hpq hf).mp hb b c
    le_rfl (by change j ≤ j+d; omega) (by change j ≤ j+d; omega) le_rfl
  obtain ⟨lo, up, hlo, hup, hdiv, hconst⟩ :=
    fiber_span hd hf hm (show a < c by change i < j+d; omega) (he₁.trans he₂)
  have hlo' : lo.val ≤ i := hlo
  have hup' : j+d ≤ up.val := hup
  have hsize := two_d_le_of_dvd hdiv (by omega : d < up.val - lo.val)
  let k := min i (up.val - 2*d)
  have hl : lo.val ≤ k := le_min hlo' (by omega)
  have hm : k ≤ i := min_le_left _ _
  have hr : j+d ≤ k+2*d := by
    dsimp [k]
    omega
  have hku : k+2*d ≤ up.val := by
    have h' : k ≤ up.val - 2*d := min_le_right _ _
    omega
  have hk : k+2*d ≤ p.val.separators := by have := up.isLt; omega
  have hc := overlap_common_cover p hd hi hj hk hm hij.le hr
  refine ⟨k, hk, hc.1, hc.2, (merge_le_iff hk (dvd_mul_left d 2) hpq hf).mpr ?_⟩
  intro x y hxl hxu hyl hyu
  exact (hconst x (show lo.val ≤ x.val by omega) (show x.val ≤ up.val by omega)).trans
    (hconst y (show lo.val ≤ y.val by omega) (show y.val ≤ up.val by omega)).symm

private theorem disjoint_common_cover (p : Partition d n) (hd : 0 < d) {i j : ℕ}
    (hi : i+d ≤ p.val.separators) (hj : j+d ≤ p.val.separators) (hij : i+d ≤ j) :
    ∃ w : Partition d n, merge p i d hi (dvd_refl d) ⋖ w ∧
      merge p j d hj (dvd_refl d) ⋖ w ∧
      ∀ q : Partition d n, merge p i d hi (dvd_refl d) ≤ q →
        merge p j d hj (dvd_refl d) ≤ q → w ≤ q := by
  let a := merge p i d hi (dvd_refl d)
  let b := merge p j d hj (dvd_refl d)
  have hw : j-d+d ≤ a.val.separators := by
    change j-d+d ≤ p.val.separators-d
    omega
  let w := merge a (j-d) d hw (dvd_refl d)
  have hwa : a ⋖ w := covBy_merge a hd _ hw
  have eqCuts (c : Finset (Fin n)) : c ∈ w.val.toCuts.cuts ↔
      c ∈ a.val.toCuts.cuts ∧ c ∈ b.val.toCuts.cuts := by
    have localEq (k : Fin a.val.separators) :
        a.val.cut k ∈ w.val.toCuts.cuts ↔ a.val.cut k ∈ b.val.toCuts.cuts := by
      rw [show a.val.cut k ∈ b.val.toCuts.cuts ↔
        (liftCut i d hi k).val < j ∨ j+d ≤ (liftCut i d hi k).val from by
          rw [cut_merge p hi (dvd_refl d) k, cut_retained hj (dvd_refl d)]]
      rw [cut_retained hw (dvd_refl d)]
      dsimp [liftCut]
      split <;> omega
    refine ⟨fun h => ⟨le_iff_cuts.mp hwa.le h, ?_⟩, ?_⟩
    · obtain ⟨k, _, rfl⟩ := mem_image.mp (le_iff_cuts.mp hwa.le h)
      exact (localEq k).mp h
    · rintro ⟨ha, hb⟩
      obtain ⟨k, _, rfl⟩ := mem_image.mp ha
      exact (localEq k).mpr hb
  have hwb : b ⋖ w := by
    apply covBy_of_drop hd (le_iff_cuts.mpr fun c hc => ((eqCuts c).mp hc).2)
    change p.val.separators-d-d+d = p.val.separators-d
    omega
  exact ⟨w, hwa, hwb, fun q haq hbq => le_iff_cuts.mpr
    fun c hc => (eqCuts c).mpr ⟨le_iff_cuts.mp haq hc, le_iff_cuts.mp hbq hc⟩⟩

theorem local_semimodular_partition {p a b q : Partition d n} (hd : 0 < d)
    (ha : p ⋖ a) (hb : p ⋖ b) (hne : a ≠ b) (haq : a ≤ q) (hbq : b ≤ q) :
    ∃ w, a ⋖ w ∧ b ⋖ w ∧ w ≤ q := by
  suffices ordered : ∀ {i j : ℕ} (hi : i+d ≤ p.val.separators) (hj : j+d ≤ p.val.separators),
      i < j → merge p i d hi (dvd_refl d) ≤ q → merge p j d hj (dvd_refl d) ≤ q →
      ∃ w, merge p i d hi (dvd_refl d) ⋖ w ∧ merge p j d hj (dvd_refl d) ⋖ w ∧ w ≤ q by
    obtain ⟨i, hi, rfl⟩ := (covBy_iff_merge hd).mp ha
    obtain ⟨j, hj, rfl⟩ := (covBy_iff_merge hd).mp hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact ordered hi hj h haq hbq
    · exact (hne rfl).elim
    · obtain ⟨w, h₁, h₂, h₃⟩ := ordered hj hi h hbq haq
      exact ⟨w, h₂, h₁, h₃⟩
  intro i j hi hj hij hiq hjq
  by_cases hov : j ≤ i+d
  · obtain ⟨k, hk, h⟩ := overlap_below_partition hd hi hj hij hov hiq hjq
    exact ⟨_, h⟩
  · obtain ⟨w, ha, hb, hw⟩ := disjoint_common_cover p hd hi hj (by omega)
    exact ⟨w, ha, hb, hw q hiq hjq⟩

end Rossi.RemainderOne

namespace Rossi.RemainderOne
open Finset D5.S3.Combinatorics.Graph.PrefixHamming
variable {n d : ℕ}

abbrev PaperPoset (d n : ℕ) := WithBot (Partition d n)
abbrev CompletedPoset (d n : ℕ) := WithBot (WithTop (Partition d n))

private theorem ground_pos (p : OrderedPartition n) : 0 < n := by
  obtain ⟨a, _⟩ := p.onto 0
  exact Nat.zero_lt_of_lt a.isLt

instance : IsEmpty (Partition d 0) :=
  ⟨fun p => (Nat.lt_irrefl 0) (ground_pos p.val)⟩

private def oneBlock (hn : 0 < n) : OrderedPartition n :=
  ⟨0, fun _ => 0, fun j => ⟨⟨0, hn⟩, Fin.ext (by
    have := j.isLt
    change 0 = j.val
    omega)⟩⟩

private theorem valid_oneBlock (hn : 0 < n) : Valid d (oneBlock hn) ↔ n ≡ 1 [MOD d] := by
  have he (j : Fin (0+1)) : j = 0 := Fin.ext (by
    have := j.isLt
    change j.val = 0
    omega)
  constructor
  · intro h
    have hh := h 0
    change ((univ : Finset (Fin n)).filter (fun _ => (0 : Fin 1) = 0)).card ≡ 1 [MOD d] at hh
    simpa using hh
  · intro h j
    change Fin (0+1) at j
    have hj := he j
    subst j
    simpa [block, oneBlock] using h

def genuineTop (hn : 0 < n) (h : n ≡ 1 [MOD d]) : Partition d n :=
  ⟨oneBlock hn, (valid_oneBlock hn).mpr h⟩

theorem le_genuineTop (p : Partition d n) (hn : 0 < n) (h : n ≡ 1 [MOD d]) :
    p ≤ genuineTop hn h := by
  apply le_iff_cuts.mpr
  change univ.image (oneBlock hn).cut ⊆ _
  change (univ : Finset (Fin 0)).image (oneBlock hn).cut ⊆ _
  intro c hc
  obtain ⟨i, _, _⟩ := mem_image.mp hc
  exact Fin.elim0 i

theorem isMax_iff_sep_lt {p : Partition d n} (hd : 0 < d) :
    IsMax p ↔ p.val.separators < d := by
  rw [isMax_iff_forall_not_lt]
  constructor
  · intro hm
    by_contra! hg
    have hc := covBy_merge p hd 0 (by omega)
    exact hm _ hc.lt
  · intro hp q hq
    obtain ⟨i, hi, _⟩ := exists_merge_below hd hq
    omega

theorem covBy_dummy_iff {p : Partition d n} (hd : 0 < d) :
    (p : WithTop (Partition d n)) ⋖ ⊤ ↔ p.val.separators < d :=
  WithTop.coe_covBy_top.trans (isMax_iff_sep_lt hd)

private theorem common_cover_below_dummy {p a b : Partition d n} (hd : 0 < d)
    (ha : p ⋖ a) (hb : p ⋖ b) (hne : a ≠ b) :
    ∃ w : WithTop (Partition d n), (a : WithTop (Partition d n)) ⋖ w ∧
      (b : WithTop (Partition d n)) ⋖ w := by
  suffices ordered : ∀ {i j : ℕ} (hi : i+d ≤ p.val.separators) (hj : j+d ≤ p.val.separators),
      i < j → ∃ w : WithTop (Partition d n),
        (merge p i d hi (dvd_refl d) : WithTop (Partition d n)) ⋖ w ∧
        (merge p j d hj (dvd_refl d) : WithTop (Partition d n)) ⋖ w by
    obtain ⟨i, hi, rfl⟩ := (covBy_iff_merge hd).mp ha
    obtain ⟨j, hj, rfl⟩ := (covBy_iff_merge hd).mp hb
    rcases lt_trichotomy i j with h | rfl | h
    · exact ordered hi hj h
    · exact (hne rfl).elim
    · obtain ⟨w, h₁, h₂⟩ := ordered hj hi h
      exact ⟨w, h₂, h₁⟩
  intro i j hi hj hij
  by_cases hdj : i+d ≤ j
  · obtain ⟨w, ha, hb, _⟩ := disjoint_common_cover p hd hi hj hdj
    exact ⟨w, WithTop.coe_covBy_coe.mpr ha, WithTop.coe_covBy_coe.mpr hb⟩
  by_cases hspace : 2*d ≤ p.val.separators
  · let k := min i (p.val.separators-2*d)
    have hk : k+2*d ≤ p.val.separators := by dsimp [k]; omega
    have hr : j+d ≤ k+2*d := by dsimp [k]; omega
    have hw := overlap_common_cover p hd hi hj hk (min_le_left _ _) hij.le hr
    exact ⟨_, WithTop.coe_covBy_coe.mpr hw.1, WithTop.coe_covBy_coe.mpr hw.2⟩
  · refine ⟨⊤, (covBy_dummy_iff hd).mpr ?_, (covBy_dummy_iff hd).mpr ?_⟩
    all_goals change p.val.separators - d < d; omega

theorem local_semimodular_withTop {p : Partition d n} {a b q : WithTop (Partition d n)}
    (hd : 0 < d) (ha : (p : WithTop (Partition d n)) ⋖ a) (hb : (p : WithTop (Partition d n)) ⋖ b)
    (hne : a ≠ b) (haq : a ≤ q) (hbq : b ≤ q) :
    ∃ w, a ⋖ w ∧ b ⋖ w ∧ w ≤ q := by
  cases a with
  | top => exact (ha.2 hb.lt (lt_of_le_of_ne le_top (Ne.symm hne))).elim
  | coe a =>
    cases b with
    | top => exact (hb.2 ha.lt (WithTop.coe_lt_top _)).elim
    | coe b =>
      have ha' := WithTop.coe_covBy_coe.mp ha
      have hb' := WithTop.coe_covBy_coe.mp hb
      have hne' : a ≠ b := fun h => hne (congrArg (fun x : Partition d n => (x : WithTop (Partition d n))) h)
      cases q with
      | top =>
        obtain ⟨w, ha, hb⟩ := common_cover_below_dummy hd ha' hb' hne'
        exact ⟨w, ha, hb, le_top⟩
      | coe q =>
        obtain ⟨w, ha, hb, hq⟩ := local_semimodular_partition hd ha' hb' hne'
          (WithTop.coe_le_coe.mp haq) (WithTop.coe_le_coe.mp hbq)
        exact ⟨w, WithTop.coe_covBy_coe.mpr ha, WithTop.coe_covBy_coe.mpr hb,
          WithTop.coe_le_coe.mpr hq⟩

end Rossi.RemainderOne
