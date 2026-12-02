/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/ScalarCoverWidths
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exit from a mirror path and the maximal-width transfer. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.ScalarLowering

/-! Exit from a mirror path and the maximal-width transfer. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

def ConstantRows {n : ℕ} (v : Fin n → ℤ) (a : Fin n) (h : ℕ) : Prop :=
  ∀ i : Fin n, a.val ≤ i.val → i.val < a.val + h → v i = v a

theorem ExitColumns.of_eq_before {n : ℕ} {C C' : Fin n → ℤ}
    (c : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (he : ∀ i, i < p.1 → C' i = C i)
    (hx : ExitColumns C c (p :: ps)) :
    ExitColumns C' c (p :: ps) := by
  induction ps generalizing p with
  | nil =>
    obtain ⟨hc, hc', hprev⟩ := hx
    refine ⟨hc, (he c hc).trans hc', ?_⟩
    intro i hi
    have hil : i < c := Fin.lt_def.mpr (by omega)
    simpa [he i (hil.trans hc)] using hprev i hi
  | cons q qs ih =>
    obtain ⟨hq1, hq2, htail⟩ := hx
    obtain ⟨ho, hot⟩ := List.pairwise_cons.mp ho
    have hq := ho q (by simp)
    have hqa := hadj q (by simp)
    have hqa' : q.1 < q.2 := Fin.lt_def.mpr (by omega)
    exact ⟨(he q.1 (hqa'.trans hq)).trans hq1, (he q.2 hq).trans hq2,
      ih q hot (fun r hr => hadj r (List.mem_cons_of_mem _ hr))
        (fun i hi => he i (hi.trans (hqa'.trans hq))) htail⟩

theorem weightValue_eq_cover_on_exit {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z b c : Fin n) (ps : List (Fin n × Fin n)) (h : ℕ)
    (hb : b.val = z.val + 1) (heq : v z = v b) (hpos : 0 < h)
    (hfit : b.val + h ≤ n) (hbase : ConstantRows v b h)
    (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1))
    (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1)
    (hrows : ∀ p ∈ ps, p.2.val + h ≤ z.val ∧ ConstantRows v p.1 (h + 1))
    (hsrc : c.val + h ≤ z.val) (hc : ConstantRows v c h)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps)) :
    (weightValue k (v - Pi.single z 1) =
      weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h)) ∧
      ∀ q ∈ (z, b) :: ps, c.val + h ≤ q.1.val := by
  let C (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - v i
  let u : Fin n → ℤ := v - Pi.single z 1
  let F (i : Fin n) := weightValue k (transferInterval u i.val b.val h)
  have step (p : Fin n × Fin n) (d : Fin n)
      (hpa : p.2.val = p.1.val + 1) (hpfit : p.2.val + h ≤ n)
      (hpe : v p.1 = v p.2) (hpr : ConstantRows v p.2 h)
      (hp0 : p.2 = b ∨ (p.2.val + h ≤ z.val ∧ (p.2.val : ℤ) + h < C p.2))
      (hd : d < p.1) (hcd : C d = p.2.val)
      (hd0 : d.val + h ≤ z.val) (hdr : ConstantRows v d h) : d.val + h < p.2.val ∧ F p.2 = F d := by
    have hsep : d.val + h < p.2.val := by
      rcases hp0 with he | ⟨_, hgap⟩
      · rw [he]
        omega
      by_contra hfail
      have hval : v p.1 = v d := hdr p.1 (by rw [Fin.lt_def] at hd; omega) (by omega)
      dsimp [C] at hcd hgap
      omega
    have hlower : p.2 = b ∨ p.2.val + h ≤ z.val :=
      hp0.imp_right And.left
    have hbound (hpb : p.2 ≠ b) : v p.2 < k := by
      have hgap := (hp0.resolve_left hpb).2
      dsimp [C] at hgap
      omega
    refine ⟨hsep, ?_⟩
    apply weightValue_cover_step hv z b p.1 p.2 d h hb hpa hsep hpfit hlower hpe hbound hdr hpr
    dsimp [C] at hcd
    omega
  have iter (p : Fin n × Fin n) (qs : List (Fin n × Fin n))
      (hpfit : p.2.val + h ≤ n) (hpe : v p.1 = v p.2) (hpr : ConstantRows v p.2 h)
      (hp0 : p.2 = b ∨ (p.2.val + h ≤ z.val ∧ (p.2.val : ℤ) + h < C p.2))
      (ho : (p :: qs).Pairwise (fun p q => q.2 < p.1))
      (ha : ∀ q ∈ p :: qs, q.2.val = q.1.val + 1)
      (hrows : ∀ q ∈ qs, q.2.val + h ≤ z.val ∧ ConstantRows v q.1 (h + 1))
      (hx : ExitColumns C c (p :: qs)) :
      F p.2 = F c ∧ ∀ q ∈ p :: qs, c.val + h ≤ q.1.val := by
    induction qs generalizing p with
    | nil =>
      obtain ⟨hh, hc', _⟩ := hx
      have hpa := ha p (by simp)
      obtain ⟨hs, hv⟩ := step p c hpa hpfit hpe hpr hp0 hh hc' hsrc hc
      exact ⟨hv, by simpa using (show c.val + h ≤ p.1.val by omega)⟩
    | cons q qs ih =>
      obtain ⟨hq1, hq2, htail⟩ := hx
      obtain ⟨hpq, ho'⟩ := List.pairwise_cons.mp ho
      have hqp := hpq q (by simp)
      have hqa := ha q (by simp)
      have hpa := ha p (by simp)
      obtain ⟨hqz, hqc⟩ := hrows q (by simp)
      have hqe : v q.1 = v q.2 := by
        dsimp [C] at hq1 hq2
        omega
      have hqr : ConstantRows v q.2 h := by
        intro i hi ht
        exact (hqc i (by omega) (by omega)).trans hqe
      obtain ⟨hsep, hs⟩ := step p q.2 hpa hpfit hpe hpr hp0 hqp hq2 hqz hqr
      have hgap : (q.2.val : ℤ) + h < C q.2 := by rw [hq2]; exact_mod_cast hsep
      obtain ⟨hvc, hsep'⟩ := ih q (by have := z.isLt; omega) hqe hqr
        (Or.inr ⟨hqz, hgap⟩) ho' (fun r hr => ha r (List.mem_cons_of_mem _ hr))
        (fun r hr => hrows r (List.mem_cons_of_mem _ hr)) htail
      refine ⟨hs.trans hvc, ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · have hq := hsep' q (by simp)
        omega
      · exact hsep' r hr
  obtain ⟨hh, hs⟩ := iter (z, b) ps hfit heq hbase (Or.inl rfl) ho ha hrows hx
  change weightValue k (transferInterval u b.val b.val h) =
    weightValue k (transferInterval u c.val b.val h) at hh
  exact ⟨by simpa only [transferInterval_self] using hh, hs⟩

structure CoverWidth {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n)
    (ps : List (Fin n × Fin n)) (h : ℕ) : Prop where
  positive : 0 < h
  bottom_fit : b.val + h ≤ n
  bottom_rows : ConstantRows v b h
  mirror_rows : ∀ p ∈ ps, p.2.val + h ≤ z.val ∧ ConstantRows v p.1 (h + 1)
  source_fit : c.val + h ≤ z.val
  source_rows : ConstantRows v c h

private theorem ExitColumns.lt_head {n : ℕ} {C : Fin n → ℤ} {c : Fin n}
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (ha : ∀ q ∈ ps, q.2.val = q.1.val + 1)
    (hx : ExitColumns C c (p :: ps)) : c < p.1 := by
  induction ps generalizing p with
  | nil => exact hx.1
  | cons q qs ih =>
    have hqp := (List.pairwise_cons.mp ho).1 q (by simp)
    have hqa := ha q (by simp)
    have hq : q.1 < q.2 := Fin.lt_def.mpr (by omega)
    exact (ih q (List.pairwise_cons.mp ho).2 (fun r hr => ha r (List.mem_cons_of_mem _ hr))
      hx.2.2).trans (hq.trans hqp)

private theorem ExitColumns.eq_weights {n : ℕ} (v : Fin n → ℤ) {c : Fin n}
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ha : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c (p :: ps)) :
    ∀ q ∈ ps, v q.1 = v q.2 := by
  induction ps generalizing p with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hq, hq', htail⟩ := hx
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have hp := ha p (by simp)
      have ht := ha r (by simp)
      change (r.1.val : ℤ) + k + 1 - v r.1 = p.1.val at hq
      change (r.2.val : ℤ) + k + 1 - v r.2 = p.2.val at hq'
      omega
    · exact ih q (fun r hr => ha r (List.mem_cons_of_mem _ hr)) htail r hr

theorem ExitColumns.source_raise {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v)
    (c : Fin n) (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ha : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c (p :: ps)) :
    v c < k ∧ ∀ i, i < c → v c < v i := by
  induction ps generalizing p with
  | nil =>
    obtain ⟨hc, hb, hp⟩ := hx
    have hpa := ha p (by simp)
    change (c.val : ℤ) + k + 1 - v c = p.2.val at hb
    rw [Fin.lt_def] at hc
    refine ⟨by omega, ?_⟩
    intro i hi
    have hi' := Fin.lt_def.mp hi
    let j : Fin n := ⟨c.val - 1, by have := c.isLt; omega⟩
    have hj : j.val + 1 = c.val := by dsimp [j]; omega
    have hj' := hp j hj
    change (j.val : ℤ) + k + 1 - v j < p.1.val at hj'
    have hmono := hv.1 (Fin.le_def.mpr (show i.val ≤ j.val by omega))
    omega
  | cons q qs ih =>
    exact ih q (fun r hr => ha r (List.mem_cons_of_mem _ hr)) hx.2.2

theorem max_coverWidth {n : ℕ} (v : Fin n → ℤ)
    (z b c : Fin n) (ps : List (Fin n × Fin n))
    (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1))
    (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps)) :
    ∃ h, CoverWidth v z b c ps h ∧ ¬ CoverWidth v z b c ps (h + 1) := by
  classical
  have single (a : Fin n) : ConstantRows v a 1 := by
    intro i hi hj
    have eq : i = a := Fin.ext (by omega)
    simp [eq]
  have hone : CoverWidth v z b c ps 1 := by
    refine ⟨by omega, by have := b.isLt; omega, single b, ?_, ?_, single c⟩
    · intro p hp
      have hz := (List.pairwise_cons.mp ho).1 p hp
      have hp' := ha p (List.mem_cons_of_mem _ hp)
      have hvalue := ExitColumns.eq_weights v (z, b) ps ha hx p hp
      change p.2 < z at hz
      refine ⟨by rw [Fin.lt_def] at hz; omega, ?_⟩
      intro i hi ht
      have hval : i.val = p.1.val ∨ i.val = p.2.val := by omega
      rcases hval with hi' | hi'
      · rw [Fin.ext hi']
      · rw [Fin.ext hi', hvalue]
    · have hc := ExitColumns.lt_head (z, b) ps ho
        (fun p hp => ha p (List.mem_cons_of_mem _ hp)) hx
      exact Fin.lt_def.mp hc
  let S := (Finset.range (n + 1)).filter (CoverWidth v z b c ps)
  have hS : S.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := b.isLt; omega), hone⟩⟩
  let h := S.max' hS
  have hh := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  refine ⟨h, hh, fun he => ?_⟩
  have hm : h + 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := he.bottom_fit; omega), he⟩
  have hg : h + 1 ≤ h := Finset.le_max' S _ hm
  omega

/-- Scalar lowering recurrence along the increasing boundary paths of the root ideal. -/
theorem evalFiniteRoots_lower_nonnegative {n : ℕ} (v : Fin n → ℤ)
    (hw : ∀ i, v i ≤ k) (hs : ∀ i, 0 ≤ weightValue k (v - Pi.single i 1)) (i : Fin n) :
    weightValue k (v - Pi.single i 1) ≤
      evalFiniteRoots reciprocalFactorial (weightRoots k v) (v - Pi.single i 1) := by
  classical
  induction i using WellFounded.induction (InvImage.wf (fun i : Fin n => n - i.val) Nat.lt_wfRel.wf) with
  | h i ih =>
    let b : ℤ := i.val + (k : ℤ) + 1 - v i
    by_cases hb : b < n
    · have hw' := hw i
      have hb0 : 0 ≤ b := by dsimp [b]; omega
      let d : Fin n := ⟨b.toNat, by omega⟩
      have hd : (d.val : ℤ) = b := Int.toNat_of_nonneg hb0
      obtain ⟨hp, hE⟩ := weightRoots_lower v i hw' d hd
      have hshift : v - Pi.single i 1 + (Pi.single i 1 - Pi.single d 1) =
          v - Pi.single d 1 := by abel
      have hrec : weightValue k (v - Pi.single i 1) =
          evalFiniteRoots reciprocalFactorial (weightRoots k v) (v - Pi.single i 1) -
          evalFiniteRoots reciprocalFactorial (weightRoots k v) (v - Pi.single d 1) := by
        unfold weightValue
        rw [evalFiniteRoots_erase _ hp, hE, hshift]
      have hlt : n - d.val < n - i.val := by
        have hdi := d.isLt
        dsimp [b] at hd
        omega
      have hdown := (hs d).trans (ih d hlt)
      linarith
    · have hE := weightRoots_lower_of_outside v i (not_lt.mp hb)
      rw [weightValue, hE]

/-- Forward roots can only decrease the total weight on a final interval. -/
theorem evalFiniteRoots_zero_of_negative_suffix {n : ℕ}
    {E : Finset (Fin n × Fin n)} (hE : ∀ p ∈ E, p.1 < p.2) (v : Fin n → ℤ)
    (i : Fin n) (hv : ∑ j ∈ (Finset.univ.filter fun j => i ≤ j), v j < 0) :
    evalFiniteRoots reciprocalFactorial E v = 0 := by
  classical
  rw [evalFiniteRoots_powerset]
  apply Finset.sum_eq_zero
  intro U hU
  let S := Finset.univ.filter fun j => i ≤ j
  let x : Fin n → ℤ := fun j => v j +
    (((U.filter fun p => p.1 = j).card : ℤ) - (U.filter fun p => p.2 = j).card)
  have fiber (p : Fin n × Fin n → Fin n) :
      ∑ j ∈ S, ((U.filter fun r => p r = j).card : ℤ) =
        ((U.filter fun r => i ≤ p r).card : ℤ) := by
    let U' := U.filter fun r => i ≤ p r
    have hcard := Finset.card_eq_sum_card_fiberwise (s := U') (t := S)
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    rw [← Nat.cast_sum, hcard]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    ext r
    simp only [U', Finset.mem_filter, and_assoc, and_congr_right_iff]
    intro _
    exact ⟨fun h => ⟨h ▸ (Finset.mem_filter.mp hj).2, h⟩, And.right⟩
  have hincl : (U.filter fun p => i ≤ p.1) ⊆ (U.filter fun p => i ≤ p.2) := by
    intro p hp
    obtain ⟨hp, hi⟩ := Finset.mem_filter.mp hp
    have h := hE p (Finset.mem_powerset.mp hU hp)
    exact Finset.mem_filter.mpr ⟨hp, hi.trans h.le⟩
  have hcard := Finset.card_le_card hincl
  have hs : ∑ j ∈ S, x j < 0 := by
    simp only [x, Finset.sum_add_distrib, Finset.sum_sub_distrib, fiber Prod.fst, fiber Prod.snd]
    change ∑ j ∈ S, v j < 0 at hv
    omega
  obtain ⟨j, hj, hneg⟩ : ∃ j ∈ S, x j < 0 := by
    by_contra! h
    exact hs.not_ge (Finset.sum_nonneg h)
  have hx : reciprocalFactorial (x j) = 0 := by
    simp [Omega.RaisingOperatorDeterminant.reciprocalFactorial, hneg]
  change (-1 : ℚ) ^ U.card * (∏ j, reciprocalFactorial (x j)) = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hx, mul_zero]

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
