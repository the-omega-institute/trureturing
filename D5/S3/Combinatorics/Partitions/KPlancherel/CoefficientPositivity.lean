/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/CoefficientPositivity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/CoefficientPositivity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: One-row scalar straightening and strict positivity of every source coefficient. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.ScalarCoverWidths

/-! One-row scalar straightening and strict positivity of every source coefficient. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

private theorem weightValue_lower_zero_row {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (i : Fin n) (hi : v i = 0) :
    weightValue k (v - Pi.single i 1) = 0 := by
  rw [weightValue]
  apply evalFiniteRoots_zero_of_negative_suffix (fun p hp => (Finset.mem_filter.mp hp).2.1) _ i
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  have hz : ∑ j ∈ (Finset.univ.filter fun j => i ≤ j), v j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    exact le_antisymm ((hv.1 (Finset.mem_filter.mp hj).2).trans_eq hi) (hv.2 j).1
  rw [hz, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact Pi.single_eq_of_ne (M := fun _ : Fin n => ℤ) hj 1
  · simp

private theorem boundedWeight_lower_of_drop {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z : Fin n) (hp : 0 < v z)
    (hdrop : ∀ j, z < j → v j < v z) : boundedWeight k (v - Pi.single z 1) := by
  have hvec : (v - Pi.single z 1) =
      fun i => v i - if z.val ≤ i.val ∧ i.val < z.val + 1 then 1 else 0 := by
    funext i
    by_cases hi : i = z
    · subst i
      simp
    · have hne : i.val ≠ z.val := fun h => hi (Fin.ext h)
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hi,
        ite_eq_right (show ¬ (z.val ≤ i.val ∧ i.val < z.val + 1) by omega)]
  rw [hvec]
  apply boundedWeight_sub_interval hv
  · intro i hi ht
    have hiz : i = z := Fin.ext (by omega)
    simpa [hiz] using hp
  · intro i j hi ht hj
    have hiz : i = z := Fin.ext (by omega)
    simpa [hiz] using hdrop j (Fin.lt_def.mpr (by omega))

private theorem MirrorColumns.eq_weights {n : ℕ} (v : Fin n → ℤ)
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hm : MirrorColumns (fun i => (i.val : ℤ) + k + 1 - v i) (p :: ps)) :
    ∀ q ∈ ps, v q.1 = v q.2 := by
  induction ps generalizing p with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hq, hq', _, htail⟩ := hm
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have hp := hadj p (by simp)
      have ht := hadj r (by simp)
      change (r.1.val : ℤ) + k + 1 - v r.1 = p.1.val at hq
      change (r.2.val : ℤ) + k + 1 - v r.2 = p.2.val at hq'
      omega
    · exact ih q (fun r hr => hadj r (List.mem_cons_of_mem _ hr)) htail r hr

private theorem lowered_weight_zero_bounded_or_exit {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z : Fin n) :
    let u := v - Pi.single z 1
    let cutoff (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - u i
    weightValue k u = 0 ∨ boundedWeight k u ∨
      (0 < v z ∧ ∃ (b : Fin n) (ps : List (Fin n × Fin n)) (c : Fin n),
        b.val = z.val + 1 ∧ v z = v b ∧
        ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ q ∈ (z, b) :: ps, q.2.val = q.1.val + 1) ∧
        ExitColumns cutoff c ((z, b) :: ps)) := by
  dsimp only
  by_cases hz : v z = 0
  · exact Or.inl (weightValue_lower_zero_row hv z hz)
  have hzpos : 0 < v z := lt_of_le_of_ne (hv.2 z).1 (Ne.symm hz)
  by_cases hdrop : ∀ j, z < j → v j < v z
  · exact Or.inr (Or.inl (boundedWeight_lower_of_drop hv z hzpos hdrop))
  push Not at hdrop
  obtain ⟨j, hzj, hge⟩ := hdrop
  let b : Fin n := ⟨z.val + 1, by have hj := j.isLt; rw [Fin.lt_def] at hzj; omega⟩
  have hzb : z < b := Fin.lt_def.mpr (by dsimp [b]; omega)
  have hbj : b ≤ j := Fin.le_def.mpr (by dsimp [b]; rw [Fin.lt_def] at hzj; omega)
  have heq : v z = v b := le_antisymm (hge.trans (hv.1 hbj)) (hv.1 hzb.le)
  let u : Fin n → ℤ := v - Pi.single z 1
  let cutoff (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - u i
  have hu (i : Fin n) (hi : i ≠ z) : u i = v i := by simp [u, hi]
  have hs : StrictMonoOn cutoff {i | i < z} := by
    intro a ha b hb hab
    have ha' : a < z := ha
    have hb' : b < z := hb
    have hm := hv.1 hab.le
    rw [Fin.lt_def] at hab
    dsimp [cutoff]
    rw [hu a ha'.ne, hu b hb'.ne]
    omega
  obtain ⟨ps, ho, ha, hzero | ⟨c, hc⟩⟩ :=
    cutoff_mirror_or_exit cutoff (z, b) rfl hs
  · left
    apply weightValue_zero_of_mirror_columns u (z, b) ps ho ha
    · change u z + 1 = u b
      rw [hu b hzb.ne']
      simp [u, heq]
    · simpa [hu b hzb.ne'] using (hv.2 b).2
    · exact MirrorColumns.eq_weights u (z, b) ps ha hzero
    · exact hzero
  · exact Or.inr (Or.inr ⟨hzpos, b, ps, c, rfl, heq, ho, ha, hc⟩)

private theorem ConstantRows.extend {n : ℕ} {v : Fin n → ℤ} {a : Fin n} {h : ℕ}
    (old : ConstantRows v a h) (j : Fin n) (hj : j.val = a.val + h) (he : v j = v a) :
    ConstantRows v a (h + 1) := by
  intro i hi ht
  by_cases hit : i.val < a.val + h
  · exact old i hi hit
  · have h := Fin.ext (show i.val = j.val by omega)
    exact h ▸ he

private theorem coverWeight_terminal_zero {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v)
    (z b c : Fin n) (ps : List (Fin n × Fin n)) (h : ℕ)
    (hb : b.val = z.val + 1)
    (ho : ((z, b) :: ps).Pairwise (fun p q => q.2 < p.1))
    (ha : ∀ p ∈ (z, b) :: ps, p.2.val = p.1.val + 1)
    (hx : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps))
    (hw : CoverWidth v z b c ps h) (hmax : ¬ CoverWidth v z b c ps (h + 1))
    (hsep : ∀ q ∈ (z, b) :: ps, c.val + h ≤ q.1.val)
    (d : Fin n) (hd : d.val = b.val + h) (hde : v d = v b) :
    weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h) = 0 := by
  let w := transferInterval (v - Pi.single z 1) c.val b.val h
  let C (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - v i
  let D (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - w i
  let u (i : Fin n) : ℤ := v i + if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0
  have hwpos := hw.positive
  have hcfit := hw.source_fit
  have hpoint (i : Fin n) : w i =
      u i - if z.val ≤ i.val ∧ i.val < z.val + (h + 1) then 1 else 0 :=
    congrFun (coverWeight_values v z b c hb h) i
  obtain ⟨hck, hstart⟩ := ExitColumns.source_raise hv c (z, b) ps ha hx
  have hu : boundedWeight k u := boundedWeight_add_interval hv c h hck hstart
  have hstrict (i j : Fin n) (hij : i < j) (hj : j.val ≤ z.val + h) : D i < D j := by
    have hm := hu.1 hij.le
    rw [Fin.lt_def] at hij
    dsimp [D]
    rw [hpoint i, hpoint j]
    split_ifs <;> omega
  have hgap {i j : Fin n} (hadj : j.val = i.val + 1) {target : ℤ}
      (hj : j.val ≤ z.val + h) (hli : D i < target) (hrj : target < D j)
      (r : Fin n) (hr : r.val ≤ z.val + h) : D r ≠ target := by
    by_cases hri : r ≤ i
    · rcases hri.eq_or_lt with rfl | hri
      · exact hli.ne
      · exact ((hstrict r i hri (by omega)).trans hli).ne
    · have h : j ≤ r := Fin.le_def.mpr (by rw [not_le, Fin.lt_def] at hri; omega)
      rcases h.eq_or_lt with rfl | hjr
      · exact hrj.ne'
      · exact (hrj.trans (hstrict j r hjr hr)).ne'
  have same (i : Fin n) (hleft : c.val + h ≤ i.val) (hright : i < z) :
      w i = v i := by
    rw [hpoint]
    have h1 : ¬ (c.val ≤ i.val ∧ i.val < c.val + h) := by omega
    have h2 : ¬ (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) := by
      rw [Fin.lt_def] at hright
      omega
    simp only [u, ite_eq_right h1, ite_eq_right h2, add_zero, sub_zero]
  have stop (P : Fin n × Fin n) (hPA : P.2.val = P.1.val + 1)
      (hlim : P.1.val ≤ z.val + h)
      {i j : Fin n} (hadj : j.val = i.val + 1) (hj : j.val ≤ z.val + h)
      (hli : D i < P.2.val) (hrj : (P.2.val : ℤ) < D j) :
      ∃ ts, (P :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ t ∈ P :: ts, t.2.val = t.1.val + 1) ∧ MirrorColumns D (P :: ts) :=
    ⟨[], by simp, by simpa using hPA, fun r hr =>
      hgap hadj hj hli hrj r (by rw [Fin.lt_def] at hr; omega)⟩
  have right_value (i : Fin n) (hic : c.val + h ≤ i.val) (hiz : i.val ≤ z.val) :
      w i = v i - if i = z then 1 else 0 := by
    rw [hpoint]
    have he : (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) ↔ i = z := by
      constructor
      · intro he
        exact Fin.ext (by omega)
      · intro he
        subst i
        omega
    simp only [u, ite_eq_right (show ¬ (c.val ≤ i.val ∧ i.val < c.val + h) by omega),
      add_zero, he]
  have shifted (p : Fin n × Fin n) (qs : List (Fin n × Fin n))
      (hp : p.2.val + h < n)
      (hplim : p.1.val + h ≤ z.val + h)
      (ho : (p :: qs).Pairwise (fun p q => q.2 < p.1))
      (ha : ∀ q ∈ p :: qs, q.2.val = q.1.val + 1)
      (hrows : ∀ q ∈ qs, q.2.val + h ≤ z.val ∧ ConstantRows v q.1 (h + 1))
      (hsep : ∀ q ∈ p :: qs, c.val + h ≤ q.1.val)
      (hx : ExitColumns C c (p :: qs)) :
      let P : Fin n × Fin n :=
        (⟨p.1.val + h, by have := ha p (by simp); omega⟩, ⟨p.2.val + h, hp⟩)
      (∃ ts : List (Fin n × Fin n),
        (P :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ t ∈ P :: ts, t.2.val = t.1.val + 1) ∧ MirrorColumns D (P :: ts)) ∨
      ((c.val + (h + 1) ≤ z.val ∧ ConstantRows v c (h + 1)) ∧
        ∀ q ∈ qs, q.2.val + (h + 1) ≤ z.val ∧ ConstantRows v q.1 (h + 2)) := by
    induction qs generalizing p with
    | nil =>
      dsimp only
      have hpa := ha p (by simp)
      let P : Fin n × Fin n :=
        (⟨p.1.val + h, by omega⟩, ⟨p.2.val + h, hp⟩)
      have hPA : P.2.val = P.1.val + 1 := by dsimp [P]; omega
      change (∃ ts, (P :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ t ∈ P :: ts, t.2.val = t.1.val + 1) ∧ MirrorColumns D (P :: ts)) ∨ _
      obtain ⟨hcp, hC, _⟩ := hx
      change (c.val : ℤ) + k + 1 - v c = p.2.val at hC
      let l : Fin n := ⟨c.val + h - 1, by have := z.isLt; omega⟩
      let r : Fin n := ⟨c.val + h, by have := z.isLt; omega⟩
      have hl : l.val + 1 = r.val := by dsimp [l, r]; omega
      have hvL : v l = v c := hw.source_rows l (by dsimp [l]; omega) (by dsimp [l]; omega)
      have hwL : w l = v c + 1 := by
        rw [hpoint, show u l = v l + 1 by
          simp only [u, ite_eq_left (show c.val ≤ l.val ∧ l.val < c.val + h by dsimp [l]; omega)],
          hvL, ite_eq_right (show ¬ (z.val ≤ l.val ∧ l.val < z.val + (h + 1)) by dsimp [l]; omega),
          sub_zero]
      have hDl : D l < P.2.val := by
        change (l.val : ℤ) + k + 1 - w l < ((p.2.val + h : ℕ) : ℤ)
        rw [hwL]
        have hlv : l.val = c.val + h - 1 := rfl
        omega
      have hvr := hv.1 (Fin.le_def.mpr (show c.val ≤ r.val by dsimp [r]; omega))
      have hwR := right_value r le_rfl (by dsimp [r]; omega)
      have hrv : r.val = c.val + h := rfl
      by_cases he : r = z
      · left
        apply stop P hPA hplim hl.symm (by dsimp [r]; omega) hDl
        change ((p.2.val + h : ℕ) : ℤ) < (r.val : ℤ) + k + 1 - w r
        rw [hwR, ite_eq_left he]
        omega
      · by_cases hvR : v r = v c
        · right
          refine ⟨⟨?_, hw.source_rows.extend r rfl hvR⟩, by simp⟩
          have hrz : r.val ≠ z.val := fun h => he (Fin.ext h)
          dsimp [r] at hrz
          omega
        · left
          apply stop P hPA hplim hl.symm (by dsimp [r]; omega) hDl
          change ((p.2.val + h : ℕ) : ℤ) < (r.val : ℤ) + k + 1 - w r
          rw [hwR, ite_eq_right he, sub_zero]
          omega
    | cons q qs ih =>
      dsimp only
      have hpa := ha p (by simp)
      have hqa := ha q (by simp)
      let P : Fin n × Fin n :=
        (⟨p.1.val + h, by omega⟩, ⟨p.2.val + h, hp⟩)
      have hPA : P.2.val = P.1.val + 1 := by dsimp [P]; omega
      change (∃ ts, (P :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ t ∈ P :: ts, t.2.val = t.1.val + 1) ∧ MirrorColumns D (P :: ts)) ∨ _
      obtain ⟨hqp, hoo⟩ := List.pairwise_cons.mp ho
      have hqP := hqp q (by simp)
      have hqP' := Fin.lt_def.mp hqP
      obtain ⟨hqfit, hqc⟩ := hrows q (by simp)
      obtain ⟨hqL, hqR, htail⟩ := hx
      change (q.1.val : ℤ) + k + 1 - v q.1 = p.1.val at hqL
      change (q.2.val : ℤ) + k + 1 - v q.2 = p.2.val at hqR
      have hqe : v q.1 = v q.2 := by omega
      have hzlt := z.isLt
      let Q : Fin n × Fin n :=
        (⟨q.1.val + h, by omega⟩, ⟨q.2.val + h, by omega⟩)
      have hQA : Q.2.val = Q.1.val + 1 := by dsimp [Q]; omega
      have hQL : v Q.1 = v q.1 := hqc Q.1 (by dsimp [Q]; omega) (by dsimp [Q]; omega)
      have hQR : v Q.2 ≤ v q.2 := hv.1 (Fin.le_def.mpr (by dsimp [Q]; omega))
      have hQse := hsep q (by simp)
      have hQLv : Q.1.val = q.1.val + h := rfl
      have hQRv : Q.2.val = q.2.val + h := rfl
      have hPLv : P.1.val = p.1.val + h := rfl
      have hPRv : P.2.val = p.2.val + h := rfl
      have hQD : D Q.1 = P.1.val := by
        change (Q.1.val : ℤ) + k + 1 - w Q.1 = P.1.val
        rw [same Q.1 (by omega) (Fin.lt_def.mpr (by omega)), hQL]
        omega
      have hQWD := right_value Q.2 (by dsimp [Q]; omega) (by dsimp [Q]; omega)
      have hQle : (P.2.val : ℤ) ≤ D Q.2 := by
        change (P.2.val : ℤ) ≤ (Q.2.val : ℤ) + k + 1 - w Q.2
        rw [hQWD]
        split_ifs <;> omega
      by_cases hQeq : D Q.2 = P.2.val
      · have hqext : q.2.val + (h + 1) ≤ z.val ∧ ConstantRows v q.1 (h + 2) := by
          have hne : Q.2 ≠ z := by
            intro he
            have hdq := hQeq
            change (Q.2.val : ℤ) + k + 1 - w Q.2 = P.2.val at hdq
            rw [hQWD, ite_eq_left he] at hdq
            omega
          have hvals : v Q.2 = v q.1 := by
            have hdq := hQeq
            change (Q.2.val : ℤ) + k + 1 - w Q.2 = P.2.val at hdq
            rw [hQWD, ite_eq_right hne, sub_zero] at hdq
            omega
          have hvne : Q.2.val ≠ z.val := fun he => hne (Fin.ext he)
          refine ⟨by dsimp [Q] at hvne; omega, hqc.extend Q.2 ?_ hvals⟩
          dsimp [Q]
          omega
        have hfitQ : q.2.val + h < n := by omega
        have hlimQ : q.1.val + h ≤ z.val + h := by omega
        have hnext := ih q hfitQ hlimQ hoo
          (fun r hr => ha r (List.mem_cons_of_mem _ hr))
          (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
          (fun r hr => hsep r (List.mem_cons_of_mem _ hr)) htail
        rcases hnext with ⟨ts, hot, hat, hmt⟩ | hext
        · have hQP : Q.2 < P.1 := Fin.lt_def.mpr (by dsimp [P, Q]; omega)
          have hone (i : Fin n) (hi : i < P.1) (he : D i = P.2.val) : i = Q.2 := by
            have hil := Fin.lt_def.mp hi
            have hiBound : i.val ≤ z.val + h := by omega
            have hqBound : Q.2.val ≤ z.val + h := by omega
            rcases lt_trichotomy i Q.2 with h | h | h
            · exact False.elim (((hstrict i Q.2 h hqBound).ne) (he.trans hQeq.symm))
            · exact h
            · exact False.elim (((hstrict Q.2 i h hiBound).ne) (hQeq.trans he.symm))
          refine Or.inl ⟨Q :: ts, List.pairwise_cons.mpr ⟨?_, hot⟩, ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hQP
            · have ht := (List.pairwise_cons.mp hot).1 r hr
              exact ht.trans ((Fin.lt_def.mpr (by omega) : Q.1 < Q.2).trans hQP)
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hPA
            · exact hat r hr
          · exact ⟨hQD, hQeq, hone, hmt⟩
        · exact Or.inr ⟨hext.1, fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hqext
            · exact hext.2 r hr⟩
      · have hqlt : D Q.1 < P.2.val := by rw [hQD]; omega
        exact Or.inl (stop P hPA hplim hQA (by dsimp [Q]; omega) hqlt
          (lt_of_le_of_ne hQle (Ne.symm hQeq)))
  have hfit : b.val + h < n := hd ▸ d.isLt
  obtain hm | hm := shifted (z, b) ps hfit (by simp) ho ha hw.mirror_rows hsep hx
  · let t : Fin n := ⟨z.val + h, by omega⟩
    have hta : d.val = t.val + 1 := by dsimp [t]; omega
    have htb : v t = v b := hw.bottom_rows t (by dsimp [t]; omega) (by dsimp [t]; omega)
    have hwt : w t = v t - 1 := by
      rw [hpoint]
      have hct : ¬ (c.val ≤ t.val ∧ t.val < c.val + h) := by dsimp [t]; omega
      have hzt : z.val ≤ t.val ∧ t.val < z.val + (h + 1) := by dsimp [t]; omega
      simp only [u, ite_eq_right hct, ite_eq_left hzt, add_zero]
    have hwd : w d = v d := by
      rw [hpoint]
      have hcd : ¬ (c.val ≤ d.val ∧ d.val < c.val + h) := by omega
      have hzd : ¬ (z.val ≤ d.val ∧ d.val < z.val + (h + 1)) := by omega
      simp only [u, ite_eq_right hcd, ite_eq_right hzd, add_zero, sub_zero]
    have hdef : w t + 1 = w d := by rw [hwt, hwd, htb, hde]; omega
    have hm' : ∃ ts, ((t, d) :: ts).Pairwise (fun p q => q.2 < p.1) ∧
        (∀ q ∈ (t, d) :: ts, q.2.val = q.1.val + 1) ∧ MirrorColumns D ((t, d) :: ts) := by
      have hd' : d = ⟨b.val + h, hfit⟩ := Fin.ext hd
      simpa only [hd'] using hm
    obtain ⟨ts, hot, hat, hmt⟩ := hm'
    exact weightValue_zero_of_mirror_columns w (t, d) ts hot hat hdef
      (by rw [hwd]; exact (hv.2 d).2) (MirrorColumns.eq_weights w (t, d) ts hat hmt) hmt
  · exact False.elim (hmax ⟨by omega, by omega, hw.bottom_rows.extend d hd hde, hm.2, hm.1.1, hm.1.2⟩)

/-- Scalar one-row straightening, including the zero branch of BMPS Theorem 7.12. -/
private theorem weightValue_one_row_straightening {k n : ℕ} (v : Fin n → ℤ)
    (hv : boundedWeight k v) (z : Fin n) :
    weightValue k (v - Pi.single z 1) = 0 ∨
      ∃ w : Fin n → ℤ, boundedWeight k w ∧ (∑ j, w j) = (∑ j, v j) - 1 ∧
        weightValue k (v - Pi.single z 1) = weightValue k w := by
  let u : Fin n → ℤ := v - Pi.single z 1
  have hu : (∑ j, u j) = (∑ j, v j) - 1 := by
    simp [u, Pi.sub_apply, Finset.sum_sub_distrib]
  rcases lowered_weight_zero_bounded_or_exit hv z with hz | hbounded | ⟨hp, b, ps, c, hb, heq, ho, ha, hx⟩
  · exact Or.inl hz
  · exact Or.inr ⟨u, hbounded, hu, rfl⟩
  have hx' : ExitColumns (fun i => (i.val : ℤ) + k + 1 - v i) c ((z, b) :: ps) := by
    apply ExitColumns.of_eq_before c (z, b) ps ho ha _ hx
    intro i hi
    change i < z at hi
    simp [Pi.single_eq_of_ne hi.ne]
  obtain ⟨h, hw, hmax⟩ := max_coverWidth v z b c ps ho ha hx'
  obtain ⟨hval, hsep⟩ := weightValue_eq_cover_on_exit hv z b c ps h hb heq hw.positive
    hw.bottom_fit hw.bottom_rows ho ha hw.mirror_rows hw.source_fit hw.source_rows hx'
  let w := transferInterval u c.val b.val h
  have hrow (i : Fin n) (hi : z.val ≤ i.val) (ht : i.val < z.val + (h + 1)) : v i = v b := by
    by_cases hiz : i = z
    · simpa [hiz] using heq
    · have hne : i.val ≠ z.val := fun h => hiz (Fin.ext h)
      exact hw.bottom_rows i (by omega) (by omega)
  by_cases hend : ∀ j : Fin n, b.val + h ≤ j.val → v j < v b
  · obtain ⟨hck, hc⟩ := ExitColumns.source_raise hv c (z, b) ps ha hx'
    have hbounded := coverWeight_bounded hv z b c hb h hw.source_fit hck hc
      (fun i hi ht => by rw [hrow i hi ht, ← heq]; exact hp)
      (fun i j hi ht hj => by rw [hrow i hi ht]; exact hend j (by omega))
    right
    refine ⟨w, hbounded, ?_, hval⟩
    have hfit := hw.source_fit
    have hzl := z.isLt
    rw [sum_transferInterval u c b h (by omega) hw.bottom_fit, hu]
  · push Not at hend
    obtain ⟨j, hj, hge⟩ := hend
    let d : Fin n := ⟨b.val + h, by have := j.isLt; omega⟩
    have hdb : b ≤ d := Fin.le_def.mpr (by dsimp [d]; omega)
    have hdj : d ≤ j := Fin.le_def.mpr hj
    have hdv : v d = v b := le_antisymm (hv.1 hdb) (hge.trans (hv.1 hdj))
    exact Or.inl (hval.trans (coverWeight_terminal_zero hv z b c ps h hb ho ha hx'
      hw hmax hsep d rfl hdv))

private theorem evalFiniteRoots_zero_weight {n : ℕ} (E : Finset (Fin n × Fin n))
    (hE : ∀ p ∈ E, p.1 < p.2) : evalFiniteRoots reciprocalFactorial E 0 = 1 := by
  classical
  rw [evalFiniteRoots_powerset,
    ← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset E)]
  have hrest :
      (∑ U ∈ (E.powerset.erase ∅), (-1 : ℚ) ^ U.card *
        ∏ i, reciprocalFactorial ((0 : Fin n → ℤ) i +
          (((U.filter fun p => p.1 = i).card : ℤ) - (U.filter fun p => p.2 = i).card))) = 0 := by
    apply Finset.sum_eq_zero
    intro U hU
    have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
    let T := U.image Prod.snd
    have hn : T.Nonempty := ⟨p.2, Finset.mem_image_of_mem _ hp⟩
    let j := T.max' hn
    have hj := Finset.max'_mem T hn
    obtain ⟨q, hq, hqj⟩ := Finset.mem_image.mp hj
    have hno : U.filter (fun p => p.1 = j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr, he⟩ := Finset.mem_filter.mp hr
      have hle : r.2 ≤ j := Finset.le_max' T _ (Finset.mem_image_of_mem _ hr)
      have hlt := hE r (hsub hr)
      exact (not_lt_of_ge hle) (he ▸ hlt)
    have hyes : 0 < (U.filter fun p => p.2 = j).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqj⟩⟩
    have hz : reciprocalFactorial ((0 : Fin n → ℤ) j +
        (((U.filter fun p => p.1 = j).card : ℤ) - (U.filter fun p => p.2 = j).card)) = 0 := by
      rw [hno, Finset.card_empty]
      have hneg : 0 - ((U.filter fun p => p.2 = j).card : ℤ) < 0 := by omega
      simp only [Pi.zero_apply, Nat.cast_zero, zero_add,
        Omega.RaisingOperatorDeterminant.reciprocalFactorial, ite_eq_left hneg]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz, mul_zero]
  change _ + _ = _
  rw [hrest, zero_add]
  simp [Omega.RaisingOperatorDeterminant.reciprocalFactorial]

private theorem weightValue_pos {n : ℕ} (v : Fin n → ℤ) (hv : boundedWeight k v) : 0 < weightValue k v := by
  classical
  have sum_nonnegative (w : Fin n → ℤ) (hw : boundedWeight k w) : 0 ≤ ∑ j, w j :=
    Finset.sum_nonneg fun j _ => (hw.2 j).1
  generalize hm : (∑ j, v j).toNat = m
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have hsum := sum_nonnegative v hv
    by_cases hzero : ∑ j, v j = 0
    · have hfun : v = 0 := funext fun j =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => (hv.2 a).1)).mp hzero j (Finset.mem_univ j)
      subst v
      rw [weightValue, evalFiniteRoots_zero_weight _ (fun p hp => (Finset.mem_filter.mp hp).2.1)]
      exact zero_lt_one
    have hsumpos : 0 < ∑ j, v j := lt_of_le_of_ne hsum (Ne.symm hzero)
    have smaller (w : Fin n → ℤ) (hw : boundedWeight k w)
        (hd : (∑ j, w j) = (∑ j, v j) - 1) : 0 < weightValue k w := by
      have hw' := sum_nonnegative w hw
      exact ih _ (by omega) w hw rfl
    have hs (j : Fin n) : 0 ≤ weightValue k (v - Pi.single j 1) := by
      rcases weightValue_one_row_straightening v hv j with hz | ⟨w, hw, hd, he⟩
      · rw [hz]
      · rw [he]
        exact (smaller w hw hd).le
    have hle := evalFiniteRoots_lower_nonnegative v (fun j => (hv.2 j).2) hs
    let S := Finset.univ.filter fun j => 0 < v j
    have hS : S.Nonempty := by
      by_contra h
      have hz : ∑ j, v j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : ¬ 0 < v j := fun hj => h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        exact le_antisymm (le_of_not_gt hj) (hv.2 j).1
      exact hzero hz
    let i := S.max' hS
    have hi : 0 < v i := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hlast (j : Fin n) (hij : i < j) : v j = 0 := by
      apply le_antisymm _ (hv.2 j).1
      exact le_of_not_gt fun hj => (not_lt_of_ge
        (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))) hij
    have hsmall : 0 < weightValue k (v - Pi.single i 1) := by
      apply smaller _ (boundedWeight_lower_of_drop hv i hi (fun j hj => by rw [hlast j hj]; exact hi))
      simp [Finset.sum_sub_distrib]
    have hpos : 0 < ∑ j, evalFiniteRoots reciprocalFactorial (weightRoots k v)
        (v - Pi.single j 1) := by
      exact Finset.sum_pos' (fun j _ => (hs j).trans (hle j))
        ⟨i, Finset.mem_univ _, hsmall.trans_le (hle i)⟩
    rw [← evalFiniteRoots_lower_sum] at hpos
    exact pos_of_mul_pos_right hpos (by exact_mod_cast hsumpos.le)

theorem sourceCoefficient_pos
    (m : Multiplicities k) : 0 < sourceCoefficient m := by
  rw [← weightValue_integerRows]
  apply weightValue_pos
  constructor
  · intro a b h
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · unfold integerRows
      exact_mod_cast (rows_sortedGE m).pairwise.rel_get_of_lt h
  · intro i
    unfold integerRows
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast
      (rows_mem_pos_le (List.get_mem (rows m) i)).2⟩

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
