/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/ScalarRoots
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Twin and mirror cancellation and the scalar degree recurrence. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.ProjectedKernel

/-! Twin and mirror cancellation and the scalar degree recurrence. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

private def RootTwin {n : ℕ} (E : Finset (Fin n × Fin n)) (p : Fin n × Fin n) : Prop :=
  p.1 < p.2 ∧ p ∈ E ∧
    let s := Equiv.swap p.1 p.2
    (E.erase p).map (Equiv.prodCongr s s).toEmbedding = E.erase p

private def RootMirror {n : ℕ} : Finset (Fin n × Fin n) → List (Fin n × Fin n) → Prop
  | _, [] => False
  | E, [p] => RootTwin E p
  | E, p :: q :: qs =>
      let r := (q.2, p.1)
      r ∈ E ∧ RootTwin (E.erase r) p ∧ RootMirror (E.erase r) (q :: qs)

private theorem rootTwin_of_incidence {n : ℕ} {E : Finset (Fin n × Fin n)} {a b : Fin n}
    (hab : a < b) (hp : (a, b) ∈ E) (forward : ∀ p ∈ E, p.1 < p.2)
    (incoming : ∀ i, i ≠ a → i ≠ b → ((i, a) ∈ E ↔ (i, b) ∈ E))
    (outgoing : ∀ j, j ≠ a → j ≠ b → ((a, j) ∈ E ↔ (b, j) ∈ E)) :
    RootTwin E (a, b) := by
  refine ⟨hab, hp, ?_⟩
  let s := Equiv.swap a b
  ext ⟨i, j⟩
  rw [Finset.mem_map_equiv]
  change (s.symm i, s.symm j) ∈ E.erase (a, b) ↔ (i, j) ∈ E.erase (a, b)
  have hs : s.symm = s := Equiv.symm_swap a b
  rw [hs]
  have hn := ne_of_lt hab
  have haa : (a, a) ∉ E := fun h => lt_irrefl _ (forward _ h)
  have hbb : (b, b) ∉ E := fun h => lt_irrefl _ (forward _ h)
  have hba : (b, a) ∉ E := fun h => hab.not_gt (forward _ h)
  by_cases hia : i = a
  · subst i
    by_cases hja : j = a
    · subst j
      simp [s, haa, hbb]
    by_cases hjb : j = b
    · subst j
      simp [s, hba]
    simpa [s, Equiv.swap_apply_of_ne_of_ne hja hjb, Finset.mem_erase, hn, hjb] using
      (outgoing j hja hjb).symm
  by_cases hib : i = b
  · subst i
    by_cases hja : j = a
    · subst j
      simp [s, hba]
    by_cases hjb : j = b
    · subst j
      simp [s, haa, hbb]
    simpa [s, Equiv.swap_apply_of_ne_of_ne hja hjb, Finset.mem_erase, hn, hjb] using
      outgoing j hja hjb
  by_cases hja : j = a
  · subst j
    simpa [s, Equiv.swap_apply_of_ne_of_ne hia hib, Finset.mem_erase, hia] using
      (incoming i hia hib).symm
  by_cases hjb : j = b
  · subst j
    simpa [s, Equiv.swap_apply_of_ne_of_ne hia hib, Finset.mem_erase, hia] using
      incoming i hia hib
  simp [s, Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hja hjb]

theorem RootTwin.eval_zero {R : Type*} [CommRing R] {n : ℕ} {E : Finset (Fin n × Fin n)}
    {p : Fin n × Fin n} (h : RootTwin E p) (f : ℤ → R) (v : Fin n → ℤ)
    (hv : v p.1 + 1 = v p.2) : evalFiniteRoots f E v = 0 := by
  exact evalFiniteRoots_twin_zero f E p.1 p.2 (ne_of_lt h.1) h.2.1 h.2.2 v hv

/-- The finite-product form of BMPS Mirror Lemma I. The mirror pairs are listed
from bottom to top, and the first asymmetric root links two consecutive pairs. -/
private theorem RootMirror.eval_shifted_zero {R : Type*} [CommRing R] {n : ℕ} (f : ℤ → R)
    (path : List (Fin n × Fin n)) (E : Finset (Fin n × Fin n))
    (hm : RootMirror E path)
    (ho : path.Pairwise (fun p q => q.2 < p.1))
    (hf : ∀ p ∈ path, p.1 < p.2)
    (v : Fin n → ℤ) (z : Fin n × Fin n) (hz : z ∈ path)
    (hv : ∀ p ∈ path, v p.1 + (if p = z then 1 else 0) = v p.2) :
    evalFiniteRoots f E v = 0 := by
  induction path generalizing E v z with
  | nil => cases hz
  | cons p tail ih =>
    cases tail with
    | nil =>
      have hpz : p = z := (List.mem_singleton.mp hz).symm
      exact RootTwin.eval_zero hm f v (by simpa [hpz] using hv p (by simp))
    | cons q qs =>
      let r := (q.2, p.1)
      change r ∈ E ∧ RootTwin (E.erase r) p ∧ RootMirror (E.erase r) (q :: qs) at hm
      obtain ⟨hr, hp, hm⟩ := hm
      obtain ⟨ho, htail⟩ := List.pairwise_cons.mp ho
      have hqp := ho q (by simp)
      have hq := hf q (by simp)
      have hf' : ∀ a ∈ q :: qs, a.1 < a.2 := fun a ha => hf a (List.mem_cons_of_mem _ ha)
      have hpv := hv p (by simp)
      rw [evalFiniteRoots_erase f hr]
      let w := v + (Pi.single q.2 1 - Pi.single p.1 1)
      change evalFiniteRoots f (E.erase r) v - evalFiniteRoots f (E.erase r) w = 0
      by_cases hpz : p = z
      · have hzv := hp.eval_zero f v (by simpa [hpz] using hpv)
        have hw : ∀ a ∈ q :: qs, w a.1 + (if a = q then 1 else 0) = w a.2 := by
          intro a ha
          have haorder := ho a ha
          have halt := hf' a ha
          have hane : a ≠ p := fun h => by rw [h] at haorder; exact (not_lt_of_ge hp.1.le) haorder
          have hvan : v a.1 = v a.2 := by
            simpa [hpz.symm, hane] using hv a (List.mem_cons_of_mem _ ha)
          rcases List.mem_cons.mp ha with rfl | ha
          · simp [w, Pi.single_eq_of_ne (ne_of_lt hq), Pi.single_eq_of_ne (ne_of_lt hqp),
              Pi.single_eq_of_ne (ne_of_lt (hq.trans hqp)), hvan]
          · have hqa := (List.pairwise_cons.mp htail).1 a ha
            have haneq : a ≠ q := fun h => by rw [h] at hqa; exact (not_lt_of_ge hq.le) hqa
            simp [w, haneq, Pi.single_eq_of_ne (ne_of_lt (hqa.trans hq)),
              Pi.single_eq_of_ne (ne_of_lt (halt.trans (hqa.trans hq))),
              Pi.single_eq_of_ne (ne_of_lt haorder),
              Pi.single_eq_of_ne (ne_of_lt (halt.trans haorder)), hvan]
        rw [hzv, ih (E.erase r) hm htail hf' w q (by simp) hw, sub_self]
      · have hz' : z ∈ q :: qs := (List.mem_cons.mp hz).resolve_left (Ne.symm hpz)
        have hzv := ih (E.erase r) hm htail hf' v z hz'
          (fun a ha => hv a (List.mem_cons_of_mem _ ha))
        have hwp : w p.1 + 1 = w p.2 := by
          have he : v p.1 = v p.2 := by simpa [hpz] using hpv
          simp [w, Pi.single_eq_of_ne (ne_of_gt hqp),
            Pi.single_eq_of_ne (ne_of_gt (hqp.trans hp.1)),
            Pi.single_eq_of_ne (ne_of_gt hp.1), he]
        rw [hzv, hp.eval_zero f w hwp, sub_self]

def boundedWeight {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : Prop :=
  Antitone v ∧ ∀ i, 0 ≤ v i ∧ v i ≤ k

def weightRoots {n : ℕ} (k : ℕ) (v : Fin n → ℤ) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ (p.2.val : ℤ) + v p.1 ≤ p.1.val + k

noncomputable def weightValue {n : ℕ} (k : ℕ) (v : Fin n → ℤ) : ℚ :=
  evalFiniteRoots reciprocalFactorial (weightRoots k v) v

def weightBoundary {n : ℕ} (k : ℕ) (v : Fin n → ℤ) (a b : Fin n) :
    Finset (Fin n × Fin n) :=
  (weightRoots k v).filter fun p =>
    p.2 = a ∧ (b.val : ℤ) + v p.1 = p.1.val + (k : ℤ) + 1

theorem weightRoots_twin_sdiff {n : ℕ} (v : Fin n → ℤ) {a b : Fin n}
    (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k) :
    RootTwin (weightRoots k v \ weightBoundary k v a b) (a, b) := by
  have hn : a < b := Fin.lt_def.mpr (by omega)
  have mem (i j : Fin n) : (i, j) ∈ weightRoots k v \ weightBoundary k v a b ↔
      i.val < j.val ∧ (j.val : ℤ) + v i ≤ i.val + k ∧
        (j ≠ a ∨ (b.val : ℤ) + v i ≠ i.val + (k : ℤ) + 1) := by
    simp only [weightBoundary, Finset.mem_sdiff, Finset.mem_filter, weightRoots,
      Finset.mem_univ, true_and, Fin.lt_def]
    tauto
  apply rootTwin_of_incidence hn
  · rw [mem]
    exact ⟨by omega, by omega, Or.inl hn.ne'⟩
  · intro p hp
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
  · intro i hia hib
    rw [mem, mem]
    have hia' : i.val ≠ a.val := fun h => hia (Fin.ext h)
    have hib' : i.val ≠ b.val := fun h => hib (Fin.ext h)
    simp [hn.ne']
    omega
  · intro j hja hjb
    rw [mem, mem]
    have hja' : j.val ≠ a.val := fun h => hja (Fin.ext h)
    have hjb' : j.val ≠ b.val := fun h => hjb (Fin.ext h)
    simp [hja]
    omega

theorem weightValue_transfer_to_boundary {n : ℕ} (v : Fin n → ℤ)
    {a b c : Fin n} (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k)
    (hS : weightBoundary k v a b = {(c, a)}) :
    evalFiniteRoots reciprocalFactorial (weightRoots k v) v =
      evalFiniteRoots reciprocalFactorial ((weightRoots k v).erase (c, a))
        (v + (Pi.single c 1 - Pi.single b 1)) := by
  have hc : (c, a) ∈ weightBoundary k v a b := by simp [hS]
  have hroot := (Finset.mem_filter.mp hc).1
  have hca : c < a := (Finset.mem_filter.mp hroot).2.1
  have hab' : a < b := Fin.lt_def.mpr (by omega)
  have h := weightRoots_twin_sdiff v hab hv hb
  rw [hS, Finset.sdiff_singleton_eq_erase] at h
  rw [evalFiniteRoots_erase _ hroot, h.eval_zero reciprocalFactorial v hv, zero_sub]
  let w := v + (Pi.single c 1 - Pi.single a 1)
  rw [← evalFiniteRoots_twin reciprocalFactorial _ a b (ne_of_lt hab') h.2.1 h.2.2 w]
  congr 1
  funext i
  by_cases hia : i = a
  · subst i
    simp [w, ne_of_gt hca, ne_of_lt hab', ne_of_gt (hca.trans hab'), ← hv]
  by_cases hib : i = b
  · subst i
    simp [w, ne_of_gt hca, ne_of_gt hab', ne_of_gt (hca.trans hab')]
    omega
  simp [w, Equiv.swap_apply_of_ne_of_ne hia hib, hia, hib]

private def cutoffRoots {n : ℕ} (cutoff : Fin n → ℤ) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ (p.2.val : ℤ) < cutoff p.1

private theorem mem_cutoffRoots {n : ℕ} (cutoff : Fin n → ℤ) (a b : Fin n) :
    (a, b) ∈ cutoffRoots cutoff ↔ a < b ∧ (b.val : ℤ) < cutoff a := by
  simp [cutoffRoots]

private theorem weightRoots_eq_cutoffRoots {n : ℕ} (v : Fin n → ℤ) :
    weightRoots k v = cutoffRoots (fun i => (i.val : ℤ) + k + 1 - v i) := by
  ext ⟨i, j⟩
  rw [mem_cutoffRoots]
  simp only [weightRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem cutoffRoots_erase_boundary {n : ℕ} (cutoff : Fin n → ℤ) (a b : Fin n)
    (hb : cutoff a = (b.val : ℤ) + 1) :
    cutoffRoots (Function.update cutoff a (b.val : ℤ)) =
      (cutoffRoots cutoff).erase (a, b) := by
  ext ⟨i, j⟩
  rw [Finset.mem_erase, mem_cutoffRoots, mem_cutoffRoots]
  by_cases hi : i = a
  · subst i
    by_cases hj : j = b
    · subst j
      simp
    · have hj' : j.val ≠ b.val := fun h => hj (Fin.ext h)
      simp [hj]
      omega
  · simp [hi]

private theorem cutoffRoots_twin {n : ℕ} (cutoff : Fin n → ℤ) (p : Fin n × Fin n)
    (hadj : p.2.val = p.1.val + 1) (heq : cutoff p.1 = cutoff p.2)
    (hroom : (p.2.val : ℤ) < cutoff p.1)
    (hceiling : ∀ i, i < p.1 → cutoff i ≠ p.2.val) :
    RootTwin (cutoffRoots cutoff) p := by
  obtain ⟨a, b⟩ := p
  have hab : a < b := Fin.lt_def.mpr (by change b.val = a.val + 1 at hadj; omega)
  apply rootTwin_of_incidence hab ((mem_cutoffRoots _ _ _).mpr ⟨hab, hroom⟩)
  · exact fun p hp => (Finset.mem_filter.mp hp).2.1
  · intro i hia hib
    rw [mem_cutoffRoots, mem_cutoffRoots]
    have hia' : i.val ≠ a.val := fun h => hia (Fin.ext h)
    have hib' : i.val ≠ b.val := fun h => hib (Fin.ext h)
    by_cases hi : i < a
    · have hne := hceiling i hi
      change cutoff i ≠ (b.val : ℤ) at hne
      change b.val = a.val + 1 at hadj
      simp only [Fin.lt_def] at *
      omega
    · change b.val = a.val + 1 at hadj
      simp only [Fin.lt_def] at *
      omega
  · intro j hja hjb
    rw [mem_cutoffRoots, mem_cutoffRoots]
    have hja' : j.val ≠ a.val := fun h => hja (Fin.ext h)
    have hjb' : j.val ≠ b.val := fun h => hjb (Fin.ext h)
    change b.val = a.val + 1 at hadj
    change cutoff a = cutoff b at heq
    simp only [Fin.lt_def] at *
    omega

def MirrorColumns {n : ℕ} (cutoff : Fin n → ℤ) : List (Fin n × Fin n) → Prop
  | [] => False
  | [p] => ∀ i, i < p.1 → cutoff i ≠ p.2.val
  | p :: q :: qs => cutoff q.1 = p.1.val ∧ cutoff q.2 = p.2.val ∧
      (∀ i, i < p.1 → cutoff i = p.2.val → i = q.2) ∧ MirrorColumns cutoff (q :: qs)

private theorem MirrorColumns.of_eq_before {n : ℕ} {cutoff cutoff' : Fin n → ℤ}
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (hpairs : ∀ q ∈ ps, q.1 < q.2)
    (he : ∀ i, i < p.1 → cutoff' i = cutoff i)
    (hm : MirrorColumns cutoff (p :: ps)) : MirrorColumns cutoff' (p :: ps) := by
  induction ps generalizing p with
  | nil =>
    change ∀ i, i < p.1 → cutoff' i ≠ p.2.val
    exact fun i hi => he i hi ▸ hm i hi
  | cons q qs ih =>
    obtain ⟨hq1, hq2, huniq, htail⟩ := hm
    obtain ⟨ho, ho'⟩ := List.pairwise_cons.mp ho
    have hq := ho q (by simp)
    have hq' := hpairs q (by simp)
    refine ⟨(he q.1 (hq'.trans hq)).trans hq1, (he q.2 hq).trans hq2, ?_, ?_⟩
    · exact fun i hi hv => huniq i hi ((he i hi).symm.trans hv)
    · exact ih q ho' (fun i hi => hpairs i (List.mem_cons_of_mem _ hi))
        (fun i hi => he i (hi.trans (hq'.trans hq))) htail

/-- Convert a chain of adjacent boundary columns into the root sets used for mirror cancellation. -/
private theorem rootMirror_of_cutoff {n : ℕ} (cutoff : Fin n → ℤ) (p : Fin n × Fin n)
    (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hwall : cutoff p.1 = cutoff p.2)
    (hroom : (p.2.val : ℤ) < cutoff p.1)
    (hm : MirrorColumns cutoff (p :: ps)) :
    RootMirror (cutoffRoots cutoff) (p :: ps) := by
  induction ps generalizing p cutoff with
  | nil => exact cutoffRoots_twin cutoff p (hadj p (by simp)) hwall hroom hm
  | cons q qs ih =>
    obtain ⟨hq1, hq2, huniq, htail⟩ := hm
    obtain ⟨ho, ho'⟩ := List.pairwise_cons.mp ho
    have hqp := ho q (by simp)
    have hqa := hadj q (by simp)
    have hq : q.1 < q.2 := Fin.lt_def.mpr (by omega)
    have hpa := hadj p (by simp)
    let next := Function.update cutoff q.2 (p.1.val : ℤ)
    have he : ∀ i, i ≠ q.2 → next i = cutoff i := fun i hi =>
      Function.update_of_ne hi _ _
    have hp1 := he p.1 hqp.ne'
    have hp2 := he p.2 (hqp.trans (Fin.lt_def.mpr (by omega))).ne'
    have hedge : (q.2, p.1) ∈ cutoffRoots cutoff :=
      (mem_cutoffRoots _ _ _).mpr ⟨hqp, by omega⟩
    have hE : cutoffRoots next = (cutoffRoots cutoff).erase (q.2, p.1) :=
      cutoffRoots_erase_boundary cutoff q.2 p.1 (by omega)
    have hceiling (i : Fin n) (hi : i < p.1) : next i ≠ p.2.val := by
      by_cases h : i = q.2
      · subst i
        simp [next]
        omega
      · rw [he i h]
        exact fun hc => h (huniq i hi hc)
    have hmirror := cutoffRoots_twin next p hpa
      (hp1.trans (hwall.trans hp2.symm)) (hp1.symm ▸ hroom) hceiling
    have hnext : next q.2 = p.1.val := Function.update_self _ _ _
    have hqnext := he q.1 hq.ne
    have ho'' : ∀ r ∈ q :: qs, r.2.val = r.1.val + 1 := fun r hr =>
      hadj r (List.mem_cons_of_mem _ hr)
    have htail' : MirrorColumns next (q :: qs) :=
      MirrorColumns.of_eq_before q qs ho'
        (fun r hr => Fin.lt_def.mpr (by have := ho'' r (List.mem_cons_of_mem _ hr); omega))
        (fun i hi => he i (hi.trans hq).ne) htail
    have hrec := ih next q ho' ho'' (hqnext.trans (hq1.trans hnext.symm))
      (by rw [hqnext, hq1]; exact_mod_cast hqp) htail'
    change (q.2, p.1) ∈ cutoffRoots cutoff ∧
      RootTwin ((cutoffRoots cutoff).erase (q.2, p.1)) p ∧
      RootMirror ((cutoffRoots cutoff).erase (q.2, p.1)) (q :: qs)
    exact ⟨hedge, hE ▸ hmirror, hE ▸ hrec⟩

theorem weightValue_zero_of_mirror_columns {n : ℕ} (v : Fin n → ℤ)
    (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (ho : (p :: ps).Pairwise (fun p q => q.2 < p.1))
    (hadj : ∀ q ∈ p :: ps, q.2.val = q.1.val + 1)
    (hdefect : v p.1 + 1 = v p.2) (hbound : v p.2 ≤ k)
    (hequal : ∀ q ∈ ps, v q.1 = v q.2)
    (hm : MirrorColumns (fun i => (i.val : ℤ) + k + 1 - v i) (p :: ps)) :
    weightValue k v = 0 := by
  let cutoff (i : Fin n) : ℤ := (i.val : ℤ) + k + 1 - v i
  have hp := hadj p (by simp)
  have ht := rootMirror_of_cutoff cutoff p ps ho hadj (by dsimp [cutoff]; omega)
    (by dsimp [cutoff]; omega) hm
  rw [weightValue, weightRoots_eq_cutoffRoots]
  apply ht.eval_shifted_zero reciprocalFactorial (p :: ps) (cutoffRoots cutoff) ho
    (fun q hq => Fin.lt_def.mpr (by have := hadj q hq; omega)) v p (by simp)
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · simpa using hdefect
  · have hpq := List.pairwise_cons.mp ho |>.1 q hq
    have hqa := hadj q (List.mem_cons_of_mem _ hq)
    have hne : q ≠ p := by intro h; subst q; rw [Fin.lt_def] at hpq; omega
    simpa [hne] using hequal q hq

def ExitColumns {n : ℕ} (cutoff : Fin n → ℤ) (r : Fin n) :
    List (Fin n × Fin n) → Prop
  | [] => False
  | [p] => r < p.1 ∧ cutoff r = p.2.val ∧
      ∀ i, i.val + 1 = r.val → cutoff i < p.1.val
  | p :: q :: qs => cutoff q.1 = p.1.val ∧ cutoff q.2 = p.2.val ∧
      ExitColumns cutoff r (q :: qs)

theorem cutoff_mirror_or_exit {n : ℕ} (cutoff : Fin n → ℤ)
    (p : Fin n × Fin n) (hadj : p.2.val = p.1.val + 1)
    (hstrict : StrictMonoOn cutoff {i | i < p.1}) :
    ∃ ps : List (Fin n × Fin n),
      (p :: ps).Pairwise (fun p q => q.2 < p.1) ∧
      (∀ q ∈ p :: ps, q.2.val = q.1.val + 1) ∧
      (MirrorColumns cutoff (p :: ps) ∨ ∃ r, ExitColumns cutoff r (p :: ps)) := by
  classical
  generalize hm : p.1.val = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    by_cases hex : ∃ r : Fin n, r < p.1 ∧ cutoff r = p.2.val
    · obtain ⟨r, hr, hc⟩ := hex
      have exit (h : ∀ i : Fin n, i.val + 1 = r.val → cutoff i < p.1.val) :
          ∃ ps : List (Fin n × Fin n),
            (p :: ps).Pairwise (fun p q => q.2 < p.1) ∧
            (∀ q ∈ p :: ps, q.2.val = q.1.val + 1) ∧
            (MirrorColumns cutoff (p :: ps) ∨ ∃ r, ExitColumns cutoff r (p :: ps)) :=
        ⟨[], by simp, by simpa using hadj, Or.inr ⟨r, hr, hc, h⟩⟩
      by_cases hzero : r.val = 0
      · exact exit (fun i hi => by omega)
      let l : Fin n := ⟨r.val - 1, by have := r.isLt; omega⟩
      have hlr : l < r := Fin.lt_def.mpr (by dsimp [l]; omega)
      have hl : l < p.1 := hlr.trans hr
      have hlt := hstrict hl hr hlr
      by_cases hmirror : cutoff l = p.1.val
      · let q := (l, r)
        have hmq : l.val < m := by rw [← hm]; exact Fin.lt_def.mp hl
        have hqa : q.2.val = q.1.val + 1 := by dsimp [q, l]; omega
        obtain ⟨qs, ho, ha, hx⟩ := ih l.val hmq q hqa
          (hstrict.mono (fun i hi => hi.trans hl)) rfl
        have hone (i : Fin n) (hi : i < p.1) (hci : cutoff i = p.2.val) : i = r :=
          hstrict.injOn hi hr (hci.trans hc.symm)
        refine ⟨q :: qs, List.pairwise_cons.mpr ⟨?_, ho⟩, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hr
          · exact ((List.pairwise_cons.mp ho).1 t ht).trans hl
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hadj
          · exact ha t ht
        · rcases hx with hz | ⟨x, hx⟩
          · exact Or.inl ⟨hmirror, hc, hone, hz⟩
          · exact Or.inr ⟨x, hmirror, hc, hx⟩
      · apply exit
        intro i hi
        have hil : i = l := Fin.ext (by dsimp [l]; omega)
        subst i
        omega
    · refine ⟨[], by simp, by simpa using hadj, Or.inl ?_⟩
      exact fun i hi hv => hex ⟨i, hi, hv⟩

theorem evalFiniteRoots_powerset {R : Type*} [CommRing R] {n : ℕ}
    (f : ℤ → R) (E : Finset (Fin n × Fin n)) (v : Fin n → ℤ) :
    evalFiniteRoots f E v = ∑ U ∈ E.powerset, (-1 : R) ^ U.card *
      ∏ i, f (v i + (((U.filter fun p => p.1 = i).card : ℤ) - (U.filter fun p => p.2 = i).card)) := by
  let g : (Fin n → ℤ) → R := fun e => ∏ i, f (v i + e i)
  calc
    evalFiniteRoots f E v =
        Omega.RaisingOperatorDeterminant.exteriorEval g (finiteRootProduct E) := rfl
    _ = ∑ U ∈ E.powerset, (-1 : R) ^ U.card *
          g (fun i => ((U.filter fun p => p.1 = i).card : ℤ) -
            ((U.filter fun p => p.2 = i).card : ℤ)) :=
      Omega.RaisingOperatorDeterminant.eval_rootProduct g E
    _ = _ := by simp only [g]

theorem weightValue_integerRows (m : Multiplicities k) :
    weightValue k (integerRows (rows m)) = sourceCoefficient m := by
  have hroots : weightRoots k (integerRows (rows m)) = raisingPairs k (rows m) := by
    ext ⟨a, b⟩
    simp only [weightRoots, raisingPairs, integerRows, Finset.mem_filter,
      Finset.mem_univ, true_and, ← Nat.cast_add, Nat.cast_le]
  rw [weightValue, hroots]
  rw [evalFiniteRoots_powerset]
  refine Finset.sum_congr rfl fun U _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [add_sub_assoc]
  rfl

private theorem reciprocalFactorial_mul_index (a : ℤ) :
    (a : ℚ) * reciprocalFactorial a = reciprocalFactorial (a - 1) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · have h' : a - 1 < 0 := by omega
    simp [Omega.RaisingOperatorDeterminant.reciprocalFactorial, h, h']
  · norm_num [Omega.RaisingOperatorDeterminant.reciprocalFactorial]
  · have ha : 0 ≤ a := h.le
    have ha' : 0 ≤ a - 1 := by omega
    have hn : (a - 1).toNat + 1 = a.toNat := by omega
    have hc : (a.toNat : ℚ) = (a : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg ha
    have hfac : a.toNat.factorial = a.toNat * (a - 1).toNat.factorial := by
      conv_lhs => rw [← hn, Nat.factorial_succ, hn]
    simp only [Omega.RaisingOperatorDeterminant.reciprocalFactorial, ite_eq_right (not_lt.mpr ha),
      ite_eq_right (not_lt.mpr ha')]
    rw [hfac, Nat.cast_mul, hc]
    have hq : (a : ℚ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

private theorem reciprocalFactorial_prod_lower_sum {n : ℕ} (w : Fin n → ℤ) :
    ((∑ i, w i : ℤ) : ℚ) * (∏ i, reciprocalFactorial (w i)) =
      ∑ j : Fin n, ∏ i : Fin n,
        reciprocalFactorial (w i - (Pi.single j (1 : ℤ) : Fin n → ℤ) i) := by
  classical
  rw [Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  let t := Finset.univ.erase j
  let u : Fin n → ℤ := w - Pi.single j 1
  have hw : (∏ i, reciprocalFactorial (w i)) =
      reciprocalFactorial (w j) * ∏ i ∈ t, reciprocalFactorial (w i) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hu : (∏ i, reciprocalFactorial (u i)) =
      reciprocalFactorial (u j) * ∏ i ∈ t, reciprocalFactorial (u i) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  change _ = ∏ i, reciprocalFactorial (u i)
  rw [hw, hu, ← mul_assoc, reciprocalFactorial_mul_index]
  congr 1
  · simp [u]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hne := (Finset.mem_erase.mp hi).1
    simp [u, Pi.single_eq_of_ne hne]

theorem evalFiniteRoots_lower_sum {n : ℕ} (E : Finset (Fin n × Fin n))
    (v : Fin n → ℤ) :
    ((∑ i, v i : ℤ) : ℚ) * evalFiniteRoots reciprocalFactorial E v =
      ∑ i, evalFiniteRoots reciprocalFactorial E (v - Pi.single i 1) := by
  classical
  let x (U : Finset (Fin n × Fin n)) (i : Fin n) : ℤ :=
    ((U.filter fun p => p.1 = i).card : ℤ) - (U.filter fun p => p.2 = i).card
  let value (U : Finset (Fin n × Fin n)) (w : Fin n → ℤ) : ℚ :=
    (-1 : ℚ) ^ U.card * ∏ i, reciprocalFactorial (w i)
  have hexpand (w : Fin n → ℤ) :
      evalFiniteRoots reciprocalFactorial E w = ∑ U ∈ E.powerset, value U (w + x U) :=
    evalFiniteRoots_powerset reciprocalFactorial E w
  have hcard (U : Finset (Fin n × Fin n)) (p : Fin n × Fin n → Fin n) :
      ∑ i, ((U.filter fun r => p r = i).card : ℤ) = U.card := by
    rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (p r))]
  have hsum (U : Finset (Fin n × Fin n)) : ∑ i, (v + x U) i = ∑ i, v i := by
    simp only [x, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hcard U Prod.fst, hcard U Prod.snd, sub_self, add_zero]
  have hpoint (U : Finset (Fin n × Fin n)) :
      ((∑ i, v i : ℤ) : ℚ) * value U (v + x U) =
        ∑ j : Fin n, value U (v - Pi.single j 1 + x U) := by
    unfold value
    rw [← Finset.mul_sum, mul_left_comm, ← hsum U]
    apply congrArg ((-1 : ℚ) ^ U.card * ·)
    rw [reciprocalFactorial_prod_lower_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    change reciprocalFactorial (v i + x U i - (Pi.single j (1 : ℤ) : Fin n → ℤ) i) =
      reciprocalFactorial (v i - (Pi.single j (1 : ℤ) : Fin n → ℤ) i + x U i)
    congr 1
    abel
  simp only [hexpand]
  rw [Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun U _ => hpoint U

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
