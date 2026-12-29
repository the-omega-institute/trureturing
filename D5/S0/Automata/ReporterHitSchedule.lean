/- GID: D5/S0/Automata/ReporterHitSchedule
   generality: G
   mirror-B: D5/B/S0/Automata/ReporterHitSchedule
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The orbit of a block length determines the shortest input covering all but one phase. -/

import D5.S0.Automata.PeriodicReport
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-! How soon can occurrences cover all but one residue after a required prefix? -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Automata.ReporterHitSchedule

open D5.S0.Automata.PeriodicReport

/-- Positive endpoint of a complete occurrence inside the tested word. -/
def Hit (w x : Word) (j : ℕ) : Prop :=
  0 < j ∧ j ≤ x.length ∧ w <:+ x.take j

/-- Every pair of different residues contains at least one hit residue. -/
def Covers (q : ℕ) (w x : Word) : Prop :=
  ∀ a b : ℕ, a < q → b < q → a ≠ b →
    ∃ j, Hit w x j ∧ (j % q = a ∨ j % q = b)

/-- A leading bit and a constant tail of length n. -/
def needle (a b : Bool) (n : ℕ) : Word := a :: List.replicate n b

/-- The order of d in the additive group of residues modulo a positive q. -/
def orbit (q d : ℕ) := q / Nat.gcd d q

private def hitEnd (q d i : ℕ) := d - 1 + (i + 1) * d + i / orbit q d

private def Marked (q d n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, i < q - 1 → 2 * d - 1 ≤ f i ∧ f i ≤ n) ∧
    (∀ i j, i < j → j < q - 1 → f i + d ≤ f j ∧ f i % q ≠ f j % q)

private lemma covers_sorted_hits {q : ℕ} {w x : Word}
    (hc : Covers q w x) (hq : 2 ≤ q) :
    ∃ f : ℕ → ℕ,
      (∀ i, i < q - 1 → Hit w x (f i)) ∧
      (∀ i j, i < j → j < q - 1 →
        f i < f j ∧ f i % q ≠ f j % q) := by
  classical
  have hex : ∃ a : ℕ, a < q ∧
      ∀ b : ℕ, b < q → b ≠ a → ∃ j : ℕ, Hit w x j ∧ j % q = b := by
    by_cases h : ∀ b : ℕ, b < q → ∃ j : ℕ, Hit w x j ∧ j % q = b
    · exact ⟨0, by omega, fun b hb _ => h b hb⟩
    · obtain ⟨a, hbad⟩ := not_forall.mp h
      have ha : a < q := by
        by_contra hna
        exact hbad (fun ha => (hna ha).elim)
      have hmiss : ¬ ∃ j : ℕ, Hit w x j ∧ j % q = a :=
        fun he => hbad (fun _ => he)
      refine ⟨a, ha, ?_⟩
      intro b hb hba
      obtain ⟨j, hj, he⟩ := hc b a hb ha hba
      rcases he with he | he
      · exact ⟨j, hj, he⟩
      · exact (hmiss ⟨j, hj, he⟩).elim
  obtain ⟨a, ha, hrep⟩ := hex
  let s : Finset ℕ := (Finset.range q).erase a
  have hs : s.card = q - 1 := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr ha),
      Finset.card_range]
  have hchoose : ∀ b : ℕ, ∃ j : ℕ, b ∈ s → Hit w x j ∧ j % q = b := by
    intro b
    by_cases hb : b ∈ s
    · obtain ⟨hne, hlt⟩ := Finset.mem_erase.mp hb
      obtain ⟨j, hj⟩ := hrep b (Finset.mem_range.mp hlt) hne
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  let g : ℕ → ℕ := fun b => Classical.choose (hchoose b)
  have hg : ∀ b : ℕ, b ∈ s → Hit w x (g b) ∧ g b % q = b := by
    intro b
    exact Classical.choose_spec (hchoose b)
  have hinj : Set.InjOn g (↑s : Set ℕ) := by
    intro b hb c hc' he
    calc
      b = g b % q := (hg b hb).2.symm
      _ = g c % q := congrArg (fun n : ℕ => n % q) he
      _ = c := (hg c hc').2
  let t : Finset ℕ := s.image g
  have ht : t.card = q - 1 := by
    unfold t
    exact (Finset.card_image_of_injOn hinj).trans hs
  have thit : ∀ j : ℕ, j ∈ t → Hit w x j := by
    intro j hj
    change j ∈ s.image g at hj
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact (hg b hb).1
  have tinj : Set.InjOn (fun j : ℕ => j % q) (↑t : Set ℕ) := by
    intro i hi j hj he
    change i ∈ s.image g at hi
    change j ∈ s.image g at hj
    change i % q = j % q at he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hj
    have hbc : b = c :=
      (hg b hb).2.symm.trans (he.trans (hg c hc').2)
    exact congrArg g hbc
  let e : Fin (q - 1) ↪o ℕ := t.orderEmbOfFin ht
  have hemem : ∀ i : Fin (q - 1), e i ∈ t := by
    intro i
    exact t.orderEmbOfFin_mem ht i
  let f : ℕ → ℕ := fun i => if hi : i < q - 1 then e ⟨i, hi⟩ else 0
  have hf : ∀ i : ℕ, ∀ hi : i < q - 1, f i = e ⟨i, hi⟩ := by
    intro i hi
    unfold f
    rw [dite_eq_left hi]
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    rw [hf i hi]
    exact thit _ (hemem ⟨i, hi⟩)
  · intro i j hij hj
    have hi : i < q - 1 := lt_trans hij hj
    rw [hf i hi, hf j hj]
    have hlt : e ⟨i, hi⟩ < e ⟨j, hj⟩ :=
      e.strictMono (show (⟨i, hi⟩ : Fin (q - 1)) < ⟨j, hj⟩ from hij)
    refine ⟨hlt, ?_⟩
    intro he
    exact (ne_of_lt hlt) (tinj (hemem ⟨i, hi⟩) (hemem ⟨j, hj⟩) he)

private lemma covers_of_distinct_hits {q : ℕ} {w x : Word} (f : ℕ → ℕ)
    (hhit : ∀ i : ℕ, i < q - 1 → Hit w x (f i))
    (hdist : ∀ i j : ℕ, i < j → j < q - 1 → f i % q ≠ f j % q) :
    Covers q w x := by
  classical
  intro a b ha hb hab
  by_contra h
  let S : Finset ℕ := (Finset.range (q - 1)).image (fun i => f i % q)
  have hinj : Set.InjOn (fun i : ℕ => f i % q)
      (↑(Finset.range (q - 1)) : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < q - 1 := Finset.mem_range.mp hi
    have hj' : j < q - 1 := Finset.mem_range.mp hj
    change f i % q = f j % q at heq
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hdist i j hij hj' heq).elim
    · exact hij
    · exact (hdist j i hij hi' heq.symm).elim
  have hcard : S.card = q - 1 := by
    unfold S
    exact (Finset.card_image_of_injOn hinj).trans (Finset.card_range _)
  have hna : a ∉ S := by
    intro hm
    change a ∈ (Finset.range (q - 1)).image (fun i => f i % q) at hm
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
    exact h ⟨f i, hhit i (Finset.mem_range.mp hi), Or.inl heq⟩
  have hnb : b ∉ S := by
    intro hm
    change b ∈ (Finset.range (q - 1)).image (fun i => f i % q) at hm
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
    exact h ⟨f i, hhit i (Finset.mem_range.mp hi), Or.inr heq⟩
  have hna' : a ∉ insert b S := by
    intro hm
    rcases Finset.mem_insert.mp hm with he | he
    · exact hab he
    · exact hna he
  have hsub : insert a (insert b S) ⊆ Finset.range q := by
    intro r hr
    apply Finset.mem_range.mpr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ha
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hb
    change r ∈ (Finset.range (q - 1)).image (fun i => f i % q) at hr
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hr
    rw [← heq]
    exact Nat.mod_lt _ (by omega)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hna',
      Finset.card_insert_of_notMem hnb, hcard, Finset.card_range] at hle
  omega

private lemma needle_hit_decomp {a b : Bool} {n i : ℕ} {x : Word}
    (h : Hit (needle a b n) x i) :
    ∃ l r : Word, x = l ++ (a :: List.replicate n b) ++ r ∧
      l.length + n + 1 = i := by
  obtain ⟨_, hi, l, hl⟩ := h
  have hlen := congrArg List.length hl
  simp [needle, List.length_take, Nat.min_eq_left hi] at hlen
  refine ⟨l, x.drop i, ?_, by omega⟩
  exact (List.take_append_drop i x).symm.trans
    (congrArg (fun t : Word => t ++ x.drop i) hl.symm)

private lemma needle_start_getElem? (a b : Bool) (n : ℕ) (l r : Word) :
    (l ++ (a :: List.replicate n b) ++ r)[l.length]? = some a := by
  rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp

private lemma needle_body_getElem? (a b : Bool) (n : ℕ) (l r : Word)
    (k : ℕ) (h₁ : l.length < k) (h₂ : k < l.length + n + 1) :
    (l ++ (a :: List.replicate n b) ++ r)[k]? = some b := by
  rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega)]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, k - l.length = t + 1 :=
    ⟨k - l.length - 1, by omega⟩
  rw [ht, List.getElem?_cons_succ]
  simp [show t < n by omega]

private lemma needle_hit_gap {a b : Bool} {n i j : ℕ} {x : Word}
    (ha : a ≠ b) (hi : Hit (needle a b n) x i)
    (hj : Hit (needle a b n) x j) (hij : i < j) :
    i + n + 1 ≤ j := by
  obtain ⟨l, r, hx, hli⟩ := needle_hit_decomp hi
  obtain ⟨s, t, hy, hsj⟩ := needle_hit_decomp hj
  by_contra h
  have h₁ : x[s.length]? = some a := by
    rw [hy]
    exact needle_start_getElem? a b n s t
  have h₂ : x[s.length]? = some b := by
    rw [hx]
    exact needle_body_getElem? a b n l r s.length (by omega) (by omega)
  exact ha (Option.some.inj (h₁.symm.trans h₂))

private lemma needle_hit_lower_bound {a b : Bool} {n i : ℕ} {x : Word}
    (ha : a ≠ b) (hp : List.replicate n b <+: x)
    (hi : Hit (needle a b n) x i) :
    2 * (n + 1) - 1 ≤ i := by
  obtain ⟨l, r, hx, hli⟩ := needle_hit_decomp hi
  obtain ⟨t, ht⟩ := hp
  by_contra h
  have hlt : l.length < n := by omega
  have h₁ : x[l.length]? = some a := by
    rw [hx]
    exact needle_start_getElem? a b n l r
  have h₂ : x[l.length]? = some b := by
    rw [← ht, List.getElem?_append_left (by simpa using hlt)]
    simp [hlt]
  exact ha (Option.some.inj (h₁.symm.trans h₂))

private lemma marked_of_needle_covers {q n N : ℕ} {a b : Bool} {x : Word}
    (hc : Covers q (needle a b n) x) (ha : a ≠ b)
    (hx : x.length ≤ N) (hq : 2 ≤ q) (_hn : 0 < n)
    (hp : List.replicate n b <+: x) :
    Marked q (n + 1) N := by
  obtain ⟨f, hf, hsort⟩ := covers_sorted_hits hc hq
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    have hhit : Hit (needle a b n) x (f i) := hf i hi
    exact ⟨needle_hit_lower_bound ha hp hhit, le_trans hhit.2.1 hx⟩
  · intro i j hij hj
    have hi : i < q - 1 := lt_trans hij hj
    obtain ⟨hlt, hne⟩ := hsort i j hij hj
    have hgap := needle_hit_gap ha (hf i hi) (hf j hj) hlt
    exact ⟨by omega, hne⟩

private lemma orbit_pos {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    0 < orbit q d := by
  unfold orbit
  exact Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right d q))
    (Nat.gcd_pos_of_pos_left q hd)

private lemma dvd_mul_iff_orbit_dvd {q d l : ℕ}
    (_hq : 0 < q) (hd : 0 < d) :
    q ∣ d * l ↔ orbit q d ∣ l := by
  let g : ℕ := Nat.gcd d q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left q hd
  have hgd : g * (d / g) = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d q)
  have hgq : g * (q / g) = q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d q)
  have hc : Nat.Coprime (q / g) (d / g) := by
    change Nat.gcd (q / g) (d / g) = 1
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Nat.gcd_mul_left, hgq, hgd, Nat.mul_one, Nat.gcd_comm q d]
  change q ∣ d * l ↔ q / g ∣ l
  constructor
  · intro h
    apply hc.dvd_of_dvd_mul_left
    obtain ⟨k, hk⟩ := h
    refine ⟨k, Nat.eq_of_mul_eq_mul_left hg ?_⟩
    rw [← Nat.mul_assoc, hgd, ← Nat.mul_assoc, hgq, hk]
  · rintro ⟨k, hk⟩
    refine ⟨(d / g) * k, ?_⟩
    calc
      d * l = (g * (d / g)) * ((q / g) * k) := by rw [hgd, hk]
      _ = (g * (q / g)) * ((d / g) * k) := by ring
      _ = q * ((d / g) * k) := by rw [hgq]

private lemma dvd_mul_orbit {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    q ∣ d * orbit q d := by
  exact (dvd_mul_iff_orbit_dvd hq hd).2 (dvd_refl (orbit q d))

private lemma hitEnd_mod_ne (q d : ℕ) (hd : 0 < d) (hq : 2 ≤ q) :
    ∀ i j : ℕ, i < j → j < q - 1 →
      hitEnd q d i % q ≠ hitEnd q d j % q := by
  intro i j hij hj he
  let g : ℕ := Nat.gcd d q
  let r : ℕ := orbit q d
  have hgd : g ∣ d := Nat.gcd_dvd_left d q
  have hgq : g ∣ q := Nat.gcd_dvd_right d q
  have hgr : g * r = q := Nat.mul_div_cancel' hgq
  have hr : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    rw [hz, Nat.mul_zero] at hgr
    omega
  have hfloor (k : ℕ) (hk : k < q) : k / r < g := by
    apply (Nat.div_lt_iff_lt_mul hr).2
    rwa [hgr]
  have hi' : i / r < g := hfloor i (by omega)
  have hj' : j / r < g := hfloor j (by omega)
  let a : ℕ := hitEnd q d i / q
  let b : ℕ := hitEnd q d j / q
  have hei : hitEnd q d i % q + q * a = hitEnd q d i :=
    Nat.mod_add_div _ _
  have hej : hitEnd q d j % q + q * b = hitEnd q d j :=
    Nat.mod_add_div _ _
  have hab : hitEnd q d i + q * b = hitEnd q d j + q * a := by
    omega
  change d - 1 + (i + 1) * d + i / r + q * b =
    d - 1 + (j + 1) * d + j / r + q * a at hab
  have hsum :
      (d * i + q * b) + i / r = (d * j + q * a) + j / r := by
    rw [Nat.add_mul i 1, Nat.add_mul j 1, Nat.one_mul, Nat.mul_comm i d,
      Nat.mul_comm j d] at hab
    omega
  have hgi : g ∣ d * i + q * b :=
    dvd_add (dvd_mul_of_dvd_left hgd i) (dvd_mul_of_dvd_left hgq b)
  have hgj : g ∣ d * j + q * a :=
    dvd_add (dvd_mul_of_dvd_left hgd j) (dvd_mul_of_dvd_left hgq a)
  have hf : i / r = j / r := by
    have hm := congrArg (fun n : ℕ => n % g) hsum
    change ((d * i + q * b) + i / r) % g =
      ((d * j + q * a) + j / r) % g at hm
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hgi, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt hi', Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hgj, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hj'] at hm
    exact hm
  have hprod : d * i + q * b = d * j + q * a := by omega
  have hdvd : q ∣ d * (j - i) := by
    refine ⟨b - a, ?_⟩
    rw [Nat.mul_sub, Nat.mul_sub]
    omega
  have hrdvd : r ∣ j - i :=
    (dvd_mul_iff_orbit_dvd (q := q) (d := d) (by omega) hd).mp hdvd
  have hrl : r ≤ j - i := Nat.le_of_dvd (by omega) hrdvd
  have hmi : i % r + r * (i / r) = i := Nat.mod_add_div i r
  have hmj : j % r + r * (j / r) = j := Nat.mod_add_div j r
  have hmj' : j % r < r := Nat.mod_lt j hr
  rw [hf] at hmi
  omega

private lemma growth_of_marked
    {q d : ℕ} {f : ℕ → ℕ}
    (hd : 0 < d)
    (hq : 2 ≤ q)
    (hpair :
      ∀ i j : ℕ, i < j → j < q - 1 →
        f i + d ≤ f j ∧ f i % q ≠ f j % q)
    (hdiv : q ∣ orbit q d * d)
    (horbit : 0 < orbit q d) :
    (∀ i j : ℕ, i < j → j < q - 1 →
      f i + (j - i) * d ≤ f j) ∧
    (∀ i : ℕ, i + orbit q d < q - 1 →
      f i + orbit q d * d + 1 ≤ f (i + orbit q d)) := by
  have walk :
      ∀ i k : ℕ, i + k < q - 1 →
        f i + k * d ≤ f (i + k) := by
    intro i k
    induction k with
    | zero =>
        intro _
        simp
    | succ k ih =>
        intro hupper
        have hprev : i + k < q - 1 := by
          omega
        have hadj : i + k < i + k + 1 := by
          omega
        have hnext : i + k + 1 < q - 1 := by
          omega
        have hp := hpair (i + k) (i + k + 1) hadj hnext
        calc
          f i + (Nat.succ k) * d =
              (f i + k * d) + d := by rw [Nat.succ_mul, Nat.add_assoc]
          _ ≤ f (i + k) + d := Nat.add_le_add_right (ih hprev) d
          _ ≤ f (i + k + 1) := hp.1

  constructor
  · intro i j hij hj
    have hu : i + (j - i) < q - 1 := by
      omega
    have he : i + (j - i) = j := by omega
    simpa only [he] using walk i (j - i) hu
  · intro i hi
    let r : ℕ := orbit q d
    have hbound : f i + r * d ≤ f (i + r) := walk i r hi
    have hres : f i % q ≠ f (i + r) % q := by
      exact (hpair i (i + r) (by omega) hi).2
    have hzero : (r * d) % q = 0 := by
      exact Nat.mod_eq_zero_of_dvd hdiv
    have hneq : f i + r * d ≠ f (i + r) := by
      intro heq
      apply hres
      rw [← heq, Nat.add_mod, hzero]
      simp
    have hlt : f i + r * d < f (i + r) :=
      lt_of_le_of_ne hbound hneq
    simpa [r] using (Nat.succ_le_iff.mpr hlt)

private lemma marked_hitEnd_le {q d n : ℕ} (hd : 0 < d) (hq : 2 ≤ q)
    (ho : 0 < orbit q d) (hm : Marked q d n) :
    hitEnd q d (q - 2) ≤ n := by
  obtain ⟨f, hb, hf⟩ := hm
  have haux : ∀ i : ℕ, i < q - 1 → hitEnd q d i ≤ f i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases hor : orbit q d ≤ i
      · let j : ℕ := i - orbit q d
        have he : j + orbit q d = i := Nat.sub_add_cancel hor
        have hj : j < i := by omega
        have hprev : hitEnd q d j ≤ f j := ih j hj (by omega)
        have hl : f j + orbit q d * d + 1 ≤ f (j + orbit q d) :=
          (growth_of_marked hd hq hf
            (by rw [Nat.mul_comm]; exact dvd_mul_orbit (by omega) hd) ho).2 j (by omega)
        have hstep :
            hitEnd q d (j + orbit q d) =
              hitEnd q d j + orbit q d * d + 1 := by
          unfold hitEnd
          rw [Nat.add_div_right j ho]
          ring
        rw [← he, hstep]
        exact le_trans (Nat.add_le_add_right
          (Nat.add_le_add_right hprev (orbit q d * d)) 1) hl
      · have hlt : i < orbit q d := by omega
        cases i with
        | zero =>
          have hbase : 2 * d - 1 ≤ f 0 := (hb 0 hi).1
          unfold hitEnd
          rw [Nat.div_eq_of_lt ho, Nat.zero_add, Nat.one_mul]
          omega
        | succ j =>
          have hprev : hitEnd q d j ≤ f j :=
            ih j (Nat.lt_succ_self j) (by omega)
          have hs : f j + d ≤ f (j + 1) :=
            (hf j (j + 1) (Nat.lt_succ_self j) hi).1
          have hstep : hitEnd q d (j + 1) = hitEnd q d j + d := by
            unfold hitEnd
            rw [Nat.div_eq_of_lt hlt,
              Nat.div_eq_of_lt (show j < orbit q d by omega)]
            ring
          change hitEnd q d (j + 1) ≤ f (j + 1)
          rw [hstep]
          exact le_trans (Nat.add_le_add_right hprev d) hs
  exact le_trans (haux (q - 2) (by omega)) (hb (q - 2) (by omega)).2

private lemma marked_lower_bound {q d n : ℕ} (hd : 0 < d) (hq : 2 ≤ q)
    (ho : 0 < orbit q d) (hm : Marked q d n) :
    q * d - 1 + (q - 2) / orbit q d ≤ n := by
  have h : hitEnd q d (q - 2) ≤ n := marked_hitEnd_le hd hq ho hm
  have he : q * d = (q - 2 + 1) * d + d := by
    calc
      q * d = (q - 2 + 1 + 1) * d := by
        exact congrArg (fun k : ℕ => k * d) (by omega)
      _ = (q - 2 + 1) * d + d := by ring
  unfold hitEnd at h
  omega

private lemma exists_word_hits (y w : Word) (f : ℕ → ℕ) (l : ℕ)
    (h0 : y.length + w.length ≤ f 0)
    (hstep : ∀ i : ℕ, i < l → f i + w.length ≤ f (i + 1))
    (hw : w ≠ []) :
    ∃ x : Word, y <+: x ∧ x.length = f l ∧
      ∀ i : ℕ, i ≤ l → Hit w x (f i) := by
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hw
  have extend (u : Word) (n : ℕ) (hn : u.length + w.length ≤ n) :
      ∃ x : Word, u <+: x ∧ x.length = n ∧ Hit w x n := by
    let p : Word := List.replicate (n - (u.length + w.length)) false
    let x : Word := (u ++ p) ++ w
    have hx : x.length = n := by
      simp only [x, p, List.length_append, List.length_replicate]
      omega
    refine ⟨x, ⟨p ++ w, ?_⟩, hx, ?_⟩
    · simp only [x, List.append_assoc]
    · refine ⟨by omega, by omega, ?_⟩
      rw [← hx, List.take_length]
      exact ⟨u ++ p, rfl⟩
  revert hstep
  induction l with
  | zero =>
      intro _
      obtain ⟨x, hy, hx, hit⟩ := extend y (f 0) h0
      refine ⟨x, hy, hx, ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      exact hit
  | succ l ih =>
      intro hstep
      obtain ⟨u, hy, hu, hits⟩ :=
        ih (fun i hi => hstep i (by omega))
      obtain ⟨x, hux, hx, hit⟩ :=
        extend u (f (l + 1)) (by
          rw [hu]
          exact hstep l (by omega))
      refine ⟨x, hy.trans hux, hx, ?_⟩
      intro i hi
      by_cases hil : i = l + 1
      · subst i
        exact hit
      · obtain ⟨hpos, hle, hsuf⟩ := hits i (by omega)
        obtain ⟨v, hv⟩ := hux
        subst x
        refine ⟨hpos, ?_, ?_⟩
        · rw [List.length_append]
          omega
        · have ht : (u ++ v).take (f i) = u.take (f i) := by
            calc
              (u ++ v).take (f i) =
                  ((u ++ v).take u.length).take (f i) := by
                    simp only [List.take_take, Nat.min_eq_left hle]
              _ = u.take (f i) := by rw [List.take_left]
          rw [ht]
          exact hsuf

private lemma exists_needle_cover (q n : ℕ) (a b : Bool)
    (hq : 2 ≤ q) (hn : 0 < n) (_hab : a ≠ b) :
    ∃ x : Word, List.replicate n b <+: x ∧
      x.length = q * (n + 1) - 1 + (q - 2) / orbit q (n + 1) ∧
      Covers q (needle a b n) x := by
  have hlen : (needle a b n).length = n + 1 := by
    simp [needle]
  have h0 :
      (List.replicate n b).length + (needle a b n).length ≤
        hitEnd q (n + 1) 0 := by
    simp [hitEnd, hlen]
  have hstep (i : ℕ) (_hi : i < q - 2) :
      hitEnd q (n + 1) i + (needle a b n).length ≤
        hitEnd q (n + 1) (i + 1) := by
    have hdiv :
        i / orbit q (n + 1) ≤ (i + 1) / orbit q (n + 1) :=
      Nat.div_le_div_right (Nat.le_succ i)
    rw [hlen]
    unfold hitEnd
    rw [Nat.add_mul (i + 1) 1 (n + 1), Nat.one_mul]
    omega
  have hw : needle a b n ≠ [] := by
    simp [needle]
  obtain ⟨x, hpref, hx, hhits⟩ :=
    exists_word_hits (List.replicate n b) (needle a b n)
      (hitEnd q (n + 1)) (q - 2) h0 hstep hw
  refine ⟨x, hpref, ?_, ?_⟩
  · have hq' : q - 2 + 1 + 1 = q := by omega
    have hmul :
        (q - 2 + 1) * (n + 1) + (n + 1) = q * (n + 1) := by
      calc
        (q - 2 + 1) * (n + 1) + (n + 1) =
            (q - 2 + 1 + 1) * (n + 1) := by
              rw [Nat.add_mul (q - 2 + 1) 1 (n + 1), Nat.one_mul]
        _ = q * (n + 1) := by rw [hq']
    rw [hx]
    unfold hitEnd
    omega
  · apply covers_of_distinct_hits (hitEnd q (n + 1))
    · intro i hi
      exact hhits i (by omega)
    · exact hitEnd_mod_ne q (n + 1) (by omega) hq

/-- After the required prefix, the first occurrence requires a full block.
The orbit of the block length determines exactly how often one extra bit is needed. -/
theorem needle_cover_iff (q n : ℕ) (a b : Bool) (hq : 2 ≤ q) (hn : 0 < n)
    (hab : a ≠ b) (N : ℕ) :
    (∃ x : Word, List.replicate n b <+: x ∧ x.length ≤ N ∧
      Covers q (needle a b n) x) ↔
    q * (n + 1) - 1 + (q - 2) / orbit q (n + 1) ≤ N := by
  constructor
  · rintro ⟨x, hp, hx, hc⟩
    exact marked_lower_bound (Nat.succ_pos _) hq
      (orbit_pos (by omega) (Nat.succ_pos _))
      (marked_of_needle_covers hc hab hx hq hn hp)
  · intro h
    obtain ⟨x, hp, hx, hc⟩ := exists_needle_cover q n a b hq hn hab
    exact ⟨x, hp, hx.le.trans h, hc⟩

end D5.S0.Automata.ReporterHitSchedule
