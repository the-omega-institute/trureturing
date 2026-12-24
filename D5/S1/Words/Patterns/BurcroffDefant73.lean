/- GID: D5/S1/Words/Patterns/BurcroffDefant73
   generality: G
   mirror-B: D5/B/S1/Words/Patterns/BurcroffDefant73
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Powerful avoidance of the skew sum `id_t ⊖ 1` bounds the permutation order. -/

import D5.S1.Words.Patterns.DerangementRatioNonconvergence
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.RelSeries

/-!
# Burcroff–Defant Conjecture 7.3

Increasing relabeling preserves power avoidance on each cycle. For `t ≥ 2`, the cycle argument
uses three orders on an initial segment containing at least half the points. Avoidance of
`id_t ⊖ 1` rules out a common increasing chain of `t` points in each pair of orders. The three
pairwise chain ranks give an injective code, bounding the cycle length by `2 * (t - 1)^3`.
The permutation order then divides the least common multiple of the allowed cycle lengths.
-/

set_option autoImplicit false
set_option warningAsError true

namespace D5.S1.Words.Patterns.BurcroffDefant73

open D5.S1.Words.Patterns.DerangementRatioNonconvergence (Contains)

private def EndsIn {α : Type*} (r : SetRel α α) (x : α) (k : ℕ) : Prop :=
  ∃ s : RelSeries r, s.length = k ∧ s.last = x

open scoped Classical in
private noncomputable def rank {α : Type*} (r : SetRel α α) (k : ℕ) (x : α) : ℕ :=
  Nat.findGreatest (EndsIn r x) k

private lemma endsIn_rank {α : Type*} (r : SetRel α α) (k : ℕ) (x : α) :
    EndsIn r x (rank r k x) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le k) ⟨RelSeries.singleton r x, rfl, rfl⟩

private lemma rank_lt {α : Type*} (r : SetRel α α) (k : ℕ)
    (h : ∀ s : RelSeries r, s.length ≠ k) (x : α) : rank r k x < k := by
  classical
  apply lt_of_le_of_ne (Nat.findGreatest_le k)
  intro heq
  obtain ⟨s, hs, _⟩ := endsIn_rank r k x
  exact h s (hs.trans heq)

private lemma rank_lt_of_rel {α : Type*} (r : SetRel α α) (k : ℕ)
    (h : ∀ s : RelSeries r, s.length ≠ k) {x y : α} (hxy : (x, y) ∈ r) :
    rank r k x < rank r k y := by
  classical
  obtain ⟨s, hlen, hlast⟩ := endsIn_rank r k x
  have hstep : (s.last, y) ∈ r := hlast ▸ hxy
  have hlong : EndsIn r y (rank r k x + 1) :=
    ⟨s.snoc y hstep, congrArg (· + 1) hlen, RelSeries.last_snoc _ _ _⟩
  exact Nat.le_findGreatest (rank_lt r k h x) hlong

/-- Adjacent points increase in both of the designated coordinates. -/
private def CommonLT {α β : Type*} [LT β] (f g : α → β) : SetRel α α :=
  {xy | f xy.1 < f xy.2 ∧ g xy.1 < g xy.2}

/-- Three orders with no pairwise common chain of k+1 elements have at most k³ points. -/
private theorem card_le_cube_of_no_common_chain {α β : Type*} [Fintype α] [LinearOrder β]
    (k : ℕ) (f g h : α → β)
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hfg : ∀ s : RelSeries (CommonLT f g), s.length ≠ k)
    (hfh : ∀ s : RelSeries (CommonLT f h), s.length ≠ k)
    (hgh : ∀ s : RelSeries (CommonLT g h), s.length ≠ k) :
    Fintype.card α ≤ k ^ 3 := by
  let code (x : α) : Fin k × Fin k × Fin k :=
    (⟨rank (CommonLT f g) k x, rank_lt _ _ hfg x⟩,
     ⟨rank (CommonLT f h) k x, rank_lt _ _ hfh x⟩,
     ⟨rank (CommonLT g h) k x, rank_lt _ _ hgh x⟩)
  have different {x y : α} (hxy : f x < f y) (heq : code x = code y) : False := by
    have hne : x ≠ y := fun e => (ne_of_lt hxy) (congrArg f e)
    have efg := congrArg (fun a : Fin k × Fin k × Fin k => a.1.val) heq
    have efh := congrArg (fun a : Fin k × Fin k × Fin k => a.2.1.val) heq
    have egh := congrArg (fun a : Fin k × Fin k × Fin k => a.2.2.val) heq
    rcases lt_or_gt_of_ne (fun e => hne (hg e)) with hgy | hgy
    · exact (ne_of_lt (rank_lt_of_rel _ _ hfg (show (x, y) ∈ CommonLT f g from ⟨hxy, hgy⟩))) efg
    rcases lt_or_gt_of_ne (fun e => hne (hh e)) with hhy | hhy
    · exact (ne_of_lt (rank_lt_of_rel _ _ hfh (show (x, y) ∈ CommonLT f h from ⟨hxy, hhy⟩))) efh
    · exact (ne_of_lt (rank_lt_of_rel _ _ hgh (show (y, x) ∈ CommonLT g h from ⟨hgy, hhy⟩)))
        egh.symm
  have hinj : Function.Injective code := by
    intro x y heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun e => hne (hf e)) with hxy | hyx
    · exact different hxy heq
    · exact different hyx heq.symm
  simpa [pow_succ, Nat.mul_assoc] using Fintype.card_le_of_injective code hinj

/-- Simultaneously meet two lower cutoffs whose excluded initial segments total less than n. -/
private theorem exists_two_ge {n : ℕ} (e₁ e₂ : Equiv.Perm (Fin n)) (cutoff : Fin n)
    (hcut : 2 * cutoff.val < n) :
    ∃ e : Fin n, cutoff ≤ e₁ e ∧ cutoff ≤ e₂ e := by
  let bad₁ := (Finset.Iio cutoff).map e₁.symm.toEmbedding
  let bad₂ := (Finset.Iio cutoff).map e₂.symm.toEmbedding
  have hcard : (bad₁ ∪ bad₂).card ≤ cutoff.val + cutoff.val := by
    simpa only [bad₁, bad₂, Finset.card_map, Fin.card_Iio] using Finset.card_union_le bad₁ bad₂
  by_contra! h
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ bad₁ ∪ bad₂ := by
    intro x _
    simpa only [bad₁, bad₂, Finset.mem_union, Finset.mem_map_equiv, Equiv.symm_symm,
      Finset.mem_Iio] using
      (show e₁ x < cutoff ∨ e₂ x < cutoff from
        if hleft : cutoff ≤ e₁ x then Or.inr (h x hleft) else Or.inl (lt_of_not_ge hleft))
  have hc : n ≤ (bad₁ ∪ bad₂).card := by
    simpa using Finset.card_le_card hcover
  omega

/-- The pattern `id_t ⊖ 1`, with values `1, 2, …, t, 0` in zero-based notation. -/
abbrev skewPattern (t : ℕ) : Equiv.Perm (Fin (t + 1)) := finRotate (t + 1)

private lemma skewPattern_castSucc {t : ℕ} (i : Fin t) :
    skewPattern t i.castSucc = i.succ :=
  finRotate_of_lt i.isLt

private lemma strictMono_snoc {α : Type*} [Preorder α] {t : ℕ} {x : Fin t → α} {r : α}
    (hx : StrictMono x) (hr : ∀ i, x i < r) :
    StrictMono (Fin.snoc x r : Fin (t + 1) → α) := by
  intro i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · exact fun hij => (lt_irrefl _ hij).elim
    · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using fun _ : i.castSucc < Fin.last t => hr i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · exact fun hij => (not_lt_of_ge j.castSucc.le_last hij).elim
    · simpa only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff] using
        fun hij : i < j => hx hij

/-- A copy of the skew pattern consists of an increasing sequence followed by a smaller value. -/
theorem contains_skewPattern_iff {t n : ℕ} (π : Equiv.Perm (Fin n)) :
    Contains (skewPattern t) π ↔
      ∃ (x : Fin t → Fin n) (r : Fin n), StrictMono x ∧ StrictMono (π ∘ x) ∧
        (∀ i, x i < r) ∧ (∀ i, π r < π (x i)) := by
  constructor
  · rintro ⟨positions, hvalues⟩
    refine ⟨positions ∘ Fin.castSucc, positions (Fin.last t),
      positions.strictMono.comp Fin.strictMono_castSucc, ?_, ?_, ?_⟩
    · intro i j hij
      apply (hvalues i.castSucc j.castSucc).mp
      simpa only [skewPattern_castSucc, Fin.succ_lt_succ_iff] using hij
    · exact fun i => positions.strictMono (Fin.castSucc_lt_last i)
    · intro i
      apply (hvalues (Fin.last t) i.castSucc).mp
      rw [skewPattern_castSucc, finRotate_last]
      exact Fin.succ_pos i
  · rintro ⟨x, r, hx, hπx, hr, hπr⟩
    let positions := OrderEmbedding.ofStrictMono (Fin.snoc x r : Fin (t + 1) → Fin n)
      (strictMono_snoc hx hr)
    refine ⟨positions, ?_⟩
    intro i j
    change skewPattern t i < skewPattern t j ↔
      π (Fin.snoc (α := fun _ => Fin n) x r i) < π (Fin.snoc (α := fun _ => Fin n) x r j)
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · rw [finRotate_last, skewPattern_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
      exact iff_of_true (Fin.succ_pos j) (hπr j)
    · rw [finRotate_last, skewPattern_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
      exact iff_of_false (not_lt_of_ge (Fin.zero_le _)) (not_lt_of_ge (hπr i).le)
    · rw [skewPattern_castSucc, skewPattern_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.succ_lt_succ_iff]
      exact hπx.lt_iff_lt.symm

/-- Avoiding `id_t ⊖ 1` rules out a common increasing chain up to the preimage of zero. -/
private theorem no_chain_before_preimage_zero {t n : ℕ} [NeZero n] (ht : 2 ≤ t)
    (π : Equiv.Perm (Fin n)) (havoid : ¬Contains (skewPattern t) π)
    (x : Fin t → Fin n) (hx : StrictMono x) (hπx : StrictMono (π ∘ x))
    (hcut : ∀ i, x i ≤ π.symm 0) : False := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 2 := ⟨t - 2, by omega⟩
  have hzero : π (π.symm 0) = 0 := π.apply_symm_apply 0
  have hlast : x (Fin.last (k + 1)) < π.symm 0 := by
    by_contra! h
    have he : x (Fin.last (k + 1)) = π.symm 0 := le_antisymm (hcut _) h
    have hfirst : (0 : Fin (k + 2)) < Fin.last (k + 1) := by
      change 0 < k + 1
      omega
    have hval : π (x 0) < π (x (Fin.last (k + 1))) := hπx hfirst
    rw [he, hzero] at hval
    exact (not_lt_of_ge (Fin.zero_le _)) hval
  have hlt (i : Fin (k + 2)) : x i < π.symm 0 :=
    (hx.monotone i.le_last).trans_lt hlast
  apply havoid ((contains_skewPattern_iff π).mpr ⟨x, π.symm 0, hx, hπx, hlt, ?_⟩)
  intro i
  rw [hzero]
  exact Fin.pos_iff_ne_zero.mpr fun e =>
    (ne_of_lt (hlt i)) (π.injective (e.trans hzero.symm))

/-- Avoiding `21` in the first power alone forces the identity. -/
private theorem eq_one_of_avoids21 {n : ℕ} (π : Equiv.Perm (Fin n))
    (havoid : ¬Contains (skewPattern 1) π) : π = 1 := by
  have hmono : StrictMono π := by
    intro a b hab
    rcases lt_or_gt_of_ne (fun e => (ne_of_lt hab) (π.injective e)) with habv | hbav
    · exact habv
    · exfalso
      exact havoid ((contains_skewPattern_iff π).mpr
        ⟨fun _ => a, b, Subsingleton.strictMono _, Subsingleton.strictMono _,
          fun _ => hab, fun _ => hbav⟩)
  exact Equiv.ext fun a => congrFun hmono.eq_id a

/-- The hypothesis in Definition 1.1, quantified over the positive powers. -/
def PowerAvoids {n : ℕ} (t : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : ℕ, 0 < k → ¬Contains (skewPattern t) (π ^ k)

private lemma identity_avoids {t n : ℕ} (ht : 0 < t) :
    ¬Contains (skewPattern t) (1 : Equiv.Perm (Fin n)) := by
  intro h
  obtain ⟨x, r, _, _, hr, hval⟩ := (contains_skewPattern_iff _).mp h
  let i : Fin t := ⟨0, ht⟩
  exact (not_lt_of_ge (hr i).le) (hval i)

private lemma avoids_nat_power {t n : ℕ} {π : Equiv.Perm (Fin n)}
    (ht : 0 < t) (h : PowerAvoids t π) (k : ℕ) :
    ¬Contains (skewPattern t) (π ^ k) := by
  cases k with
  | zero => simpa only [pow_zero] using identity_avoids (n := n) ht
  | succ k => exact h _ (Nat.succ_pos k)

/-- Natural exponents below the degree enumerate the orbit of any point in a full cycle. -/
private noncomputable def orbitEquiv {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hcycle : σ.IsCycleOn Set.univ) (a : Fin n) : Equiv.Perm (Fin n) := by
  have hs : σ.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by simpa using hcycle
  refine Equiv.ofBijective (fun i : Fin n => (σ ^ i.val) a) ⟨?_, ?_⟩
  · intro i j h
    apply Fin.ext
    apply hs.injOn_pow_apply (Finset.mem_univ a) _ _ h
    · simp
    · simp
  · intro b
    obtain ⟨k, hk, he⟩ := hs.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
    exact ⟨⟨k, by simpa using hk⟩, he⟩

private lemma orbitEquiv_inv_apply {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hcycle : σ.IsCycleOn Set.univ) (a i : Fin n) :
    orbitEquiv hcycle.inv a i = (σ ^ i.val).symm a := by
  change ((σ⁻¹) ^ i.val) a = ((σ ^ i.val)⁻¹) a
  rw [inv_pow]

private lemma no_common_chain_of_avoids {α : Type*} {t n : ℕ} [NeZero n]
    (ht : 2 ≤ t) (π : Equiv.Perm (Fin n)) (havoid : ¬Contains (skewPattern t) π)
    (f : α → Fin n) (hcut : ∀ x, f x ≤ π.symm 0) :
    ∀ s : RelSeries (CommonLT f (fun x => π (f x))), s.length ≠ t - 1 := by
  intro s hlen
  have he : t = s.length + 1 := by omega
  subst t
  apply no_chain_before_preimage_zero ht π havoid (fun i => f (s i))
  · exact Fin.strictMono_iff_lt_succ.mpr fun i => (s.step i).1
  · exact Fin.strictMono_iff_lt_succ.mpr fun i => (s.step i).2
  · exact fun i => hcut (s i)

/-- The degree of a single power-avoiding cycle is at most `2 (t - 1)^3`. -/
private theorem card_le_of_cycleOn_univ {t n : ℕ} [NeZero n] (ht : 2 ≤ t)
    (σ : Equiv.Perm (Fin n)) (hcycle : σ.IsCycleOn Set.univ) (havoid : PowerAvoids t σ) :
    n ≤ 2 * (t - 1) ^ 3 := by
  have hn := NeZero.pos n
  let top : Fin n := ⟨n - 1, by omega⟩
  let cutoff : Fin n := ⟨(n - 1) / 2, by omega⟩
  obtain ⟨j, hj⟩ := (orbitEquiv hcycle top).surjective (0 : Fin n)
  let d := σ ^ j.val
  have hd : d top = 0 := hj
  have hd_inv : d.symm 0 = top := d.symm_apply_eq.mpr hd.symm
  obtain ⟨i, gi0, gitop⟩ :=
    exists_two_ge (orbitEquiv hcycle.inv (0 : Fin n)) (orbitEquiv hcycle.inv top)
      cutoff (by change 2 * ((n - 1) / 2) < n; omega)
  let g := σ ^ i.val
  have hg0 : cutoff ≤ g.symm 0 := by
    rw [orbitEquiv_inv_apply hcycle 0 i] at gi0
    exact gi0
  have hgtop : cutoff ≤ g.symm top := by
    rw [orbitEquiv_inv_apply hcycle top i] at gitop
    exact gitop
  let h := d * g
  have hh_inv : h.symm 0 = g.symm top := by
    apply h.symm_apply_eq.mpr
    change 0 = d (g (g.symm top))
    rw [Equiv.apply_symm_apply, hd]
  have hha : ¬Contains (skewPattern t) h := by
    change ¬Contains (skewPattern t) (σ ^ j.val * σ ^ i.val)
    rw [← pow_add]
    exact avoids_nat_power (by omega) havoid _
  let lower : Fin (cutoff.val + 1) ↪o Fin n := Fin.castLEOrderEmb cutoff.isLt
  have hlower (x : Fin (cutoff.val + 1)) : lower x ≤ cutoff := by
    change x.val ≤ cutoff.val
    exact Nat.le_of_lt_succ x.isLt
  have htop (x : Fin n) : x ≤ top := by
    change x.val ≤ n - 1
    have := x.isLt
    omega
  have hfg := no_common_chain_of_avoids ht g (avoids_nat_power (by omega) havoid i.val)
    lower (fun x => (hlower x).trans hg0)
  have hfh := no_common_chain_of_avoids ht h hha lower
    (fun x => (hlower x).trans (hh_inv.symm ▸ hgtop))
  have hgh := no_common_chain_of_avoids ht d (avoids_nat_power (by omega) havoid j.val)
    (fun x => g (lower x)) (fun x => hd_inv.symm ▸ htop (g (lower x)))
  have hc := card_le_cube_of_no_common_chain (t - 1) lower
    (fun x => g (lower x)) (fun x => h (lower x))
    lower.injective (g.injective.comp lower.injective) (h.injective.comp lower.injective)
    hfg hfh hgh
  rw [Fintype.card_fin] at hc
  change (n - 1) / 2 + 1 ≤ (t - 1) ^ 3 at hc
  omega

/-- An invariant cyclic subset inherits power avoidance through increasing relabeling. -/
theorem card_le_of_cycleOn {t n : ℕ} (ht : 2 ≤ t) {π : Equiv.Perm (Fin n)}
    (havoid : PowerAvoids t π) (s : Finset (Fin n)) (hcycle : π.IsCycleOn (s : Set (Fin n))) :
    s.card ≤ 2 * (t - 1) ^ 3 := by
  by_cases hs : s.card = 0
  · simp [hs]
  let : NeZero s.card := ⟨hs⟩
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  let r := π.subtypePerm (fun x => hcycle.apply_mem_iff (x := x))
  let σ := e.symm.toEquiv.permCongrHom r
  let emb : Fin s.card ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun i => (e i : Fin n)) e.strictMono
  have comm (k : ℕ) (i : Fin s.card) : emb ((σ ^ k) i) = (π ^ k) (emb i) := by
    change (e ((σ ^ k) i) : Fin n) = (π ^ k) (e i : Fin n)
    rw [← map_pow]
    simp [Equiv.permCongrHom, Equiv.permCongr_apply, r]
  have hσcycle : σ.IsCycleOn Set.univ := by
    refine ⟨?_, ?_⟩
    · exact σ.bijective.bijOn_univ
    · intro i _ j _
      obtain ⟨k, _, hk⟩ := hcycle.exists_pow_eq (e i).2 (e j).2
      refine ⟨(k : ℤ), ?_⟩
      rw [zpow_natCast]
      apply emb.injective
      exact (comm k i).trans hk
  have hσavoid : PowerAvoids t σ := by
    intro k hk hcontains
    obtain ⟨f, hf⟩ := hcontains
    apply havoid k hk
    refine ⟨f.trans emb, ?_⟩
    intro i j
    change skewPattern t i < skewPattern t j ↔
      (π ^ k) (emb (f i)) < (π ^ k) (emb (f j))
    rw [← comm k (f i), ← comm k (f j), emb.strictMono.lt_iff_lt]
    exact hf i j
  exact card_le_of_cycleOn_univ ht σ hσcycle hσavoid

/-- The least common multiple of the positive cycle lengths allowed by the bound. -/
def cycleLengthLCM (t : ℕ) : ℕ :=
  (Finset.Icc 1 (2 * (t - 1) ^ 3)).lcm id

theorem orderOf_dvd_cycleLengthLCM {t n : ℕ}
    (π : Equiv.Perm (Fin n)) (havoid : PowerAvoids t π) :
    orderOf π ∣ cycleLengthLCM t := by
  by_cases hzero : t = 0
  · subst t
    have hπ : π = 1 := by
      apply Equiv.ext
      intro r
      exact (havoid 1 Nat.one_pos ((contains_skewPattern_iff (π ^ 1)).mpr
        ⟨Fin.elim0, r, Subsingleton.strictMono _, Subsingleton.strictMono _,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩)).elim
    simp [hπ]
  by_cases hone : t = 1
  · subst t
    have hπ := eq_one_of_avoids21 π (by simpa only [pow_one] using havoid 1 Nat.one_pos)
    simp [hπ]
  have ht : 2 ≤ t := by omega
  classical
  refine orderOf_dvd_iff_pow_eq_one.mpr (Equiv.ext fun x => ?_)
  rcases eq_or_ne (π x) x with hfix | hmove
  · exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix _
  let s := (π.cycleOf x).support
  have hx : x ∈ s := by
    simp [s, Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self, hmove]
  have hcycle := π.isCycleOn_support_cycleOf x
  have hcard := card_le_of_cycleOn ht havoid s hcycle
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hdvd : s.card ∣ cycleLengthLCM t :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hpos, hcard⟩)
  exact (hcycle.pow_apply_eq hx).mpr hdvd

private theorem orderOf_dvd_factorial {t n : ℕ}
    (π : Equiv.Perm (Fin n)) (havoid : PowerAvoids t π) :
    orderOf π ∣ (2 * (t - 1) ^ 3).factorial :=
  (orderOf_dvd_cycleLengthLCM π havoid).trans
    (Finset.lcm_dvd fun _ hx =>
      Nat.dvd_factorial (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2)

/-- The possible orders of power-avoiding permutations in arbitrary positive degree. -/
def Xi (t : ℕ) : Set ℕ :=
  {a | ∃ (n : ℕ), 0 < n ∧ ∃ π : Equiv.Perm (Fin n), PowerAvoids t π ∧ orderOf π = a}

/-- The case `t = 1` follows directly from the identity characterization of `21` avoidance. -/
theorem xi_one : Xi 1 = {1} := by
  ext a
  constructor
  · rintro ⟨n, _, π, hπ, rfl⟩
    rw [eq_one_of_avoids21 π (by simpa only [pow_one] using hπ 1 Nat.one_pos), orderOf_one]
    rfl
  · intro ha
    have ha' : a = 1 := ha
    subst a
    refine ⟨1, Nat.one_pos, 1, ?_, orderOf_one⟩
    intro k _
    simpa only [one_pow] using identity_avoids (n := 1) Nat.one_pos

/-- Burcroff–Defant, *Pattern-Avoiding Permutation Powers*, Conjecture 7.3. -/
theorem conjecture73 (t : ℕ) (ht : 0 < t) : (Xi t).Finite := by
  by_cases h : t = 1
  · subst t
    rw [xi_one]
    exact Set.finite_singleton 1
  refine (Set.finite_Icc 0 (2 * (t - 1) ^ 3).factorial).subset ?_
  rintro a ⟨n, _, π, hπ, rfl⟩
  exact ⟨Nat.zero_le _, Nat.le_of_dvd (Nat.factorial_pos _)
    (orderOf_dvd_factorial π hπ)⟩

end D5.S1.Words.Patterns.BurcroffDefant73
