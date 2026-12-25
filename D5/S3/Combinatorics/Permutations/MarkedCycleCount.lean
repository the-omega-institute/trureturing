/- GID: D5/S3/Combinatorics/Permutations/MarkedCycleCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/MarkedCycleCount
   mirror-E: none(waiver:symbolic-cycle-enumeration)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Fin, mathlib/module/Mathlib.Data.Fintype.CardEmbedding]
   utility: none
   digest: Exact cycle statistics of a permutation with two ordered marks. -/

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Ordered marks give coordinates on their cycles and leave a free permutation on the complement. -/

set_option autoImplicit false

open Equiv Function Finset

namespace D5.S3.Combinatorics.Permutations.MarkedCycleCount

universe u v

variable {A : Type u} {I : Type v}

/-- A permutation with two ordered marks. -/
structure MarkedPerm (I : Type v) where
  perm : Perm I
  first : I
  second : I

private instance [Finite I] : Finite (MarkedPerm I) :=
  Finite.of_injective (fun w => (w.perm,w.first,w.second)) (by
    rintro ⟨⟩ ⟨⟩ h
    cases h
    rfl)

/-- The ambient permutation and marks admit the given numbered cycle pattern. -/
private def Fits (ρ : Perm A) (a b : A) (w : MarkedPerm I) : Prop :=
  ∃ e : A ↪ I, Semiconj e ρ w.perm ∧ e a = w.first ∧ e b = w.second

/-- The two distinguished points generate all numbered positions. -/
private def Rooted (ρ : Perm A) (a b : A) : Prop :=
  ∀ i, (∃ n : ℕ, (ρ^[n]) a = i) ∨ (∃ n : ℕ, (ρ^[n]) b = i)

private abbrev Outside (e : A ↪ I) := (Set.range e)ᶜ

private noncomputable def frame (e : A ↪ I) : A ⊕ Outside e ≃ I := by
  classical
  exact ((ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))

private theorem frame_inl (e : A ↪ I) (x : A) : frame e (Sum.inl x) = e x := rfl

private theorem frame_inr (e : A ↪ I) (x : Outside e) : frame e (Sum.inr x) = x.1 := rfl

private noncomputable def transport (ρ : Perm A) (e : A ↪ I) (s : Perm (Outside e)) : Perm I :=
  (frame e).permCongr (ρ.sumCongr s)

private theorem transport_range (ρ : Perm A) (e : A ↪ I) (s : Perm (Outside e)) (x : A) :
    transport ρ e s (e x) = e (ρ x) := by
  rw [← frame_inl,transport,permCongr_apply,Equiv.symm_apply_apply,sumCongr_apply,Sum.map_inl,frame_inl]

private theorem transport_outside (ρ : Perm A) (e : A ↪ I) (s : Perm (Outside e)) (x : Outside e) :
    transport ρ e s x.1 = (s x).1 := by
  rw [← frame_inr,transport,permCongr_apply,Equiv.symm_apply_apply,sumCongr_apply,Sum.map_inr,frame_inr]

private theorem range_iff (e : A ↪ I) (ρ : Perm A) (p : Perm I) (h : Semiconj e ρ p) (x : I) :
    x ∈ Set.range e ↔ p x ∈ Set.range e := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨ρ i,h i⟩
  · rintro ⟨i,hi⟩
    refine ⟨ρ.symm i, p.injective ?_⟩
    rw [← h,ρ.apply_symm_apply,hi]

private noncomputable def restrictOutside (e : A ↪ I) (ρ : Perm A) (p : Perm I)
    (h : Semiconj e ρ p) : Perm (Outside e) :=
  subtypeEquiv p fun x => not_congr (range_iff e ρ p h x)

private theorem transport_restrictOutside (e : A ↪ I) (ρ : Perm A) (p : Perm I)
    (h : Semiconj e ρ p) : transport ρ e (restrictOutside e ρ p h) = p := by
  ext x
  obtain ⟨x,rfl⟩ := (frame e).surjective x
  cases x with
  | inl i => rw [frame_inl,transport_range,h]
  | inr i => rw [frame_inr,transport_outside]; rfl

private theorem embedding_unique {ρ : Perm A} {a b : A} (hr : Rooted ρ a b)
    {p : Perm I} {e f : A ↪ I} (he : Semiconj e ρ p) (hf : Semiconj f ρ p)
    (ha : e a = f a) (hb : e b = f b) : e = f := by
  ext i
  obtain ⟨n,rfl⟩ | ⟨n,rfl⟩ := hr i
  · rw [(he.iterate_right n).eq,(hf.iterate_right n).eq,ha]
  · rw [(he.iterate_right n).eq,(hf.iterate_right n).eq,hb]

private noncomputable def encode (ρ : Perm A) (a b : A) :
    (Σ e : A ↪ I, Perm (Outside e)) → {w : MarkedPerm I // Fits ρ a b w}
  | ⟨e,r⟩ => ⟨⟨transport ρ e r,e a,e b⟩, e, (fun x => (transport_range ρ e r x).symm),rfl,rfl⟩

/-- A rooted cycle pattern leaves precisely an arbitrary permutation of the unused labels. -/
private noncomputable def extensionEquiv (ρ : Perm A) (a b : A) (h : Rooted ρ a b) :
    (Σ e : A ↪ I, Perm (Outside e)) ≃ {w : MarkedPerm I // Fits ρ a b w} := by
  apply Equiv.ofBijective (encode ρ a b)
  constructor
  · rintro ⟨e,r⟩ ⟨f,s⟩ he
    have hw := congrArg Subtype.val he
    have hp : transport ρ e r = transport ρ f s := congrArg MarkedPerm.perm hw
    have ha : e a = f a := congrArg MarkedPerm.first hw
    have hb : e b = f b := congrArg MarkedPerm.second hw
    have hf : e = f := embedding_unique h
      (fun x => (transport_range ρ e r x).symm)
      (fun x => (transport_range ρ f s x).symm.trans (congrFun (congrArg (fun p : Perm I => ⇑p) hp.symm) (f x))) ha hb
    subst f
    congr
    ext x
    rw [← transport_outside ρ e r, ← transport_outside ρ e s, hp]
  · rintro ⟨⟨p,d,q⟩,f⟩
    obtain ⟨e,hp,hd,hq⟩ := f
    refine ⟨⟨e,restrictOutside e ρ p hp⟩,?_⟩
    apply Subtype.ext
    change MarkedPerm.mk (transport ρ e (restrictOutside e ρ p hp)) (e a) (e b) = MarkedPerm.mk p d q
    rw [transport_restrictOutside,hd,hq]

/-- All feasible rooted pattern classes have one ambient factorial of realizations. -/
private theorem count_fits [Fintype A] [Fintype I] (ρ : Perm A) (a b : A) (h : Rooted ρ a b)
    (hcard : Fintype.card A ≤ Fintype.card I) :
    Nat.card {w : MarkedPerm I // Fits ρ a b w} = (Fintype.card I).factorial := by
  classical
  have hc (e : A ↪ I) : Fintype.card (Outside e) = Fintype.card I - Fintype.card A := by
    rw [Fintype.card_compl_set, Fintype.card_range e]
  rw [← Nat.card_congr (extensionEquiv (I := I) ρ a b h), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Fintype.card_perm, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    Fintype.card_embedding_eq]
  convert Nat.factorial_mul_descFactorial hcard using 1
  simp [mul_comm]

/-- The length of the cycle through a point. -/
noncomputable def period (p : Perm I) (x : I) : ℕ := minimalPeriod p x

private theorem period_pos [Finite I] (p : Perm I) (x : I) : 0 < period p x :=
  minimalPeriod_pos_of_mem_periodicPts (p.injective.mem_periodicPts x)

private theorem period_of_embedding {A : Type*} (s : Perm A) (p : Perm I)
    (e : A ↪ I) (h : Semiconj e s p) (x : A) : period p (e x) = period s x := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change p^[n] (e x) = e x ↔ s^[n] x = x
  rw [← (h.iterate_right n).eq]
  exact e.injective.eq_iff

private theorem rot (k : ℕ) (i : Fin k) (j : Fin k) : (finRotate k)^[i.val] j = j + i := by
  rw [← finCycle_eq_finRotate_iterate]
  rfl

private theorem rot_at {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (finRotate k)^[i.val] ⟨0,hk⟩ = i := by
  have := NeZero.of_pos hk
  rw [rot]
  exact zero_add i

private theorem rot_period {k : ℕ} (hk : 0 < k) : period (finRotate k) ⟨0,hk⟩ = k := by
  let z : Fin k := ⟨0,hk⟩
  have hz : 0 < period (finRotate k) z := period_pos _ _
  have hl : period (finRotate k) z ≤ k := by
    simpa [period] using (minimalPeriod_le_card (f := finRotate k) (x := z))
  change period (finRotate k) z = k
  by_contra hn
  have hlt : period (finRotate k) z < k := by omega
  have hi := rot_at hk ⟨period (finRotate k) z,hlt⟩
  rw [show (finRotate k)^[period (finRotate k) z] z = z from iterate_minimalPeriod] at hi
  exact hz.ne (congrArg Fin.val hi)

private theorem rot_next {k : ℕ} (hk : 0 < k) (i : Fin k) :
    (finRotate k i).val = (i.val+1) % k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [coe_finRotate]
    split
    · next h => rw [h,Fin.val_last,Nat.mod_self]
    · next h =>
      have : i.val < k := by
        have hne : i.val ≠ k := fun he => h (Fin.ext he)
        omega
      rw [Nat.mod_eq_of_lt (by omega)]

private def trail (p : Perm I) (x : I) (k : ℕ) (h : period p x = k) : Fin k ↪ I :=
  ⟨fun i => p^[i.val] x, fun i j he =>
    Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (by change i.val < period p x; rw [h]; exact i.isLt)
      (by change j.val < period p x; rw [h]; exact j.isLt)).mp he)⟩

private theorem trail_conj (p : Perm I) (x : I) (k : ℕ) (h : period p x = k) (hk : 0 < k) :
    Semiconj (trail p x k h) (finRotate k) p := by
  intro i
  change p^[((finRotate k i).val)] x = p (p^[i.val] x)
  rw [rot_next hk]
  have hm := iterate_mod_minimalPeriod_eq (f := p) (x := x) (n := i.val + 1)
  change p^[(i.val+1) % period p x] x = p^[i.val+1] x at hm
  rw [h, iterate_succ_apply'] at hm
  exact hm

/-- The marks have a fixed cycle length and directed gap. -/
def SameCycleGap (k h : ℕ) (w : MarkedPerm I) : Prop :=
  period w.perm w.first = k ∧ w.perm^[h] w.first = w.second

/-- The marks lie in distinct cycles with the specified ordered lengths. -/
def DistinctCycleLengths (k l : ℕ) (w : MarkedPerm I) : Prop :=
  period w.perm w.first = k ∧ period w.perm w.second = l ∧
    ∀ n : ℕ, w.perm^[n] w.first ≠ w.second

private theorem one_iff {k h : ℕ} (hk : 0 < k) (hh : h < k) (w : MarkedPerm I) :
    SameCycleGap k h w ↔ Fits (finRotate k) ⟨0,hk⟩ ⟨h,hh⟩ w := by
  constructor
  · rintro ⟨hp,hd⟩
    exact ⟨trail w.perm w.first k hp, trail_conj _ _ _ _ hk, rfl,hd⟩
  · rintro ⟨e,he,ha,hb⟩
    refine ⟨?_,?_⟩
    · rw [← ha,period_of_embedding _ _ _ he,rot_period]
    · rw [← ha,← hb,← (he.iterate_right h).eq, rot_at hk ⟨h,hh⟩]

private theorem count_one_pattern [Fintype I] (k h : ℕ) (hk : 0 < k) (hh : h < k) (hn : k ≤ Fintype.card I) :
    Nat.card {w : MarkedPerm I // SameCycleGap k h w} = (Fintype.card I).factorial := by
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (one_iff hk hh))]
  apply count_fits
  · exact fun i => Or.inl ⟨i.val,rot_at hk i⟩
  · simpa using hn

private theorem left_iter {A B : Type*} (s : Perm A) (t : Perm B) (x : A) (n : ℕ) :
    (s.sumCongr t)^[n] (Sum.inl x) = Sum.inl (s^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

private theorem right_iter {A B : Type*} (s : Perm A) (t : Perm B) (x : B) (n : ℕ) :
    (s.sumCongr t)^[n] (Sum.inr x) = Sum.inr (t^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

private theorem two_iff {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (w : MarkedPerm I) :
    DistinctCycleLengths k l w ↔ Fits ((finRotate k).sumCongr (finRotate l)) (Sum.inl ⟨0,hk⟩)
      (Sum.inr ⟨0,hl⟩) w := by
  constructor
  · rintro ⟨hp,hq,hd⟩
    let g := trail w.perm w.first k hp
    let f := trail w.perm w.second l hq
    have disj (i : Fin k) (j : Fin l) : g i ≠ f j := by
      intro he
      change w.perm^[i.val] w.first = w.perm^[j.val] w.second at he
      have he' := congrArg (w.perm^[l-j.val]) he
      rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel j.isLt.le] at he'
      have hback : w.perm^[l] w.second = w.second := hq ▸ iterate_minimalPeriod (f := w.perm) (x := w.second)
      exact hd _ (he'.trans hback)
    let e : Fin k ⊕ Fin l ↪ I := ⟨Sum.elim g f, by
      intro x y h
      cases x <;> cases y
      · exact congrArg Sum.inl (g.injective h)
      · exact (disj _ _ h).elim
      · exact (disj _ _ h.symm).elim
      · exact congrArg Sum.inr (f.injective h)⟩
    refine ⟨e,?_,rfl,rfl⟩
    intro i
    cases i with
    | inl i => exact trail_conj _ _ _ hp hk i
    | inr i => exact trail_conj _ _ _ hq hl i
  · rintro ⟨e,he,ha,hb⟩
    refine ⟨?_,?_,?_⟩
    · rw [← ha,period_of_embedding _ _ _ he]
      apply Eq.trans _ (rot_period hk)
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro n
      simp only [IsPeriodicPt,IsFixedPt,left_iter,Sum.inl.injEq]
    · rw [← hb,period_of_embedding _ _ _ he]
      apply Eq.trans _ (rot_period hl)
      apply minimalPeriod_eq_minimalPeriod_iff.mpr
      intro n
      simp only [IsPeriodicPt,IsFixedPt,right_iter,Sum.inr.injEq]
    · intro n
      rw [← ha,← hb,← (he.iterate_right n).eq,left_iter]
      exact e.injective.ne (by simp)

private theorem count_two_pattern [Fintype I] (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hn : k+l ≤ Fintype.card I) :
    Nat.card {w : MarkedPerm I // DistinctCycleLengths k l w} = (Fintype.card I).factorial := by
  rw [Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) (two_iff hk hl))]
  apply count_fits
  · intro i
    cases i with
    | inl i => exact Or.inl ⟨i.val,by rw [left_iter,rot_at]⟩
    | inr i => exact Or.inr ⟨i.val,by rw [right_iter,rot_at]⟩
  · simpa using hn

/-- Distinct marks in cycles of length at least three. -/
def Legal (w : MarkedPerm I) : Prop :=
  w.first ≠ w.second ∧ w.perm (w.perm w.first) ≠ w.first ∧
    w.perm (w.perm w.second) ≠ w.second

/-- The two predecessor–mark–successor triples have six distinct entries. -/
def Separate (w : MarkedPerm I) : Prop :=
  Function.Injective (fun v : Bool × Fin 3 =>
    let x := if v.1 then w.second else w.first
    if v.2 = 0 then w.perm.symm x else if v.2 = 1 then x else w.perm x)

private theorem period_two [Finite I] (p : Perm I) (x : I) :
    p (p x) ≠ x ↔ 3 ≤ period p x := by
  have hp := period_pos p x
  change ¬ IsPeriodicPt p 2 x ↔ _
  rw [isPeriodicPt_iff_minimalPeriod_dvd]
  change ¬ period p x ∣ 2 ↔ _
  constructor
  · intro hn
    by_contra! h
    have he : period p x = 1 ∨ period p x = 2 := by omega
    rcases he with e | e <;> simp [e] at hn
  · intro h hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega

private theorem period_inj {p : Perm I} {x : I} {i j : ℕ}
    (hi : i < period p x) (hj : j < period p x) :
    p^[i] x = p^[j] x ↔ i = j :=
  iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj

private theorem separate_forward_iff (w : MarkedPerm I) :
    Separate w ↔ Function.Injective (fun v : Bool × Fin 3 =>
      w.perm^[v.2.val] (if v.1 then w.second else w.first)) := by
  let f (v : Bool × Fin 3) :=
    let x := if v.1 then w.second else w.first
    if v.2 = 0 then w.perm.symm x else if v.2 = 1 then x else w.perm x
  have h : (fun v : Bool × Fin 3 => w.perm^[v.2.val] (if v.1 then w.second else w.first)) =
      w.perm ∘ f := by
    funext v
    rcases v with ⟨b,i⟩
    fin_cases i <;> simp [f, Function.iterate_succ_apply]
  rw [h]
  exact ⟨fun hs => w.perm.injective.comp hs, fun hs => fun _ _ he =>
    hs (congrArg w.perm he)⟩

private theorem separate_iff (w : MarkedPerm I) (hx : 3 ≤ period w.perm w.first)
    (hy : 3 ≤ period w.perm w.second) :
    Separate w ↔ ∀ i j : Fin 3, w.perm^[i.val] w.first ≠ w.perm^[j.val] w.second := by
  rw [separate_forward_iff]
  constructor
  · intro h i j he
    have hh := h (a₁ := (false,i)) (a₂ := (true,j)) he
    exact Bool.false_ne_true (congrArg Prod.fst hh)
  · intro h
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he
    · exact congrArg (Prod.mk false) (Fin.ext ((period_inj (by omega) (by omega)).mp he))
    · exact (h i j he).elim
    · exact (h j i he.symm).elim
    · exact congrArg (Prod.mk true) (Fin.ext ((period_inj (by omega) (by omega)).mp he))

private theorem period_at [Finite I] (w : MarkedPerm I) {k h : ℕ} (ho : SameCycleGap k h w) :
    period w.perm w.second = k := by
  rw [← ho.2,period,minimalPeriod_apply_iterate (w.perm.injective.mem_periodicPts _)]
  exact ho.1

private theorem one_separate [Finite I] {w : MarkedPerm I} {k h : ℕ} (hk : 3 ≤ k)
    (hkl : h < k) (ho : SameCycleGap k h w) :
    Separate w ↔ 3 ≤ h ∧ h + 3 ≤ k := by
  rw [separate_iff w (ho.1.symm ▸ hk) ((period_at w ho).symm ▸ hk)]
  constructor
  · intro hsep
    have hlt : 3 ≤ h := by
      by_contra! hlow
      exact hsep ⟨h,hlow⟩ 0 ho.2
    refine ⟨hlt,?_⟩
    by_contra! hu
    have he := hsep 0 ⟨k-h,by omega⟩
    change w.first ≠ w.perm^[k-h] w.second at he
    rw [← ho.2,← iterate_add_apply,Nat.sub_add_cancel hkl.le] at he
    have hc : w.perm^[period w.perm w.first] w.first = w.first := iterate_minimalPeriod
    rw [ho.1] at hc
    exact he hc.symm
  · rintro ⟨hl,hu⟩ i j he
    rw [← ho.2,← iterate_add_apply] at he
    have h' := (period_inj (by rw [ho.1]; omega) (by rw [ho.1]; omega)).mp he
    omega

private theorem two_separate {w : MarkedPerm I} {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (ht : DistinctCycleLengths k l w) : Separate w := by
  rw [separate_iff w (ht.1.symm ▸ hk) (ht.2.1.symm ▸ hl)]
  intro i j h
  have he := congrArg (w.perm^[l-j.val]) h
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega : j.val ≤ l)] at he
  exact ht.2.2 _ (he.trans (ht.2.1 ▸ iterate_minimalPeriod (f := w.perm) (x := w.second)))

/-- The same-cycle class has one ambient factorial of elements. Its two triples are
disjoint precisely when the two directed gaps are at least three. -/
theorem count_one [Fintype I] (k h : ℕ) (hk : 0 < k) (hh : h < k)
    (hn : k ≤ Fintype.card I) :
    Nat.card {w : MarkedPerm I // SameCycleGap k h w} = (Fintype.card I).factorial ∧
      (3 ≤ k → ∀ w : MarkedPerm I, SameCycleGap k h w → (Separate w ↔ 3 ≤ h ∧ h + 3 ≤ k)) :=
  ⟨count_one_pattern k h hk hh hn, fun h3 _ hw => one_separate h3 hh hw⟩

/-- A distinct-cycle class of feasible ordered lengths has one ambient factorial of
elements. If both cycles have length at least three, all members have disjoint triples. -/
theorem count_two [Fintype I] (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hn : k + l ≤ Fintype.card I) :
    Nat.card {w : MarkedPerm I // DistinctCycleLengths k l w} = (Fintype.card I).factorial ∧
      (3 ≤ k → 3 ≤ l → ∀ w : MarkedPerm I, DistinctCycleLengths k l w → Separate w) :=
  ⟨count_two_pattern k l hk hl hn, fun hk3 hl3 _ hw => two_separate hk3 hl3 hw⟩


variable [Fintype I]

private abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
private abbrev OneKey (n : ℕ) := {p : Pair n // ¬ p.val.2.val < 2}

private theorem card_pair (n : ℕ) : Nat.card (Pair n) = n.choose 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa only [univ_product_univ, card_univ, Fintype.card_fin] using
    (card_product_filter_lt (s := (univ : Finset (Fin n))))

private theorem card_oneKey (n : ℕ) (hn : 2 ≤ n) : Nat.card (OneKey n) = n.choose 2 - 1 := by
  classical
  have h : Nat.card {p : Pair n // p.val.2.val < 2} = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change 0 < 1; omega⟩, by change 1 < 2; omega⟩, ?_⟩
    rintro ⟨⟨⟨u,v⟩,huv⟩,hv⟩
    change u.val < v.val at huv
    change v.val < 2 at hv
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by change u.val = 0; omega)) (Fin.ext (by change v.val = 1; omega))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card, h, card_pair]

private theorem count_partition {X J : Type*} [Finite X] [Fintype J]
    (P : J → X → Prop) (Q : X → Prop) (c : ℕ)
    (cover : ∀ x, Q x → ∃! j, P j x)
    (valid : ∀ j x, P j x → Q x)
    (count : ∀ j, Nat.card {x // P j x} = c) :
    Nat.card {x // Q x} = Nat.card J * c := by
  let f : (Σ j, {x // P j x}) → {x // Q x} :=
    fun ⟨j,x⟩ => ⟨x.val, valid j x.val x.property⟩
  have hf : Bijective f := by
    constructor
    · rintro ⟨j,x⟩ ⟨k,y⟩ he
      have hxy : x.val = y.val := congrArg Subtype.val he
      obtain ⟨m,_,hm⟩ := cover x.val (valid j x.val x.property)
      have hjk : j = k := (hm j x.property).trans (hm k (hxy ▸ y.property)).symm
      subst k
      cases Subtype.ext hxy
      rfl
    · intro x
      obtain ⟨j,hj,_⟩ := cover x.val x.property
      exact ⟨⟨j,⟨x.val,hj⟩⟩,Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma, Nat.card_eq_fintype_card]
  simp_rw [count]
  simp

/-- The second mark is reached by a forward iterate from the first mark. -/
def InSameCycle (w : MarkedPerm I) : Prop := ∃ j : ℕ, w.perm^[j] w.first = w.second

private theorem same_coords (w : MarkedPerm I) (hw : Legal w) (hs : InSameCycle w) :
    ∃ k h : ℕ, 3 ≤ k ∧ k ≤ Fintype.card I ∧ 0 < h ∧ h < k ∧ SameCycleGap k h w := by
  let k := period w.perm w.first
  have hk : 3 ≤ k := (period_two w.perm w.first).mp hw.2.1
  have hn : k ≤ Fintype.card I := minimalPeriod_le_card
  obtain ⟨j,hj⟩ := hs
  let h := j % k
  have hlt : h < k := Nat.mod_lt j (by omega)
  have hh : w.perm^[h] w.first = w.second := iterate_mod_minimalPeriod_eq.trans hj
  have hp : 0 < h := by
    by_contra! hzero
    have he : h = 0 := by omega
    exact hw.1 (by simpa [he] using hh)
  exact ⟨k,h,hk,hn,hp,hlt,rfl,hh⟩

private theorem two_coords (w : MarkedPerm I) (hw : Legal w) (hn : ¬ InSameCycle w) :
    ∃ k l : ℕ, 3 ≤ k ∧ 3 ≤ l ∧ k+l ≤ Fintype.card I ∧ DistinctCycleLengths k l w := by
  let k := period w.perm w.first
  let l := period w.perm w.second
  have hk : 3 ≤ k := (period_two w.perm w.first).mp hw.2.1
  have hl : 3 ≤ l := (period_two w.perm w.second).mp hw.2.2
  have ht : DistinctCycleLengths k l w := ⟨rfl,rfl,fun j he => hn ⟨j,he⟩⟩
  obtain ⟨e,_,_,_⟩ := (two_iff (by omega) (by omega) w).mp ht
  exact ⟨k,l,hk,hl,by simpa using Fintype.card_le_of_injective e e.injective,ht⟩

private theorem legal_one {w : MarkedPerm I} {k h : ℕ} (hk : 3 ≤ k) (h0 : 0 < h)
    (hh : h < k) (hw : SameCycleGap k h w) : Legal w ∧ InSameCycle w := by
  refine ⟨⟨?_,(period_two _ _).mpr (hw.1.symm ▸ hk),
      (period_two _ _).mpr ((period_at w hw).symm ▸ hk)⟩,h,hw.2⟩
  intro he
  have ha := (period_inj (by rw [hw.1]; omega) (by rw [hw.1]; exact hh)).mp
    (show w.perm^[0] w.first = w.perm^[h] w.first from he.trans hw.2.symm)
  omega

private theorem legal_two {w : MarkedPerm I} {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l)
    (hw : DistinctCycleLengths k l w) : Legal w ∧ ¬ InSameCycle w :=
  ⟨⟨hw.2.2 0,(period_two _ _).mpr (hw.1.symm ▸ hk),
    (period_two _ _).mpr (hw.2.1.symm ▸ hl)⟩, fun ⟨j,hj⟩ => hw.2.2 j hj⟩

omit [Fintype I] in
private theorem one_unique {k h k' h' : ℕ} {w : MarkedPerm I}
    (hh : h < k) (hh' : h' < k') (ho : SameCycleGap k h w) (ho' : SameCycleGap k' h' w) :
    k = k' ∧ h = h' :=
  ⟨ho.1.symm.trans ho'.1,(period_inj (ho.1.symm ▸ hh) (ho'.1.symm ▸ hh')).mp
    (ho.2.trans ho'.2.symm)⟩

private theorem count_same (hn : 2 ≤ Fintype.card I) :
    Nat.card {w : MarkedPerm I // Legal w ∧ InSameCycle w} =
      ((Fintype.card I).choose 2 - 1) * (Fintype.card I).factorial := by
  classical
  let n := Fintype.card I
  let P (p : OneKey n) := SameCycleGap (p.val.val.2.val+1) (p.val.val.1.val+1) (I := I)
  have shape (p : OneKey n) : 3 ≤ p.val.val.2.val+1 ∧
      p.val.val.1.val+1 < p.val.val.2.val+1 ∧ p.val.val.2.val+1 ≤ n :=
    ⟨by have := p.property; omega,
      Nat.succ_lt_succ p.val.property, p.val.val.2.isLt⟩
  rw [← card_oneKey n hn]
  apply count_partition P
  · intro w ⟨hw,hs⟩
    obtain ⟨k,h,hk,hkn,h0,hh,ho⟩ := same_coords w hw hs
    let p : OneKey n := ⟨⟨(⟨h-1,by omega⟩,⟨k-1,by omega⟩), by
      change h-1 < k-1; omega⟩, by change ¬ k-1 < 2; omega⟩
    have hp : P p w := by
      change SameCycleGap (k-1+1) (h-1+1) w
      simpa [show k-1+1 = k by omega, show h-1+1 = h by omega] using ho
    refine ⟨p,hp,fun p' hp' => ?_⟩
    obtain ⟨he,he'⟩ := one_unique (shape p').2.1 (shape p).2.1 hp' hp
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact fun p w hp => legal_one (shape p).1 (Nat.zero_lt_succ _) (shape p).2.1 hp
  · exact fun p => (count_one _ _ (Nat.zero_lt_succ _) (shape p).2.1 (shape p).2.2).1

private theorem count_same_sep :
    Nat.card {w : MarkedPerm I // (Legal w ∧ InSameCycle w) ∧ Separate w} =
      (Fintype.card I - 4).choose 2 * (Fintype.card I).factorial := by
  classical
  let n := Fintype.card I
  let P (p : Pair (n-4)) := SameCycleGap (p.val.2.val+5) (p.val.1.val+3) (I := I)
  have shape (p : Pair (n-4)) : p.val.1.val+3+3 ≤ p.val.2.val+5 ∧ p.val.2.val+5 ≤ n := by
    have h : p.val.1.val < p.val.2.val := p.property
    have hb := p.val.2.isLt
    omega
  have lt' (p : Pair (n-4)) : p.val.1.val+3 < p.val.2.val+5 := by have := (shape p).1; omega
  rw [← card_pair (n-4)]
  apply count_partition P
  · intro w ⟨⟨hw,hs⟩,hsep⟩
    obtain ⟨k,h,hk,hkn,h0,hh,ho⟩ := same_coords w hw hs
    obtain ⟨h3,hk3⟩ := (one_separate hk hh ho).mp hsep
    let p : Pair (n-4) := ⟨(⟨h-3,by omega⟩,⟨k-5,by omega⟩), by
      change h-3 < k-5; omega⟩
    have hp : P p w := by
      change SameCycleGap (k-5+5) (h-3+3) w
      simpa [show k-5+5 = k by omega, show h-3+3 = h by omega] using ho
    refine ⟨p,hp,fun p' hp' => ?_⟩
    obtain ⟨he,he'⟩ := one_unique (lt' p') (lt' p) hp' hp
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p w hp
    exact ⟨legal_one (by omega) (by omega) (lt' p) hp,
      (one_separate (by omega) (lt' p) hp).mpr ⟨by omega,(shape p).1⟩⟩
  · exact fun p => (count_one _ _ (by omega) (lt' p) (shape p).2).1

private theorem count_different :
    Nat.card {w : MarkedPerm I // Legal w ∧ ¬ InSameCycle w} =
      (Fintype.card I - 4).choose 2 * (Fintype.card I).factorial := by
  classical
  let n := Fintype.card I
  let P (p : Pair (n-4)) := DistinctCycleLengths (p.val.1.val+3) (p.val.2.val-p.val.1.val+2) (I := I)
  have shape (p : Pair (n-4)) : 3 ≤ p.val.2.val-p.val.1.val+2 ∧
      p.val.1.val+3+(p.val.2.val-p.val.1.val+2) ≤ n := by
    have h : p.val.1.val < p.val.2.val := p.property
    have hb := p.val.2.isLt
    omega
  rw [← card_pair (n-4)]
  apply count_partition P
  · intro w ⟨hw,hn⟩
    obtain ⟨k,l,hk,hl,hkn,ht⟩ := two_coords w hw hn
    let p : Pair (n-4) := ⟨(⟨k-3,by omega⟩,⟨k+l-5,by omega⟩), by
      change k-3 < k+l-5; omega⟩
    have hp : P p w := by
      change DistinctCycleLengths (k-3+3) (k+l-5-(k-3)+2) w
      simpa [show k-3+3 = k by omega,show k+l-5-(k-3)+2 = l by omega] using ht
    refine ⟨p,hp,fun p' hp' => ?_⟩
    have he := (hp'.1.symm.trans hp.1)
    have he' := (hp'.2.1.symm.trans hp.2.1)
    have hpp : p.val.1.val < p.val.2.val := p.property
    have hpp' : p'.val.1.val < p'.val.2.val := p'.property
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact fun p w hp => legal_two (by omega) (shape p).1 hp
  · exact fun p => (count_two _ _ (by omega) (by have := (shape p).1; omega) (shape p).2).1


private theorem card_split {X : Type*} [Finite X] (P Q : X → Prop) :
    Nat.card {x // P x} = Nat.card {x // P x ∧ Q x} + Nat.card {x // P x ∧ ¬ Q x} := by
  classical
  let R : {x // P x} → Prop := fun x => Q x.val
  let e : {x // R x} ≃ {x // P x ∧ Q x} :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
      fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  let f : {x // ¬ R x} ≃ {x // P x ∧ ¬ Q x} :=
    ⟨fun x => ⟨x.val.val, x.val.property, x.property⟩,
      fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr e, ← Nat.card_congr f, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl R).symm

private theorem different_separate (w : MarkedPerm I) (hw : Legal w ∧ ¬ InSameCycle w) :
    Separate w := by
  obtain ⟨_,_,hk,hl,_,ht⟩ := two_coords w hw.1 hw.2
  exact two_separate hk hl ht

private theorem choose_twice (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    apply Nat.mul_div_cancel'
    rw [Nat.mul_comm]
    exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

private theorem count_arithmetic (n : ℕ) (hn : 4 ≤ n) :
    n.choose 2 - 1 + (n-4).choose 2 = n*n + 9 - 5*n := by
  rcases eq_or_lt_of_le hn with rfl | h
  · decide
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5 ≤ n)
  have h := choose_twice (5+m)
  have h' := choose_twice (5+m-4)
  have ha : 5 + m - 1 = m + 4 := by omega
  have hb : 5 + m - 4 = m + 1 := by omega
  rw [ha] at h
  rw [hb, show m+1-1=m by omega] at h'
  rw [hb]
  have hpos : 1 ≤ (5+m).choose 2 := by
    have he : (5+m)*(m+4) = m*m+9*m+20 := by ring
    omega
  have hmul : 5*(5+m) ≤ (5+m)*(5+m) := Nat.mul_le_mul_right _ (by omega)
  have hpoly :
      (5+m)*(m+4) + (m+1)*m + 10*(5+m) = 2*((5+m)*(5+m)) + 20 := by ring
  omega

/-- Counts all legal pairs and the separated same-cycle and distinct-cycle pairs. -/
theorem total_counts (hn : 4 ≤ Fintype.card I) :
    let n := Fintype.card I
    Nat.card {w : MarkedPerm I // Legal w} = n.factorial * (n*n + 9 - 5*n) ∧
    Nat.card {w : MarkedPerm I // Legal w ∧ Separate w} = n.factorial * (n-5) * (n-4) ∧
    Nat.card {w : MarkedPerm I // Legal w ∧ InSameCycle w} = (n.choose 2 - 1) * n.factorial ∧
    Nat.card {w : MarkedPerm I // Legal w ∧ ¬ InSameCycle w} = (n-4).choose 2 * n.factorial ∧
    Nat.card {w : MarkedPerm I // (Legal w ∧ InSameCycle w) ∧ Separate w} =
      (n-4).choose 2 * n.factorial ∧
    Nat.card {w : MarkedPerm I // (Legal w ∧ ¬ InSameCycle w) ∧ Separate w} =
      (n-4).choose 2 * n.factorial := by
  dsimp only
  let n := Fintype.card I
  have hdiff : Nat.card {w : MarkedPerm I // (Legal w ∧ ¬ InSameCycle w) ∧ Separate w} =
      (n-4).choose 2 * n.factorial := by
    have e := Equiv.subtypeEquiv (Equiv.refl (MarkedPerm I))
      (p := fun w => (Legal w ∧ ¬ InSameCycle w) ∧ Separate w) (q := fun w => Legal w ∧ ¬ InSameCycle w)
      (fun w => show ((Legal w ∧ ¬ InSameCycle w) ∧ Separate w) ↔ Legal w ∧ ¬ InSameCycle w from
        ⟨And.left,fun h => ⟨h,different_separate w h⟩⟩)
    exact (Nat.card_congr e).trans count_different
  refine ⟨?_,?_,count_same (by omega),count_different,count_same_sep,hdiff⟩
  · rw [card_split Legal InSameCycle, count_same (by omega), count_different, ← Nat.add_mul,
      count_arithmetic _ hn, Nat.mul_comm]
  · rw [card_split (fun w => Legal w ∧ Separate w) InSameCycle]
    have permute (p : MarkedPerm I → Prop) :
        Nat.card {w : MarkedPerm I // (Legal w ∧ Separate w) ∧ p w} =
          Nat.card {w : MarkedPerm I // (Legal w ∧ p w) ∧ Separate w} :=
      Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _)
        (fun _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩))
    rw [permute,permute,count_same_sep,hdiff,← Nat.add_mul,← Nat.two_mul,choose_twice,
      show n-4-1 = n-5 by omega]
    dsimp only [n]; ac_rfl

end D5.S3.Combinatorics.Permutations.MarkedCycleCount
