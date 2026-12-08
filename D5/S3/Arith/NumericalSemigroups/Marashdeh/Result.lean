/- GID: D5/S3/Arith/NumericalSemigroups/Marashdeh/Result
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/Marashdeh/Result
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marashdeh's type inequality for conductor at most three times the multiplicity. -/
import D5.S3.Arith.NumericalSemigroups.Marashdeh.ConductorCases
import D5.S3.Arith.NumericalSemigroups.Marashdeh.HighCharge
import D5.S3.Arith.NumericalSemigroups.Marashdeh.WideCharge

set_option autoImplicit false

open scoped BigOperators

open ArslanInce (apery)

namespace Marashdeh

private structure MixedOffsets {S : AddSubmonoid ℕ} (P : Parameters S) where
  d : ℕ
  last : ℕ
  conductor_eq : P.conductor = 2 * P.m + d
  last_eq : P.last = 2 * P.m + last
  last_pos : 0 < last
  d_le : d ≤ P.m

namespace MixedOffsets

variable {S : AddSubmonoid ℕ} {P : Parameters S} (M : MixedOffsets P)

private def First (j : ℕ) : Prop := j ≤ M.last ∧ P.m + j ∈ S
private def Second (P : Parameters S) (j : ℕ) : Prop := 2 * P.m + j ∈ S
private def FirstSum (j : ℕ) : Prop := ∃ p q, M.First p ∧ M.First q ∧ j = p + q
private def Good (y : ℕ) : Prop := ∀ h, M.First h → Second P (y + h)
private def Mixed (i : ℕ) : Prop :=
  M.last < i ∧ i < M.d ∧ ∃ p q, M.First p ∧ q ≤ M.last ∧ Second P q ∧ i = p + q

private theorem last_lt_d : M.last < M.d := by
  have := P.last_lt_F
  have := M.last_eq
  have := M.conductor_eq
  unfold Parameters.conductor at *
  omega

private theorem first_zero : M.First 0 := ⟨Nat.zero_le _, by simpa using P.m_mem⟩

private theorem second_of_first {j : ℕ} (h : M.First j) : Second P j := by
  change 2 * P.m + j ∈ S
  rw [show 2 * P.m + j = (P.m + j) + P.m by omega]
  exact S.add_mem h.2 P.m_mem

private theorem sum_second {p q : ℕ} (hp : M.First p) (hq : M.First q) :
    Second P (p + q) := by
  change 2 * P.m + (p + q) ∈ S
  rw [show 2 * P.m + (p + q) = (P.m + p) + (P.m + q) by omega]
  exact S.add_mem hp.2 hq.2

private theorem le_last_of_second {j : ℕ} (hjd : j < M.d) (hj : Second P j) :
    j ≤ M.last := by
  have hce := M.conductor_eq
  unfold Parameters.conductor at hce
  have := P.le_last (show 2 * P.m + j ≤ P.F by omega) hj
  have := M.last_eq
  omega

private theorem exists_max_first_below (k : ℕ) :
    ∃ a, M.First a ∧ a ≤ k ∧ ∀ j, M.First j → j ≤ k → j ≤ a := by
  classical
  let pool := (Finset.range (k + 1)).filter M.First
  have hne : pool.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    M.first_zero⟩⟩
  have ha := Finset.mem_filter.mp (pool.max'_mem hne)
  exact ⟨pool.max' hne, ha.2, by have := Finset.mem_range.mp ha.1; omega,
    fun j hj hk => pool.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj⟩)⟩

private theorem not_good_iff {y : ℕ} : ¬ M.Good y ↔
    ∃ h, M.First h ∧ ¬ Second P (y + h) := by
  classical
  simp [Good, not_forall]

private def FirstTarget (y : ℕ) : Prop :=
  0 < y ∧ y ≤ M.last ∧ (M.First y ∨ M.Good y)

private def PrimitiveTarget (x : ℕ) : Prop :=
  0 < x ∧ x ≤ M.last ∧ Second P x ∧ ¬ M.FirstSum x

private def PairTarget (j s : ℕ) : Prop :=
  ¬ Second P j ∧ Second P s ∧ j < s ∧ s < M.last

private theorem first_primitive {y : ℕ} (hy : 0 < y) (hf : M.First y) :
    P.m + y ∈ P.availablePrimitives := by
  have hm := M.d_le
  have hl := M.last_lt_d
  have hyl := hf.1
  have hlast := M.last_eq
  refine P.mem_availablePrimitives.mpr ⟨⟨hf.2, by omega, ?_⟩, by omega, ?_⟩
  · rintro ⟨p, q, hp, hq, hpp, hqp, he⟩
    have := P.m_le hpp hp
    have := P.m_le hqp hq
    omega
  · intro h
    have := (P.mem_terminalLifts.mp h).1
    omega

private theorem first_pair {y : ℕ} (hy : y ≤ M.last) (hf : ¬ M.First y) (hg : M.Good y) :
    (P.m + y, 2 * P.m) ∈ P.dPrime := by
  have hm := M.d_le
  have hl := M.last_lt_d
  have hlast := M.last_eq
  have hpos := M.last_pos
  have hce := M.conductor_eq
  refine P.mem_dPrime.mpr
    ⟨⟨fun h => hf ⟨hy, h⟩, ?_⟩, (by simpa [Second] using M.second_of_first M.first_zero),
      by omega, by omega⟩
  intro s hs hmem
  by_cases hb : P.conductor ≤ (P.m + y) + s
  · exact P.mem_of_conductor_le hb
  have hms := P.m_le hs hmem
  let h := s - P.m
  have he : s = P.m + h := by omega
  have hd : h < M.d := by omega
  have ha : M.First h := ⟨M.le_last_of_second hd (by
    change 2 * P.m + h ∈ S
    rw [show 2 * P.m + h = s + P.m by omega]
    exact S.add_mem hmem P.m_mem), he ▸ hmem⟩
  have hsum : 2 * P.m + (y + h) ∈ S := hg h ha
  rwa [show (P.m + y) + s = 2 * P.m + (y + h) by omega]

private theorem second_primitive {x : ℕ} (hx : M.PrimitiveTarget x) :
    2 * P.m + x ∈ P.availablePrimitives := by
  obtain ⟨hpos, hxl, hmem, hn⟩ := hx
  have hlast := M.last_eq
  have hm := P.m_pos
  refine P.mem_availablePrimitives.mpr ⟨⟨hmem, by omega, ?_⟩, by omega, ?_⟩
  · rintro ⟨p, q, hp, hq, hpp, hqp, he⟩
    have hp_m := P.m_le hpp hp
    have hq_m := P.m_le hqp hq
    let a := p - P.m
    let b := q - P.m
    have ha : P.m + a = p := by omega
    have hb : P.m + b = q := by omega
    exact hn ⟨a, b, ⟨by omega, ha ▸ hp⟩, ⟨by omega, hb ▸ hq⟩, by omega⟩
  · intro h
    have := (P.mem_terminalLifts.mp h).1
    omega

private inductive OffsetTarget where
  | first (y : ℕ)
  | primitive (x : ℕ)
  | pair (j s : ℕ)

private def Valid : OffsetTarget → Prop
  | .first y => M.FirstTarget y
  | .primitive x => M.PrimitiveTarget x
  | .pair j s => M.PairTarget j s

private theorem exists_realization :
    Nonempty ({t : OffsetTarget // M.Valid t} ↪
      {t : ↥P.availablePrimitives ⊕ ↥P.dPrime // P.IsLowTarget M.d t}) := by
  classical
  have hdm := M.d_le
  have hld := M.last_lt_d
  have hlast := M.last_eq
  have hce := M.conductor_eq
  let realize : {t : OffsetTarget // M.Valid t} →
      {t : ↥P.availablePrimitives ⊕ ↥P.dPrime // P.IsLowTarget M.d t} := by
    rintro ⟨t, ht⟩
    cases t with
    | first y =>
      obtain ⟨hy, hyl, hroute⟩ := (show M.FirstTarget y from ht)
      exact if hf : M.First y then
        ⟨.inl ⟨_, M.first_primitive hy hf⟩, Or.inl (by change P.m + y < P.m + M.d; omega)⟩
      else
        ⟨.inr ⟨_, M.first_pair hyl hf (hroute.resolve_left hf)⟩, Or.inl ⟨by change P.m + y < P.m + M.d; omega, rfl⟩⟩
    | primitive x =>
      have hx := (show M.PrimitiveTarget x from ht).1
      exact ⟨.inl ⟨_, M.second_primitive ht⟩, Or.inr (by change 2 * P.m < 2 * P.m + x; omega)⟩
    | pair j s =>
      obtain ⟨hj, hs, hjs, hsl⟩ := (show M.PairTarget j s from ht)
      have hc : P.conductor ≤ 3 * P.m + j := by omega
      exact ⟨.inr ⟨_, P.mem_dPrime_of_secondLayer hj hs hjs (by omega) hc⟩,
        Or.inr (by change 2 * P.m < 2 * P.m + s; omega)⟩
  let decode : (↥P.availablePrimitives ⊕ ↥P.dPrime) → OffsetTarget
    | .inl p => if p.val < 2 * P.m then .first (p.val - P.m)
        else .primitive (p.val - 2 * P.m)
    | .inr pair => if pair.val.2 = 2 * P.m then .first (pair.val.1 - P.m)
        else .pair (pair.val.1 - 2 * P.m) (pair.val.2 - 2 * P.m)
  have recover (t : {t : OffsetTarget // M.Valid t}) : decode (realize t).val = t.val := by
    obtain ⟨t, ht⟩ := t
    cases t with
    | first y =>
      have hy := (show M.FirstTarget y from ht).2.1
      have hlt : P.m + y < 2 * P.m := by omega
      by_cases hf : M.First y <;> simp [realize, decode, hf, hlt]
    | primitive x =>
      have h : ¬ (2 * P.m + x < 2 * P.m) := by omega
      simp [realize, decode, h]
    | pair j s =>
      have hs := (show M.PairTarget j s from ht).2.2.1
      have h : s ≠ 0 := by omega
      simp [realize, decode, h]
  exact ⟨⟨realize, fun t t' h => Subtype.ext ((recover t).symm.trans ((congrArg
    (fun v => decode v.val) h).trans (recover t')))⟩⟩

/-- The shift on each route recovers the source offset. The three target
constructors give disjoint images after realization in the semigroup. -/
private theorem combine {firstShift otherShift : ℕ} {PairDomain : ℕ → Prop}
    (assign : {x : ℕ // PairDomain x} → ℕ × ℕ)
    (valid : ∀ x, M.PairTarget (assign x).1 (assign x).2)
    (inj : Function.Injective assign)
    (cover : ∀ i, M.Mixed i →
      (∃ y, i = firstShift + y ∧ M.FirstTarget y) ∨
      (∃ x, i = otherShift + x ∧ M.PrimitiveTarget x) ∨
      (∃ x, i = otherShift + x ∧ PairDomain x)) :
    Nonempty ({i : ℕ // M.Mixed i} ↪ {t : OffsetTarget // M.Valid t}) := by
  classical
  let recover : OffsetTarget → ℕ
    | .first y => firstShift + y
    | .primitive x => otherShift + x
    | .pair j s => otherShift + if h : ∃ x, assign x = (j, s) then (Classical.choose h).val else 0
  have pair_recover (x : {x : ℕ // PairDomain x}) :
      recover (.pair (assign x).1 (assign x).2) = otherShift + x.val := by
    have h : ∃ y, assign y = ((assign x).1, (assign x).2) := ⟨x, rfl⟩
    have he : Classical.choose h = x := inj (Classical.choose_spec h)
    change otherShift + (if h : ∃ y, assign y = ((assign x).1, (assign x).2)
      then (Classical.choose h).val else 0) = otherShift + x.val
    rw [dite_eq_left h, he]
  have existsTarget (i : {i : ℕ // M.Mixed i}) :
      ∃ t : {t : OffsetTarget // M.Valid t}, recover t.val = i.val := by
    rcases cover i i.property with ⟨y, he, hy⟩ | ⟨x, he, hx⟩ | ⟨x, he, hx⟩
    · exact ⟨⟨.first y, hy⟩, he.symm⟩
    · exact ⟨⟨.primitive x, hx⟩, he.symm⟩
    · exact ⟨⟨.pair _ _, valid ⟨x, hx⟩⟩, (pair_recover ⟨x, hx⟩).trans he.symm⟩
  refine ⟨⟨fun i => Classical.choose (existsTarget i), ?_⟩⟩
  intro i j eq
  apply Subtype.ext
  exact (Classical.choose_spec (existsTarget i)).symm.trans
    ((congrArg (fun t : {t : OffsetTarget // M.Valid t} => recover t.val) eq).trans
      (Classical.choose_spec (existsTarget j)))

/-- At narrow offset, ordinary pairs preserve the difference between the
largest offset and the first-layer gap. A pair ending at the last offset is
replaced using the second summand of the mixed decomposition. -/
private inductive NarrowPair (M : MixedOffsets P) (a y : ℕ) : ℕ → ℕ → Prop
  | ordinary {h : ℕ} (gap : ¬ M.First y) (member : M.First h)
      (missing : ¬ Second P (y + h)) (beforeLast : a + h < M.last) :
      NarrowPair M a y (y + h) (a + h)
  | replacement {p q : ℕ} (edge : M.last = 2 * a) (member : M.First p)
      (second : Second P q) (sum : M.last + y = p + q) (missing : ¬ Second P (a + y))
      (lo : a + y < q) (hi : q < M.last) :
      NarrowPair M a y (a + y) q

private theorem narrow_pair_unique {a y z j s j' s' : ℕ}
    (left : M.NarrowPair a y j s) (right : M.NarrowPair a z j' s')
    (hj : j = j') (hs : s = s') : y = z := by
  cases left <;> cases right
  case ordinary.ordinary => omega
  case replacement.replacement => omega
  case ordinary.replacement =>
    rename_i h gap _ _ _ p edge member _ sum _ _ _
    have he : y = p := by omega
    exact (gap (he ▸ member)).elim
  case replacement.ordinary =>
    rename_i p edge member _ sum _ _ _ h gap _ _ _
    have he : z = p := by omega
    exact (gap (he ▸ member)).elim

private theorem narrow_embedding {a : ℕ} (ha : M.First a)
    (top : ∀ h, M.First h → h ≤ a) (narrow : 2 * a ≤ M.last) :
    Nonempty ({i : ℕ // M.Mixed i} ↪ {t : OffsetTarget // M.Valid t}) := by
  classical
  let NeedsPair := fun y => 0 < y ∧ y ≤ a ∧ ¬ M.First y ∧ ¬ M.Good y ∧ M.Mixed (M.last + y)
  have supported (y : {y : ℕ // NeedsPair y}) :
      ∃ pair : ℕ × ℕ, M.NarrowPair a y.val pair.1 pair.2 := by
    obtain ⟨_, hy, gap, bad, _, _, p, q, hp, hql, hq, sum⟩ := y.property
    obtain ⟨h, hh, missing⟩ := M.not_good_iff.mp bad
    have hha := top h hh
    by_cases hlast : a + h < M.last
    · exact ⟨(_, _), .ordinary gap hh missing hlast⟩
    have he : h = a := by omega
    subst h
    have hqp : q < M.last := by
      by_contra! h
      have e : y.val = p := by omega
      exact gap (e ▸ hp)
    have hpa : p < a := by
      have h := top p hp
      by_contra! h'
      have e : q = y.val + a := by omega
      exact missing (e ▸ hq)
    exact ⟨(_, _), .replacement (by omega) hp hq sum
      (by simpa [Nat.add_comm] using missing) (by omega) hqp⟩
  let assign (y : {y : ℕ // NeedsPair y}) := Classical.choose (supported y)
  have charge (y : {y : ℕ // NeedsPair y}) :
      M.NarrowPair a y.val (assign y).1 (assign y).2 := Classical.choose_spec (supported y)
  apply M.combine (firstShift := M.last) (otherShift := M.last) assign
  · intro y
    have hy := y.property.2.1
    have c := charge y
    generalize (assign y).1 = j at c ⊢
    generalize (assign y).2 = s at c ⊢
    cases c with
    | ordinary gap member missing beforeLast =>
      have hya : y.val < a := lt_of_le_of_ne hy (fun e => gap (e.symm ▸ ha))
      exact ⟨missing, M.sum_second ha member, by omega, beforeLast⟩
    | replacement edge member second sum missing lo hi =>
      exact ⟨missing, second, lo, hi⟩
  · intro y z eq
    exact Subtype.ext (M.narrow_pair_unique (charge y) (charge z)
      (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  · intro i hi
    have mixed := hi
    obtain ⟨hil, _, p, q, hp, hq, _, sum⟩ := hi
    have hpa := top p hp
    let y := i - M.last
    have he : i = M.last + y := by omega
    have hy : 0 < y := by omega
    have hya : y ≤ a := by omega
    by_cases hf : M.First y
    · exact Or.inl ⟨y, he, hy, by omega, Or.inl hf⟩
    by_cases hg : M.Good y
    · exact Or.inl ⟨y, he, hy, by omega, Or.inr hg⟩
    exact Or.inr (Or.inr ⟨y, he, hy, hya, hf, hg, he ▸ mixed⟩)

/-- The wide branch reuses the pair injection at positive width. At width zero,
every missing offset is paired with the second summand of its mixed lift. -/
private theorem wide_embedding {a k : ℕ} (ha : M.First a)
    (top : ∀ h, M.First h → h ≤ a) (width : M.last = a + k) (wide : M.d ≤ 2 * a) :
    Nonempty ({i : ℕ // M.Mixed i} ↪ {t : OffsetTarget // M.Valid t}) := by
  classical
  obtain ⟨u, hu, huk, htop⟩ := M.exists_max_first_below k
  obtain ⟨v, hv, hvk, hbelow⟩ := M.exists_max_first_below (k - 1)
  let D : WideOffsets :=
    { first := M.First
      second := Second P
      largest := a
      width := k
      smallMax := u
      belowWidthMax := v
      largest_mem := ha
      largest_second := M.second_of_first ha
      smallMax_mem := hu
      smallMax_le := huk
      belowWidthMax_mem := hv
      belowWidthMax_lt := fun _ => by omega
      belowWidth_bound := fun hp hk => hbelow _ hp (by omega)
      sums := fun hp hq _ => M.sum_second hp hq }
  let PairDomain := fun x =>
    if k = 0 then ¬ Second P x ∧ M.Mixed (a + x) else D.NeedsPair x
  have no_sum_in_window {x : ℕ} (hxl : M.last < a + x) (hxd : a + x < M.d) :
      ¬ M.First x := by
    intro hx
    exact (Nat.not_le_of_gt hxl) (M.le_last_of_second hxd (M.sum_second ha hx))
  have assign_exists :
      ∃ assign : {x : ℕ // PairDomain x} → ℕ × ℕ,
        (∀ x, M.PairTarget (assign x).1 (assign x).2) ∧ Function.Injective assign := by
    by_cases hk : k = 0
    · have choose_second (x : {x : ℕ // PairDomain x}) : ∃ q, M.PairTarget x.val q := by
        have ⟨gap, mixed⟩ : ¬ Second P x.val ∧ M.Mixed (a + x.val) := by
          simpa only [PairDomain, ite_eq_left hk] using x.property
        obtain ⟨hxl, hxd, p, q, hp, hql, hq, sum⟩ := mixed
        have hx := no_sum_in_window hxl hxd
        have hp_le := top p hp
        have hq_lt : q < M.last := by
          by_contra! h
          have he : x.val = p := by omega
          exact hx (he ▸ hp)
        exact ⟨q, gap, hq, lt_of_le_of_ne (by omega) (fun he => gap (he ▸ hq)), hq_lt⟩
      exact ⟨fun x => (x.val, Classical.choose (choose_second x)),
        fun x => Classical.choose_spec (choose_second x), fun _ _ eq =>
          Subtype.ext (congrArg Prod.fst eq)⟩
    · obtain ⟨assign, valid, inj⟩ := D.exists_injective_pair_charge
      let toWide (x : {x : ℕ // PairDomain x}) : {x : ℕ // D.NeedsPair x} :=
        ⟨x.val, by simpa only [PairDomain, ite_eq_right hk] using x.property⟩
      refine ⟨assign ∘ toWide, ?_, ?_⟩
      · intro x
        obtain ⟨hj, hs, hjs, hsl⟩ := valid (toWide x)
        change (assign (toWide x)).2 < a + k at hsl
        exact ⟨hj, hs, hjs, width.symm ▸ hsl⟩
      · intro x x' he
        exact Subtype.ext (congrArg (fun y : {y : ℕ // D.NeedsPair y} => y.val) (inj _ _ he))
  obtain ⟨assign, valid, inj⟩ := assign_exists
  apply M.combine (firstShift := a + u) (otherShift := a) assign valid inj
  intro i hi
  have ⟨hil, hid, _⟩ := hi
  let x := i - a
  have he : i = a + x := by omega
  have hxk : k < x := by omega
  have hxa : x < a := by omega
  have hxd : a + x < M.d := by omega
  have hx := no_sum_in_window (show M.last < a + x by omega) hxd
  by_cases hxB : Second P x
  · by_cases hxsum : M.FirstSum x
    · obtain ⟨p, q, hp, hq, sum⟩ := hxsum
      have small {b : ℕ} (hb : M.First b) (hbx : b ≤ x) : b ≤ k := by
        have hle := M.le_last_of_second (show a + b < M.d by omega) (M.sum_second ha hb)
        omega
      have hpk := small hp (by omega)
      have hqk := small hq (by omega)
      have hpu := htop p hp hpk
      have hqu := htop q hq hqk
      let y := x - u
      have hshift : x = u + y := by omega
      have hyp : 0 < y := by omega
      have hyu : y ≤ u := by omega
      by_cases hyA : M.First y
      · exact Or.inl ⟨y, by omega, hyp, by omega, Or.inl hyA⟩
      by_cases hyGood : M.Good y
      · exact Or.inl ⟨y, by omega, hyp, by omega, Or.inr hyGood⟩
      have hyu' : y < u := lt_of_le_of_ne hyu (fun eq => hyA (eq ▸ hu))
      obtain ⟨h, hh, hmissing⟩ := M.not_good_iff.mp hyGood
      have hk : k ≠ 0 := by omega
      refine Or.inr (Or.inr ⟨x, he, ?_⟩)
      simp only [PairDomain, ite_eq_right hk]
      exact Or.inr ⟨y, h, ⟨hshift, hyp, hyu', hyA, p, q, hp, hq, hpk, hqk, sum⟩,
        hh, hmissing, top h hh⟩
    · exact Or.inr (Or.inl ⟨x, he, by omega, by omega, hxB, hxsum⟩)
  · refine Or.inr (Or.inr ⟨x, he, ?_⟩)
    by_cases hk : k = 0
    · simpa only [PairDomain, ite_eq_left hk] using And.intro hxB (he ▸ hi)
    · simp only [PairDomain, ite_eq_right hk]
      exact Or.inl ⟨hxB, hxa, Nat.pos_of_ne_zero hk⟩

private theorem exists_mixed_embedding :
    Nonempty ({i : ℕ // M.Mixed i} ↪ {t : OffsetTarget // M.Valid t}) := by
  obtain ⟨a, ha, hal, htop⟩ := M.exists_max_first_below M.last
  have top : ∀ h, M.First h → h ≤ a := fun h hh => htop h hh hh.1
  by_cases hn : 2 * a ≤ M.last
  · exact M.narrow_embedding ha top hn
  have hd : M.d ≤ 2 * a := by
    by_contra! h
    have := M.le_last_of_second (show a + a < M.d by omega) (M.sum_second ha ha)
    omega
  exact M.wide_embedding ha top (k := M.last - a) (by omega) hd

end MixedOffsets

namespace Parameters

variable {S : AddSubmonoid ℕ} (P : Parameters S)

/-- The remaining decomposable terminal lifts inject into the low targets. -/
private theorem exists_remainingCharge {d : ℕ} (hce : P.conductor = 2 * P.m + d)
    (hc : P.conductor ≤ 3 * P.m) (hlast : 2 * P.m < P.last) :
    Nonempty (↥(P.remainingLifts d) ↪
      {t : ↥P.availablePrimitives ⊕ ↥P.dPrime // P.IsLowTarget d t}) := by
  let ell := P.last - 2 * P.m
  have he : P.last = 2 * P.m + ell := by omega
  let M : MixedOffsets P :=
    { d := d
      last := ell
      conductor_eq := hce
      last_eq := he
      last_pos := by omega
      d_le := by omega }
  let offset (n : ↥(P.remainingLifts d)) : ℕ := n.val - 3 * P.m
  have offset_spec (n : ↥(P.remainingLifts d)) :
      n.val = 3 * P.m + offset n ∧ M.Mixed (offset n) := by
    obtain ⟨i, p, q, hi, hil, hid, sum, hp, hq, hpl, hql⟩ :=
      P.remainingLift_mixed hce n.property
    have eq : offset n = i := by dsimp [offset]; omega
    rw [eq]
    refine ⟨hi, ?_⟩
    change ell < i ∧ i < d ∧ ∃ p q, (p ≤ ell ∧ P.m + p ∈ S) ∧
      q ≤ ell ∧ 2 * P.m + q ∈ S ∧ i = p + q
    exact ⟨by omega, hid, p, q, ⟨by omega, hp⟩, by omega, hq, sum⟩
  let toOffset : ↥(P.remainingLifts d) ↪ {i : ℕ // M.Mixed i} :=
    ⟨fun n => ⟨offset n, (offset_spec n).2⟩, fun n n' h => by
      have ho : offset n = offset n' := congrArg Subtype.val h
      apply Subtype.ext
      rw [(offset_spec n).1, (offset_spec n').1, ho]⟩
  obtain ⟨route⟩ := M.exists_mixed_embedding
  obtain ⟨realize⟩ := M.exists_realization
  exact ⟨(toOffset.trans route).trans realize⟩

/-- Marashdeh's inequality in the positive-offset conductor range. -/
private theorem conjecture49_of_two_mul_lt_conductor_of_two_mul_lt_last
    (hhi : P.conductor ≤ 3 * P.m) (hlast : 2 * P.m < P.last) : P.Conjecture49 := by
  have hce : P.conductor = 2 * P.m + (P.conductor - 2 * P.m) := by
    have := P.last_lt_F
    unfold conductor
    omega
  obtain ⟨charge⟩ := P.exists_remainingCharge hce hhi hlast
  exact P.conjecture49_of_remainingCharge charge

open Classical in
/-- Marashdeh's Conjecture 4.9 for conductor at most three times the multiplicity. -/
theorem conjecture49_of_conductor_le_three_mul (hc : P.conductor ≤ 3 * P.m) :
    P.pf.card ≤ P.primitives.card - 1 +
      ∑ f ∈ P.pf, ((Finset.Ioc f P.F).filter (fun s => s ∈ S)).card := by
  change P.Conjecture49
  by_cases hlo : P.conductor ≤ 2 * P.m
  · exact P.conjecture49_of_conductor_le_two_mul hlo
  have hlt : 2 * P.m < P.conductor := Nat.lt_of_not_ge hlo
  have hF : 2 * P.m ≤ P.F := by unfold conductor at hlt; omega
  have hmem : 2 * P.m ∈ S := by
    simpa only [Nat.two_mul] using S.add_mem P.m_mem P.m_mem
  rcases (P.le_last hF hmem).lt_or_eq with hlast | hlast
  · exact P.conjecture49_of_two_mul_lt_conductor_of_two_mul_lt_last hc hlast
  · exact P.conjecture49_of_two_mul_lt_conductor_of_last_eq_two_mul hlast.symm

end Parameters

end Marashdeh
