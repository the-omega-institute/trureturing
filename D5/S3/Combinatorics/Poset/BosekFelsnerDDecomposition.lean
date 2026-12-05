/- GID: D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/BosekFelsnerDDecomposition
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.claim; result=D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.result; claim=D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.claim
   digest: Odd-spine orders exclude the six-point pattern and fail d-decomposability. -/

import D5.S3.Combinatorics.SweepDimension.FiniteDilworth
import Mathlib.Order.Height

set_option autoImplicit false

namespace D5.S3.Combinatorics.Poset.BosekFelsnerDDecomposition

open SweepDimension.FiniteDilworth

/-- An ordered coloring is an antichain partition when strict comparisons cross colors. -/
def AntichainColoring {α : Type*} [Preorder α] {k : ℕ} (color : α → Fin k) : Prop :=
  ∀ ⦃x y⦄, x < y → color x ≠ color y

/-- The maximum size of a subset partitionable into at most `k` antichains. -/
noncomputable def dCount (α : Type*) [Fintype α] [PartialOrder α] (k : ℕ) : ℕ :=
  open Classical in
  (Finset.univ : Finset α).powerset.sup fun S =>
    if ∃ color : S → Fin k, AntichainColoring color then S.card else 0

/-- The number of vertices whose color lies in the first `k` classes. -/
noncomputable def prefixSize {α : Type*} [Fintype α] {h : ℕ}
    (color : α → Fin h) (k : ℕ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun x => (color x).val < k).card

/-- An ordered partition into height-many antichains with optimal initial unions. -/
def DDecomposable (α : Type*) [Fintype α] [PartialOrder α] : Prop :=
  let height := (Set.univ : Set α).chainHeight (· ≤ ·)
  ∃ color : α → Fin height.toNat, AntichainColoring color ∧
    ∀ k, 1 ≤ k → k ≤ height.toNat → prefixSize color k = dCount α k

private theorem one_color_iff {α : Type*} [PartialOrder α] (S : Finset α) :
    (∃ c : S → Fin 1, AntichainColoring c) ↔ IsAntichain (· ≤ ·) (S : Set α) := by
  constructor
  · rintro ⟨c, hc⟩ x hx y hy hxy hle
    exact hc (show (⟨x, hx⟩ : S) < ⟨y, hy⟩ from lt_of_le_of_ne hle (fun e => hxy (congrArg Subtype.val e)))
      (Subsingleton.elim _ _)
  · intro h
    refine ⟨fun _ => 0, ?_⟩
    intro x y hxy
    exact False.elim (h x.property y.property (fun e => (ne_of_lt hxy) (Subtype.ext e)) (le_of_lt hxy))

private theorem dCount_one (α : Type*) [Fintype α] [PartialOrder α] :
    dCount α 1 = maxAntichainSize α := by
  classical
  unfold dCount maxAntichainSize
  simp only [one_color_iff]

private theorem dCount_eq_card {α : Type*} [Fintype α] [PartialOrder α] {k : ℕ}
    {c : α → Fin k} (hc : AntichainColoring c) : dCount α k = Fintype.card α := by
  classical
  unfold dCount
  apply le_antisymm
  · apply Finset.sup_le
    intro S _
    split
    · exact Finset.card_le_univ S
    · exact Nat.zero_le _
  · let U : Finset α := Finset.univ
    have h : ∃ color : U → Fin k, AntichainColoring color :=
      ⟨fun x => c x, by intro x y hlt; exact hc (show (x : α) < (y : α) from hlt)⟩
    simpa only [U, ite_eq_left h, Finset.card_univ] using
      (Finset.le_sup (s := (Finset.univ : Finset α).powerset)
        (f := fun S => if ∃ color : S → Fin k, AntichainColoring color then S.card else 0)
        (Finset.mem_powerset_self U))

private abbrev Side (s leaves : ℕ) := Fin (s + 1) ⊕ Fin leaves

/-- Even spine vertices and right leaves are lower. Odd spine vertices and left leaves are upper. -/
def OddSpine (s a b : ℕ) : Type := Side s b ⊕ Side s a

instance spineFintype (s a b : ℕ) : Fintype (OddSpine s a b) :=
  inferInstanceAs (Fintype (Side s b ⊕ Side s a))

variable {s a b : ℕ}

private def edge : Side s b → Side s a → Prop
  | .inl i, .inl j => i.val = j.val ∨ i.val = j.val + 1
  | .inl i, .inr _ => i = 0
  | .inr _, .inl j => j = Fin.last s
  | .inr _, .inr _ => False

private def spineLe (x y : OddSpine s a b) : Prop :=
  x = y ∨ match (x : Side s b ⊕ Side s a), (y : Side s b ⊕ Side s a) with
          | .inl l, .inr u => edge l u
          | _, _ => False

/-- Reflexivity and just the spine and leaf comparisons. -/
instance spineOrder (s a b : ℕ) : PartialOrder (OddSpine s a b) where
  le := spineLe
  le_refl _ := Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    cases x <;> cases y <;> cases z <;> contradiction
  le_antisymm := by
    intro x y hxy hyx
    rcases hxy with h | hxy
    · exact h
    rcases hyx with h | hyx
    · exact h.symm
    cases x <;> cases y <;> contradiction

private def lower (l : Side s b) : OddSpine s a b := Sum.inl l
private def upper (u : Side s a) : OddSpine s a b := Sum.inr u

private theorem spine_lt {x y : OddSpine s a b} :
    x < y ↔ ∃ l u, x = lower l ∧ y = upper u ∧ edge l u := by
  constructor
  · intro h
    have hle := h.le
    change spineLe x y at hle
    rcases hle with e | hle
    · exact (h.ne e).elim
    cases x <;> cases y
    · exact hle.elim
    · exact ⟨_, _, rfl, rfl, hle⟩
    · exact hle.elim
    · exact hle.elim
  · rintro ⟨l, u, rfl, rfl, h⟩
    apply lt_of_le_not_ge (Or.inr h)
    rintro (e | h)
    · change (Sum.inr u : Side s b ⊕ Side s a) = Sum.inl l at e
      exact Sum.inr_ne_inl e
    · exact h

@[simp] private theorem lower_lt_upper (l : Side s b) (u : Side s a) :
    (lower l : OddSpine s a b) < upper u ↔ edge l u := by
  constructor
  · intro h
    obtain ⟨l', u', hl, hu, e⟩ := spine_lt.mp h
    rw [Sum.inl.inj hl, Sum.inr.inj hu]
    exact e
  · intro h
    exact spine_lt.mpr ⟨l, u, rfl, rfl, h⟩

private def sideColor (x : OddSpine s a b) : Fin 2 :=
  match (x : Side s b ⊕ Side s a) with
  | .inl _ => 0
  | .inr _ => 1

private theorem sideColor_valid : AntichainColoring (sideColor (s := s) (a := a) (b := b)) := by
  intro x y hxy
  obtain ⟨l, u, rfl, rfl, _⟩ := spine_lt.mp hxy
  exact (by decide : (0 : Fin 2) ≠ 1)

private theorem height_two :
    (Set.univ : Set (OddSpine s a b)).chainHeight (· ≤ ·) = 2 := by
  apply le_antisymm
  · rw [Set.chainHeight_eq_iSup]
    refine iSup_le fun C => ?_
    have hinj : Set.InjOn sideColor C.val := by
      intro x hx y hy hsame
      by_contra hne
      rcases C.property.2 hx hy hne with h | h
      · exact sideColor_valid (lt_of_le_of_ne h hne) hsame
      · exact sideColor_valid (lt_of_le_of_ne h (Ne.symm hne)) hsame.symm
    simpa using Set.encard_le_encard_of_injOn (Set.mapsTo_univ _ _) hinj
  · let x : OddSpine s a b := lower (.inl 0)
    let y : OddSpine s a b := upper (.inl 0)
    have hxy : x < y := lower_lt_upper _ _ |>.mpr (Or.inl rfl)
    have hchain : IsChain (· ≤ ·) ({x, y} : Set (OddSpine s a b)) :=
      IsChain.pair hxy.le
    simpa [Set.encard_pair (ne_of_lt hxy : x ≠ y)] using
      Set.encard_le_chainHeight_of_isChain Set.univ {x, y} (Set.subset_univ _) hchain

/-- The forbidden order has lower center `x₂` and upper center `y₂`, with two leaves at each. -/
abbrev Forbidden := OddSpine 0 2 2

/-- The literal finite-poset exclusion question in arXiv:1401.1225 §4.2. -/
def claim : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α], ¬ Nonempty (Forbidden ↪o α) → DDecomposable α

private theorem three_not_two {V : Type*} {x y z p q : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x = p ∨ x = q) (hy : y = p ∨ y = q) (hz : z = p ∨ z = q) : False := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
    first | exact hxy (hx.trans hy.symm) | exact hxz (hx.trans hz.symm) |
      exact hyz (hy.trans hz.symm)

private theorem lower_center (l : Side s b) {x y z : Side s a}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : edge l x) (hy : edge l y) (hz : edge l z) : l = .inl 0 := by
  by_contra hn
  obtain ⟨p, q, h⟩ : ∃ p q : Side s a, ∀ v, edge l v → v = p ∨ v = q := by
    cases l with
    | inl i =>
      let prev : Fin (s + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      refine ⟨.inl i, .inl prev, ?_⟩
      intro v hv
      cases v with
      | inl j =>
        rcases hv with h | h
        · exact Or.inl (congrArg Sum.inl (Fin.ext h.symm))
        · exact Or.inr (congrArg Sum.inl (Fin.ext (by change j.val = i.val - 1; omega)))
      | inr j => exact (hn (congrArg Sum.inl hv)).elim
    | inr i =>
      refine ⟨.inl (Fin.last s), .inl (Fin.last s), ?_⟩
      intro v hv
      cases v with
      | inl j => exact Or.inl (congrArg Sum.inl hv)
      | inr j => exact hv.elim
  exact three_not_two hxy hxz hyz (h x hx) (h y hy) (h z hz)

private theorem upper_center (u : Side s a) {x y z : Side s b}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : edge x u) (hy : edge y u) (hz : edge z u) : u = .inl (Fin.last s) := by
  by_contra hn
  obtain ⟨p, q, h⟩ : ∃ p q : Side s b, ∀ v, edge v u → v = p ∨ v = q := by
    cases u with
    | inl j =>
      have hj : j.val ≠ s := fun h => hn (congrArg Sum.inl (Fin.ext h))
      let next : Fin (s + 1) := ⟨j.val + 1, by have := j.isLt; omega⟩
      refine ⟨.inl j, .inl next, ?_⟩
      intro v hv
      cases v with
      | inl i =>
        rcases hv with h | h
        · exact Or.inl (congrArg Sum.inl (Fin.ext h))
        · exact Or.inr (congrArg Sum.inl (Fin.ext h))
      | inr i => exact (hn (congrArg Sum.inl hv)).elim
    | inr j =>
      refine ⟨.inl 0, .inl 0, ?_⟩
      intro v hv
      cases v with
      | inl i => exact Or.inl (congrArg Sum.inl hv)
      | inr i => exact hv.elim
  exact three_not_two hxy hxz hyz (h x hx) (h y hy) (h z hz)

private theorem excludes (hs : 1 ≤ s) : ¬ Nonempty (Forbidden ↪o OddSpine s a b) := by
  rintro ⟨f⟩
  let x : Forbidden := lower (.inl 0)
  let y : Forbidden := upper (.inl 0)
  let p (i : Fin 2) : Forbidden := lower (.inr i)
  let q (i : Fin 2) : Forbidden := upper (.inr i)
  have hxy : f x < f y := f.strictMono (lower_lt_upper _ _ |>.mpr (Or.inl rfl))
  have hpy (i : Fin 2) : f (p i) < f y :=
    f.strictMono (lower_lt_upper _ _ |>.mpr (Fin.ext rfl))
  have hxq (i : Fin 2) : f x < f (q i) := f.strictMono (lower_lt_upper _ _ |>.mpr rfl)
  obtain ⟨l, u, hx, hy, h⟩ := spine_lt.mp hxy
  obtain ⟨p₀, v₀, hp₀, hv₀, he₀⟩ := spine_lt.mp (hpy 0)
  obtain ⟨p₁, v₁, hp₁, hv₁, he₁⟩ := spine_lt.mp (hpy 1)
  obtain ⟨w₀, q₀, hw₀, hq₀, hf₀⟩ := spine_lt.mp (hxq 0)
  obtain ⟨w₁, q₁, hw₁, hq₁, hf₁⟩ := spine_lt.mp (hxq 1)
  have vu₀ : v₀ = u := Sum.inr.inj (hv₀.symm.trans hy)
  have vu₁ : v₁ = u := Sum.inr.inj (hv₁.symm.trans hy)
  have wl₀ : w₀ = l := Sum.inl.inj (hw₀.symm.trans hx)
  have wl₁ : w₁ = l := Sum.inl.inj (hw₁.symm.trans hx)
  subst v₀ v₁ w₀ w₁
  have hl : l = .inl 0 := lower_center l
    (fun e => Sum.inl_ne_inr ((Sum.inr.inj (f.injective (hy.trans ((congrArg upper e).trans hq₀.symm))) : (Sum.inl (0 : Fin 1) : Side 0 2) = Sum.inr _)))
    (fun e => Sum.inl_ne_inr ((Sum.inr.inj (f.injective (hy.trans ((congrArg upper e).trans hq₁.symm))) : (Sum.inl (0 : Fin 1) : Side 0 2) = Sum.inr _)))
    (fun e => (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj (Sum.inr.inj (f.injective (hq₀.trans ((congrArg upper e).trans hq₁.symm)))))) h hf₀ hf₁
  have hu : u = .inl (Fin.last s) := upper_center u
    (fun e => Sum.inl_ne_inr ((Sum.inl.inj (f.injective (hx.trans ((congrArg lower e).trans hp₀.symm))) : (Sum.inl (0 : Fin 1) : Side 0 2) = Sum.inr _)))
    (fun e => Sum.inl_ne_inr ((Sum.inl.inj (f.injective (hx.trans ((congrArg lower e).trans hp₁.symm))) : (Sum.inl (0 : Fin 1) : Side 0 2) = Sum.inr _)))
    (fun e => (by decide : (0 : Fin 2) ≠ 1) (Sum.inr.inj (Sum.inl.inj (f.injective (hp₀.trans ((congrArg lower e).trans hp₁.symm)))))) h he₀ he₁
  rw [hl, hu] at h
  change 0 = s ∨ 0 = s + 1 at h
  omega

private def witness : (Fin a ⊕ Fin b) ⊕ Fin s ↪ OddSpine s a b where
  toFun
    | .inl (.inl i) => upper (.inr i)
    | .inl (.inr i) => lower (.inr i)
    | .inr i => upper (.inl i.castSucc)
  inj' := by
    rintro ((i | i) | i) ((j | j) | j) h
    all_goals
      change (show Side s b ⊕ Side s a from _) = _ at h
      simp only [lower, upper, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
        Sum.inr_ne_inl, Fin.castSucc_inj] at h ⊢
    all_goals exact h

private theorem witness_antichain :
    IsAntichain (· ≤ ·) (Set.range (witness (s := s) (a := a) (b := b))) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hle
  obtain ⟨l, u, hx, hy, h⟩ := spine_lt.mp (lt_of_le_of_ne hle hne)
  rcases x with (x | x) | x
  · exact Sum.inr_ne_inl (show (Sum.inr _ : Side s b ⊕ Side s a) = Sum.inl _ from hx)
  · have hl : l = .inr x := (Sum.inl.inj hx).symm
    subst l
    rcases y with (y | y) | y
    · have hu : u = .inr y := (Sum.inr.inj hy).symm
      subst u
      exact h
    · exact Sum.inl_ne_inr (show (Sum.inl _ : Side s b ⊕ Side s a) = Sum.inr _ from hy)
    · have hu : u = .inl y.castSucc := (Sum.inr.inj hy).symm
      subst u
      exact (Fin.ne_of_lt (Fin.castSucc_lt_last y)) h
  · exact Sum.inr_ne_inl (show (Sum.inr _ : Side s b ⊕ Side s a) = Sum.inl _ from hx)

private abbrev PairIndex (s : ℕ) := Option (Option (Fin s))

private def pairLower (hb : 2 ≤ b) : PairIndex s → Side s b
  | none => .inl 0
  | some none => .inr ⟨0, by omega⟩
  | some (some i) => .inl i.succ

private def pairUpper (ha : 2 ≤ a) : PairIndex s → Side s a
  | none => .inr ⟨0, by omega⟩
  | some none => .inl (Fin.last s)
  | some (some i) => .inl i.castSucc

private theorem pairLower_injective (hb : 2 ≤ b) : Function.Injective (pairLower (s := s) hb) := by
  rintro (_ | (_ | i)) (_ | (_ | j)) h <;> simp_all [pairLower, eq_comm]

private theorem pairUpper_injective (ha : 2 ≤ a) : Function.Injective (pairUpper (s := s) ha) := by
  rintro (_ | (_ | i)) (_ | (_ | j)) h <;>
    simp_all [pairUpper, eq_comm, Fin.ne_of_lt (Fin.castSucc_lt_last _)]

private theorem pair_lt (ha : 2 ≤ a) (hb : 2 ≤ b) (i : PairIndex s) :
    (lower (pairLower hb i) : OddSpine s a b) < upper (pairUpper ha i) := by
  apply (lower_lt_upper _ _).mpr
  rcases i with _ | (_ | i) <;> first | exact Or.inr rfl | rfl

private theorem width_eq (ha : 2 ≤ a) (hb : 2 ≤ b) :
    maxAntichainSize (OddSpine s a b) = a + b + s := by
  classical
  apply le_antisymm
  · obtain ⟨A, hA, hcard⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := OddSpine s a b)
    let f (i : PairIndex s) : OddSpine s a b :=
      if lower (pairLower hb i) ∈ A then upper (pairUpper ha i) else lower (pairLower hb i)
    have hf (i : PairIndex s) : f i ∈ Aᶜ := by
      by_cases h : lower (pairLower hb i) ∈ A
      · have hlt := pair_lt ha hb i
        have hu : upper (pairUpper ha i) ∉ A := fun hu => hA.not_lt h hu hlt
        simpa [f, h, Finset.mem_compl] using hu
      · simp [f, h, Finset.mem_compl]
    have hinj : Function.Injective f := by
      intro i j h
      unfold f at h
      split at h <;> split at h
      · exact pairUpper_injective ha (Sum.inr.inj h)
      · contradiction
      · contradiction
      · exact pairLower_injective hb (Sum.inl.inj h)
    have hle := Fintype.card_le_of_injective (fun i => (⟨f i, hf i⟩ : ↥(Aᶜ)))
      (fun _ _ h => hinj (congrArg Subtype.val h))
    have htotal : Fintype.card (OddSpine s a b) = s + 1 + b + (s + 1 + a) := by
      change Fintype.card (Side s b ⊕ Side s a) = _
      simp [Fintype.card_sum]
    rw [Fintype.card_coe, Finset.card_compl, htotal, hcard] at hle
    simp only [Fintype.card_option, Fintype.card_fin] at hle
    omega
  · let A := Finset.univ.map (witness (s := s) (a := a) (b := b))
    have hA : IsAntichain (· ≤ ·) (A : Set (OddSpine s a b)) := by
      simpa [A] using witness_antichain (s := s) (a := a) (b := b)
    have hle := card_le_maxAntichainSize hA
    simpa [A, Fintype.card_sum] using hle

/-- The size of an individual antichain class. -/
noncomputable def partSize {α : Type*} [Fintype α] {k : ℕ}
    (color : α → Fin k) (i : Fin k) : ℕ :=
  open Classical in
  (Finset.univ.filter fun x => color x = i).card

private theorem prefixSize_one {α : Type*} [Fintype α] (c : α → Fin 2) :
    prefixSize c 1 = partSize c 0 := by
  classical
  unfold prefixSize partSize
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  omega

private theorem eq_of_ne_same {x y z : Fin 2} (hx : x ≠ z) (hy : y ≠ z) : x = y := by
  simp only [ne_eq, Fin.ext_iff] at hx hy ⊢
  omega

private theorem forced_colors {c : OddSpine s a b → Fin 2} (hc : AntichainColoring c) :
    (∀ l, c (lower l) = c (lower (.inl 0))) ∧
    (∀ u, c (upper u) = c (upper (.inl 0))) := by
  have across (i : Fin (s + 1)) : c (lower (.inl i)) ≠ c (upper (.inl i)) :=
    hc ((lower_lt_upper _ _).mpr (Or.inl rfl))
  have same (i : Fin (s + 1)) : c (lower (.inl i)) = c (lower (.inl 0)) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h : c (lower (.inl i.succ)) ≠ c (upper (.inl i.castSucc)) :=
        hc ((lower_lt_upper _ _).mpr (Or.inr rfl))
      exact (eq_of_ne_same h (across i.castSucc)).trans ih
  have opposite (i : Fin (s + 1)) : c (upper (.inl i)) = c (upper (.inl 0)) :=
    eq_of_ne_same (fun e => (across i).symm (e.trans (same i).symm)) (across 0).symm
  refine ⟨?_, ?_⟩
  · rintro (i | i)
    · exact same i
    · have h : c (lower (.inr i)) ≠ c (upper (.inl (Fin.last s))) :=
        hc ((lower_lt_upper _ _).mpr rfl)
      rw [opposite] at h
      exact eq_of_ne_same h (across 0)
  · rintro (i | i)
    · exact opposite i
    · have h : c (lower (.inl 0)) ≠ c (upper (.inr i)) :=
        hc ((lower_lt_upper _ _).mpr rfl)
      exact eq_of_ne_same h.symm (across 0).symm

private theorem card_spine :
    Fintype.card (OddSpine s a b) = a + b + 2 * s + 2 := by
  change Fintype.card (Side s b ⊕ Side s a) = _
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem part_sizes {c : OddSpine s a b → Fin 2} (hc : AntichainColoring c) :
    (partSize c 0 = b + s + 1 ∧ partSize c 1 = a + s + 1) ∨
    (partSize c 0 = a + s + 1 ∧ partSize c 1 = b + s + 1) := by
  classical
  obtain ⟨hl, hu⟩ := forced_colors hc
  let lo : Fin 2 := c (lower (.inl 0))
  let hi : Fin 2 := c (upper (.inl 0))
  have hn : lo ≠ hi := hc ((lower_lt_upper _ _).mpr (Or.inl rfl))
  have lowerPart : partSize c lo = b + s + 1 := by
    unfold partSize
    let S : Finset (Side s b) := Finset.univ
    have hcard : S.card = (Finset.univ.filter fun x => c x = lo).card := by
      refine Finset.card_nbij lower ?_ ?_ ?_
      · intro l _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl l⟩
      · intro l _ l' _ e
        exact Sum.inl.inj e
      · intro x hx
        have hcolor := (Finset.mem_filter.mp hx).2
        cases x with
        | inl l => exact ⟨l, Finset.mem_univ _, rfl⟩
        | inr u => exact (hn (hcolor.symm.trans (hu u))).elim
    rw [← hcard]
    simp only [S, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  have upperPart : partSize c hi = a + s + 1 := by
    unfold partSize
    let S : Finset (Side s a) := Finset.univ
    have hcard : S.card = (Finset.univ.filter fun x => c x = hi).card := by
      refine Finset.card_nbij upper ?_ ?_ ?_
      · intro u _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu u⟩
      · intro u _ u' _ e
        exact Sum.inr.inj e
      · intro x hx
        have hcolor := (Finset.mem_filter.mp hx).2
        cases x with
        | inl l => exact (hn ((hl l).symm.trans hcolor)).elim
        | inr u => exact ⟨u, Finset.mem_univ _, rfl⟩
    rw [← hcard]
    simp only [S, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  have hlo : lo = 0 ∨ lo = 1 := by
    simp only [Fin.ext_iff]
    omega
  rcases hlo with h | h
  · have h' : hi = 1 := eq_of_ne_same (by simpa [h] using hn.symm) (by decide)
    exact Or.inl ⟨h ▸ lowerPart, h' ▸ upperPart⟩
  · have h' : hi = 0 := eq_of_ne_same (by simpa [h] using hn.symm) (by decide)
    exact Or.inr ⟨h' ▸ upperPart, h ▸ lowerPart⟩

private theorem not_decomposable (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ DDecomposable (OddSpine s a b) := by
  unfold DDecomposable
  rw [height_two]
  change ¬ ∃ color : OddSpine s a b → Fin 2, AntichainColoring color ∧
    ∀ k, 1 ≤ k → k ≤ 2 → prefixSize color k = dCount (OddSpine s a b) k
  rintro ⟨c, hc, hk⟩
  have h := hk 1 (by decide) (by decide)
  rw [prefixSize_one, dCount_one, width_eq ha hb] at h
  rcases part_sizes hc with hsize | hsize <;> omega

/-- The exact obstruction for every odd spine of length at least three and both leaf counts. -/
theorem oddSpine_counterexamples (hs : 1 ≤ s) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (Set.univ : Set (OddSpine s a b)).chainHeight (· ≤ ·) = 2 ∧
    ¬ Nonempty (Forbidden ↪o OddSpine s a b) ∧
    dCount (OddSpine s a b) 1 = a + b + s ∧
    dCount (OddSpine s a b) 2 = a + b + 2 * s + 2 ∧
    (∀ c : OddSpine s a b → Fin 2, AntichainColoring c →
      ((partSize c 0 = b + s + 1 ∧ partSize c 1 = a + s + 1) ∨
       (partSize c 0 = a + s + 1 ∧ partSize c 1 = b + s + 1)) ∧
      dCount (OddSpine s a b) 1 - max (partSize c 0) (partSize c 1) = min a b - 1) ∧
    ¬ DDecomposable (OddSpine s a b) := by
  have hone : dCount (OddSpine s a b) 1 = a + b + s := (dCount_one _).trans (width_eq ha hb)
  refine ⟨height_two, excludes hs, hone, (dCount_eq_card sideColor_valid).trans card_spine,
    ?_, not_decomposable ha hb⟩
  intro c hc
  have h := part_sizes hc
  refine ⟨h, ?_⟩
  rw [hone]
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁] <;> omega

/-- The universal induced-exclusion claim is false. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨_, hp, _, _, _, hn⟩ := oddSpine_counterexamples (s := 1) (a := 2) (b := 2)
    (by decide) (by decide) (by decide)
  exact hn (h (OddSpine 1 2 2) hp)

end D5.S3.Combinatorics.Poset.BosekFelsnerDDecomposition
