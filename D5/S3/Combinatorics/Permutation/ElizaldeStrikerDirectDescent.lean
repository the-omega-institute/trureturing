/- GID: D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Adjacent natural-label crossings transport every descent position of a linear extension. -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic

/-!
# Direct descent transport for natural labelings

Elizalde–Striker, arXiv:2611.41758v1, §5.2, pp. 24–25, Problem 5.2.
Natural labelings and linear extensions are order-preserving bijections to the same finite chain.
Each adjacent label crossing acts on extensions by exchanging the two crossed elements exactly
when they are consecutive in the extension. The left-to-right alignment of the labelings
determines the crossings before any input extension is considered.
-/

namespace D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent

variable {P : Type*} [PartialOrder P] {n : ℕ}

/-- An order-preserving bijection from the poset to its chain of positions. -/
structure Extension (P : Type*) [PartialOrder P] (n : ℕ) where
  rank : P ≃ Fin n
  monotone : Monotone rank

private theorem extension_ext {u v : Extension P n} (h : ∀ x, u.rank x = v.rank x) : u = v := by
  cases u
  cases v
  congr
  exact Equiv.ext h

private def Adjacent (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

private instance (i j : Fin n) : Decidable (Adjacent i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem adjacent_swap {i j : Fin n} : Adjacent i j → Adjacent j i :=
  Or.symm

private def IsPair {α : Type*} (a b x y : α) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private theorem swap_lt_swap_iff {a b x y : Fin n}
    (h : Adjacent a b) (hxy : ¬ IsPair a b x y) :
    Equiv.swap a b x < Equiv.swap a b y ↔ x < y := by
  rcases eq_or_ne x a with hxa | hxa
  · subst x
    rcases eq_or_ne y a with hya | hya
    · subst y
      simp
    have hyb : y ≠ b := fun hy => hxy (Or.inl ⟨rfl, hy⟩)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
    have hya' : y.val ≠ a.val := fun he => hya (Fin.ext he)
    have hyb' : y.val ≠ b.val := fun he => hyb (Fin.ext he)
    change b.val < y.val ↔ a.val < y.val
    rcases h with h | h <;> omega
  rcases eq_or_ne x b with hxb | hxb
  · subst x
    rcases eq_or_ne y b with hyb | hyb
    · subst y
      simp
    have hya : y ≠ a := fun hy => hxy (Or.inr ⟨rfl, hy⟩)
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
    have hya' : y.val ≠ a.val := fun he => hya (Fin.ext he)
    have hyb' : y.val ≠ b.val := fun he => hyb (Fin.ext he)
    change a.val < y.val ↔ b.val < y.val
    rcases h with h | h <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  rcases eq_or_ne y a with hya | hya
  · subst y
    rw [Equiv.swap_apply_left]
    have hxa' : x.val ≠ a.val := fun he => hxa (Fin.ext he)
    have hxb' : x.val ≠ b.val := fun he => hxb (Fin.ext he)
    change x.val < b.val ↔ x.val < a.val
    rcases h with h | h <;> omega
  rcases eq_or_ne y b with hyb | hyb
  · subst y
    rw [Equiv.swap_apply_right]
    have hxa' : x.val ≠ a.val := fun he => hxa (Fin.ext he)
    have hxb' : x.val ≠ b.val := fun he => hxb (Fin.ext he)
    change x.val < a.val ↔ x.val < b.val
    rcases h with h | h <;> omega
  rw [Equiv.swap_apply_of_ne_of_ne hya hyb]

private def swapRank (u : Extension P n) (a b : P) : P ≃ Fin n :=
  u.rank.trans (Equiv.swap (u.rank a) (u.rank b))

private theorem swapRank_apply (u : Extension P n) (a b x : P) :
    swapRank u a b x = Equiv.swap (u.rank a) (u.rank b) (u.rank x) := rfl

private theorem swapRank_symm_apply (u : Extension P n) (a b : P) (i : Fin n) :
    (swapRank u a b).symm i = u.rank.symm (Equiv.swap (u.rank a) (u.rank b) i) := by
  simp [swapRank, Equiv.symm_swap]

private def Incomparable (a b : P) : Prop :=
  ¬ a ≤ b ∧ ¬ b ≤ a

private def swapExtension (u : Extension P n) (a b : P) (hab : Incomparable a b)
    (h : Adjacent (u.rank a) (u.rank b)) : Extension P n where
  rank := swapRank u a b
  monotone := by
    intro x y hxy
    rcases eq_or_ne x y with rfl | hne
    · exact le_rfl
    have hpair : ¬ IsPair (u.rank a) (u.rank b) (u.rank x) (u.rank y) := by
      rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact hab.1 (u.rank.injective hx ▸ u.rank.injective hy ▸ hxy)
      · exact hab.2 (u.rank.injective hx ▸ u.rank.injective hy ▸ hxy)
    exact ((swap_lt_swap_iff h hpair).2
      (lt_of_le_of_ne (u.monotone hxy) (fun he => hne (u.rank.injective he)))).le

/-- A crossing of consecutive labels occupied by incomparable elements. -/
structure Crossing (u : Extension P n) where
  left : P
  right : P
  consecutive : (u.rank left).val + 1 = (u.rank right).val
  incomparable : Incomparable left right

/-- The labeling immediately after a crossing. -/
def Crossing.target {u : Extension P n} (c : Crossing u) : Extension P n :=
  swapExtension u c.left c.right c.incomparable (Or.inl c.consecutive)

private def exchange (a b : P) (hab : Incomparable a b) (t : Extension P n) :
    Extension P n :=
  if h : Adjacent (t.rank a) (t.rank b) then swapExtension t a b hab h else t

private theorem exchange_involutive (a b : P) (hab : Incomparable a b) :
    Function.Involutive (exchange (n := n) a b hab) := by
  intro t
  unfold exchange
  split
  next h =>
    have h' : Adjacent ((swapExtension t a b hab h).rank a)
        ((swapExtension t a b hab h).rank b) := by
      simpa [swapExtension, swapRank_apply] using adjacent_swap h
    rw [dite_eq_left h']
    apply extension_ext
    intro x
    simp [swapExtension, swapRank_apply, Equiv.swap_comm (t.rank b) (t.rank a)]
  · rfl

/-- The action of a label crossing on the input extension. -/
def Crossing.transport {u : Extension P n} (c : Crossing u) :
    Extension P n ≃ Extension P n :=
  let h := exchange_involutive (n := n) c.left c.right c.incomparable
  ⟨exchange c.left c.right c.incomparable, exchange c.left c.right c.incomparable, h, h⟩

/-- Zero-based positions corresponding to the paper's positions by adding one. -/
def descentPositions (labeling t : Extension P n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun i =>
    labeling.rank (t.rank.symm ⟨i.val + 1, by omega⟩) <
      labeling.rank (t.rank.symm ⟨i.val, by omega⟩)

private theorem readingWord_swap (labeling t : Extension P n) (a b : P) (i : Fin n) :
    swapRank labeling a b ((swapRank t a b).symm i) =
      labeling.rank (t.rank.symm i) := by
  rw [swapRank_symm_apply, swapRank_apply]
  rcases eq_or_ne i (t.rank a) with rfl | ha
  · simp
  rcases eq_or_ne i (t.rank b) with rfl | hb
  · simp
  rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne]
  · exact fun h => ha (by simpa using congrArg t.rank (labeling.rank.injective h))
  · exact fun h => hb (by simpa using congrArg t.rank (labeling.rank.injective h))

private theorem crossing_descentPositions {u : Extension P n} (c : Crossing u)
    (t : Extension P n) : descentPositions c.target (c.transport t) = descentPositions u t := by
  change descentPositions c.target (exchange c.left c.right c.incomparable t) = _
  unfold exchange
  split
  · ext i
    simp [descentPositions, Crossing.target, swapExtension, readingWord_swap]
  next h =>
    ext i
    simp only [descentPositions, Finset.mem_filter, Finset.mem_univ, true_and]
    apply swap_lt_swap_iff (Or.inl c.consecutive)
    let j : Fin n := ⟨i.val + 1, by omega⟩
    let k : Fin n := ⟨i.val, by omega⟩
    have hk : k.val + 1 = j.val := rfl
    change ¬ IsPair (u.rank c.left) (u.rank c.right)
      (u.rank (t.rank.symm j)) (u.rank (t.rank.symm k))
    rintro (⟨hleft, hright⟩ | ⟨hright, hleft⟩)
    · have hj : j = t.rank c.left := by
        simpa using congrArg t.rank (u.rank.injective hleft)
      have hk' : k = t.rank c.right := by
        simpa using congrArg t.rank (u.rank.injective hright)
      exact h (Or.inr (by simpa only [hj, hk'] using hk))
    · have hj : j = t.rank c.right := by
        simpa using congrArg t.rank (u.rank.injective hright)
      have hk' : k = t.rank c.left := by
        simpa using congrArg t.rank (u.rank.injective hleft)
      exact h (Or.inl (by simpa only [hj, hk'] using hk))

/-- An ordered sequence of adjacent crossings with its two endpoint labelings. -/
inductive Path : Extension P n → Extension P n → Type _
  | nil (u) : Path u u
  | cons {u v} (c : Crossing u) (rest : Path c.target v) : Path u v

private def Path.append {u v w : Extension P n} :
    Path u v → Path v w → Path u w
  | .nil _, rest => rest
  | .cons c tail, rest => .cons c (tail.append rest)

/-- Compose in crossing order. The inverse acts in reverse order. -/
def Path.transport {u v : Extension P n} : Path u v → (Extension P n ≃ Extension P n)
  | .nil _ => Equiv.refl _
  | .cons c rest => c.transport.trans rest.transport

private def AgreesBelow (u v : Extension P n) (k : ℕ) : Prop :=
  ∀ i : Fin n, i.val < k → u.rank.symm i = v.rank.symm i

private structure Alignment (u v : Extension P n) (k : ℕ) where
  last : Extension P n
  path : Path u last
  agrees : AgreesBelow last v k

/-- Move the occupant of target position `k` left to that position. -/
private def pull (u v : Extension P n) (k : Fin n)
    (fixed : AgreesBelow u v k.val) : Alignment u v (k.val + 1) :=
  let b := v.rank.symm k
  if h : k.val < (u.rank b).val then
    let j : Fin n := ⟨(u.rank b).val - 1, by have := (u.rank b).isLt; omega⟩
    let a := u.rank.symm j
    have ha : u.rank a = j := u.rank.apply_symm_apply j
    have hc : (u.rank a).val + 1 = (u.rank b).val := by
      rw [ha]
      change (u.rank b).val - 1 + 1 = (u.rank b).val
      omega
    have hj : k.val ≤ j.val := by
      change k.val ≤ (u.rank b).val - 1
      omega
    have htarget : k < v.rank a := by
      have hge : k ≤ v.rank a := by
        by_contra! hlt
        have he := fixed (v.rank a) hlt
        simp only [Equiv.symm_apply_apply] at he
        have he' : u.rank a = v.rank a := by simpa using (congrArg u.rank he).symm
        rw [ha] at he'
        have hv : (v.rank a).val < k.val := hlt
        have hv' := congrArg Fin.val he'
        omega
      refine lt_of_le_of_ne hge ?_
      intro he
      have he' : a = b := by
        apply v.rank.injective
        simpa [b] using he.symm
      rw [he'] at hc
      omega
    have hab : Incomparable a b := by
      constructor
      · intro hle
        have hv := v.monotone hle
        have hb : v.rank b = k := v.rank.apply_symm_apply k
        exact (not_le_of_gt htarget) (hb ▸ hv)
      · intro hle
        have hv : (u.rank b).val ≤ (u.rank a).val := u.monotone hle
        omega
    let c : Crossing u := ⟨a, b, hc, hab⟩
    have keep : AgreesBelow c.target v k.val := by
      intro i hi
      have hia : i ≠ u.rank a := by
        rw [ha]
        intro he
        have := congrArg Fin.val he
        omega
      have hib : i ≠ u.rank b := by
        intro he
        have := congrArg Fin.val he
        omega
      change (swapRank u a b).symm i = v.rank.symm i
      rw [swapRank_symm_apply, Equiv.swap_apply_of_ne_of_ne hia hib]
      exact fixed i hi
    have smaller : (c.target.rank b).val < (u.rank b).val := by
      change (swapRank u a b b).val < (u.rank b).val
      rw [swapRank_apply, Equiv.swap_apply_right]
      omega
    let tail := pull c.target v k keep
    ⟨tail.last, .cons c tail.path, tail.agrees⟩
  else
    ⟨u, .nil _, by
      intro i hi
      by_cases hp : i.val < k.val
      · exact fixed i hp
      have hik : i = k := Fin.ext (by omega)
      subst i
      have hk : u.rank b = k := by
        apply Fin.ext
        by_contra! hn
        have hlt : (u.rank b).val < k.val := by omega
        have he := fixed (u.rank b) hlt
        simp only [Equiv.symm_apply_apply] at he
        have he' : v.rank b = u.rank b := by simpa using congrArg v.rank he
        have hb : v.rank b = k := v.rank.apply_symm_apply k
        rw [hb] at he'
        have := congrArg Fin.val he'
        omega
      exact (congrArg u.rank.symm hk.symm).trans (u.rank.symm_apply_apply b)⟩
termination_by (u.rank (v.rank.symm k)).val
decreasing_by exact smaller

private def align (u v : Extension P n) (k : ℕ) (fixed : AgreesBelow u v k) : Path u v :=
  if hk : k < n then
    let first := pull u v ⟨k, hk⟩ fixed
    first.path.append (align first.last v (k + 1) first.agrees)
  else
    have he : u = v := by
      apply extension_ext
      intro x
      have ha := fixed (u.rank x) (by have := (u.rank x).isLt; omega)
      simpa using (congrArg v.rank ha).symm
    he ▸ Path.nil u
termination_by n - k
decreasing_by omega

/-- Scan target positions from left to right, pulling each occupant to its target position. -/
def canonicalPath (u v : Extension P n) : Path u v :=
  align u v 0 (by intro i h; omega)

/-- The direct bijection uses only the crossings determined by the two natural labelings. -/
def directBijection (u v : Extension P n) : Extension P n ≃ Extension P n :=
  (canonicalPath u v).transport

private theorem Path.transport_descentPositions {u v : Extension P n} (p : Path u v)
    (t : Extension P n) : descentPositions v (p.transport t) = descentPositions u t := by
  induction p generalizing t with
  | nil => rfl
  | cons c rest ih =>
    exact (ih (c.transport t)).trans (crossing_descentPositions c t)

private theorem small_transport {u v : Extension P n} (p : Path u v) (h : n ≤ 1) :
    p.transport = Equiv.refl _ := by
  cases p with
  | nil => rfl
  | @cons u v c rest =>
    have hc := c.consecutive
    have hl := (u.rank c.left).isLt
    have hr := (u.rank c.right).isLt
    omega

/-- The direct bijection preserves every descent position and is the identity for `n ≤ 1`. -/
theorem direct_transport (u v t : Extension P n) :
    descentPositions v (directBijection u v t) = descentPositions u t ∧
    (n ≤ 1 → directBijection u v = Equiv.refl _) := by
  exact ⟨(canonicalPath u v).transport_descentPositions t, small_transport (canonicalPath u v)⟩

end D5.S3.Combinatorics.Permutation.ElizaldeStrikerDirectDescent
