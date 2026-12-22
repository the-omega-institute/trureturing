/- GID: D5/S1/Words/RunLength/DestutterRecovery
   generality: G
   mirror-B: D5/B/S1/Words/RunLength/DestutterRecovery
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Destuttering and prefix run indices recover finite words exactly at interior coverage. -/

import Mathlib.Data.List.Destutter

/-!
# Indexed recovery from destuttering
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.RunLength.DestutterRecovery

universe u

variable {α : Type u} [DecidableEq α]

/-- The zero-based run index at the end of the prefix through position `i`. -/
def prefixChanges (l : List α) (i : Nat) : Nat :=
  ((l.take (i + 1)).destutter (· ≠ ·)).length - 1

private theorem seeded_head (a : α) (l : List α) :
    (l.destutter' (· ≠ ·) a)[0]? = some a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      by_cases h : a ≠ b
      · simp [List.destutter'_cons_pos l h]
      · rw [List.destutter'_cons_neg l h, ih]

private theorem seeded_read (l : List α) (a : α) (i : Nat) (hi : i ≤ l.length) :
    (l.destutter' (· ≠ ·) a)[((l.take i).destutter' (· ≠ ·) a).length - 1]? =
      (a :: l)[i]? := by
  induction l generalizing a i with
  | nil =>
      have he : i = 0 := by simpa using hi
      subst i
      rfl
  | cons b l ih =>
      cases i with
      | zero => simpa using seeded_head a (b :: l)
      | succ i =>
          have hil : i ≤ l.length := Nat.le_of_succ_le_succ hi
          by_cases h : a = b
          · subst a
            simpa only [List.take_succ_cons, List.destutter'_cons_neg (R := (· ≠ ·)) _ (not_not_intro (rfl : b = b)),
              List.getElem?_cons_succ] using ih b i hil
          · simp only [List.take_succ_cons, List.destutter'_cons_pos (R := (· ≠ ·)) _ h,
              List.length_cons,
              List.getElem?_cons_succ, Nat.add_sub_cancel]
            have hp : 0 < ((l.take i).destutter' (· ≠ ·) b).length :=
              List.length_pos_of_ne_nil (List.destutter'_ne_nil (a := b) (l.take i) (· ≠ ·))
            rw [show ((l.take i).destutter' (· ≠ ·) b).length =
                (((l.take i).destutter' (· ≠ ·) b).length - 1) + 1 by omega]
            simpa only [List.getElem?_cons_succ] using ih b i hil

/-- The prefix run index reads the original letter from the fully destuttered list. -/
theorem getElemOpt_destutter_prefixChanges (l : List α) {i : Nat} (hi : i < l.length) :
    (l.destutter (· ≠ ·))[prefixChanges l i]? = l[i]? := by
  cases l with
  | nil => simp at hi
  | cons a l =>
      simpa only [prefixChanges, List.take_succ_cons, List.destutter_cons'] using
        seeded_read l a i (by simpa only [List.length_cons, Nat.lt_succ_iff] using hi)

private theorem prefixChanges_zero {l : List α} (hl : 0 < l.length) :
    prefixChanges l 0 = 0 := by
  cases l with
  | nil => simp at hl
  | cons a l => simp [prefixChanges]

private theorem seeded_replicate_append (a : α) (m : Nat) (ys : List α) :
    (List.replicate m a ++ ys).destutter' (· ≠ ·) a = ys.destutter' (· ≠ ·) a := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append, List.destutter'_cons_neg _ (not_not_intro rfl), ih]

private theorem destutter_replicate_pos (a : α) {m : Nat} (hm : 0 < m) :
    (List.replicate m a).destutter (· ≠ ·) = [a] := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [List.replicate_succ, List.destutter_cons']
  simpa only [List.append_nil, List.destutter'_nil] using seeded_replicate_append a n []

private theorem destutter_two_blocks {a b : α} (hab : a ≠ b) {m n : Nat}
    (hm : 0 < m) (hn : 0 < n) :
    (List.replicate m a ++ List.replicate n b).destutter (· ≠ ·) = [a, b] := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 1 := ⟨n - 1, by omega⟩
  rw [List.replicate_succ, List.cons_append, List.destutter_cons', seeded_replicate_append,
    List.replicate_succ, List.destutter'_cons_pos _ hab]
  simpa only [List.append_nil, List.destutter'_nil] using
    congrArg (a :: ·) (seeded_replicate_append b q [])

private theorem prefixChanges_two_blocks {a b : α} (hab : a ≠ b) {m n : Nat}
    (hm : 0 < m) (hn : 0 < n) (i : Nat) :
    prefixChanges (List.replicate m a ++ List.replicate n b) i = if i < m then 0 else 1 := by
  unfold prefixChanges
  rw [List.take_append, List.length_replicate, List.take_replicate, List.take_replicate]
  by_cases hi : i < m
  · have hz : min (i + 1 - m) n = 0 := by omega
    rw [ite_eq_left hi, hz, List.replicate_zero, List.append_nil, destutter_replicate_pos a (by omega)]
    rfl
  · rw [ite_eq_right hi, destutter_two_blocks hab (by omega) (by omega)]
    rfl

/-- For a nontrivial alphabet, the compressed word and the sampled prefix run indices
determine every list of length `N` exactly when every interior position is sampled. -/
theorem sampled_recovery_iff [Nontrivial α] (N : Nat) (S : Set (Fin N)) :
    (∀ l m : List α, l.length = N → m.length = N →
      l.destutter (· ≠ ·) = m.destutter (· ≠ ·) →
      (∀ i : Fin N, i ∈ S → prefixChanges l i.val = prefixChanges m i.val) →
      l = m) ↔
    ∀ i : Fin N, 0 < i.val → i.val + 1 < N → i ∈ S := by
  classical
  constructor
  · intro recover i hi hlast
    by_contra hmissing
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    let l := List.replicate i.val a ++ List.replicate (N - i.val) b
    let m := List.replicate (i.val + 1) a ++ List.replicate (N - (i.val + 1)) b
    have hl : l.length = N := by simp [l, Nat.add_sub_of_le (Nat.le_of_lt i.isLt)]
    have hm : m.length = N := by simp [m, Nat.add_sub_of_le (Nat.le_of_lt hlast)]
    have hcl : l.destutter (· ≠ ·) = [a, b] := destutter_two_blocks hab hi (by omega)
    have hcm : m.destutter (· ≠ ·) = [a, b] := destutter_two_blocks hab (by omega) (by omega)
    have hlAt (k : Nat) : prefixChanges l k = if k < i.val then 0 else 1 :=
      prefixChanges_two_blocks hab hi (by omega) k
    have hmAt (k : Nat) : prefixChanges m k = if k < i.val + 1 then 0 else 1 :=
      prefixChanges_two_blocks hab (by omega) (by omega) k
    have e := recover l m hl hm (hcl.trans hcm.symm) (by
      intro j hj
      have hne : j.val ≠ i.val := fun e => hmissing ((Fin.ext e) ▸ hj)
      have same : j.val < i.val ↔ j.val < i.val + 1 := by omega
      simp only [hlAt, hmAt, same])
    have impossible := congrArg (fun x => prefixChanges x i.val) e
    rw [hlAt, hmAt, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)] at impossible
    exact Nat.one_ne_zero impossible
  · intro cover l m hl hm hc samples
    apply List.ext_getElem (hl.trans hm.symm)
    intro i hil him
    let j : Fin N := ⟨i, hl ▸ hil⟩
    have he : prefixChanges l i = prefixChanges m i := by
      by_cases hi₀ : i = 0
      · subst i
        exact (prefixChanges_zero hil).trans (prefixChanges_zero him).symm
      · by_cases hlast : i + 1 < N
        · exact samples j (cover j (Nat.pos_of_ne_zero hi₀) hlast)
        · unfold prefixChanges
          rw [List.take_of_length_le (by omega : l.length ≤ i + 1),
            List.take_of_length_le (by omega : m.length ≤ i + 1), hc]
    have el := getElemOpt_destutter_prefixChanges l hil
    have em := getElemOpt_destutter_prefixChanges m him
    rw [hc, he] at el
    have helem := el.symm.trans em
    rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem him] at helem
    exact Option.some.inj helem

end D5.S1.Words.RunLength.DestutterRecovery
