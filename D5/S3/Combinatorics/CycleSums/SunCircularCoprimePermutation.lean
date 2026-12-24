/- GID: D5/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every permitted size has a circular permutation with fixed endpoints and adjacent sums coprime to both neighbouring moduli. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Init
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Sun's Conjecture 3.9

Zhi-Wei Sun, *Some new problems in additive combinatorics*, arXiv:1309.1679v9,
p. 12, Conjecture 3.9 and Remark 3.9(ii). The odd paths follow Sun's
constructions. The even paths use a twelve-label splice and a choice of
orientation based on the size modulo three.
-/

namespace D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation

/-- Offsets −3, −2, 0, and 3, with offset 2 also allowed when 3 divides n.
Negative offsets are expressed by adding to the sum. -/
private def SpliceEdge (n x y : ℕ) : Prop :=
  x + y + 3 = n ∨ x + y + 2 = n ∨ x + y = n ∨ x + y = n + 3 ∨
    (n % 3 = 0 ∧ x + y = n + 2)

private instance (n : ℕ) : DecidableRel (SpliceEdge n) := fun x y => by
  unfold SpliceEdge
  infer_instance

private def SplicePath (n : ℕ) (path : List ℕ) : Prop :=
  path.Perm (List.range (n + 1)) ∧ path.head? = some 0 ∧ path.getLast? = some n ∧
    path.IsChain (SpliceEdge n)

private instance (n : ℕ) (path : List ℕ) : Decidable (SplicePath n path) := by
  unfold SplicePath
  infer_instance

private theorem chain_append {α : Type} {r : α → α → Prop} {left right : List α}
    {x y : α} (hl : left.IsChain r) (hr : right.IsChain r)
    (hlast : left.getLast? = some x) (hfirst : right.head? = some y) (hxy : r x y) :
    (left ++ right).IsChain r := by
  apply hl.append hr
  intro a ha b hb
  rw [hlast, Option.mem_some] at ha
  rw [hfirst, Option.mem_some] at hb
  subst a
  subst b
  exact hxy

private def splicePrefix (N : ℕ) : List ℕ :=
  [0, N - 2, 5, N - 5, 2, N - 4, 4, N - 1, 1, N - 3]

private theorem splice_perm {n : ℕ} (hn : 6 ≤ n) {path : List ℕ}
    (hp : path.Perm (List.range (n + 1))) :
    (splicePrefix (n + 12) ++ path.map (fun x => x + 6) ++ [3, n + 12]).Perm
      (List.range (n + 12 + 1)) := by
  have hlen : path.length = n + 1 := by simpa only [List.length_range] using hp.length_eq
  have hprefix (x : ℕ) (hx : x ∈ splicePrefix (n + 12)) :
      (x < 6 ∨ n + 6 < x) ∧ x ≠ 3 ∧ x < n + 12 := by
    simp only [splicePrefix, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hmiddle (x : ℕ) (hx : x ∈ path.map (fun y => y + 6)) : 6 ≤ x ∧ x ≤ n + 6 := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy' := List.mem_range.mp (hp.mem_iff.mp hy)
    omega
  have hdPrefix : (splicePrefix (n + 12)).Nodup := by
    simp only [splicePrefix, List.nodup_cons, List.nodup_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_false_eq_true, not_or, and_true]
    repeat' apply And.intro
    all_goals omega
  have hdMiddle : (path.map (fun x => x + 6)).Nodup :=
    (hp.nodup_iff.mpr List.nodup_range).map (fun _ _ h => by omega)
  have hdSuffix : ([3, n + 12] : List ℕ).Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_false_eq_true, and_true]
    omega
  have hdLeft : (splicePrefix (n + 12) ++ path.map (fun x => x + 6)).Nodup := by
    refine hdPrefix.append hdMiddle (List.disjoint_left.mpr ?_)
    intro x hx hy
    have h₁ := hprefix x hx
    have h₂ := hmiddle x hy
    omega
  have hd : (splicePrefix (n + 12) ++ path.map (fun x => x + 6) ++ [3, n + 12]).Nodup := by
    refine hdLeft.append hdSuffix (List.disjoint_left.mpr ?_)
    intro x hx hy
    simp only [List.mem_append] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hx with hx | hx
    · have := hprefix x hx
      omega
    · have := hmiddle x hx
      omega
  refine (List.subperm_of_subset hd ?_).perm_of_length_le ?_
  · intro x hx
    simp only [List.mem_append] at hx
    apply List.mem_range.mpr
    rcases hx with (hx | hx) | hx
    · have := (hprefix x hx).2.2
      omega
    · have := (hmiddle x hx).2
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
  · simp only [List.length_range, List.length_append, List.length_map, hlen, splicePrefix,
      List.length_cons, List.length_nil]
    omega

private theorem splice_path {n : ℕ} (hn : 6 ≤ n) {path : List ℕ}
    (hp : SplicePath n path) :
    SplicePath (n + 12) (splicePrefix (n + 12) ++ path.map (fun x => x + 6) ++ [3, n + 12]) := by
  unfold SplicePath at hp ⊢
  rcases hp with ⟨hperm, hfirst, hlast, hchain⟩
  let N := n + 12
  let middle := path.map (fun x => x + 6)
  have hmod : N % 3 = n % 3 := by
    change (n + 12) % 3 = n % 3
    simpa only [show (12 : ℕ) % 3 = 0 by decide, Nat.add_zero, Nat.mod_mod] using
      Nat.add_mod n 12 3
  have hmiddle : middle.IsChain (SpliceEdge N) := by
    apply (List.isChain_map (fun x : ℕ => x + 6)).mpr
    apply hchain.imp
    intro x y h
    unfold SpliceEdge at h ⊢
    rw [hmod]
    dsimp only [N]
    omega
  have hmidFirst : middle.head? = some 6 := by simp [middle, hfirst]
  have hmidLast : middle.getLast? = some (n + 6) := by simp [middle, hlast]
  have hpre : (splicePrefix N).IsChain (SpliceEdge N) := by
    simp only [splicePrefix, List.isChain_cons_cons, List.isChain_singleton, and_true]
    repeat' apply And.intro
    all_goals unfold SpliceEdge
    all_goals dsimp only [N]
    all_goals omega
  have hpreJoin : SpliceEdge N (N - 3) 6 := by
    unfold SpliceEdge
    dsimp only [N]
    omega
  have hsuffix : ([3, N] : List ℕ).IsChain (SpliceEdge N) := by
    rw [List.isChain_pair]
    unfold SpliceEdge
    omega
  have hpostJoin : SpliceEdge N (n + 6) 3 := by
    unfold SpliceEdge
    dsimp only [N]
    omega
  have hleft := chain_append hpre hmiddle
    (show (splicePrefix N).getLast? = some (N - 3) by rfl) hmidFirst hpreJoin
  refine ⟨splice_perm hn hperm, rfl, ?_, ?_⟩
  · simp [List.getLast?_append]
  · have hmidNonempty : middle ≠ [] := by
      intro hnil
      simp [hnil] at hmidLast
    have hleftLast : (splicePrefix N ++ middle).getLast? = some (n + 6) :=
      (List.getLast?_append_of_ne_nil (splicePrefix N) hmidNonempty).trans hmidLast
    exact chain_append hleft hsuffix hleftLast
      (show ([3, N] : List ℕ).head? = some 3 by rfl) hpostJoin

private theorem exists_splice_path (n : ℕ) :
    6 ≤ n → n % 2 = 0 → ∃ path, SplicePath n path := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn heven
    by_cases hsmall : n ≤ 16
    · have hseed : n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 := by omega
      rcases hseed with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨[0, 3, 1, 5, 4, 2, 6], by decide⟩
      · exact ⟨[0, 6, 2, 4, 7, 1, 5, 3, 8], by decide⟩
      · exact ⟨[0, 7, 1, 9, 4, 6, 2, 8, 5, 3, 10], by decide⟩
      · exact ⟨[0, 9, 1, 8, 6, 3, 11, 4, 10, 5, 7, 2, 12], by decide⟩
      · exact ⟨[0, 11, 1, 13, 4, 7, 10, 2, 12, 5, 6, 8, 9, 3, 14], by decide⟩
      · exact ⟨[0, 13, 1, 15, 4, 9, 7, 12, 2, 14, 5, 11, 8, 6, 10, 3, 16], by decide⟩
    · have hbase : 6 ≤ n - 12 := by omega
      have hstep : n - 12 + 12 = n := by omega
      have hparity : (n - 12) % 2 = 0 := by
        have h := congrArg (fun k : ℕ => k % 2) hstep
        change (n - 12 + 12) % 2 = n % 2 at h
        simpa only [Nat.add_mod (n - 12) 12 2, show (12 : ℕ) % 2 = 0 by decide,
          Nat.add_zero, Nat.mod_mod, heven] using h
      obtain ⟨path, hp⟩ := ih (n - 12) (by omega) hbase hparity
      have h := splice_path hbase hp
      rw [hstep] at h
      exact ⟨_, h⟩

/-- The offsets after choosing the orientation using n modulo 3. -/
private def AdmissibleOffset (n sum : ℕ) : Prop :=
  sum + 3 = n ∨ (sum + 2 = n ∧ n % 3 ≠ 2) ∨ sum = n ∨ sum = n + 3 ∨
    (sum = n + 2 ∧ n % 3 ≠ 1)

private theorem mem_le_of_perm_range {n x : ℕ} {path : List ℕ}
    (hp : path.Perm (List.range (n + 1))) (hx : x ∈ path) : x ≤ n :=
  Nat.le_of_lt_succ (List.mem_range.mp (hp.mem_iff.mp hx))

private theorem reflect_perm {n : ℕ} {path : List ℕ}
    (hp : path.Perm (List.range (n + 1))) :
    (path.reverse.map (fun x => n - x)).Perm (List.range (n + 1)) := by
  have hr := (List.reverse_perm path).trans hp
  have hd := hr.nodup_iff.mpr List.nodup_range
  have hdMap : (path.reverse.map (fun x => n - x)).Nodup := by
    apply hd.map_on
    intro x hx y hy hxy
    have hx' := mem_le_of_perm_range hr hx
    have hy' := mem_le_of_perm_range hr hy
    omega
  apply (List.perm_ext_iff_of_nodup hdMap List.nodup_range).mpr
  intro x
  constructor
  · intro hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (by omega)
  · intro hx
    have hx' := List.mem_range.mp hx
    refine List.mem_map.mpr ⟨n - x, hr.mem_iff.mpr (List.mem_range.mpr (by omega)), ?_⟩
    omega

private theorem orient_path {n : ℕ} {path : List ℕ} (hp : SplicePath n path) :
    ∃ oriented : List ℕ, oriented.Perm (List.range (n + 1)) ∧ oriented.head? = some 0 ∧
      oriented.getLast? = some n ∧ oriented.IsChain (fun x y => AdmissibleOffset n (x + y)) := by
  unfold SplicePath at hp
  rcases hp with ⟨hperm, hfirst, hlast, hchain⟩
  by_cases hreflect : n % 3 = 2
  · refine ⟨path.reverse.map (fun x => n - x), reflect_perm hperm, ?_, ?_, ?_⟩
    · simp [hlast]
    · simp [hfirst]
    · apply (List.isChain_map (fun x : ℕ => n - x)).mpr
      apply List.isChain_reverse.mpr
      refine List.IsChain.imp_of_mem_imp ?_ hchain
      intro x y hx hy hxy
      have hx' := mem_le_of_perm_range hperm hx
      have hy' := mem_le_of_perm_range hperm hy
      have hsum : (n - y) + (n - x) = 2 * n - (x + y) := by omega
      unfold SpliceEdge at hxy
      change AdmissibleOffset n ((n - y) + (n - x))
      rw [hsum]
      unfold AdmissibleOffset
      omega
  · refine ⟨path, hperm, hfirst, hlast, hchain.imp ?_⟩
    intro x y hxy
    unfold SpliceEdge at hxy
    unfold AdmissibleOffset
    omega

private theorem gcd_eq_gcd_of_sum_eq {s m d : ℕ} (h : s + d = m) :
    Nat.gcd s m = Nat.gcd d m := by
  calc
    Nat.gcd s m = Nat.gcd (m - d) m := by rw [show m - d = s by omega]
    _ = Nat.gcd d m := Nat.gcd_self_sub_left (by omega)

private theorem gcd_eq_gcd_of_eq_sum {s m d : ℕ} (h : s = m + d) :
    Nat.gcd s m = Nat.gcd d m := by
  rw [h, Nat.gcd_self_add_left]

private theorem gcd_two_of_odd (m : ℕ) (hm : m % 2 = 1) : Nat.gcd 2 m = 1 := by
  rw [Nat.gcd_rec 2 m, hm, Nat.gcd_one_left]

private theorem gcd_four_of_odd (m : ℕ) (hm : m % 2 = 1) : Nat.gcd 4 m = 1 := by
  have h : m % 4 = 1 ∨ m % 4 = 3 := by
    have hmod := Nat.mod_mod_of_dvd m (show 2 ∣ 4 by decide)
    omega
  rw [Nat.gcd_rec 4 m]
  rcases h with h | h <;> rw [h] <;> decide

private theorem gcd_three_of_mod_ne_zero (m : ℕ) (hm : m % 3 ≠ 0) : Nat.gcd 3 m = 1 := by
  have h : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rw [Nat.gcd_rec 3 m]
  rcases h with h | h <;> rw [h] <;> decide

private theorem admissible_gcd {n s : ℕ} (hn : 6 ≤ n) (heven : n % 2 = 0)
    (hs : AdmissibleOffset n s) :
    Nat.gcd s (n - 1) = 1 ∧ Nat.gcd s (n + 1) = 1 := by
  have hoddMinus : (n - 1) % 2 = 1 := by omega
  have hoddPlus : (n + 1) % 2 = 1 := by omega
  unfold AdmissibleOffset at hs
  rcases hs with hs | ⟨hs, hmod⟩ | hs | hs | ⟨hs, hmod⟩
  · constructor
    · exact (gcd_eq_gcd_of_sum_eq (d := 2) (by omega)).trans (gcd_two_of_odd _ hoddMinus)
    · exact (gcd_eq_gcd_of_sum_eq (d := 4) (by omega)).trans (gcd_four_of_odd _ hoddPlus)
  · constructor
    · exact (gcd_eq_gcd_of_sum_eq (d := 1) (by omega)).trans (Nat.gcd_one_left _)
    · have hm : (n + 1) % 3 ≠ 0 := by omega
      exact (gcd_eq_gcd_of_sum_eq (d := 3) (by omega)).trans (gcd_three_of_mod_ne_zero _ hm)
  · constructor
    · exact (gcd_eq_gcd_of_eq_sum (d := 1) (by omega)).trans (Nat.gcd_one_left _)
    · exact (gcd_eq_gcd_of_sum_eq (d := 1) (by omega)).trans (Nat.gcd_one_left _)
  · constructor
    · exact (gcd_eq_gcd_of_eq_sum (d := 4) (by omega)).trans (gcd_four_of_odd _ hoddMinus)
    · exact (gcd_eq_gcd_of_eq_sum (d := 2) (by omega)).trans (gcd_two_of_odd _ hoddPlus)
  · constructor
    · have hm : (n - 1) % 3 ≠ 0 := by omega
      exact (gcd_eq_gcd_of_eq_sum (d := 3) (by omega)).trans (gcd_three_of_mod_ne_zero _ hm)
    · exact (gcd_eq_gcd_of_eq_sum (d := 1) (by omega)).trans (Nat.gcd_one_left _)

/-- The even cases as a list permutation. Appending the initial label includes the closing edge. -/
private theorem conjecture3_9_even_list (n : ℕ) (hpos : 0 < n) (hne₂ : n ≠ 2) (hne₄ : n ≠ 4)
    (heven : Even n) :
    ∃ path : List ℕ, path.Perm (List.range (n + 1)) ∧ path.head? = some 0 ∧
      path.getLast? = some n ∧ (path ++ [0]).IsChain
        (fun x y => Nat.gcd (x + y) (n - 1) = 1 ∧ Nat.gcd (x + y) (n + 1) = 1) := by
  have hmod := Nat.even_iff.mp heven
  have hn : 6 ≤ n := by omega
  obtain ⟨path, hp⟩ := exists_splice_path n hn hmod
  obtain ⟨oriented, hperm, hfirst, hlast, hchain⟩ := orient_path hp
  refine ⟨oriented, hperm, hfirst, hlast, chain_append ?_ (List.isChain_singleton 0) hlast rfl ?_⟩
  · exact hchain.imp fun _ _ h => admissible_gcd hn hmod h
  · apply admissible_gcd hn hmod
    simp [AdmissibleOffset]

/-- For n = 2k + 1, the first path reverses the interior odd labels in place.
At positions `2j + 1, 2j + 2` its labels are `n - 2 - 2j, 2 + 2j`.
The second path reverses the interior even labels in place, giving `1 + 2j, n - 1 - 2j`. -/
private def label (k : ℕ) (second : Bool) (i : ℕ) : ℕ :=
  if 0 < i ∧ i < 2 * k + 1 ∧ i % 2 = (if second then 0 else 1) then
    2 * k + (if second then 2 else 0) - i
  else i

private theorem label_bound (k : ℕ) (second : Bool) {i : ℕ} (hi : i < 2 * k + 2) :
    label k second i < 2 * k + 2 := by
  cases second <;> simp only [label, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] <;>
    split_ifs <;> omega

private theorem label_involutive (k : ℕ) (second : Bool) :
    Function.Involutive (label k second) := by
  intro i
  cases second <;> simp only [label, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] <;>
    split_ifs <;> omega

private def oddPath (k : ℕ) (second : Bool) : List ℕ :=
  List.ofFn fun i : Fin (2 * k + 1 + 1) => label k second i

private theorem oddPath_perm (k : ℕ) (second : Bool) :
    (oddPath k second).Perm (List.range (2 * k + 1 + 1)) := by
  have hnodup : (oddPath k second).Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro i j hij
    simp only [oddPath, List.getElem_ofFn] at hij
    exact Fin.ext ((label_involutive k second).injective hij)
  refine (List.subperm_of_subset hnodup ?_).perm_of_length_le ?_
  · intro x hx
    obtain ⟨i, hindex, hi⟩ := List.mem_iff_getElem.mp hx
    simp only [oddPath, List.length_ofFn] at hindex
    simp only [oddPath, List.getElem_ofFn] at hi
    rw [← hi]
    exact List.mem_range.mpr (label_bound k second (by omega))
  · simp [oddPath]

private theorem oddPath_head (k : ℕ) (second : Bool) :
    (oddPath k second).head? = some 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [oddPath])]
  simp only [oddPath, List.getElem_ofFn]
  simp [label]

private theorem oddPath_last (k : ℕ) (second : Bool) :
    (oddPath k second).getLast? = some (2 * k + 1) := by
  rw [List.getLast?_eq_getElem?, show (oddPath k second).length - 1 = 2 * k + 1 by
    simp [oddPath], List.getElem?_eq_getElem (by simp [oddPath])]
  simp only [oddPath, List.getElem_ofFn]
  simp [label]

private theorem first_adjacent {k i : ℕ} (hk : 0 < k) (hi : i < 2 * k + 1) :
    let n := 2 * k + 1
    let s := label k false i + label k false (i + 1)
    s = n - 2 ∨ s = n ∨ s = 2 * n - 1 := by
  dsimp only
  simp only [label, Bool.false_eq_true, ite_false, Nat.add_zero]
  split_ifs <;> omega

private theorem second_adjacent {k i : ℕ} (hi : i < 2 * k + 1) :
    let n := 2 * k + 1
    let s := label k true i + label k true (i + 1)
    s = 1 ∨ s = n ∨ s = n + 2 := by
  dsimp only
  simp only [label, ite_true]
  split_ifs <;> omega

private def GoodSum (n s : ℕ) : Prop :=
  Nat.gcd s (n - 1) = 1 ∧ Nat.gcd s (n + 1) = 1

private theorem good_center {n : ℕ} (hn : 0 < n) : GoodSum n n := by
  constructor
  · have hs : 1 + (n - 1) = n := by omega
    calc
      Nat.gcd n (n - 1) = Nat.gcd (1 + (n - 1)) (n - 1) := by rw [hs]
      _ = 1 := by rw [Nat.gcd_add_self_left, Nat.gcd_one_left]
  · exact (gcd_eq_gcd_of_sum_eq (d := 1) (by omega)).trans (Nat.gcd_one_left _)

private theorem first_good {n s : ℕ} (hn : 3 ≤ n) (hm : (n + 1) % 3 ≠ 0)
    (hs : s = n - 2 ∨ s = n ∨ s = 2 * n - 1) : GoodSum n s := by
  have hlower : GoodSum n (n - 2) :=
    ⟨(gcd_eq_gcd_of_sum_eq (d := 1) (by omega)).trans (Nat.gcd_one_left _),
      (gcd_eq_gcd_of_sum_eq (d := 3) (by omega)).trans (gcd_three_of_mod_ne_zero (n + 1) hm)⟩
  rcases hs with rfl | rfl | rfl
  · exact hlower
  · exact good_center (by omega)
  · constructor
    · rw [show 2 * n - 1 = 1 + (n - 1) * 2 by omega,
        Nat.gcd_add_mul_left_left, Nat.gcd_one_left]
    · rw [show 2 * n - 1 = (n + 1) + (n - 2) by omega, Nat.gcd_self_add_left]
      exact hlower.2

private theorem second_good {n s : ℕ} (hn : 3 ≤ n) (hm : (n - 1) % 3 ≠ 0)
    (hs : s = 1 ∨ s = n ∨ s = n + 2) : GoodSum n s := by
  rcases hs with rfl | rfl | rfl
  · exact ⟨Nat.gcd_one_left _, Nat.gcd_one_left _⟩
  · exact good_center (by omega)
  · constructor
    · rw [show n + 2 = (n - 1) + 3 by omega, Nat.gcd_self_add_left]
      exact gcd_three_of_mod_ne_zero (n - 1) hm
    · rw [show n + 2 = (n + 1) + 1 by omega, Nat.gcd_self_add_left, Nat.gcd_one_left]

private theorem oddPath_cycle (k : ℕ) (second : Bool)
    (hedge : ∀ i < 2 * k + 1, GoodSum (2 * k + 1)
      (label k second i + label k second (i + 1))) :
    (oddPath k second ++ [0]).IsChain (fun x y => GoodSum (2 * k + 1) (x + y)) := by
  refine List.isChain_append.mpr ⟨?_, List.isChain_singleton _, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [oddPath, List.length_ofFn] at hi
    simpa only [oddPath, List.getElem_ofFn] using hedge i (by omega)
  · intro x hx y hy
    simp only [oddPath_last, Option.mem_some] at hx
    change y ∈ (some 0 : Option ℕ) at hy
    simp only [Option.mem_some] at hy
    subst x
    subst y
    simpa only [Nat.add_zero] using good_center (n := 2 * k + 1) (by omega)

private theorem conjecture3_9_one :
    ∃ path : List ℕ, path.Perm (List.range (1 + 1)) ∧ path.head? = some 0 ∧
      path.getLast? = some 1 ∧ (path ++ [0]).IsChain
        (fun x y => Nat.gcd (x + y) (1 - 1) = 1 ∧ Nat.gcd (x + y) (1 + 1) = 1) := by
  refine ⟨[0, 1], by decide, rfl, rfl, ?_⟩
  simp [List.isChain_cons_cons]

/-- The odd cases as a list permutation. Appending 0 includes the closing edge from n. -/
private theorem conjecture3_9_odd_list (n : ℕ) (hodd : Odd n) :
    ∃ path : List ℕ, path.Perm (List.range (n + 1)) ∧ path.head? = some 0 ∧
      path.getLast? = some n ∧ (path ++ [0]).IsChain
        (fun x y => Nat.gcd (x + y) (n - 1) = 1 ∧ Nat.gcd (x + y) (n + 1) = 1) := by
  have hmod := Nat.odd_iff.mp hodd
  by_cases hone : n = 1
  · subst n
    exact conjecture3_9_one
  let k := n / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hn : n = 2 * k + 1 := by dsimp [k]; omega
  rw [hn]
  by_cases hm : (2 * k + 1 + 1) % 3 = 0
  · -- Then n ≡ 5 (mod 6), so the second path applies.
    refine ⟨oddPath k true, oddPath_perm k true, oddPath_head k true, oddPath_last k true,
      oddPath_cycle k true ?_⟩
    intro i hi
    exact second_good (by omega) (by omega) (second_adjacent hi)
  · -- Here n ≡ 1 or 3 (mod 6), so the first path applies.
    refine ⟨oddPath k false, oddPath_perm k false, oddPath_head k false, oddPath_last k false,
      oddPath_cycle k false ?_⟩
    intro i hi
    exact first_good (by omega) hm (first_adjacent hk hi)

/-- Convert an endpoint-preserving list cycle to the corresponding cyclic Fin permutation. -/
private theorem finRotate_of_list {n : ℕ} {path : List ℕ}
    (hperm : path.Perm (List.range (n + 1))) (hfirst : path.head? = some 0)
    (hlast : path.getLast? = some n)
    (hcycle : (path ++ [0]).IsChain
      (fun x y => Nat.gcd (x + y) (n - 1) = 1 ∧ Nat.gcd (x + y) (n + 1) = 1)) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), e 0 = 0 ∧ e (Fin.last n) = Fin.last n ∧
      ∀ i : Fin (n + 1),
        Nat.gcd ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) (n - 1) = 1 ∧
        Nat.gcd ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) (n + 1) = 1 := by
  have hlen : path.length = n + 1 := by simpa only [List.length_range] using hperm.length_eq
  let value (i : Fin (n + 1)) : Fin (n + 1) :=
    let hi : i.val < path.length := by simpa only [hlen] using i.isLt
    ⟨path[i.val]'hi, List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem hi))⟩
  have hbij : Function.Bijective value := by
    constructor
    · intro i j hij
      have hd := hperm.nodup_iff.mpr List.nodup_range
      have hindex :
          (⟨i.val, by rw [hlen]; exact i.isLt⟩ : Fin path.length) =
            ⟨j.val, by rw [hlen]; exact j.isLt⟩ :=
        hd.injective_get (congrArg Fin.val hij)
      exact Fin.ext (congrArg (fun a : Fin path.length => a.val) hindex)
    · intro x
      have hx : x.val ∈ path := hperm.mem_iff.mpr (List.mem_range.mpr x.isLt)
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨j, by simpa only [hlen] using hj⟩, Fin.ext heq⟩
  let e := Equiv.ofBijective value hbij
  have hzero : e 0 = 0 := by
    apply Fin.ext
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < path.length by omega)] at hfirst
    exact Option.some.inj hfirst
  have hend : e (Fin.last n) = Fin.last n := by
    apply Fin.ext
    rw [List.getLast?_eq_getElem?, show path.length - 1 = n by omega,
      List.getElem?_eq_getElem (show n < path.length by omega)] at hlast
    exact Option.some.inj hlast
  refine ⟨e, hzero, hend, ?_⟩
  intro i
  by_cases hi : i = Fin.last n
  · subst i
    rw [finRotate_last, hzero, hend]
    exact (List.isChain_append.mp hcycle).2.2 n
      (by rw [hlast]; exact Option.mem_some_self n) 0 (Option.mem_some_self 0)
  · have hi' : i.val + 1 < n + 1 := Nat.succ_lt_succ (Fin.val_lt_last hi)
    have hnext : finRotate (n + 1) i = (⟨i.val + 1, hi'⟩ : Fin (n + 1)) :=
      Fin.ext (coe_finRotate_of_ne_last hi)
    rw [hnext]
    exact hcycle.left_of_append.getElem i.val (by simpa only [hlen] using hi')

/-- Sun's Conjecture 3.9. The rotation includes the edge from the last index to zero. -/
theorem result (n : ℕ) (hpos : 0 < n) (hne₂ : n ≠ 2) (hne₄ : n ≠ 4) :
    ∃ e : Fin (n + 1) ≃ Fin (n + 1), e 0 = 0 ∧ e (Fin.last n) = Fin.last n ∧
      ∀ i : Fin (n + 1),
        Nat.gcd ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) (n - 1) = 1 ∧
        Nat.gcd ((e i : ℕ) + (e (finRotate (n + 1) i) : ℕ)) (n + 1) = 1 := by
  obtain ⟨path, hperm, hfirst, hlast, hcycle⟩ :
      ∃ path : List ℕ, path.Perm (List.range (n + 1)) ∧ path.head? = some 0 ∧
        path.getLast? = some n ∧ (path ++ [0]).IsChain
          (fun x y => Nat.gcd (x + y) (n - 1) = 1 ∧ Nat.gcd (x + y) (n + 1) = 1) := by
    rcases Nat.even_or_odd n with heven | hodd
    · exact conjecture3_9_even_list n hpos hne₂ hne₄ heven
    · exact conjecture3_9_odd_list n hodd
  exact finRotate_of_list hperm hfirst hlast hcycle

end D5.S3.Combinatorics.CycleSums.SunCircularCoprimePermutation
