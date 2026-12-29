/- GID: D5/S3/Combinatorics/PartizanGame/Octal072031
   generality: I
   mirror-B: D5/B/S3/Combinatorics/PartizanGame/Octal072031
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact Conway values of the even heaps of 0.72:0.31. -/


import D5.S3.Combinatorics.PartizanGame.Port.Game.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.Abel

/-! Normal-play heap values for Liang's partizan octal game 0.72:0.31
(arXiv:2612.33204v1, §6.3), in Conway's quotient of game forms. -/

noncomputable section
open Set
namespace LiangOctal

abbrev CG := Game.{0}

abbrev cut (L R : Set CG) [Small.{0} L] [Small.{0} R] : CG := !{L | R}

private theorem cut_le_cut {L R L' R' : Set CG}
    [Small.{0} L] [Small.{0} R] [Small.{0} L'] [Small.{0} R'] :
    cut L R ≤ cut L' R' ↔
      (∀ x ∈ L, ¬ cut L' R' ≤ x) ∧ (∀ y ∈ R', ¬ y ≤ cut L R) :=
  Game.ofSets_le_ofSets_iff

private theorem left_blocks {L R : Set CG} [Small.{0} L] [Small.{0} R] {x y : CG}
    (hx : x ∈ L) (h : y ≤ x) : ¬ cut L R ≤ y :=
  fun hy => Game.lf_ofSets_of_mem_left (t := R) hx (hy.trans h)

private theorem right_blocks {L R : Set CG} [Small.{0} L] [Small.{0} R] {x y : CG}
    (hx : x ∈ R) (h : x ≤ y) : ¬ y ≤ cut L R :=
  fun hy => Game.ofSets_lf_of_mem_right (s := L) hx (h.trans hy)

private theorem cut_zero : cut ∅ ∅ = 0 := by
  exact (Game.zero_def.trans (ofSets_eq_ofSets_cases (fun _ ↦ (∅ : Set CG)) trivial)).symm

private theorem cut_le_zero {L R : Set CG} [Small.{0} L] [Small.{0} R] :
    cut L R ≤ 0 ↔ ∀ x ∈ L, ¬ 0 ≤ x := by
  simp only [← cut_zero, cut_le_cut, mem_empty_iff_false, false_implies, implies_true, and_true]

private theorem zero_le_cut {L R : Set CG} [Small.{0} L] [Small.{0} R] :
    0 ≤ cut L R ↔ ∀ y ∈ R, ¬ y ≤ 0 := by
  simp only [← cut_zero, cut_le_cut, mem_empty_iff_false, false_implies, implies_true, true_and]

private theorem cut_out (L R : Set CG) [Small.{0} L] [Small.{0} R] :
    cut L R = Game.mk !{Game.out '' L | Game.out '' R} := by
  simp [Set.image_image]

private theorem cut_add (L R L' R' : Set CG)
    [Small.{0} L] [Small.{0} R] [Small.{0} L'] [Small.{0} R'] :
    cut L R + cut L' R' =
      cut ((· + cut L' R') '' L ∪ (cut L R + ·) '' L')
          ((· + cut L' R') '' R ∪ (cut L R + ·) '' R') := by
  conv_lhs => rw [cut_out L R, cut_out L' R', ← Game.mk_add, IGame.ofSets_add_ofSets]
  simp only [Game.mk_ofSets, Set.image_union, Set.image_image,
    Game.mk_add, Game.out_eq]
  simp only [Set.image_id']

private theorem cut_neg (L R : Set CG) [Small.{0} L] [Small.{0} R] :
    -cut L R = cut ((-·) '' R) ((-·) '' L) := by
  conv_lhs => rw [cut_out L R, ← Game.mk_neg, IGame.neg_ofSets]
  simp only [Game.mk_ofSets, ← Set.image_neg_eq_neg, Set.image_image,
    Game.mk_neg, Game.out_eq]

private theorem cut_drop_right {L : Set CG} [Small.{0} L] {a b : CG} (h : a ≤ b) :
    cut L {a, b} = cut L {a} := by
  apply le_antisymm <;> rw [cut_le_cut]
  · exact ⟨fun x hx => left_blocks hx le_rfl, by
      intro y hy
      rcases Set.mem_singleton_iff.1 hy with rfl
      exact right_blocks (by simp) le_rfl⟩
  · refine ⟨fun x hx => left_blocks hx le_rfl, ?_⟩
    intro y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact right_blocks (by simp) le_rfl
    · exact right_blocks (by simp) h

def star : CG := cut {0} {0}
def up : CG := cut {0} {star}

private theorem star_not_nonneg : ¬ 0 ≤ star := right_blocks (by simp) le_rfl
private theorem star_not_nonpos : ¬ star ≤ 0 := left_blocks (by simp) le_rfl

private theorem neg_star : -star = star := by simp [star, cut_neg]

private theorem star_add_star : star + star = 0 := by
  calc
    star + star = -star + star := congrArg (· + star) neg_star.symm
    _ = 0 := neg_add_cancel _

private theorem up_pos : 0 < up := by
  refine lt_of_le_not_ge (zero_le_cut.2 ?_) (left_blocks (by simp) le_rfl)
  simpa using star_not_nonpos

/-- Heap moves of 0.72:0.31. A split removes one token and leaves two
positive heap sizes. The empty heap is the zero game. -/
def heap : Nat → CG
  | 0 => 0
  | 1 => star
  | 2 => cut {star} {star, 0}
  | n + 3 =>
      cut ({heap (n + 2), heap (n + 1)} ∪
        Set.range (fun a : {a : Nat // 1 ≤ a ∧ a ≤ n + 1} =>
          heap a.val + heap (n + 2 - a.val)))
        {heap (n + 2)}
termination_by n => n
decreasing_by all_goals (try have := a.property); omega

private theorem heap_one : heap 1 = star := by rw [heap]

private theorem heap_two : heap 2 = cut {star} {star, 0} := by rw [heap]

private theorem heap_two_eq_neg_up : heap 2 = -up := by
  have neg_up : -up = cut {star} {0} := by
    simp only [up, cut_neg, image_singleton, neg_star, neg_zero]
  have hs : ¬ star ≤ -up := by
    rw [star, neg_up, cut_le_cut]
    exact fun h => h.1 0 (by simp) (neg_up ▸ neg_nonpos.mpr up_pos.le)
  rw [heap_two, neg_up]
  apply le_antisymm <;> rw [cut_le_cut]
  · exact ⟨fun x hx => left_blocks hx le_rfl, by
      intro y hy
      rcases Set.mem_singleton_iff.1 hy with rfl
      exact right_blocks (by simp) le_rfl⟩
  · refine ⟨fun x hx => left_blocks hx le_rfl, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨neg_up ▸ hs, right_blocks (by simp) le_rfl⟩


/-- The two families of candidate values, indexed by their coefficient of up. -/
def M (j : Int) : CG := j • up
def T (j : Int) : CG := M j + star

private theorem M_add (i j : Int) : M (i + j) = M i + M j := add_zsmul _ _ _
private theorem M_zero : M 0 = 0 := zero_zsmul _
private theorem M_one : M 1 = up := one_zsmul _
private theorem M_neg (i : Int) : M (-i) = -M i := neg_zsmul _ _
private theorem T_zero : T 0 = star := by simp [T, M_zero]

private theorem M_succ (i : Int) : M (i + 1) = M i + up := by rw [M_add, M_one]

private theorem T_succ (i : Int) : T (i + 1) = T i + up := by
  simp only [T, M_succ]
  abel

private theorem T_def (i : Int) : T i = M i + star := rfl

private theorem T_add_star (i : Int) : T i + star = M i := by
  rw [T, add_assoc, star_add_star, add_zero]

private theorem M_mono : Monotone M :=
  fun _ _ h => zsmul_le_zsmul_left up_pos.le h

private theorem M_strict : StrictMono M :=
  fun _ _ h => zsmul_lt_zsmul_left up_pos h

private theorem T_mono : Monotone T :=
  fun _ _ h => add_le_add_left (M_mono h) _

private theorem T_strict : StrictMono T :=
  fun _ _ h => add_lt_add_left (M_strict h) _

private theorem M_cut (n : Nat) :
    M ((n : Int) + 1) = cut {M n} {T n} := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_add, M_one, M_zero, T_zero, up]
  | succ n ih =>
    have h := cut_add ({M (n : Int)} : Set CG) {T n} {0} {star}
    change cut {M (n : Int)} {T n} + up = _ at h
    rw [← ih] at h
    rw [Nat.cast_succ, M_succ, h]
    simp only [image_singleton, add_zero]
    change cut ({M n + up} ∪ {M ((n : Int) + 1)})
      ({T n + up} ∪ {M ((n : Int) + 1) + star}) = _
    rw [← M_succ, ← T_succ, ← T_def]
    simp only [union_self]

private theorem T_cut (n : Nat) :
    T ((n : Int) + 1) = cut {T n, M ((n : Int) + 1)} {M n} := by
  have h := cut_add ({M n} : Set CG) {T n} {0} {0}
  rw [← M_cut] at h
  change M ((n : Int) + 1) + star = _ at h
  rw [T, h]
  simp only [image_singleton, add_zero, singleton_union]
  change cut {T n, M ((n : Int) + 1)} {T n + star, M ((n : Int) + 1)} = _
  rw [T_add_star]
  exact cut_drop_right (L := {T n, M ((n : Int) + 1)}) (M_mono (a := (n : Int)) (b := (n : Int) + 1) (by omega))

private theorem M_cut_of_pos {k : Int} (hk : 0 < k) :
    M k = cut {M (k - 1)} {T (k - 1)} := by
  have h : ((k - 1).toNat : Int) = k - 1 := Int.toNat_of_nonneg (by omega)
  simpa only [h, sub_add_cancel] using M_cut (k - 1).toNat

private theorem T_cut_of_pos {k : Int} (hk : 0 < k) :
    T k = cut {T (k - 1), M k} {M (k - 1)} := by
  have h : ((k - 1).toNat : Int) = k - 1 := Int.toNat_of_nonneg (by omega)
  simpa only [h, sub_add_cancel] using T_cut (k - 1).toNat

private theorem T_one_cut : T 1 = cut {star, up} {0} := by
  simpa only [Nat.cast_zero, zero_add, T_zero, M_one, M_zero] using T_cut 0

private theorem T_one_not_nonneg : ¬ 0 ≤ T 1 := by
  rw [T_one_cut]
  exact right_blocks (by simp) le_rfl

private theorem T_one_not_nonpos : ¬ T 1 ≤ 0 := by
  rw [T_one_cut]
  exact left_blocks (by simp) up_pos.le

private theorem not_T_le_M_same (k : Int) : ¬ T k ≤ M k := by
  intro h
  apply star_not_nonpos
  exact le_of_add_le_add_left (a := M k) (by simpa only [add_zero, ← T_def] using h)

private theorem not_M_le_T_same (k : Int) : ¬ M k ≤ T k := by
  intro h
  apply star_not_nonneg
  have h' : M k + 0 ≤ M k + star := by simpa only [add_zero, ← T_def] using h
  exact le_of_add_le_add_left h'

private theorem not_M_le_T_prev (k : Int) : ¬ M k ≤ T (k - 1) :=
  fun h => not_M_le_T_same k (h.trans (T_mono (by omega)))

private theorem not_T_prev_le_M (k : Int) : ¬ T (k - 1) ≤ M k := by
  intro h
  apply T_one_not_nonneg
  have eq : T (k - 1) + T 1 = M k := by
    rw [T, T, M_one]
    calc
      M (k - 1) + star + (up + star) = (M (k - 1) + up) + (star + star) := by abel
      _ = M k := by rw [star_add_star, add_zero, ← M_succ, sub_add_cancel]
  rw [← eq] at h
  exact le_of_add_le_add_left (by simpa only [add_zero] using h)


/-- Values of all ordered splits after one removal from a heap of size `n+3`. -/
def splits (n : Nat) : Set CG :=
  Set.range (fun a : {a : Nat // 1 ≤ a ∧ a ≤ n + 1} =>
    heap a.val + heap (n + 2 - a.val))

instance (n : Nat) : Small.{0} (splits n) := by
  unfold splits
  infer_instance

private theorem mem_splits {n : Nat} {x : CG} :
    x ∈ splits n ↔ ∃ a b : Nat, 1 ≤ a ∧ 1 ≤ b ∧ a + b = n + 2 ∧
      heap a + heap b = x := by
  constructor
  · rintro ⟨⟨a, ha, ha'⟩, rfl⟩
    exact ⟨a, n + 2 - a, ha, by omega, by omega, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨⟨a, ha, by omega⟩, by
      change heap a + heap (n + 2 - a) = _
      rw [show n + 2 - a = b by omega]⟩

private theorem heap_succ_succ_succ (n : Nat) :
    heap (n + 3) = cut ({heap (n + 2), heap (n + 1)} ∪ splits n) {heap (n + 2)} := by
  rw [heap]
  rfl

private theorem splits_zero : splits 0 = {0} := by
  ext x
  simp only [mem_splits, mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rw [show a = 1 by omega, show b = 1 by omega, heap_one, star_add_star]
  · rintro rfl
    exact ⟨1, 1, by decide, by decide, rfl, by rw [heap_one, star_add_star]⟩

private theorem splits_one : splits 1 = {star + -up} := by
  ext x
  simp only [mem_splits, mem_singleton_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have h : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 := by omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [heap_one, heap_two_eq_neg_up]
    · rw [heap_one, heap_two_eq_neg_up, add_comm]
  · rintro rfl
    exact ⟨1, 2, by decide, by decide, rfl, by rw [heap_one, heap_two_eq_neg_up]⟩

private theorem neg_up_lt_zero : -up < 0 := neg_neg_of_pos up_pos

private theorem heap_three_raw : heap 3 = cut {-up, star, 0} {-up} := by
  simp only [heap_succ_succ_succ 0, splits_zero]
  change cut ({heap 2, heap 1} ∪ {0}) {heap 2} = _
  rw [heap_one, heap_two_eq_neg_up]
  simp only [insert_union, singleton_union]

private theorem heap_three_not_nonneg : ¬ 0 ≤ heap 3 := by
  rw [heap_three_raw]
  exact right_blocks (by simp) neg_up_lt_zero.le

private theorem heap_three_not_nonpos : ¬ heap 3 ≤ 0 := by
  rw [heap_three_raw]
  exact left_blocks (by simp) le_rfl

private theorem neg_up_not_le_star : ¬ -up ≤ star := by
  intro h
  apply T_one_not_nonneg
  have h' := add_le_add_left h up
  rw [neg_add_cancel, add_comm star up, ← M_one, ← T_def] at h'
  exact h'

private theorem star_lt_heap_three : star < heap 3 := by
  have hleft := heap_three_not_nonpos
  rw [heap_three_raw] at hleft ⊢
  apply lt_of_le_not_ge _ (left_blocks (by simp) le_rfl)
  rw [star, cut_le_cut]
  simp only [mem_singleton_iff, forall_eq]
  exact
    ⟨hleft, neg_up_not_le_star⟩

private theorem heap_three_lt_T_one : heap 3 < T 1 := by
  have hright := heap_three_not_nonneg
  rw [heap_three_raw] at hright ⊢
  rw [T_one_cut]
  apply lt_of_le_not_ge
  · rw [cut_le_cut]
    refine ⟨?_, by simpa only [mem_singleton_iff, forall_eq] using hright⟩
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact left_blocks (show up ∈ ({star, up} : Set CG) by simp)
        (neg_up_lt_zero.le.trans up_pos.le)
    · exact left_blocks (by simp) le_rfl
    · exact left_blocks (show up ∈ ({star, up} : Set CG) by simp) up_pos.le
  · have h : -up ≤ cut {star, up} {0} := by
      rw [← heap_two_eq_neg_up, heap_two, cut_le_cut]
      exact ⟨fun x hx => left_blocks (by
        rcases Set.mem_singleton_iff.1 hx with rfl
        simp) le_rfl, by
        intro y hy
        rcases Set.mem_singleton_iff.1 hy with rfl
        exact right_blocks (by simp) le_rfl⟩
    exact right_blocks (by simp) h

private theorem heap_four : heap 4 = 0 := by
  simp only [heap_succ_succ_succ 1, splits_one]
  change cut ({heap 3, heap 2} ∪ {star + -up}) {heap 3} = 0
  rw [heap_two_eq_neg_up]
  apply le_antisymm
  · rw [cut_le_zero]
    intro x hx
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with (rfl | rfl) | rfl
    · exact heap_three_not_nonneg
    · exact not_le_of_gt neg_up_lt_zero
    · intro h
      apply T_one_not_nonpos
      have h' : star + up ≤ 0 := by
        simpa only [neg_zero, neg_add, neg_star, neg_neg] using neg_le_neg h
      calc
        T 1 = up + star := by rw [T_def, M_one]
        _ = star + up := add_comm _ _
        _ ≤ 0 := h'
  · rw [zero_le_cut]
    simpa only [mem_singleton_iff, forall_eq] using heap_three_not_nonpos

private theorem cut_le_single_right {L L' : Set CG} {r r' : CG}
    [Small.{0} L] [Small.{0} L'] :
    cut L {r} ≤ cut L' {r'} ↔
      (∀ x ∈ L, ¬ cut L' {r'} ≤ x) ∧ ¬ r' ≤ cut L {r} := by
  simp only [cut_le_cut, mem_singleton_iff, forall_eq]

private theorem self_right {L : Set CG} {r : CG} [Small.{0} L] :
    ¬ r ≤ cut L {r} := right_blocks (by simp) le_rfl

private theorem left_le_heap_cut {c d y : CG} {S : Set CG} [Small.{0} S]
    (h : y ≤ c ∨ y ≤ d) : ¬ cut ({c, d} ∪ S) {c} ≤ y := by
  rcases h with hc | hd
  · exact left_blocks (show c ∈ ({c, d} ∪ S : Set CG) by simp) hc
  · exact left_blocks (show d ∈ ({c, d} ∪ S : Set CG) by simp) hd

private theorem heap_five : heap 5 = T 1 := by
  have hx : heap 5 = cut ({0, heap 3} ∪ splits 2) {0} := by
    rw [heap_succ_succ_succ 2]
    change cut ({heap 4, heap 3} ∪ splits 2) {heap 4} = _
    rw [heap_four]
  have hn : ¬ T 1 ≤ up := M_one ▸ not_T_le_M_same 1
  have hs (x : CG) (hx : x ∈ splits 2) : ¬ T 1 ≤ x := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_splits.mp hx
    have cases : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by omega
    have hsum : star + heap 3 ≤ up := by
      calc
        star + heap 3 ≤ star + T 1 := add_le_add_right heap_three_lt_T_one.le _
        _ = up := by rw [add_comm, T_add_star, M_one]
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [heap_one]
      exact fun h => hn (h.trans hsum)
    · rw [heap_one, add_comm]
      exact fun h => hn (h.trans hsum)
    · rw [heap_two_eq_neg_up]
      exact fun h => T_one_not_nonpos
        (h.trans (by simpa only [add_zero] using add_le_add neg_up_lt_zero.le neg_up_lt_zero.le))
  apply le_antisymm
  · rw [hx, T_one_cut, cut_le_single_right]
    refine ⟨?_, self_right⟩
    intro x h
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at h
    rw [← T_one_cut]
    rcases h with (rfl | rfl) | h
    · exact T_one_not_nonpos
    · exact not_le_of_gt heap_three_lt_T_one
    · exact hs x h
  · rw [hx, T_one_cut, cut_le_single_right]
    refine ⟨?_, self_right⟩
    intro x h
    simp only [mem_insert_iff, mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact left_le_heap_cut (Or.inr star_lt_heap_three.le)
    · have hnot : ¬ cut ({0, heap 3} ∪ splits 2) {0} ≤ 0 :=
        left_le_heap_cut (Or.inl le_rfl)
      have hstar : star ≤ cut ({0, heap 3} ∪ splits 2) {0} := by
        rw [star, cut_le_single_right]
        exact ⟨fun x h => by
          simp only [mem_singleton_iff] at h
          subst x
          exact hnot, star_not_nonneg⟩
      have hnup : ¬ star ≤ up := by
        rw [up]
        exact self_right
      exact fun hle => hnup (hstar.trans hle)

private def adjustment (a : Nat) : Int :=
  if a = 1 then 3 else if a = 2 then 1 else if a = 3 then 2 else 0

private def index (a : Nat) : Int := (a : Int) - 4

private def form (a : Nat) (i : Int) : CG :=
  if a % 2 = 0 then M i else T i

private def encoded (a : Nat) : CG := form a (index a + adjustment a)

private theorem heap_le_encoded {a : Nat} (ha : 1 ≤ a)
    (h : 4 ≤ a → heap a = form a (index a)) : heap a ≤ encoded a := by
  rcases (show a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with rfl | rfl | rfl | ha'
  · change heap 1 ≤ T 0
    rw [T_zero, heap_one]
  · have eq : encoded 2 = -up := by
      change M (-1) = -up
      rw [M_neg, M_one]
    rw [eq, heap_two_eq_neg_up]
  · change heap 3 ≤ T 1
    exact heap_three_lt_T_one.le
  · rw [h ha', encoded]
    have hz : adjustment a = 0 := by
      simp [adjustment, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega]
    rw [hz, add_zero]

private theorem T_add_M (i j : Int) : T i + M j = T (i + j) := by
  simp only [T_def, M_add]
  abel

private theorem M_add_T (i j : Int) : M i + T j = T (i + j) := by
  simp only [T_def, M_add, add_assoc]

private theorem T_add_T (i j : Int) : T i + T j = M (i + j) := by
  simp only [T_def, M_add]
  calc
    M i + star + (M j + star) = M i + M j + (star + star) := by abel
    _ = M i + M j := by rw [star_add_star, add_zero]

private theorem form_add (a b : Nat) (i j : Int) :
    form a i + form b j = form (a + b) (i + j) := by
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · simpa only [form, ite_eq_left ha, ite_eq_left hb, ite_eq_left (show (a+b) % 2 = 0 by omega)]
      using (M_add i j).symm
  · simpa only [form, ite_eq_left ha, ite_eq_right hb, ite_eq_right (show ¬ (a+b) % 2 = 0 by omega)]
      using M_add_T i j
  · simpa only [form, ite_eq_right ha, ite_eq_left hb, ite_eq_right (show ¬ (a+b) % 2 = 0 by omega)]
      using T_add_M i j
  · simpa only [form, ite_eq_right ha, ite_eq_right hb, ite_eq_left (show (a+b) % 2 = 0 by omega)]
      using T_add_T i j

private theorem adjustment_odd_heap {a b : Nat} (hs : 4 ≤ a + b) :
    adjustment a + adjustment b ≤ 5 := by
  unfold adjustment
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem adjustment_even_heap {a b : Nat} (hs : 5 ≤ a + b)
    (ho : (a + b) % 2 = 1) : adjustment a + adjustment b ≤ 3 := by
  unfold adjustment
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem split_encodes {n : Nat} (ih : ∀ a < n + 3, 4 ≤ a → heap a = form a (index a))
    {x : CG} (hx : x ∈ splits n) :
    ∃ a b : Nat, a + b = n + 2 ∧
      x ≤ form (a + b) (index a + adjustment a + (index b + adjustment b)) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_splits.mp hx
  refine ⟨a, b, hab, ?_⟩
  exact (add_le_add (heap_le_encoded ha (ih a (by omega)))
    (heap_le_encoded hb (ih b (by omega)))).trans_eq (form_add _ _ _ _)

private theorem split_bound_odd {n : Nat} (hn : 2 ≤ n) (ho : (n + 3) % 2 = 1)
    (ih : ∀ a < n + 3, 4 ≤ a → heap a = form a (index a))
    {x : CG} (hx : x ∈ splits n) : x ≤ M (index (n + 3)) := by
  obtain ⟨a, b, hab, h⟩ := split_encodes ih hx
  have hd := adjustment_odd_heap (a := a) (b := b) (by omega)
  rw [form, ite_eq_left (show (a+b) % 2 = 0 by omega)] at h
  exact h.trans (M_mono (by unfold index; omega))

private theorem split_bound_even {n : Nat} (hn : 3 ≤ n) (he : (n + 3) % 2 = 0)
    (ih : ∀ a < n + 3, 4 ≤ a → heap a = form a (index a))
    {x : CG} (hx : x ∈ splits n) : x ≤ T (index (n + 3) - 2) := by
  obtain ⟨a, b, hab, h⟩ := split_encodes ih hx
  have hd := adjustment_even_heap (a := a) (b := b) (by omega) (by omega)
  rw [form, ite_eq_right (show ¬ (a+b) % 2 = 0 by omega)] at h
  exact h.trans (T_mono (by unfold index; omega))

private theorem even_cut_value {k : Int} (hk : 2 ≤ k) {S : Set CG} [Small.{0} S]
    (bound : ∀ x ∈ S, x ≤ T (k - 2)) (witness : T (k - 2) ∈ S) :
    cut ({T (k - 1), M (k - 2)} ∪ S) {T (k - 1)} = M k := by
  have hm := M_cut_of_pos (k := k) (by omega)
  have hT : T (k - 2) ≤ cut ({T (k - 1), M (k - 2)} ∪ S) {T (k - 1)} := by
    by_cases h : k = 2
    · subst k
      change T 0 ≤ cut ({T 1, M 0} ∪ S) {T 1}
      rw [T_zero, M_zero, star, cut_le_single_right]
      refine ⟨?_, by
        change ¬ T 1 ≤ star
        rw [← T_zero]
        exact not_le_of_gt (T_strict (by decide))⟩
      intro x hx
      rcases mem_singleton_iff.mp hx with rfl
      exact left_le_heap_cut (Or.inr le_rfl)
    · have eq := T_cut_of_pos (k := k - 2) (by omega)
      rw [eq, cut_le_single_right]
      refine ⟨?_, by rw [← eq]; exact not_le_of_gt (T_strict (by omega))⟩
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact left_blocks (mem_union_right _ witness) (T_mono (by omega))
      · exact left_le_heap_cut (Or.inr le_rfl)
  apply le_antisymm
  · rw [hm, cut_le_single_right]
    refine ⟨?_, self_right⟩
    intro x hx
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at hx
    rw [← hm]
    rcases hx with (rfl | rfl) | hx
    · exact not_M_le_T_prev k
    · exact not_le_of_gt (M_strict (by omega))
    · exact fun h => not_M_le_T_prev k
        (h.trans ((bound x hx).trans (T_mono (by omega))))
  · rw [hm, cut_le_single_right]
    refine ⟨?_, hm ▸ not_T_prev_le_M k⟩
    intro x hx
    rcases mem_singleton_iff.mp hx with rfl
    have hright : ¬ T (k - 2) ≤ M (k - 1) := by
      have he : k - 1 - 1 = k - 2 := by omega
      rw [M_cut_of_pos (k := k - 1) (by omega), he]
      exact self_right
    exact fun h => hright (hT.trans h)

private theorem odd_cut_value {k : Int} (hk : 3 ≤ k) {S : Set CG} [Small.{0} S]
    (bound : ∀ x ∈ S, x ≤ M k) :
    cut ({M (k - 1), T (k - 2)} ∪ S) {M (k - 1)} = T k := by
  have ht := T_cut_of_pos (k := k) (by omega)
  have htprev := T_cut_of_pos (k := k - 1) (by omega)
  have hm := M_cut_of_pos (k := k) (by omega)
  have he : k - 1 - 1 = k - 2 := by omega
  rw [he] at htprev
  have hT : T (k - 1) ≤ cut ({M (k - 1), T (k - 2)} ∪ S) {M (k - 1)} := by
    rw [htprev, cut_le_single_right]
    refine ⟨?_, by rw [← htprev]; exact not_M_le_T_same (k - 1)⟩
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact left_le_heap_cut (Or.inr le_rfl)
    · exact left_le_heap_cut (Or.inl le_rfl)
  have hM : M (k - 2) ≤ cut ({M (k - 1), T (k - 2)} ∪ S) {M (k - 1)} := by
    have eq := M_cut_of_pos (k := k - 2) (by omega)
    rw [eq, cut_le_single_right]
    refine ⟨?_, by rw [← eq]; exact not_le_of_gt (M_strict (by omega))⟩
    intro x hx
    rcases mem_singleton_iff.mp hx with rfl
    exact left_le_heap_cut (Or.inl (M_mono (by omega)))
  have hleft {x : CG} (hx : x ≤ M k) : ¬ cut {T (k - 1), M k} {M (k - 1)} ≤ x :=
    left_blocks (show M k ∈ ({T (k - 1), M k} : Set CG) by simp) hx
  apply le_antisymm
  · rw [ht, cut_le_single_right]
    refine ⟨?_, self_right⟩
    intro x hx
    simp only [mem_union, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with (rfl | rfl) | hx
    · exact hleft (M_mono (by omega))
    · rw [← ht]
      exact not_le_of_gt (T_strict (by omega))
    · exact hleft (bound x hx)
  · rw [ht, cut_le_single_right]
    refine ⟨?_, self_right⟩
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [htprev, cut_le_single_right]
      exact fun h => h.2 hM
    · rw [hm, cut_le_single_right]
      exact fun h => h.2 hT

private theorem heap_form (n : Nat) : 4 ≤ n → heap n = form n (index n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | hn'
    · change heap 4 = M 0
      rw [heap_four, M_zero]
    · change heap 5 = T 1
      exact heap_five
    · obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m + 3 := ⟨n - 3, by omega⟩
      let k : Int := index (m + 3)
      have hk : 2 ≤ k := by dsimp [k, index]; omega
      have hc := ih (m + 2) (by omega) (by omega)
      have hd := ih (m + 1) (by omega) (by omega)
      have ec : index (m + 2) = k - 1 := by dsimp [k, index]; omega
      have ed : index (m + 1) = k - 2 := by dsimp [k, index]; omega
      rw [ec] at hc
      rw [ed] at hd
      have raw := heap_succ_succ_succ m
      by_cases he : (m + 3) % 2 = 0
      · rw [form, ite_eq_right (show ¬ (m + 2) % 2 = 0 by omega)] at hc
        rw [form, ite_eq_left (show (m + 1) % 2 = 0 by omega)] at hd
        rw [hc, hd] at raw
        have hw : T (k - 2) ∈ splits m := by
          refine mem_splits.mpr ⟨1, m + 1, by omega, by omega, by omega, ?_⟩
          rw [heap_one, hd, add_comm, ← T_def]
        rw [form, ite_eq_left he]
        exact raw.trans (even_cut_value hk (fun _ hx =>
          split_bound_even (by omega) he ih hx) hw)
      · rw [form, ite_eq_left (show (m + 2) % 2 = 0 by omega)] at hc
        rw [form, ite_eq_right (show ¬ (m + 1) % 2 = 0 by omega)] at hd
        rw [hc, hd] at raw
        have hk' : 3 ≤ k := by dsimp [k, index]; omega
        rw [form, ite_eq_right he]
        exact raw.trans (odd_cut_value hk' (fun _ hx =>
          split_bound_odd (by omega) (by omega) ih hx))

/-- Simultaneous value formula for every heap from size four onward. -/
private theorem heap_from_four (n : Nat) (hn : 4 ≤ n) :
    heap n = if n % 2 = 0 then ((n : Int) - 4) • up else ((n : Int) - 4) • up + star :=
  heap_form n hn

/-- Liang’s even-heap formula, with its two small cases. -/
theorem heap_even : heap 2 = -up ∧ heap 4 = 0 ∧
    ∀ m : Nat, 3 ≤ m → heap (2 * m) = (2 * (m : Int) - 4) • up := by
  refine ⟨heap_two_eq_neg_up, heap_four, fun m hm => ?_⟩
  rw [heap_from_four (2 * m) (by omega), ite_eq_left (by omega), Nat.cast_mul]
  rfl

end LiangOctal

