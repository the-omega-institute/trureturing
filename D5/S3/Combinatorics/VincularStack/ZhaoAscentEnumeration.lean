/- GID: D5/S3/Combinatorics/VincularStack/ZhaoAscentEnumeration
   generality: G
   mirror-B: D5/B/S3/Combinatorics/VincularStack/ZhaoAscentEnumeration
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The stack avoiding 1-32 and 12-3 sorts a Catalan-weighted number of permutations. -/

import D5.S3.Combinatorics.VincularStack.ZhaoAscentBlocks
import D5.S3.Combinatorics.VincularStack.VincularStackCatalan
import Mathlib.Data.Finset.Interval

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.VincularStack.ZhaoAscentEnumeration

open Finset

open D5.S3.Combinatorics.VincularStack.VincularStackCatalan
  (AvoidingWord PermutationWord standardWord standardWord_mem standardWord_nodup avoids231
   contains231StartingWith avoidingCard_eq_catalan)

theorem avoids231Bool_eq (w : List ℕ) : avoids231 w = true ↔ Avoids231 w := by
  have head (x : ℕ) (w : List ℕ) : contains231StartingWith x w = true ↔
      ∃ y z, z < x ∧ x < y ∧ [y,z].Sublist w := by
    induction w with
    | nil =>
      constructor
      · simp [contains231StartingWith]
      · rintro ⟨y,z,_,_,hs⟩
        have h := hs.length_le
        simp at h
    | cons y w ih =>
      simp only [contains231StartingWith, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true, ih]
      constructor
      · rintro (⟨hxy,z,hz,hzx⟩ | ⟨v,z,hzx,hxv,hs⟩)
        · exact ⟨y,z,hzx,hxy,(List.singleton_sublist.mpr hz).cons_cons y⟩
        · exact ⟨v,z,hzx,hxv,hs.cons y⟩
      · rintro ⟨v,z,hzx,hxv,hs⟩
        cases hs with
        | cons _ hs => exact Or.inr ⟨v,z,hzx,hxv,hs⟩
        | cons_cons _ hs => exact Or.inl ⟨hxv,z,List.singleton_sublist.mp hs,hzx⟩
  induction w with
  | nil =>
    simp only [avoids231, true_iff]
    intro x y z _ _ hs
    have h := hs.length_le
    simp at h
  | cons x w ih =>
    simp only [avoids231, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, head, ih]
    constructor
    · rintro ⟨hh,ht⟩ a y z hza hay hs
      cases hs with
      | cons _ hs => exact ht hza hay hs
      | cons_cons _ hs => exact hh ⟨y,z,hza,hay,hs⟩
    · intro h
      exact ⟨fun ⟨y,z,hz,hy,hs⟩ => h hz hy (hs.cons_cons x),h.sublist (List.sublist_cons_self _ _)⟩

private def reflect (n x : ℕ) : ℕ := n + 1 - x

private theorem reflect_lt_iff {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    reflect n x < reflect n y ↔ y < x := by unfold reflect; omega

private theorem reflect_involutive_on {n x : ℕ} (hx : x ≤ n) : reflect n (reflect n x) = x := by
  unfold reflect
  omega

private theorem reflect_word_involutive {n : ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ≤ n) :
    (w.map (reflect n)).map (reflect n) = w := by
  rw [List.map_map]
  calc
    _ = w.map id := List.map_congr_left (fun x hx => reflect_involutive_on (hw x hx))
    _ = w := List.map_id _

private theorem avoids213_reflect {n : ℕ} {w : List ℕ} (h : ∀ x ∈ w, x ≤ n) :
    Avoids231 (w.map (reflect n)) ↔ Avoids213 w := by
  constructor
  · rintro ha ⟨x,y,z,hs,hyx,hxz⟩
    have hx := h x (hs.subset (by simp))
    have hy := h y (hs.subset (by simp))
    have hz := h z (hs.subset (by simp))
    exact ha ((reflect_lt_iff hz hx).mpr hxz) ((reflect_lt_iff hx hy).mpr hyx)
      (hs.map (reflect n))
  · intro ha x y z hzx hxy hs
    obtain ⟨v,hv,he⟩ := List.sublist_map_iff.mp hs
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d,rest⟩⟩⟩⟩
    · simp at he
    · simp at he
    · simp at he
    · simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      have ha' := h a (hv.subset (by simp))
      have hb := h b (hv.subset (by simp))
      have hc := h c (hv.subset (by simp))
      exact ha ⟨a,b,c,hv,(reflect_lt_iff ha' hb).mp hxy,(reflect_lt_iff hc ha').mp hzx⟩
    · simp at he

private theorem reflect_perm {n : ℕ} {w : List ℕ} (hw : w.Perm (standardWord n)) :
    (w.map (reflect n)).Perm (standardWord n) := by
  have hbounds : ∀ x ∈ w, 0 < x ∧ x ≤ n := fun x hx => (standardWord_mem n x).mp (hw.mem_iff.mp hx)
  have hn : (w.map (reflect n)).Nodup := (hw.nodup_iff.mpr (standardWord_nodup _)).map_on
    (fun x hx y hy h => by
      have h₁ := (reflect_lt_iff (hbounds x hx).2 (hbounds y hy).2)
      have h₂ := (reflect_lt_iff (hbounds y hy).2 (hbounds x hx).2)
      omega)
  apply (List.perm_ext_iff_of_nodup hn (standardWord_nodup _)).mpr
  intro x
  rw [List.mem_map, standardWord_mem]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hpos,hmax⟩ := hbounds y hy
    unfold reflect
    omega
  · rintro ⟨hpos,hmax⟩
    refine ⟨reflect n x, hw.mem_iff.mpr ((standardWord_mem _ _).mpr ?_),reflect_involutive_on hmax⟩
    unfold reflect
    omega

private def CoreWord (n : ℕ) := {w : PermutationWord n // Avoids213 w.val}

private noncomputable def coreEquiv (n : ℕ) : CoreWord n ≃ AvoidingWord n where
  toFun w := ⟨⟨w.val.val.map (reflect n),reflect_perm w.val.property⟩,
    (avoids231Bool_eq _).mpr ((avoids213_reflect (fun x hx =>
      ((standardWord_mem n x).mp (w.val.property.mem_iff.mp hx)).2)).mpr w.property)⟩
  invFun w := by
    refine ⟨⟨w.val.val.map (reflect n),reflect_perm w.val.property⟩,?_⟩
    have hw : ∀ x ∈ w.val.val, x ≤ n := fun x hx =>
      ((standardWord_mem n x).mp (w.val.property.mem_iff.mp hx)).2
    have hr : ∀ x ∈ w.val.val.map (reflect n), x ≤ n := fun x hx =>
      ((standardWord_mem n x).mp ((reflect_perm w.val.property).mem_iff.mp hx)).2
    apply (avoids213_reflect hr).mp
    rw [reflect_word_involutive hw]
    exact (avoids231Bool_eq _).mp w.property
  left_inv w := Subtype.ext (Subtype.ext (reflect_word_involutive
    (fun x hx => ((standardWord_mem n x).mp (w.val.property.mem_iff.mp hx)).2)))
  right_inv w := Subtype.ext (Subtype.ext (reflect_word_involutive
    (fun x hx => ((standardWord_mem n x).mp (w.val.property.mem_iff.mp hx)).2)))

private theorem coreCard (n : ℕ) : Nat.card (CoreWord n) = catalan n :=
  (Nat.card_congr (coreEquiv n)).trans (avoidingCard_eq_catalan n)

open D5.S3.Combinatorics.VincularStack.VincularStackCatalan
  (PermutationWord standardWord standardWord_mem standardWord_nodup)

def SortableByFirst (n k : ℕ) :=
  {w : List ℕ // ((k+1) :: w).Perm (standardWord (n+1)) ∧ Avoids231 (output w [k+1])}

private def initialHigh (n k r : ℕ) : List ℕ := List.range' (k+2+r) (n-k-r)
private def secondHigh (k r : ℕ) : List ℕ := List.range' (k+2) r

private def insertAt (i : ℕ) (block w : List ℕ) : List ℕ := w.take i ++ block ++ w.drop i

private def encode (n k r : ℕ) (core : List ℕ) : List ℕ :=
  initialHigh n k r ++ insertAt (core.idxOf k + 1) (secondHigh k r) core

private theorem first_bounds {n k : ℕ} {w : List ℕ}
    (h : ((k+1) :: w).Perm (standardWord (n+1))) : ∀ x ∈ w, 0 < x ∧ x ≤ n+1 :=
  fun _ hx => (standardWord_mem _ _).mp (h.mem_iff.mp (List.mem_cons_of_mem _ hx))

private theorem tail_low_mem {n k : ℕ} {w : List ℕ}
    (h : ((k+1) :: w).Perm (standardWord (n+1))) (hk : k ≤ n) {x : ℕ}
    (hx : 0 < x) (hxk : x ≤ k) : x ∈ w :=
  (List.mem_cons.mp (h.mem_iff.mpr ((standardWord_mem _ _).mpr ⟨hx,by omega⟩))).resolve_left
    (by omega)

private theorem core_filter_perm {n k : ℕ} {w : List ℕ}
    (h : ((k+1) :: w).Perm (standardWord (n+1))) (hk : k ≤ n) :
    (w.filter (fun x => decide (x ≤ k))).Perm (standardWord k) := by
  have hn := (List.nodup_cons.mp (h.nodup_iff.mpr (standardWord_nodup _))).2
  apply (List.perm_ext_iff_of_nodup (hn.filter _) (standardWord_nodup _)).mpr
  intro x
  simp only [List.mem_filter,decide_eq_true_eq,standardWord_mem]
  exact ⟨fun h' => ⟨(first_bounds h x h'.1).1,h'.2⟩,
    fun h' => ⟨tail_low_mem h hk h'.1 h'.2,h'.2⟩⟩

private theorem perm_of_range_bounds {n : ℕ} {w : List ℕ} (hn : w.Nodup)
    (h : ∀ x, x ∈ w ↔ 0 < x ∧ x ≤ n) : w.Perm (standardWord n) :=
  (List.perm_ext_iff_of_nodup hn (standardWord_nodup _)).mpr (fun x =>
    (h x).trans (standardWord_mem n x).symm)

private theorem insertAt_perm (i : ℕ) (block w : List ℕ) :
    (insertAt i block w).Perm (block ++ w) := by
  unfold insertAt
  have h := (List.perm_append_comm (l₁ := w.take i) (l₂ := block)).append_right (w.drop i)
  simpa only [List.append_assoc, List.take_append_drop] using h

private theorem insertAt_after_value {pre post : List ℕ} {k : ℕ}
    (hn : k ∉ pre) (block : List ℕ) :
    insertAt ((pre ++ k :: post).idxOf k + 1) block (pre ++ k :: post) =
      (pre ++ [k]) ++ (block ++ post) := by
  unfold insertAt
  rw [List.idxOf_append_of_notMem hn,List.idxOf_cons_self,Nat.add_zero]
  have hl : (pre ++ [k]).length = pre.length + 1 := by simp
  have he : pre ++ k :: post = (pre ++ [k]) ++ post := by simp [List.append_assoc]
  rw [← hl,he,List.take_left,List.drop_left,List.append_assoc]

private theorem high_ranges_mem (n k r x : ℕ) (hn : r ≤ n-k) :
    x ∈ initialHigh n k r ++ secondHigh k r ↔ k+2 ≤ x ∧ x ≤ n+1 := by
  simp only [List.mem_append,initialHigh,secondHigh,List.mem_range'_1]
  omega

private theorem high_ranges_nodup (n k r : ℕ) :
    (initialHigh n k r ++ secondHigh k r).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range',List.nodup_range',?_⟩
  intro x hx y hy
  simp only [initialHigh,secondHigh,List.mem_range'_1] at hx hy
  omega

private theorem encode_perm {n k r : ℕ} (hk : k ≤ n) (hr : r ≤ n-k) (w : CoreWord k) :
    ((k+1) :: encode n k r w.val.val).Perm (standardWord (n+1)) := by
  let core := w.val.val
  have hc : ∀ x, x ∈ core ↔ 0 < x ∧ x ≤ k :=
    fun x => w.val.property.mem_iff.trans (standardWord_mem _ _)
  have hnc := w.val.property.nodup_iff.mpr (standardWord_nodup _)
  have hp : (encode n k r core).Perm ((initialHigh n k r ++ secondHigh k r) ++ core) := by
    unfold encode
    rw [List.append_assoc]
    exact (insertAt_perm _ _ _).append_left _
  apply (hp.cons (k+1)).trans
  apply perm_of_range_bounds
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨high_ranges_nodup _ _ _,hnc,?_⟩⟩
    · rw [List.mem_append,high_ranges_mem _ _ _ _ hr,hc]
      omega
    · intro x hx y hy
      have h₁ := (high_ranges_mem _ _ _ _ hr).mp hx
      have h₂ := (hc y).mp hy
      omega
  · intro x
    rw [List.mem_cons,List.mem_append,high_ranges_mem _ _ _ _ hr,hc]
    omega

private theorem encode_shape {n k r : ℕ} (hk₀ : 0 < k) (w : CoreWord k) :
    BlockShape (k+1) (encode n k r w.val.val) := by
  have hw : ∀ x, x ∈ w.val.val ↔ 0 < x ∧ x ≤ k :=
    fun x => w.val.property.mem_iff.trans (standardWord_mem _ _)
  obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp ((hw k).mpr ⟨hk₀,le_rfl⟩)
  have hnd : (pre ++ k :: post).Nodup := he ▸ w.val.property.nodup_iff.mpr (standardWord_nodup _)
  have hnot : k ∉ pre := fun h => (List.nodup_append.mp hnd).2.2 k h k (by simp) rfl
  have hnot' := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have hsplit : w.val.val = (pre ++ [k]) ++ post := by rw [he]; simp [List.append_assoc]
  have hbefore : ∀ y ∈ pre, y < k := by
    intro y hy
    have h := ((hw y).mp (he ▸ List.mem_append_left _ hy)).2
    exact lt_of_le_of_ne h (fun he => hnot (he ▸ hy))
  have hafter : ∀ y ∈ post, y < k := by
    intro y hy
    have h := ((hw y).mp (he ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy))).2
    exact lt_of_le_of_ne h (fun he => hnot' (he ▸ hy))
  right
  refine ⟨initialHigh n k r,pre,k,secondHigh k r,post,?_,by omega,hbefore,hafter,
    List.pairwise_lt_range',List.pairwise_lt_range',?_,?_,?_,hsplit ▸ w.property⟩
  · unfold encode
    rw [he,insertAt_after_value hnot]
  · intro y hy
    have h := List.mem_range'_1.mp hy
    omega
  · intro y hy
    have h := List.mem_range'_1.mp hy
    omega
  · intro y hy z hz
    have h₁ := List.mem_range'_1.mp hy
    have h₂ := List.mem_range'_1.mp hz
    omega

private def pack (n k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n)
    (p : CoreWord k × Fin (n-k+1)) : SortableByFirst n k := by
  have hr : p.2.val ≤ n-k := by have := p.2.isLt; omega
  have hp := encode_perm hk hr p.1
  exact ⟨_,hp,(block_shape_iff _ _ (hp.nodup_iff.mpr (standardWord_nodup _))).mpr
    (encode_shape (r := p.2.val) (n := n) hk₀ p.1)⟩

open D5.S3.Combinatorics.VincularStack.VincularStackCatalan
  (standardWord standardWord_mem standardWord_nodup)

private theorem encode_core_filter {n k r : ℕ} (w : CoreWord k) :
    (encode n k r w.val.val).filter (fun x => decide (x ≤ k)) = w.val.val := by
  have hn : ∀ y ∈ initialHigh n k r, ¬ decide (y ≤ k) = true := by
    intro y hy
    have h := List.mem_range'_1.mp hy
    simp
    omega
  have hr : ∀ y ∈ secondHigh k r, ¬ decide (y ≤ k) = true := by
    intro y hy
    have h := List.mem_range'_1.mp hy
    simp
    omega
  have hc : ∀ y ∈ w.val.val, decide (y ≤ k) = true := fun y hy =>
    decide_eq_true ((standardWord_mem _ _).mp (w.val.property.mem_iff.mp hy)).2
  simp only [encode,insertAt,List.filter_append,List.filter_eq_nil_iff.mpr hn,
    List.filter_eq_nil_iff.mpr hr,List.nil_append,List.append_nil]
  rw [List.filter_eq_self.mpr (fun y hy => hc y ((List.take_sublist ..).subset hy)),
      List.filter_eq_self.mpr (fun y hy => hc y ((List.drop_sublist ..).subset hy)),
      List.take_append_drop]

private theorem encode_initial_length {n k r : ℕ} (hk : 0 < k) (w : CoreWord k) :
    ((encode n k r w.val.val).takeWhile (fun x => decide (k+1 < x))).length =
      n-k-r := by
  have hkm : k ∈ w.val.val := w.val.property.mem_iff.mpr
    ((standardWord_mem _ _).mpr ⟨hk,le_rfl⟩)
  obtain ⟨pre,post,he⟩ := List.mem_iff_append.mp hkm
  have hd : (pre ++ k :: post).Nodup := he ▸ w.val.property.nodup_iff.mpr (standardWord_nodup _)
  have hnot : k ∉ pre := fun hy => (List.nodup_append.mp hd).2.2 k hy k (by simp) rfl
  have hhi : ∀ x ∈ initialHigh n k r, decide (k+1 < x) = true := by
    intro x hx
    have h := List.mem_range'_1.mp hx
    exact decide_eq_true (by omega)
  unfold encode
  rw [he,insertAt_after_value hnot,List.takeWhile_append_of_pos hhi]
  cases pre with
  | nil => simp [initialHigh]
  | cons x pre =>
    have hx : x ≤ k := ((standardWord_mem _ _).mp (w.val.property.mem_iff.mp
      (he ▸ List.mem_append_left _ (by simp)))).2
    have hnot : ¬ k+1 < x := by omega
    simp [hnot,initialHigh]

private theorem pack_injective (n k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n) :
    Function.Injective (pack n k hk₀ hk) := by
  intro a b hab
  have he := congrArg Subtype.val hab
  change encode n k a.2.val a.1.val.val = encode n k b.2.val b.1.val.val at he
  have hcore := congrArg (List.filter (fun x => decide (x ≤ k))) he
  simp only [encode_core_filter] at hcore
  have hlen := congrArg (fun w => (w.takeWhile (fun x => decide (k+1 < x))).length) he
  rw [encode_initial_length hk₀ a.1,encode_initial_length hk₀ b.1] at hlen
  have hra := a.2.isLt
  have hrb := b.2.isLt
  exact Prod.ext (Subtype.ext (Subtype.ext hcore)) (Fin.ext (by omega))

open D5.S3.Combinatorics.VincularStack.VincularStackCatalan
  (standardWord standardWord_mem standardWord_nodup)

private theorem high_interval_partition {n k : ℕ} {w high inner : List ℕ}
    (hw : ((k+1) :: w).Perm (standardWord (n+1))) (hk : k ≤ n)
    (hfilter : w.filter (fun x => decide (k+1 < x)) = high ++ inner)
    (hhi : high.Pairwise (· < ·)) (hin : inner.Pairwise (· < ·))
    (hsep : ∀ y ∈ high, ∀ z ∈ inner, z < y) :
    ∃ r ≤ n-k, high = initialHigh n k r ∧ inner = secondHigh k r := by
  let r := inner.length
  have hnd : (inner ++ high).Nodup := by
    have hn := (List.nodup_cons.mp (hw.nodup_iff.mpr (standardWord_nodup _))).2
    have hf := hn.filter (fun x => decide (k+1 < x))
    rw [hfilter] at hf
    exact List.perm_append_comm.nodup_iff.mpr hf
  have hmem : ∀ x, x ∈ inner ++ high ↔ k+2 ≤ x ∧ x ≤ n+1 := by
    intro x
    have he : x ∈ inner ++ high ↔ x ∈ w.filter (fun x => decide (k+1 < x)) := by
      rw [hfilter,List.mem_append,List.mem_append,or_comm]
    rw [he,List.mem_filter,decide_eq_true_eq]
    constructor
    · intro hx
      have := (first_bounds hw x hx.1).2
      omega
    · intro hx
      exact ⟨(List.mem_cons.mp (hw.mem_iff.mpr ((standardWord_mem _ _).mpr
        ⟨by omega,hx.2⟩))).resolve_left (by omega),by omega⟩
  have hlen : (inner ++ high).length = n-k := by
    have hr : (inner ++ high).Perm (List.range' (k+2) (n-k)) := by
      apply (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr
      intro x
      rw [hmem,List.mem_range'_1]
      omega
    simpa using hr.length_eq
  have hr : r ≤ n-k := by
    simp only [List.length_append] at hlen
    change inner.length ≤ n-k
    omega
  have hcmp : (inner ++ high).Perm (secondHigh k r ++ initialHigh n k r) := by
    apply (List.perm_ext_iff_of_nodup hnd
      (List.perm_append_comm.nodup_iff.mpr (high_ranges_nodup n k r))).mpr
    intro x
    rw [hmem,List.mem_append,or_comm,← List.mem_append,high_ranges_mem _ _ _ _ hr]
  have hdec : (inner ++ high).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨hin,hhi,fun i hi j hj => hsep j hj i hi⟩
  have hc : (secondHigh k r ++ initialHigh n k r).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_lt_range',List.pairwise_lt_range',?_⟩
    intro i hi j hj
    have h₁ := List.mem_range'_1.mp hi
    have h₂ := List.mem_range'_1.mp hj
    omega
  have he := List.Perm.eq_of_pairwise' (hdec.imp Nat.le_of_lt) (hc.imp Nat.le_of_lt) hcmp
  have hl : inner.length = (secondHigh k r).length := by simp [r,secondHigh]
  have hi : inner = secondHigh k r := by
    have h := congrArg (List.take inner.length) he
    rw [List.take_left,hl,List.take_left] at h
    exact h
  rw [hi] at he
  exact ⟨r,hr,List.append_cancel_left he,hi⟩

private theorem pack_surjective (n k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n) :
    Function.Surjective (pack n k hk₀ hk) := by
  rintro ⟨w,hw,ha⟩
  have hn := hw.nodup_iff.mpr (standardWord_nodup _)
  rcases (block_shape_iff (k+1) w hn).mp ha with
    ⟨_,hh⟩ | ⟨high,pre,u,inner,post,rfl,hu,hpre,hpost,hhi,hii,hh,hi,hsep,hcore⟩
  · have h1 : 1 ∈ w := tail_low_mem hw hk (by omega) (by omega)
    exact ((not_lt_of_ge (show 1 ≤ k+1 by omega)) (hh _ h1)).elim
  · have hp' : ∀ y ∈ pre ++ [u], y ≤ k := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · have := hpre y hy
        omega
      · have he : y = u := by simpa using hy
        omega
    have hpo' : ∀ y ∈ post, y ≤ k := fun y hy => by have := hpost y hy; omega
    let word := high ++ ((pre ++ [u]) ++ (inner ++ post))
    have hexcl {w : List ℕ} (h : ∀ x ∈ w, x ≤ k) :
        w.filter (fun x => decide (k+1 < x)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by
        have hle := h x hx
        exact fun hc => (by omega : ¬ k+1 < x) (of_decide_eq_true hc))
    have hkeep {w : List ℕ} (h : ∀ x ∈ w, k+1 < x) :
        w.filter (fun x => decide (k+1 < x)) = w :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx))
    have hflt : word.filter (fun x => decide (k+1 < x)) = high ++ inner := by
      change (high ++ ((pre ++ [u]) ++ (inner ++ post))).filter _ = _
      rw [List.filter_append,hkeep hh,List.filter_append,hexcl hp',
        List.filter_append,hkeep hi,hexcl hpo',List.nil_append,List.append_nil]
    obtain ⟨r,hr,hhigh,hinner⟩ := high_interval_partition hw hk hflt hhi hii hsep
    have hlowex {w : List ℕ} (h : ∀ x ∈ w, k+1 < x) :
        w.filter (fun x => decide (x ≤ k)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by
        have hgt := h x hx
        exact fun hc => (by omega : ¬ x ≤ k) (of_decide_eq_true hc))
    have hlowkeep {w : List ℕ} (h : ∀ x ∈ w, x ≤ k) :
        w.filter (fun x => decide (x ≤ k)) = w :=
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (h x hx))
    have hlow : word.filter (fun x => decide (x ≤ k)) = (pre ++ [u]) ++ post := by
      change (high ++ ((pre ++ [u]) ++ (inner ++ post))).filter _ = _
      rw [List.filter_append,hlowex hh,List.filter_append,hlowkeep hp',
        List.filter_append,hlowex hi,hlowkeep hpo',List.nil_append,List.nil_append]
    have hlowPerm : ((pre ++ [u]) ++ post).Perm (standardWord k) :=
      hlow ▸ core_filter_perm hw hk
    have huEq : u = k := by
      have hkm : k ∈ (pre ++ [u]) ++ post := hlowPerm.mem_iff.mpr
        ((standardWord_mem _ _).mpr ⟨hk₀,le_rfl⟩)
      rcases List.mem_append.mp hkm with hkm | hkm
      · rcases List.mem_append.mp hkm with hkm | hkm
        · have := hpre k hkm
          omega
        · simpa [eq_comm] using hkm
      · have := hpost k hkm
        omega
    subst u
    let core : CoreWord k := ⟨⟨(pre ++ [k]) ++ post,hlowPerm⟩,hcore⟩
    refine ⟨(core,⟨r,by omega⟩),Subtype.ext ?_⟩
    have hkpre : k ∉ pre := fun h => lt_irrefl k (hpre k h)
    change encode n k r ((pre ++ [k]) ++ post) = word
    have he : (pre ++ [k]) ++ post = pre ++ k :: post := by simp [List.append_assoc]
    rw [encode,he,insertAt_after_value hkpre,← hhigh,← hinner]

private noncomputable def packEquiv (n k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n) :
    CoreWord k × Fin (n-k+1) ≃ SortableByFirst n k :=
  Equiv.ofBijective (pack n k hk₀ hk) ⟨pack_injective n k hk₀ hk,pack_surjective n k hk₀ hk⟩

open D5.S3.Combinatorics.VincularStack.VincularStackCatalan
  (PermutationWord permutationWordEquiv standardWord standardWord_mem standardWord_nodup)

private def Sortable (n : ℕ) := {w : PermutationWord n // Avoids231 (output w.val [])}

private theorem first_one_unique (n : ℕ) (w : SortableByFirst n 0) :
    w.val = List.range' 2 n := by
  have hp := w.property.1
  have hn := hp.nodup_iff.mpr (standardWord_nodup _)
  have hhi : ∀ y ∈ w.val, 1 < y := by
    intro y hy
    have hpos := (first_bounds hp y hy).1
    have hne : y ≠ 1 := fun he => (List.nodup_cons.mp (show (1 :: w.val).Nodup from hn)).1 (he ▸ hy)
    omega
  have hdec : w.val.Pairwise (· < ·) := by
    rcases (block_shape_iff 1 w.val hn).mp w.property.2 with
      ⟨h,_⟩ | ⟨high,pre,u,inner,post,he,hu,_,_,_,_,_,_,_,_⟩
    · exact h
    · exact ((not_lt_of_ge (hhi u (by simp [he])).le) hu).elim
  have hperm : w.val.Perm (List.range' 2 n) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_cons.mp hn).2 List.nodup_range').mpr
    intro x
    rw [List.mem_range'_1]
    constructor
    · intro hx
      have := hhi x hx
      have := (first_bounds hp x hx).2
      omega
    · intro h
      apply (List.mem_cons.mp (hp.mem_iff.mpr ((standardWord_mem _ _).mpr ⟨by omega,by omega⟩))).resolve_left
      omega
  exact List.Perm.eq_of_pairwise' (hdec.imp Nat.le_of_lt)
    ((List.pairwise_lt_range' (s := 2) (n := n)).imp Nat.le_of_lt) hperm

private theorem first_card_zero (n : ℕ) : Nat.card (SortableByFirst n 0) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => Subtype.ext ((first_one_unique n x).trans (first_one_unique n y).symm)⟩,?_⟩
  have hp : (1 :: List.range' 2 n).Perm (standardWord (n+1)) := by
    apply perm_of_range_bounds
    · refine List.nodup_cons.mpr ⟨?_,List.nodup_range'⟩
      rw [List.mem_range'_1]
      omega
    · intro x
      rw [List.mem_cons,List.mem_range'_1]
      omega
  have hs : BlockShape 1 (List.range' 2 n) := Or.inl ⟨List.pairwise_lt_range',fun x hx => by
    have := List.mem_range'_1.mp hx
    omega⟩
  exact ⟨⟨_,hp,(block_shape_iff _ _ (hp.nodup_iff.mpr (standardWord_nodup _))).mpr hs⟩⟩

private theorem first_card_pos (n k : ℕ) (hk₀ : 0 < k) (hk : k ≤ n) :
    Nat.card (SortableByFirst n k) = (n-k+1) * catalan k := by
  rw [← Nat.card_congr (packEquiv n k hk₀ hk),Nat.card_prod,coreCard,Nat.card_fin,Nat.mul_comm]

private noncomputable def splitFirst (n : ℕ) : Sortable (n+1) ≃ Σ k : Fin (n+1), SortableByFirst n k.val where
  toFun p := by
    rcases p with ⟨⟨w,hw⟩,hs⟩
    cases w with
    | nil => have h := hw.length_eq; simp [standardWord] at h
    | cons m w =>
      have hm := (standardWord_mem (n+1) m).mp (hw.mem_iff.mp (by simp))
      have he : m-1+1=m := by omega
      exact ⟨⟨m-1,by omega⟩,⟨w,by simpa only [he] using hw,by
        simpa only [he,output,push,List.nil_append] using hs⟩⟩
  invFun p := ⟨⟨(p.1.val+1) :: p.2.val,p.2.property.1⟩,
    by simpa only [output,push,List.nil_append] using p.2.property.2⟩
  left_inv := by
    rintro ⟨⟨w,hw⟩,hs⟩
    cases w with
    | nil => have h := hw.length_eq; simp [standardWord] at h
    | cons m w =>
      apply Subtype.ext
      apply Subtype.ext
      have hm := (standardWord_mem (n+1) m).mp (hw.mem_iff.mp (by simp))
      change (m-1+1) :: w = m :: w
      congr 1
      omega
  right_inv := by
    rintro ⟨⟨k,hk⟩,⟨w,hw,hs⟩⟩
    simp

private theorem sortableCard (n : ℕ) : Nat.card (Sortable (n+1)) =
    1 + ∑ k ∈ Finset.Ico 1 (n+1), (n+1-k) * catalan k := by
  let : Finite {l : List ℕ // l.Perm (standardWord (n+1))} :=
    Finite.of_equiv (Equiv.Perm (Fin (n+1))) (permutationWordEquiv (n+1))
  have : ∀ k : Fin (n+1), Finite (SortableByFirst n k.val) := fun k =>
    Finite.of_injective
      (fun w : SortableByFirst n k.val => (⟨_,w.property.1⟩ : PermutationWord (n+1)))
      (fun w v h => Subtype.ext (List.cons.inj (congrArg Subtype.val h)).2)
  rw [Nat.card_congr (splitFirst n),Nat.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.card (SortableByFirst n k)),Finset.range_eq_Ico]
  have hunion : insert 0 (Finset.Ico 1 (n+1)) = Finset.Ico 0 (n+1) := by
    ext x
    simp
    omega
  rw [← hunion,Finset.sum_insert (by simp),first_card_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k h
  obtain ⟨hk,hkn⟩ := Finset.mem_Ico.mp h
  have he : n-k+1=n+1-k := by omega
  rw [first_card_pos n k hk (by omega),he]

/-- Number of permutations accepted after the two linked stacks. -/
def tableFourSortingCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (Fin n) =>
    D5.S3.Combinatorics.VincularStack.VincularStackCatalan.avoids231
      (output (List.ofFn (fun i : Fin n => (p i).val + 1)) []) = true)).card

/-- Zhao's Table 4 enumeration for simultaneous avoidance of 1-32 and 12-3. -/
theorem result (n : ℕ) (hn : 0 < n) :
    tableFourSortingCount n = 1 + ∑ k ∈ Finset.Ico 1 n, (n-k) * catalan k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let matched := (Finset.univ : Finset (Equiv.Perm (Fin (m+1)))).filter
    (fun p => D5.S3.Combinatorics.VincularStack.VincularStackCatalan.avoids231
      (output (List.ofFn (fun i : Fin (m+1) => (p i).val + 1)) []) = true)
  have count : matched.card = Nat.card (Sortable (m+1)) := by
    let e : ↑matched ≃ Sortable (m+1) :=
      Equiv.subtypeEquiv (permutationWordEquiv _) (fun p => by
        simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and]
        exact avoids231Bool_eq _)
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr e
  exact count.trans (sortableCard m)

end D5.S3.Combinatorics.VincularStack.ZhaoAscentEnumeration
