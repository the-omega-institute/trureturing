/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherCyclicTotalCount
   mirror-E: none(waiver:rooted-cycle-enumeration)
   anchors: [mathlib/module/Mathlib.Data.List.NodupEquivFin]
   utility: none
   digest: Single cycles avoiding circular 1432 are counted by minimum-rooted list avoiders. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherRootedCycleBridge
import D5.S3.Combinatorics.RotationAvoidance.RotationAvoidanceEnumeration
import D5.S3.Combinatorics.RotationAvoidance.RotationAvoidanceSymmetry
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.NodupEquivFin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432

open D5.S3.Combinatorics
open D5.S3.Combinatorics.RotationAvoidance
open D5.S3.Combinatorics.RotationAvoidance.RotationAvoidanceCircular
open D5.S3.Combinatorics.RotationAvoidance.RotationAvoidanceDefs
open D5.S3.Combinatorics.Nonnesting.NonnestingDefs

private def oneBased {n : ℕ} (w : Fin n → Fin n) : List ℕ :=
  List.ofFn fun i => (w i).val + 1

private theorem oneBased_injective (n : ℕ) :
    Function.Injective (oneBased (n := n)) := by
  intro f g he
  have h : (fun i => (f i).val + 1) = (fun i => (g i).val + 1) :=
    List.ofFn_inj.mp he
  funext i
  exact Fin.ext (Nat.add_right_cancel (congrFun h i))

private theorem oneBased_perm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (oneBased w).Perm (List.range' 1 n) := by
  have hrange : (List.ofFn fun i : Fin n => i.val + 1) = List.range' 1 n := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_range'_1]
    exact Nat.add_comm _ _
  rw [← hrange]
  exact w.ofFn_comp_perm (fun i => i.val + 1)

private theorem oneBased_head {n : ℕ} [NeZero n] (w : Fin n → Fin n) :
    (oneBased w).head? = some ((w 0).val + 1) := by
  rw [oneBased, List.head?_eq_getElem?, List.getElem?_ofFn,
    dif_pos (Nat.pos_of_ne_zero (NeZero.ne n))]
  rfl

private theorem exists_perm_of_oneBased {n : ℕ} {p : List ℕ}
    (hp : p.Perm (List.range' 1 n)) :
    ∃ w : Equiv.Perm (Fin n), oneBased w = p := by
  have hlen : p.length = n := by simpa using hp.length_eq
  let index (i : Fin n) : Fin p.length := Fin.cast hlen.symm i
  have bounds (i : Fin n) : 1 ≤ p.get (index i) ∧ p.get (index i) < 1 + n :=
    List.mem_range'_1.mp (hp.mem_iff.mp (p.get_mem (index i)))
  let read (i : Fin n) : Fin n := ⟨p.get (index i) - 1, by
    have := bounds i
    omega⟩
  have hread (i : Fin n) : (read i).val + 1 = p.get (index i) := by
    change p.get (index i) - 1 + 1 = p.get (index i)
    exact Nat.sub_add_cancel (bounds i).1
  have hinj : Function.Injective read := by
    intro i j he
    have hget : p.get (index i) = p.get (index j) := by rw [← hread i, ← hread j, he]
    have hindex := (hp.nodup_iff.mpr List.nodup_range').get_inj_iff.mp hget
    exact Fin.ext (congrArg (fun k : Fin p.length => k.val) hindex)
  let w := Equiv.ofBijective read (Finite.injective_iff_bijective.mp hinj)
  refine ⟨w, List.ext_getElem (by simp [oneBased, hlen]) ?_⟩
  intro i hi hj
  simp only [oneBased, List.getElem_ofFn]
  exact hread ⟨i, by simpa only [oneBased, List.length_ofFn] using hi⟩

private theorem ofFn_sublist_iff {k n : ℕ} (f : Fin k → ℕ) (g : Fin n → ℕ) :
    (List.ofFn f).Sublist (List.ofFn g) ↔
      ∃ e : Fin k ↪o Fin n, ∀ i, f i = g (e i) := by
  let src := Fin.castOrderIso (List.length_ofFn (f := f))
  let dst := Fin.castOrderIso (List.length_ofFn (f := g))
  have getF (i : Fin (List.ofFn f).length) : (List.ofFn f).get i = f (src i) :=
    List.get_ofFn f i
  have getG (i : Fin (List.ofFn g).length) : (List.ofFn g).get i = g (dst i) :=
    List.get_ofFn g i
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨src.symm.toOrderEmbedding.trans (e.trans dst.toOrderEmbedding), ?_⟩
    intro i
    calc
      f i = f (src (src.symm i)) := congrArg f (src.apply_symm_apply i).symm
      _ = (List.ofFn f).get (src.symm i) := (getF _).symm
      _ = (List.ofFn g).get (e (src.symm i)) := he _
      _ = g (dst (e (src.symm i))) := getG _
  · rintro ⟨e, he⟩
    refine ⟨src.toOrderEmbedding.trans (e.trans dst.symm.toOrderEmbedding), ?_⟩
    intro i
    calc
      (List.ofFn f).get i = f (src i) := getF _
      _ = g (e (src i)) := he _
      _ = g (dst (dst.symm (e (src i)))) := congrArg g (dst.apply_symm_apply _).symm
      _ = (List.ofFn g).get (dst.symm (e (src i))) := (getG _).symm

private theorem occurs1432_oneBased {n : ℕ} (w : Fin n → Fin n) :
    Occurs [1, 4, 3, 2] (oneBased w) ↔
      ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
        w a < w d ∧ w d < w c ∧ w c < w b := by
  let label (i : Fin n) := (w i).val + 1
  change ArrowWilfDefs.Contains [1, 4, 3, 2] [] 4 (List.ofFn label) ↔ _
  constructor
  · rintro ⟨x, hx, _, hsub, _⟩
    change (List.ofFn ![x 1, x 4, x 3, x 2]).Sublist (List.ofFn label) at hsub
    obtain ⟨e, he⟩ := (ofFn_sublist_iff _ _).mp hsub
    have ha : x 1 = label (e 0) := he 0
    have hb : x 4 = label (e 1) := he 1
    have hc : x 3 = label (e 2) := he 2
    have hd : x 2 = label (e 3) := he 3
    have h12 := hx 1 (by decide) (by decide)
    have h23 := hx 2 (by decide) (by decide)
    have h34 := hx 3 (by decide) (by decide)
    refine ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide : (0 : Fin 4) < 1),
      e.strictMono (by decide : (1 : Fin 4) < 2),
      e.strictMono (by decide : (2 : Fin 4) < 3), ?_⟩
    change x 1 < x 2 at h12
    change x 2 < x 3 at h23
    change x 3 < x 4 at h34
    rw [ha, hd] at h12
    rw [hd, hc] at h23
    rw [hc, hb] at h34
    exact ⟨Nat.lt_of_succ_lt_succ h12, Nat.lt_of_succ_lt_succ h23,
      Nat.lt_of_succ_lt_succ h34⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, had, hdc, hcb⟩
    let positions : Fin 4 → Fin n := ![a, b, c, d]
    have hpos : StrictMono positions := Fin.strictMono_iff_lt_succ.mpr (by
      intro i
      fin_cases i
      · exact hab
      · exact hbc
      · exact hcd)
    let x (r : ℕ) := if r = 1 then label a else if r = 2 then label d
      else if r = 3 then label c else label b
    have hsub : (([1, 4, 3, 2] : List ℕ).map x).Sublist (oneBased w) := by
      change (List.ofFn fun i => label (positions i)).Sublist (List.ofFn label)
      exact (ofFn_sublist_iff _ _).mpr ⟨OrderEmbedding.ofStrictMono positions hpos, fun _ => rfl⟩
    refine ⟨x, ?_, ?_, hsub, by simp⟩
    · intro r hlow hhigh
      have hr : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr with rfl | rfl | rfl
      · exact Nat.add_lt_add_right (Fin.lt_def.mp had) 1
      · exact Nat.add_lt_add_right (Fin.lt_def.mp hdc) 1
      · exact Nat.add_lt_add_right (Fin.lt_def.mp hcb) 1
    · intro r hlow hhigh
      apply hsub.subset
      apply List.mem_map_of_mem
      have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem oneBased_rotate {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsSingleCycle π) (root cut : Fin n) :
    (oneBased (cycleWord π root)).rotate cut.val =
      oneBased (cycleWord π (cycleWord π root cut)) := by
  let label (i : Fin n) := i.val + 1
  change (List.ofFn fun i => label (cycleWord π root i)).rotate cut.val =
    List.ofFn fun i => label (cycleWord π (cycleWord π root cut) i)
  rw [List.ofFn_comp' (cycleWord π root) label,
    List.ofFn_comp' (cycleWord π (cycleWord π root cut)) label,
    ← List.map_rotate, cycleWord_ofFn_rotate hπ]

private theorem oneBased_mem_circularAvoiders {n : ℕ} [NeZero n]
    {π : Equiv.Perm (Fin n)} (hπ : IsSingleCycle π) :
    oneBased (cycleWord π 0) ∈ circularAvoiders n [1, 4, 3, 2] ↔
      Avoids1432InEveryRotation π := by
  constructor
  · intro h root a b c d hab hbc hcd
    dsimp only
    intro hbad
    obtain ⟨cut, hcut⟩ := hπ 0 root
    have hav := h.1.2 cut.val cut.isLt
    rw [oneBased_rotate hπ, hcut] at hav
    exact hav ((occurs1432_oneBased _).mpr ⟨a, b, c, d, hab, hbc, hcd, hbad⟩)
  · intro h
    refine ⟨⟨oneBased_perm (cycleWordEquiv π hπ 0), ?_⟩, ?_⟩
    · intro cut hcut
      let r : Fin n := ⟨cut, hcut⟩
      change ¬ Occurs [1, 4, 3, 2] ((oneBased (cycleWord π 0)).rotate r.val)
      rw [oneBased_rotate hπ, occurs1432_oneBased]
      rintro ⟨a, b, c, d, hab, hbc, hcd, hbad⟩
      exact h (cycleWord π 0 r) a b c d hab hbc hcd hbad
    · rw [oneBased_head, cycleWord_zero, Fin.val_zero]

/-- Reading the cycle at zero and adding one to each label gives the canonical all-cuts avoider. -/
noncomputable def singleCycleAvoidersEquivCircularAvoiders (n : ℕ) [NeZero n] :
    {π : Equiv.Perm (Fin n) // IsSingleCycle π ∧ Avoids1432InEveryRotation π} ≃
      circularAvoiders n [1, 4, 3, 2] := by
  let read (p : {π : Equiv.Perm (Fin n) // IsSingleCycle π ∧ Avoids1432InEveryRotation π}) :
      circularAvoiders n [1, 4, 3, 2] :=
    ⟨oneBased (cycleWord p.val 0), (oneBased_mem_circularAvoiders p.2.1).mpr p.2.2⟩
  refine Equiv.ofBijective read ⟨?_, ?_⟩
  · intro p q he
    have hw : cycleWord p.val 0 = cycleWord q.val 0 :=
      oneBased_injective n (congrArg Subtype.val he)
    have hequiv : cycleWordEquiv p.val p.2.1 0 = cycleWordEquiv q.val q.2.1 0 :=
      Equiv.ext (congrFun hw)
    exact Subtype.ext ((successorOfWord_cycleWordEquiv p.2.1 0).symm.trans
      ((congrArg successorOfWord hequiv).trans (successorOfWord_cycleWordEquiv q.2.1 0)))
  · intro p
    obtain ⟨w, hw⟩ := exists_perm_of_oneBased p.2.1.1
    have hw0 : w 0 = 0 := by
      have hhead : p.val.head? = some 1 := p.2.2
      rw [← hw, oneBased_head, Option.some.injEq] at hhead
      apply Fin.ext
      rw [Fin.val_zero]
      omega
    have hcycle := successorOfWord_isSingleCycle w
    have hword : cycleWord (successorOfWord w) 0 = w := by
      funext i
      simpa only [hw0] using cycleWord_successorOfWord w i
    have hav : Avoids1432InEveryRotation (successorOfWord w) := by
      apply (oneBased_mem_circularAvoiders hcycle).mp
      rw [hword, hw]
      exact p.2
    exact ⟨⟨successorOfWord w, hcycle, hav⟩, Subtype.ext ((congrArg oneBased hword).trans hw)⟩

private theorem circularAvoiders_rotate_four (n : ℕ) (hn : 0 < n)
    (q : List ℕ) (hq : q.Perm [1, 2, 3, 4]) (shift : ℕ) (hshift : shift < 4) :
    circularAvoiders n (q.rotate shift) = circularAvoiders n q := by
  have hlen : q.length = 4 := by simpa using hq.length_eq
  have forward (p r : List ℕ) (hlen : r.length = 4) (offset : ℕ)
      (h : ∀ cut < 4, ¬ Occurs (r.rotate cut) p) :
      ∀ cut < 4, ¬ Occurs ((r.rotate offset).rotate cut) p := by
    intro cut _
    rw [List.rotate_rotate, ← List.rotate_mod, hlen]
    exact h _ (Nat.mod_lt _ (by decide))
  have restore : (q.rotate shift).rotate (4 - shift) = q := by
    rw [List.rotate_rotate, show shift + (4 - shift) = 4 by omega,
      ← hlen, List.rotate_length]
  have hrot := (List.rotate_perm q shift).trans hq
  ext p
  constructor
  · intro hp
    have h := (all_cuts_iff_cycle_avoidance n hn _ p hrot hp.1.1).mp hp.1
    refine ⟨(all_cuts_iff_cycle_avoidance n hn q p hq hp.1.1).mpr ?_, hp.2⟩
    simpa only [restore] using forward p (q.rotate shift)
      (by simpa only [List.length_rotate] using hlen) (4 - shift) h
  · intro hp
    have h := (all_cuts_iff_cycle_avoidance n hn q p hq hp.1.1).mp hp.1
    exact ⟨(all_cuts_iff_cycle_avoidance n hn _ p hrot hp.1.1).mpr
      (forward p q hlen shift h), hp.2⟩

private theorem circular1432_eq_ascending (n : ℕ) (hn : 0 < n) :
    (circularAvoiders n [1, 4, 3, 2]).ncard = (circularAvoiders n [1, 2, 3, 4]).ncard := by
  have hrot := circularAvoiders_rotate_four n hn [1, 4, 3, 2] (by decide) 1 (by decide)
  rw [show ([1, 4, 3, 2] : List ℕ).rotate 1 = [4, 3, 2, 1] by decide] at hrot
  -- The rotated pattern 4321 lies in the complement–reverse orbit of 1234.
  have hw := RotationAvoidanceSymmetry.orbit_wilfEquivalent n hn [1, 2, 3, 4] [4, 3, 2, 1]
    (by decide) (by simp [orbit, complement]) n le_rfl
  rw [(counting_cuts n hn [1, 2, 3, 4]).1, (counting_cuts n hn [4, 3, 2, 1]).1,
    hrot] at hw
  exact (Nat.eq_of_mul_eq_mul_left hn hw).symm

private theorem circular_ascending_count (m : ℕ) :
    (circularAvoiders (m + 1) [1, 2, 3, 4]).ncard =
      2 ^ (m + 1) - 2 * m - 1 - (m + 1).choose 3 := by
  let words := Fishburn.FishburnClassicalDefs.classicalAvoiders m [[1, 2, 3], [3, 4, 1, 2]]
  let emit (word : List ℕ) := 1 :: word.map Nat.succ
  have perm_emit (word : List ℕ) (hp : word.Perm (List.range' 1 m)) :
      (emit word).Perm (List.range' 1 (m + 1)) := by
    have hrange : (List.range' 1 m).map Nat.succ = List.range' 2 m := by
      exact (show List.range' (1 + 1) m = (List.range' 1 m).map (· + 1) from
        List.range'_succ_left).symm
    simpa only [emit, hrange, List.range'_succ, Nat.reduceAdd, Nat.mul_one] using
      (hp.map Nat.succ).cons 1
  have shift (q word : List ℕ) (hq : letters q = q.length) :
      Occurs q (word.map Nat.succ) ↔ Occurs q word := by
    unfold Occurs
    rw [hq]
    exact ArcherCyclicPadovanPatterns.contains_map_iff q word Nat.succ
      (fun _ _ h => Nat.succ_lt_succ h)
  have member (word : List ℕ) (hp : word.Perm (List.range' 1 m)) :
      emit word ∈ circularAvoiders (m + 1) [1, 2, 3, 4] ↔ word ∈ words := by
    change (1 :: word.map Nat.succ) ∈ circularAvoiders (m + 1) [1, 2, 3, 4] ↔ _
    rw [(RotationAvoidanceCounts.minimum_rooted_reductions m _ (perm_emit word hp)).1,
      shift [1, 2, 3] word rfl, shift [3, 4, 1, 2] word rfl]
    simp [words, Fishburn.FishburnClassicalDefs.classicalAvoiders, hp]
  have hcard : words.ncard = (circularAvoiders (m + 1) [1, 2, 3, 4]).ncard := by
    apply Set.ncard_congr (fun word _ => emit word)
    · intro word hw
      exact (member word hw.1).mpr hw
    · intro u v _ _ huv
      exact List.map_injective_iff.mpr Nat.succ_injective (List.cons.inj huv).2
    · intro circle hcircle
      cases circle with
      | nil => simp [circularAvoiders] at hcircle
      | cons head tail =>
        have hhead : head = 1 := by simpa using hcircle.2
        subst head
        have htail : tail.Perm (List.range' 2 m) := by
          have hp := hcircle.1.1
          rw [List.range'_succ] at hp
          exact List.Perm.cons_inv hp
        let word := tail.map (· - 1)
        have hword : word.Perm (List.range' 1 m) := by
          have hmapped : (List.range' 2 m).map (· - 1) = List.range' 1 m := by
            apply List.ext_getElem (by simp)
            intro i hi hj
            simp only [List.getElem_map, List.getElem_range'_1]
            omega
          exact hmapped ▸ htail.map (· - 1)
        have hrestore : emit word = 1 :: tail := by
          change 1 :: (tail.map (· - 1)).map Nat.succ = 1 :: tail
          apply congrArg (List.cons 1)
          rw [List.map_map]
          conv_rhs => rw [← List.map_id tail]
          apply List.map_congr_left
          intro value hv
          have := (List.mem_range'_1.mp (htail.mem_iff.mp hv)).1
          dsimp
          omega
        refine ⟨word, (member word hword).mp ?_, hrestore⟩
        rwa [hrestore]
  rw [← hcard]
  exact RotationAvoidanceEnumeration.ascending_count m

/-- The number of single cycles of positive size avoiding 1432 at every cut. -/
theorem card_singleCycle_avoids1432 (n : ℕ) (hn : 0 < n) :
    Nat.card {π : Equiv.Perm (Fin n) // IsSingleCycle π ∧ Avoids1432InEveryRotation π} =
      2 ^ n + 1 - (2 * n + n.choose 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Nat.card_congr (singleCycleAvoidersEquivCircularAvoiders (m + 1)),
    Nat.card_coe_set_eq, circular1432_eq_ascending (m + 1) (Nat.succ_pos m),
    circular_ascending_count]
  omega

end ArcherCircular1432
