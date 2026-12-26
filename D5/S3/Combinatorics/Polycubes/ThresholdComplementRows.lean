/- GID: D5/S3/Combinatorics/Polycubes/ThresholdComplementRows
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdComplementRows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Complementary anchors constrain optimal pairs of small threshold winners. -/

import D5.S3.Combinatorics.Polycubes.ThresholdPairCarriers
import Mathlib.Data.Finset.Card

/-! A complementary pair in a two-change listing limits incomparability
after orienting axis membership away from the first anchor. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdComplementRows

open Finset
open IntervalRowFiber IntervalThresholdObstruction ThresholdPairCarriers

private def admissibleBits (order : Equiv.Perm (Fin 5)) (bits : Fin 5 → Bool) : Prop :=
  bits 0 = false ∧ bits 1 = true ∧
    (changes (fun i (_ : Unit) => bits (order i)) ()).card ≤ 2

private instance (order : Equiv.Perm (Fin 5)) (bits : Fin 5 → Bool) :
    Decidable (admissibleBits order bits) := by unfold admissibleBits; infer_instance

private theorem comparable_pair (order : Equiv.Perm (Fin 5)) :
    ∃ a b : Fin 3, a ≠ b ∧
      ∀ bits, admissibleBits order bits → bits (a.castLE (by decide) + 2) = true →
        bits (b.castLE (by decide) + 2) = true := by
  have all : ∀ p : Equiv.Perm (Fin 5), ∃ a b : Fin 3, a ≠ b ∧
      ∀ bits, admissibleBits p bits → bits (a.castLE (by decide) + 2) = true →
        bits (b.castLE (by decide) + 2) = true := by
    decide +kernel
  exact all order

private theorem comparable_on_complement_anchors {n : ℕ} {C : Type}
    (member : Fin (n + 1) → C → Bool) (p : Fin 5 ↪ Fin (n + 1))
    (opposite : ∀ c, member (p 0) c ≠ member (p 1) c)
    (bound : ∀ c, (changes member c).card ≤ 2) :
    ∃ a b : Fin 3, a ≠ b ∧ ∀ c,
      member (p (a.castLE (by decide) + 2)) c ≠ member (p 0) c →
        member (p (b.castLE (by decide) + 2)) c ≠ member (p 0) c := by
  classical
  let selected := Finset.univ.map p
  have hcard : selected.card = 5 := by simp [selected]
  let order := selected.orderEmbOfFin hcard
  let select := Finset.equivMap p (Finset.univ : Finset (Fin 5))
  let fromAll : Fin 5 ≃ ↥(Finset.univ : Finset (Fin 5)) :=
    ⟨fun i => ⟨i, mem_univ i⟩, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  let perm : Equiv.Perm (Fin 5) := (selected.orderIsoOfFin hcard).toEquiv.trans
    ((fromAll.trans select).symm)
  have same (i : Fin 5) : p (perm i) = order i := by
    have eq : (fromAll.trans select) (perm i) = selected.orderIsoOfFin hcard i := by simp [perm]
    exact congrArg Subtype.val eq
  obtain ⟨a, b, ne, cmp⟩ := comparable_pair perm
  refine ⟨a, b, ne, ?_⟩
  intro c ha
  let bits (i : Fin 5) := decide (member (p i) c ≠ member (p 0) c)
  let oriented (i : Fin (n + 1)) := decide (member i c ≠ member (p 0) c)
  have ong : changes (fun i (_ : Unit) => oriented i) () = changes member c := by
    ext e
    simp only [changes, mem_filter, mem_univ, true_and, oriented]
    cases member (p 0) c <;> cases member e.castSucc c <;> cases member e.succ c <;> decide
  have r : (changes (fun i (_ : Unit) => bits (perm i)) ()).card ≤ 2 := by
    change (changes (fun i (_ : Unit) => oriented (p (perm i))) ()).card ≤ 2
    simp only [same]
    exact (restrict_changes oriented order).trans (by rw [ong]; exact bound c)
  have valid : admissibleBits perm bits := ⟨by simp [bits], by simp [bits, (opposite c).symm], r⟩
  exact of_decide_eq_true (cmp bits valid (decide_eq_true ha))

/-- Comparison by disagreement with the first anchor. -/
def towardComplement {k : ℕ} (B S T : Finset (Fin k)) : Prop :=
  T ∩ B ⊆ S ∩ B ∧ S \ B ⊆ T \ B

private theorem comparison_on_anchor_disagreements {n : ℕ} {C : Type}
    (member : Fin (n + 1) → C → Bool) (p : Fin 5 ↪ Fin (n + 1))
    (bound : ∀ c, (changes member c).card ≤ 2) :
    ∃ a b : Fin 3, a ≠ b ∧ ∀ c, member (p 0) c ≠ member (p 1) c →
      member (p (a.castLE (by decide) + 2)) c ≠ member (p 0) c →
        member (p (b.castLE (by decide) + 2)) c ≠ member (p 0) c := by
  let C' := {c : C // member (p 0) c ≠ member (p 1) c}
  let oriented : Fin (n + 1) → C' → Bool := fun i c => member i c.val
  obtain ⟨a,b,distinct,comparison⟩ := comparable_on_complement_anchors oriented p
    (fun c => c.property) (fun c => bound c.val)
  exact ⟨a,b,distinct,fun c hc => comparison ⟨c,hc⟩⟩

private theorem common_core_three_row_comparison {k n : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (bound : ∀ x, (changes (fun i j => decide (j ∈ rows i)) x).card ≤ 2)
    (pos : Fin 5 ↪ Fin (n + 1)) (coverAxes : rows (pos 0) ∪ rows (pos 1) = univ)
    (coreInRows : ∀ j : Fin 3, rows (pos 0) ∩ rows (pos 1) ⊆
      rows (pos (j.castLE (by decide) + 2))) :
    ∃ a b : Fin 3, a ≠ b ∧
      ∀ x : Fin k,
        decide (x ∈ rows (pos (a.castLE (by decide) + 2))) ≠ decide (x ∈ rows (pos 0)) →
        decide (x ∈ rows (pos (b.castLE (by decide) + 2))) ≠ decide (x ∈ rows (pos 0)) := by
  let member := fun i j => decide (j ∈ rows i)
  obtain ⟨a,b,distinct,compare⟩ := comparison_on_anchor_disagreements member pos bound
  refine ⟨a,b,distinct,fun x diff => ?_⟩
  change member (pos (a.castLE (by decide) + 2)) x ≠ member (pos 0) x at diff
  apply compare x _ diff
  by_contra same
  have all : x ∈ rows (pos 0) ∪ rows (pos 1) := coverAxes.symm ▸ mem_univ x
  have both : x ∈ rows (pos 0) ∩ rows (pos 1) := by
    dsimp [member] at same
    have e := decide_eq_decide.mp same
    rcases mem_union.mp all with h | h
    · exact mem_inter.mpr ⟨h,e.mp h⟩
    · exact mem_inter.mpr ⟨e.mpr h,h⟩
  exact diff (by simp [member, coreInRows a both, (mem_inter.mp both).1])

private theorem shared_core_threshold_anchors_compare {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (B D : Finset (Fin k)) (P : Fin 3 → Finset (Fin k))
    (cover : B ∪ D = univ) (core : ∀ i, B ∩ D ⊆ P i)
    (allMin : ∀ S ∈ ({B, D} ∪ (Finset.univ.image P) : Finset (Finset (Fin k))),
      minimalWinner w q S)
    (distinct : Function.Injective (Fin.cases B (Fin.cases D P) : Fin 5 → Finset (Fin k))) :
    ∃ a b : Fin 3, a ≠ b ∧ towardComplement B (P a) (P b) := by
  classical
  let five : Fin 5 → Finset (Fin k) := Fin.cases B (Fin.cases D P)
  have members (i : Fin 5) :
      five i ∈ ({B, D} ∪ (Finset.univ.image P) : Finset (Finset (Fin k))) := by
    fin_cases i
    · simp [five]
    · change D ∈ ({B, D} ∪ (Finset.univ.image P) : Finset (Finset (Fin k)))
      simp
    · exact mem_union_right _ (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨1, mem_univ _, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨2, mem_univ _, rfl⟩)
  choose pos eq using fun i => (complete (five i)).mp (allMin _ (members i))
  have injective : Function.Injective pos := by
    intro i j equality
    exact distinct ((eq i).symm.trans ((congrArg rows equality).trans (eq j)))
  let p : Fin 5 ↪ Fin (n + 1) := ⟨pos, injective⟩
  have full : rows (p 0) ∪ rows (p 1) = univ := by
    change rows (pos 0) ∪ rows (pos 1) = univ
    rwa [eq, eq]
  have common (i : Fin 3) : rows (p 0) ∩ rows (p 1) ⊆
      rows (p (i.castLE (by decide) + 2)) := by
    change rows (pos 0) ∩ rows (pos 1) ⊆
      rows (pos (i.castLE (by decide) + 2))
    rw [eq,eq,eq]
    fin_cases i <;> exact core _
  obtain ⟨a, b, ne, comparison⟩ :=
    common_core_three_row_comparison rows bound p full common
  have propCompare (x : Fin k) :
      decide (x ∈ P a) ≠ decide (x ∈ B) → decide (x ∈ P b) ≠ decide (x ∈ B) := by
    have h := comparison x
    change (decide (x ∈ rows (pos (a.castLE (by decide) + 2))) ≠
      decide (x ∈ rows (pos 0))) → _ at h
    change (decide (x ∈ rows (pos (a.castLE (by decide) + 2))) ≠
      decide (x ∈ rows (pos 0))) →
      (decide (x ∈ rows (pos (b.castLE (by decide) + 2))) ≠ decide (x ∈ rows (pos 0))) at h
    rw [eq, eq, eq] at h
    revert h
    fin_cases a <;> fin_cases b <;> exact id
  refine ⟨a, b, ne, ?_, ?_⟩
  · intro x hx
    obtain ⟨hb, hB⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨?_, hB⟩
    by_contra ha
    have bad := propCompare x (by simp [ha, hB])
    exact bad (by simp [hb, hB])
  · intro x hx
    obtain ⟨ha, hB⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨?_, hB⟩
    by_contra hb
    have bad := propCompare x (by simp [ha, hB])
    exact bad (by simp [hb, hB])

/-- Three minimal winners containing the common anchor axes cannot be pairwise incomparable
in a complete two-change order if the two anchors cover all axes. -/
theorem covering_anchors_avoid_three_incomparable {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B D : Finset (Fin k)} (minB : minimalWinner w q B) (minD : minimalWinner w q D)
    (cover : B ∪ D = univ) (anchorNe : B ≠ D)
    (P : Fin 3 → Finset (Fin k)) (hp : ∀ i, minimalWinner w q (P i))
    (core : ∀ i, B ∩ D ⊆ P i)
    (h : ∀ i j, i ≠ j → ¬ towardComplement B (P i) (P j)) : False := by
  classical
  have ineB (i : Fin 3) : B ≠ P i := by
    intro equality
    apply h i (i + 1) (by omega)
    rw [← equality]
    simp [towardComplement]
  have ineD (i : Fin 3) : D ≠ P i := by
    intro equality
    apply h (i + 1) i (by omega)
    rw [← equality]
    constructor
    · intro x hx
      have h := mem_inter.mp hx
      exact mem_inter.mpr ⟨core (i + 1) (mem_inter.mpr ⟨h.2,h.1⟩),h.2⟩
    · intro x hx
      obtain ⟨pos,neg⟩ := mem_sdiff.mp hx
      have all : x ∈ B ∪ D := cover.symm ▸ mem_univ x
      exact mem_sdiff.mpr ⟨(mem_union.mp all).resolve_left neg,neg⟩
  have pinj : Function.Injective P := by
    intro i j equality
    by_contra ne
    apply h i j ne
    rw [equality]
    exact ⟨Subset.rfl, Subset.rfl⟩
  have five : Function.Injective (Fin.cases B (Fin.cases D P) : Fin 5 → Finset (Fin k)) := by
    intro i j equality
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (anchorNe equality).elim
        | succ j => exact (ineB j equality).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero => exact (anchorNe equality.symm).elim
        | succ i => exact (ineB i equality.symm).elim
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact (ineD j equality).elim
        | succ i =>
          cases j using Fin.cases with
          | zero => exact (ineD i equality.symm).elim
          | succ j =>
            have e : i = j := pinj equality
            exact congrArg (fun t : Fin 3 => t.succ.succ) e
  have min (S) (hs : S ∈ ({B, D} ∪ (Finset.univ.image P) : Finset (Finset (Fin k)))) :
      minimalWinner w q S := by
    rcases mem_union.mp hs with two | someRow
    · rcases mem_insert.mp two with rfl | other
      · exact minB
      · rw [mem_singleton.mp other]
        exact minD
    · obtain ⟨i, _, rfl⟩ := mem_image.mp someRow
      exact hp i
  obtain ⟨a, b, ne, cmp⟩ := shared_core_threshold_anchors_compare rows complete bound B D P cover core min five
  exact h a b ne cmp

private theorem avoids_three_incomparable {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B : Finset (Fin k)} (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (P : Fin 3 → Finset (Fin k)) (hp : ∀ i, minimalWinner w q (P i))
    (h : ∀ i j, i ≠ j → ¬ towardComplement B (P i) (P j)) : False := by
  classical
  have bd : B ≠ Bᶜ := by
    intro eq
    have noAxis (x : Fin k) : False := by
      by_cases hx : x ∈ B
      · exact (mem_compl.mp (eq ▸ hx)) hx
      · exact hx (eq.symm ▸ mem_compl.mpr hx)
    apply h 0 1 (by decide)
    exact ⟨fun x _ => (noAxis x).elim, fun x _ => (noAxis x).elim⟩
  exact covering_anchors_avoid_three_incomparable rows complete bound minB minD
    (union_compl B) bd P hp (by simp) h

/-- A winning subset of a minimal winner must be the whole row. -/
theorem minimal_same_of_subset {k : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {S T : Finset (Fin k)} (minT : minimalWinner w q T)
    (sub : S ⊆ T) (winS : winning w q S) : S = T := by
  by_contra ne
  exact minT.2 S (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩) winS

private theorem small_anchor_incomparable {k : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {B S : Finset (Fin k)} {t a : Fin k} (tB : t ∈ B) (aB : a ∉ B)
    (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (minA : minimalWinner w q ({t,a} : Finset (Fin k))) (minS : minimalWinner w q S)
    (neB : S ≠ B) (neD : S ≠ Bᶜ) (neA : S ≠ {t,a}) :
    (¬ towardComplement B S {t,a}) ∧ (¬ towardComplement B {t,a} S) := by
  constructor
  · rintro ⟨left, right⟩
    have tS : t ∈ S := (mem_inter.mp (left (mem_inter.mpr ⟨by simp, tB⟩))).1
    by_cases aS : a ∈ S
    · exact neA (minimal_same_of_subset minS (insert_subset_iff.mpr ⟨tS, singleton_subset_iff.mpr aS⟩) minA.1).symm
    · apply neB (minimal_same_of_subset minB ?_ minS.1)
      intro i hi
      by_contra ib
      have im := (mem_sdiff.mp (right (mem_sdiff.mpr ⟨hi, ib⟩))).1
      rcases mem_insert.mp im with rfl | last
      · exact ib tB
      · exact aS (mem_singleton.mp last ▸ hi)
  · rintro ⟨left, right⟩
    have aS : a ∈ S := (mem_sdiff.mp (right (mem_sdiff.mpr ⟨by simp, aB⟩))).1
    by_cases tS : t ∈ S
    · exact neA (minimal_same_of_subset minS (insert_subset_iff.mpr ⟨tS, singleton_subset_iff.mpr aS⟩) minA.1).symm
    · apply neD (minimal_same_of_subset minD ?_ minS.1)
      intro i hi
      refine mem_compl.mpr ?_
      intro ib
      have im := (mem_inter.mp (left (mem_inter.mpr ⟨hi, ib⟩))).1
      rcases mem_insert.mp im with rfl | last
      · exact tS hi
      · exact aB (mem_singleton.mp last ▸ ib)

private theorem two_axis_anchor_prevents_companion {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B C : Finset (Fin k)} {t a : Fin k}
    (tB : t ∈ B) (aB : a ∉ B) (tC : t ∈ C)
    (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (minA : minimalWinner w q ({t,a} : Finset (Fin k))) (minC : minimalWinner w q C)
    (cB : C ≠ B) (largeC : 2 < C.card) : False := by
  classical
  have cA : C ≠ {t,a} := by
    intro eq
    rw [eq] at largeC
    have le := card_insert_le t ({a} : Finset (Fin k))
    simp only [card_singleton] at le
    omega
  have cD : C ≠ Bᶜ := fun eq => (mem_compl.mp (eq ▸ tC)) tB
  obtain ⟨d, dC, dB⟩ : ∃ d ∈ C, d ∉ B := by
    by_contra! sub
    exact cB (minimal_same_of_subset minB sub minC.1)
  have dD : d ∈ Bᶜ := mem_compl.mpr dB
  let R := B.erase t
  let S := Bᶜ.erase d
  have splitB : (∑ i ∈ R, w i) + w t = ∑ i ∈ B, w i := by
    exact sum_erase_add _ w tB
  have splitD : (∑ i ∈ S, w i) + w d = ∑ i ∈ Bᶜ, w i := by
    exact sum_erase_add _ w dD
  have weightR : (∑ i ∈ R, w i) < w d := by
    by_contra! large
    have apart : Disjoint S R := disjoint_left.mpr fun x hS hR =>
      (mem_compl.mp (mem_of_mem_erase hS)) (mem_of_mem_erase hR)
    have win : winning w q (S ∪ R) := by
      unfold winning
      rw [sum_union apart]
      have winD := minD.1
      change q ≤ ∑ i ∈ Bᶜ, w i at winD
      omega
    obtain ⟨W, sub, minW⟩ := minimal_inside win
    have nott : t ∉ W := by
      intro tw
      rcases mem_union.mp (sub tw) with hS | hR
      · exact (mem_compl.mp (mem_of_mem_erase hS)) tB
      · exact (mem_erase.mp hR).1 rfl
    have notd : d ∉ W := by
      intro dw
      rcases mem_union.mp (sub dw) with hS | hR
      · exact (mem_erase.mp hS).1 rfl
      · exact dB (mem_of_mem_erase hR)
    have wB : W ≠ B := fun eq => nott (eq.symm ▸ tB)
    have wD : W ≠ Bᶜ := fun eq => notd (eq.symm ▸ dD)
    have wA : W ≠ {t,a} := fun eq => nott (eq.symm ▸ mem_insert_self _ _)
    have nWA := small_anchor_incomparable tB aB minB minD minA minW wB wD wA
    have nCA := small_anchor_incomparable tB aB minB minD minA minC cB cD cA
    have nWC : ¬ towardComplement B W C := fun h =>
      nott (mem_inter.mp (h.1 (mem_inter.mpr ⟨tC, tB⟩))).1
    have nCW : ¬ towardComplement B C W := fun h =>
      notd (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨dC, dB⟩))).1
    apply avoids_three_incomparable rows complete bound minB minD ![{t,a}, C, W]
    · intro i
      fin_cases i <;> first | exact minA | exact minC | exact minW
    · intro i j ne
      fin_cases i <;> fin_cases j <;> first
        | exact (ne rfl).elim
        | exact nWA.1 | exact nWA.2 | exact nCA.1 | exact nCA.2 | exact nWC | exact nCW
  have winPair : winning w q ({t,d} : Finset (Fin k)) := by
    have neq : t ≠ d := fun eq => dB (eq ▸ tB)
    unfold winning
    rw [sum_insert (by simp [neq]), sum_singleton]
    have winB := minB.1
    change q ≤ ∑ i ∈ B, w i at winB
    omega
  have pairC : ({t,d} : Finset (Fin k)) ⊆ C := insert_subset_iff.mpr ⟨tC, singleton_subset_iff.mpr dC⟩
  have equal := minimal_same_of_subset minC pairC winPair
  rw [← equal] at largeC
  have le := card_insert_le t ({d} : Finset (Fin k))
  simp only [card_singleton] at le
  omega

private abbrev weight {k : ℕ} (w : Fin k → ℕ) (S : Finset (Fin k)) :=
  ∑ i ∈ S, w i

/-- The sum of the weights of three distinct axes. -/
theorem triple_weight {k : ℕ} (w : Fin k → ℕ) {t a b : Fin k}
    (ta : t ≠ a) (tb : t ≠ b) (ab : a ≠ b) :
    weight w {t,a,b} = w t + w a + w b := by
  unfold weight
  rw [sum_insert (by simp [ta,tb]), sum_insert (by simp [ab]), sum_singleton]
  omega

/-- A winning triple is minimal if every set of at most two axes loses. -/
theorem winner_of_triple_weight {k : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (noSmall : ∀ S : Finset (Fin k), S.card ≤ 2 → ¬ winning w q S)
    {t a b : Fin k} (ta : t ≠ a) (tb : t ≠ b) (ab : a ≠ b)
    (win : q ≤ w t + w a + w b) : minimalWinner w q ({t,a,b} : Finset (Fin k)) := by
  have size : ({t,a,b} : Finset (Fin k)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ta,tb]), card_pair ab]
  refine ⟨?_, fun S proper => noSmall S ?_⟩
  · change q ≤ weight w {t,a,b}
    rw [triple_weight w ta tb ab]
    exact win
  · have h := card_lt_card proper
    omega

private theorem blocked_by_absent_axis {k : ℕ} {B S T : Finset (Fin k)} {x : Fin k}
    (xT : x ∈ T) (xB : x ∈ B) (notS : x ∉ S) : ¬ towardComplement B S T := by
  intro h
  exact notS (mem_inter.mp (h.1 (mem_inter.mpr ⟨xT,xB⟩))).1

private theorem blocked_by_new_axis {k : ℕ} {B S T : Finset (Fin k)} {x : Fin k}
    (xS : x ∈ S) (xB : x ∉ B) (notT : x ∉ T) : ¬ towardComplement B S T := by
  intro h
  exact notT (mem_sdiff.mp (h.2 (mem_sdiff.mpr ⟨xS,xB⟩))).1

private theorem triple_order_obstruction {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B : Finset (Fin k)} (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    {A C W : Finset (Fin k)} (minA : minimalWinner w q A) (minC : minimalWinner w q C)
    (minW : minimalWinner w q W)
    (ac : ¬ towardComplement B A C) (ca : ¬ towardComplement B C A)
    (aw : ¬ towardComplement B A W) (wa : ¬ towardComplement B W A)
    (cw : ¬ towardComplement B C W) (wc : ¬ towardComplement B W C) : False := by
  apply avoids_three_incomparable rows complete bound minB minD ![A,C,W]
  · intro i
    fin_cases i <;> first | exact minA | exact minC | exact minW
  · intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact ac | exact ca | exact aw | exact wa | exact cw | exact wc

private theorem all_four_private_outside {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B : Finset (Fin k)} (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (noSmall : ∀ S : Finset (Fin k), S.card ≤ 2 → ¬ winning w q S)
    {t a b c d : Fin k} (distinct : Function.Injective (![t,a,b,c,d] : Fin 5 → Fin k))
    (aB : a ∉ B) (bB : b ∉ B) (cB : c ∉ B) (dB : d ∉ B)
    (minA : minimalWinner w q ({t,a,b} : Finset (Fin k)))
    (minC : minimalWinner w q ({t,c,d} : Finset (Fin k))) : False := by
  classical
  suffices main : ∀ (a b c d : Fin k),
      Function.Injective (![t,a,b,c,d] : Fin 5 → Fin k) →
      a ∉ B → b ∉ B → c ∉ B → d ∉ B → w b ≤ w a → w d ≤ w c →
      minimalWinner w q ({t,a,b} : Finset (Fin k)) →
      minimalWinner w q ({t,c,d} : Finset (Fin k)) → False by
    let P : Fin 5 → Fin k := ![t,a,b,c,d]
    have swapLeft : Function.Injective (![t,b,a,c,d] : Fin 5 → Fin k) := by
      have eq : (![t,b,a,c,d] : Fin 5 → Fin k) = P ∘ Equiv.swap (1 : Fin 5) 2 := by funext i; fin_cases i <;> rfl
      rw [eq]
      exact distinct.comp (Equiv.swap _ _).injective
    have swapRight : Function.Injective (![t,a,b,d,c] : Fin 5 → Fin k) := by
      have eq : (![t,a,b,d,c] : Fin 5 → Fin k) = P ∘ Equiv.swap (3 : Fin 5) 4 := by funext i; fin_cases i <;> rfl
      rw [eq]
      exact distinct.comp (Equiv.swap _ _).injective
    have swapBoth : Function.Injective (![t,b,a,d,c] : Fin 5 → Fin k) := by
      have eq : (![t,b,a,d,c] : Fin 5 → Fin k) = P ∘ Equiv.swap (1 : Fin 5) 2 ∘ Equiv.swap (3 : Fin 5) 4 := by
        funext i
        fin_cases i <;> rfl
      rw [eq]
      exact distinct.comp ((Equiv.swap _ _).injective.comp (Equiv.swap _ _).injective)
    have sA : minimalWinner w q ({t,b,a} : Finset (Fin k)) := by
      rw [show ({b,a} : Finset (Fin k)) = {a,b} from insert_comm b a ∅]
      exact minA
    have sC : minimalWinner w q ({t,d,c} : Finset (Fin k)) := by
      rw [show ({d,c} : Finset (Fin k)) = {c,d} from insert_comm d c ∅]
      exact minC
    rcases le_total (w b) (w a) with wa | wb <;> rcases le_total (w d) (w c) with wc | wd
    · exact main a b c d distinct aB bB cB dB wa wc minA minC
    · exact main a b d c swapRight aB bB dB cB wa wd minA sC
    · exact main b a c d swapLeft bB aB cB dB wb wc sA minC
    · exact main b a d c swapBoth bB aB dB cB wb wd sA sC
  intro a b c d distinct aB bB cB dB weightA weightC minA minC
  have ta : t ≠ a := fun h => (by decide : (0 : Fin 5) ≠ 1) (distinct h)
  have tb : t ≠ b := fun h => (by decide : (0 : Fin 5) ≠ 2) (distinct h)
  have tc : t ≠ c := fun h => (by decide : (0 : Fin 5) ≠ 3) (distinct h)
  have td : t ≠ d := fun h => (by decide : (0 : Fin 5) ≠ 4) (distinct h)
  have ab : a ≠ b := fun h => (by decide : (1 : Fin 5) ≠ 2) (distinct h)
  have ac : a ≠ c := fun h => (by decide : (1 : Fin 5) ≠ 3) (distinct h)
  have ad : a ≠ d := fun h => (by decide : (1 : Fin 5) ≠ 4) (distinct h)
  have bc : b ≠ c := fun h => (by decide : (2 : Fin 5) ≠ 3) (distinct h)
  have bd : b ≠ d := fun h => (by decide : (2 : Fin 5) ≠ 4) (distinct h)
  have cd : c ≠ d := fun h => (by decide : (3 : Fin 5) ≠ 4) (distinct h)
  have winA := minA.1
  have winC := minC.1
  change q ≤ weight w {t,a,b} at winA
  change q ≤ weight w {t,c,d} at winC
  rw [triple_weight w ta tb ab] at winA
  rw [triple_weight w tc td cd] at winC
  have mixed : q ≤ w t + w a + w c := by omega
  have minW := winner_of_triple_weight noSmall ta tc ac mixed
  exact triple_order_obstruction rows complete bound minB minD minA minC minW
    (blocked_by_new_axis (x := a) (by simp) aB (by simp [ta.symm,ac,ad]))
    (blocked_by_new_axis (x := c) (by simp) cB (by simp [tc.symm,ac.symm,bc.symm]))
    (blocked_by_new_axis (x := b) (by simp) bB (by simp [tb.symm,ab.symm,bc]))
    (blocked_by_new_axis (x := c) (by simp) cB (by simp [tc.symm,ac.symm,bc.symm]))
    (blocked_by_new_axis (x := d) (by simp) dB (by simp [td.symm,ad.symm,cd.symm]))
    (blocked_by_new_axis (x := a) (by simp) aB (by simp [ta.symm,ac,ad]))

private theorem split_private_axes {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B : Finset (Fin k)} (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (noSmall : ∀ S : Finset (Fin k), S.card ≤ 2 → ¬ winning w q S)
    {t x a y c : Fin k}
    (tB : t ∈ B) (xB : x ∈ B) (aB : a ∉ B) (yB : y ∈ B) (cB : c ∉ B)
    (tx : t ≠ x) (ty : t ≠ y) (xy : x ≠ y) (ac : a ≠ c)
    (minA : minimalWinner w q ({t,x,a} : Finset (Fin k)))
    (minC : minimalWinner w q ({t,y,c} : Finset (Fin k))) : False := by
  have ta : t ≠ a := fun eq => aB (eq ▸ tB)
  have tc : t ≠ c := fun eq => cB (eq ▸ tB)
  have xa : x ≠ a := fun eq => aB (eq ▸ xB)
  have xc : x ≠ c := fun eq => cB (eq ▸ xB)
  have ya : y ≠ a := fun eq => aB (eq ▸ yB)
  have yc : y ≠ c := fun eq => cB (eq ▸ yB)
  have winA := minA.1
  have winC := minC.1
  change q ≤ weight w {t,x,a} at winA
  change q ≤ weight w {t,y,c} at winC
  rw [triple_weight w tx ta xa] at winA
  rw [triple_weight w ty tc yc] at winC
  have nAC : ¬ towardComplement B {t,x,a} {t,y,c} :=
    blocked_by_new_axis (x := a) (by simp) aB (by simp [ta.symm,ya.symm,ac])
  have nCA : ¬ towardComplement B {t,y,c} {t,x,a} :=
    blocked_by_new_axis (x := c) (by simp) cB (by simp [tc.symm,xc.symm,ac.symm])
  by_cases cross : q ≤ w t + w x + w c
  · have minW := winner_of_triple_weight noSmall tx tc xc cross
    exact triple_order_obstruction rows complete bound minB minD minA minC minW nAC nCA
      (blocked_by_new_axis (x := a) (by simp) aB (by simp [ta.symm,xa.symm,ac]))
      (blocked_by_new_axis (x := c) (by simp) cB (by simp [tc.symm,xc.symm,ac.symm]))
      (blocked_by_absent_axis (x := x) (by simp) xB (by simp [tx.symm,xy,xc]))
      (blocked_by_absent_axis (x := y) (by simp) yB (by simp [ty.symm,xy.symm,yc]))
  · have other : q ≤ w t + w y + w a := by omega
    have minW := winner_of_triple_weight noSmall ty ta ya other
    exact triple_order_obstruction rows complete bound minB minD minA minC minW nAC nCA
      (blocked_by_absent_axis (x := y) (by simp) yB (by simp [ty.symm,xy.symm,ya]))
      (blocked_by_absent_axis (x := x) (by simp) xB (by simp [tx.symm,xy,xa]))
      (blocked_by_new_axis (x := c) (by simp) cB (by simp [tc.symm,yc.symm,ac.symm]))
      (blocked_by_new_axis (x := a) (by simp) aB (by simp [ta.symm,ya.symm,ac]))

private theorem mixed_private_axes {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B : Finset (Fin k)} (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (noSmall : ∀ S : Finset (Fin k), S.card ≤ 2 → ¬ winning w q S)
    (largeD : 3 < Bᶜ.card)
    {t x a b c : Fin k}
    (tB : t ∈ B) (xB : x ∈ B) (aB : a ∉ B) (bB : b ∉ B) (cB : c ∉ B)
    (tx : t ≠ x) (ac : a ≠ c) (bc : b ≠ c)
    (minA : minimalWinner w q ({t,a,b} : Finset (Fin k)))
    (minC : minimalWinner w q ({t,x,c} : Finset (Fin k))) : False := by
  have ta : t ≠ a := fun eq => aB (eq ▸ tB)
  have tc : t ≠ c := fun eq => cB (eq ▸ tB)
  have xa : x ≠ a := fun eq => aB (eq ▸ xB)
  have nAC : ¬ towardComplement B {t,a,b} {t,x,c} :=
    blocked_by_new_axis (x := a) (by simp) aB (by simp [ta.symm,xa.symm,ac])
  have ca : c ≠ a := ac.symm
  have cx : c ≠ x := fun eq => cB (eq ▸ xB)
  have nCA : ¬ towardComplement B {t,x,c} {t,a,b} :=
    blocked_by_new_axis (x := c) (by simp) cB (by simp [tc.symm,ca,bc.symm])
  obtain ⟨d, dD, hd⟩ : ∃ d ∈ Bᶜ, d ∉ ({a,b,c} : Finset (Fin k)) := by
    by_contra! sub
    have cards := card_le_card sub
    have outer := card_insert_le a ({b,c} : Finset (Fin k))
    have inner := card_insert_le b ({c} : Finset (Fin k))
    simp only [card_singleton] at inner
    omega
  have dB := mem_compl.mp dD
  have td : t ≠ d := fun eq => dB (eq ▸ tB)
  have xd : x ≠ d := fun eq => dB (eq ▸ xB)
  have da : d ≠ a := fun eq => hd (by simp [eq])
  have db : d ≠ b := fun eq => hd (by simp [eq])
  have dc : d ≠ c := fun eq => hd (by simp [eq])
  by_cases cross : q ≤ w t + w x + w d
  · have minW := winner_of_triple_weight noSmall tx td xd cross
    exact triple_order_obstruction rows complete bound minB minD minA minC minW nAC nCA
      (blocked_by_new_axis (x := a) (by simp) aB (by simp [ta.symm,xa.symm,da.symm]))
      (blocked_by_new_axis (x := d) (by simp) dB (by simp [td.symm,da,db]))
      (blocked_by_new_axis (x := c) (by simp) cB (by simp [tc.symm,dc.symm,cx]))
      (blocked_by_new_axis (x := d) (by simp) dB (by simp [td.symm,xd.symm,dc]))
  · let R := (B.erase t).erase x
    let S := Bᶜ.erase d
    have splitB : weight w R + w x + w t = weight w B := by
      rw [sum_erase_add _ w (mem_erase.mpr ⟨tx.symm,xB⟩), sum_erase_add _ w tB]
    have splitD : weight w S + w d = weight w Bᶜ := sum_erase_add _ w dD
    have winB : q ≤ weight w B := minB.1
    have winD : q ≤ weight w Bᶜ := minD.1
    have apart : Disjoint S R := disjoint_left.mpr fun j jS jR =>
      (mem_compl.mp (mem_of_mem_erase jS)) (mem_of_mem_erase (mem_of_mem_erase jR))
    have win : winning w q (S ∪ R) := by
      unfold winning
      rw [sum_union apart]
      change q ≤ weight w S + weight w R
      omega
    obtain ⟨W, sub, minW⟩ := minimal_inside win
    have nott : t ∉ W := by
      intro tw
      rcases mem_union.mp (sub tw) with hS | hR
      · exact (mem_compl.mp (mem_of_mem_erase hS)) tB
      · exact (mem_erase.mp (mem_of_mem_erase hR)).1 rfl
    obtain ⟨u, uW, uR⟩ : ∃ u ∈ W, u ∈ R := by
      by_contra! miss
      have inS : W ⊆ S := fun j hj => (mem_union.mp (sub hj)).resolve_right (miss j hj)
      exact minD.2 W (inS.trans_ssubset (erase_ssubset dD)) minW.1
    have uB : u ∈ B := mem_of_mem_erase (mem_of_mem_erase uR)
    have ut : u ≠ t := (mem_erase.mp (mem_of_mem_erase uR)).1
    have ux : u ≠ x := (mem_erase.mp uR).1
    have ua : u ≠ a := fun eq => aB (eq ▸ uB)
    have ub : u ≠ b := fun eq => bB (eq ▸ uB)
    have uc : u ≠ c := fun eq => cB (eq ▸ uB)
    exact triple_order_obstruction rows complete bound minB minD minA minC minW nAC nCA
      (blocked_by_absent_axis (x := u) uW uB (by simp [ut,ua,ub]))
      (blocked_by_absent_axis (x := t) (by simp) tB nott)
      (blocked_by_absent_axis (x := u) uW uB (by simp [ut,ux,uc]))
      (blocked_by_absent_axis (x := t) (by simp) tB nott)


private theorem insert_pair_reorder {k : ℕ} (t a b : Fin k) :
    ({t,a,b} : Finset (Fin k)) = {t,b,a} := by
  rw [show ({a,b} : Finset (Fin k)) = {b,a} from insert_comm a b ∅]

private theorem three_axis_twins_obstruction {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B A C : Finset (Fin k)} (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    (noSmall : ∀ S : Finset (Fin k), S.card ≤ 2 → ¬ winning w q S)
    (largeD : 3 < Bᶜ.card)
    {t : Fin k} (tB : t ∈ B) (meet : A ∩ C = {t})
    (sA : A.card = 3) (sC : C.card = 3)
    (minA : minimalWinner w q A) (minC : minimalWinner w q C)
    (aNeB : A ≠ B) (cNeB : C ≠ B) : False := by
  have meetT : t ∈ A ∩ C := by rw [meet]; simp
  obtain ⟨tA,tC⟩ := mem_inter.mp meetT
  have pair (S : Finset (Fin k)) (ts : t ∈ S) (size : S.card = 3)
      (ms : minimalWinner w q S) (neB : S ≠ B) :
      ∃ a b, t ≠ a ∧ t ≠ b ∧ a ≠ b ∧ b ∉ B ∧ S = {t,a,b} := by
    have size₂ := card_erase_of_mem ts
    rw [size] at size₂
    obtain ⟨a,b,ab,rest⟩ := card_eq_two.mp size₂
    have eq : S = {t,a,b} := by rw [← rest, insert_erase ts]
    have ta : t ≠ a := by
      intro e
      have am : a ∈ S.erase t := by rw [rest]; simp
      exact (mem_erase.mp am).1 e.symm
    have tb : t ≠ b := by
      intro e
      have bm : b ∈ S.erase t := by rw [rest]; simp
      exact (mem_erase.mp bm).1 e.symm
    by_cases bB : b ∈ B
    · have aB : a ∉ B := by
        intro ha
        apply neB (minimal_same_of_subset minB ?_ ms.1)
        rw [eq]
        simp only [insert_subset_iff, singleton_subset_iff, ha, bB, tB, and_self]
      exact ⟨b,a,tb,ta,ab.symm,aB,eq.trans (insert_pair_reorder t a b)⟩
    · exact ⟨a,b,ta,tb,ab,bB,eq⟩
  obtain ⟨a,b,ta,tb,ab,bB,hA⟩ := pair A tA sA minA aNeB
  obtain ⟨c,d,tc,td,cd,dB,hC⟩ := pair C tC sC minC cNeB
  have outside {u v : Fin k} (uA : u ∈ A) (vC : v ∈ C) (tu : t ≠ u) : u ≠ v := by
    intro e
    have mem := mem_inter.mpr ⟨uA, e.symm ▸ vC⟩
    rw [meet] at mem
    exact tu (mem_singleton.mp mem).symm
  have aA : a ∈ A := by rw [hA]; simp
  have bA : b ∈ A := by rw [hA]; simp
  have cC : c ∈ C := by rw [hC]; simp
  have dC : d ∈ C := by rw [hC]; simp
  have ac := outside aA cC ta
  have ad := outside aA dC ta
  have bc := outside bA cC tb
  have bd := outside bA dC tb
  rw [hA] at minA
  rw [hC] at minC
  by_cases aB : a ∈ B <;> by_cases cB : c ∈ B
  · exact split_private_axes rows complete bound minB minD noSmall tB aB bB cB dB ta tc ac bd minA minC
  · exact mixed_private_axes rows complete bound minB minD noSmall largeD tB aB cB dB bB ta bc.symm bd.symm minC minA
  · exact mixed_private_axes rows complete bound minB minD noSmall largeD tB cB aB bB dB tc ad bd minA minC
  · have inj : Function.Injective (![t,a,b,c,d] : Fin 5 → Fin k) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (ta h).elim | exact (tb h).elim | exact (tc h).elim | exact (td h).elim
        | exact (ab h).elim | exact (ac h).elim | exact (ad h).elim
        | exact (bc h).elim | exact (bd h).elim | exact (cd h).elim
        | exact (ta h.symm).elim | exact (tb h.symm).elim
        | exact (tc h.symm).elim | exact (td h.symm).elim
        | exact (ab h.symm).elim | exact (ac h.symm).elim | exact (ad h.symm).elim
        | exact (bc h.symm).elim | exact (bd h.symm).elim | exact (cd h.symm).elim
    exact all_four_private_outside rows complete bound minB minD noSmall inj aB bB cB dB minA minC


private theorem no_small_winners_at_minimum {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (axisCount : r + 5 ≤ k) (radius : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → k ≤ carrierCost r S T)
    {A : Finset (Fin k)} (sA : A.card = 3) (minA : minimalWinner w q A) :
    ∀ S : Finset (Fin k), S.card ≤ 2 → ¬ winning w q S := by
  intro S size win
  obtain ⟨T, sub, minT⟩ := minimal_inside win
  have tiny : T.card ≤ 2 := (card_le_card sub).trans size
  have interSmall : (T ∩ A).card ≤ 1 := by
    by_contra! large
    have eq : T ∩ A = T :=
      eq_of_subset_of_card_le inter_subset_left (tiny.trans large)
    have tA : T ⊆ A := eq ▸ inter_subset_right
    have same := minimal_same_of_subset minA tA minT.1
    rw [same, sA] at tiny
    omega
  have cost := minimum T A minT minA
  unfold carrierCost at cost
  have count := card_union_add_card_inter T A
  have values : (T ∩ A).card = 0 ∨ (T ∩ A).card = 1 := by omega
  rcases values with zero | one
  · rw [zero, Nat.mul_zero] at cost
    omega
  · rw [one, Nat.mul_one] at cost
    omega

/-- Complementary anchors exclude a two-axis minimal winner paired with a larger winner sharing one axis. -/
theorem two_axis_row_pair_obstruction {k n : ℕ} {w : Fin k → ℕ} {q : ℕ}
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    {B A C : Finset (Fin k)} (minB : minimalWinner w q B) (minD : minimalWinner w q Bᶜ)
    {t : Fin k} (tB : t ∈ B) (meet : A ∩ C = {t})
    (sA : A.card = 2) (sC : 2 < C.card)
    (minA : minimalWinner w q A) (minC : minimalWinner w q C)
    (aNeB : A ≠ B) (cNeB : C ≠ B) : False := by
  have meetT : t ∈ A ∩ C := by rw [meet]; simp
  obtain ⟨tA,tC⟩ := mem_inter.mp meetT
  have num := card_erase_of_mem tA
  rw [sA] at num
  obtain ⟨a, rest⟩ := card_eq_one.mp num
  have eq : A = {t,a} := by rw [← rest, insert_erase tA]
  have aB : a ∉ B := by
    intro ha
    apply aNeB (minimal_same_of_subset minB ?_ minA.1)
    rw [eq]
    exact insert_subset_iff.mpr ⟨tB, singleton_subset_iff.mpr ha⟩
  exact two_axis_anchor_prevents_companion rows complete bound tB aB tC
    minB minD (eq ▸ minA) minC cNeB sC

/-- Complementary winning rows exclude a tied optimal pair of small winners
with a singleton intersection and total size six. -/
theorem complementary_boundary_obstruction {k n r : ℕ}
    {w : Fin k → ℕ} {q : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (axisCount : r + 5 ≤ k) (radius : 1 ≤ r)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → k ≤ carrierCost r S T)
    {A B C : Finset (Fin k)} (aMin : minimalWinner w q A) (bMin : minimalWinner w q B)
    (cMin : minimalWinner w q C) (dMin : minimalWinner w q Bᶜ)
    (bParity : B.card % 2 ≠ A.card % 2) (dParity : Bᶜ.card % 2 ≠ A.card % 2)
    (acParity : A.card % 2 = C.card % 2)
    (meetCard : (A ∩ C).card = 1) (sizeSum : A.card + C.card = 6)
    (aSmall : 2 ≤ A.card) (cSmall : 2 ≤ C.card) : False := by
  obtain ⟨t, meet⟩ := card_eq_one.mp meetCard
  have core (Anchor : Finset (Fin k)) (mt : t ∈ Anchor)
      (minAnchor : minimalWinner w q Anchor) (minOther : minimalWinner w q Anchorᶜ)
      (pAnchor : Anchor.card % 2 ≠ A.card % 2)
      (pOther : Anchorᶜ.card % 2 ≠ A.card % 2) : False := by
    have aNe : A ≠ Anchor := fun eq => pAnchor (congrArg (fun S : Finset (Fin k) => S.card % 2) eq.symm)
    have cNe : C ≠ Anchor := fun eq => pAnchor
      ((congrArg (fun S : Finset (Fin k) => S.card % 2) eq.symm).trans acParity.symm)
    by_cases sA : A.card = 2
    · exact two_axis_row_pair_obstruction rows complete bound minAnchor minOther mt meet sA
        (by omega) aMin cMin aNe cNe
    by_cases sC : C.card = 2
    · have rev : C ∩ A = {t} := by rwa [inter_comm]
      exact two_axis_row_pair_obstruction rows complete bound minAnchor minOther mt rev sC
        (by omega) cMin aMin cNe aNe
    have a₃ : A.card = 3 := by omega
    have c₃ : C.card = 3 := by omega
    have noSmall := no_small_winners_at_minimum axisCount radius minimum a₃ aMin
    have dLarge : 3 < Anchorᶜ.card := by
      by_contra! h
      have h₂ : Anchorᶜ.card ≤ 2 := by omega
      exact noSmall _ h₂ minOther.1
    exact three_axis_twins_obstruction rows complete bound minAnchor minOther noSmall
      dLarge mt meet a₃ c₃ aMin cMin aNe cNe
  by_cases tB : t ∈ B
  · exact core B tB bMin dMin bParity dParity
  · exact core Bᶜ (mem_compl.mpr tB) dMin (by simpa) dParity (by simpa)

end D5.S3.Combinatorics.Polycubes.ThresholdComplementRows
