/- GID: D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification.claim; result=D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification.result; claim=D5/S3/Combinatorics/Permutation/IncreasingRoots/ExactClassification.claim
   digest: Thirty is the first missing-profile length and exactly seventeen of its eighteen upsets occur. -/

import D5.S3.Combinatorics.Permutation.IncreasingRoots.ProfileObstruction
import D5.S1.Words.Patterns.Separable.CutFactorization
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.Sublists
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Increasing-root profiles through length thirty

The labeled-fiber refinement supplies Bouvel, Fertin and Vialette's Lemma 5.1.
Ascending skew blocks followed by a higher ascending tail supply the realizers.
-/

namespace D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification

open Finset
open D5.S1.Words.Patterns.Separable.CutFactorization (blockSum)
open scoped BigOperators

private def IncreasingFibers {n k : ℕ} (π : Equiv.Perm (Fin n)) (label : Fin n → Fin k) : Prop :=
  ∀ ⦃i j⦄, i < j → label i = label j → π i < π j

/-- Rank transport along an equality of lengths, on both positions and values. -/
private def transportPerm {m n : ℕ} (h : m = n) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  (finCongr h).symm.trans (π.trans (finCongr h))

private theorem blockSum_head_val {m n : ℕ} (skew : Bool)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin n)) (i : Fin m) :
    (blockSum skew α β (Fin.castAdd n i)).val = (if skew then n else 0) + (α i).val := by
  cases skew <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm, Nat.add_comm]

private theorem blockSum_tail_val {m n : ℕ} (skew : Bool)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin n)) (i : Fin n) :
    (blockSum skew α β (Fin.natAdd m i)).val = (if skew then 0 else m) + (β i).val := by
  cases skew <;> simp [blockSum, Equiv.sumCongr, Equiv.sumComm]

private def classSize {n k : ℕ} (label : Fin n → Fin k) (c : Fin k) : ℕ :=
  (Finset.univ.filter fun i => label i = c).card

private theorem blockSum_increasingFibers_iff {m n k : ℕ} (skew : Bool)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin n)) (label : Fin (m + n) → Fin k) :
    IncreasingFibers (blockSum skew α β) label ↔
      IncreasingFibers α (label ∘ Fin.castAdd n) ∧
      IncreasingFibers β (label ∘ Fin.natAdd m) ∧
      (skew = true → ∀ i j, label (Fin.castAdd n i) ≠ label (Fin.natAdd m j)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij heq
      have hv := h (show Fin.castAdd n i < Fin.castAdd n j from hij) heq
      simpa only [Fin.lt_def, blockSum_head_val, Nat.add_lt_add_iff_left] using hv
    · intro i j hij heq
      have hv := h (show Fin.natAdd m i < Fin.natAdd m j by simpa using hij) heq
      simpa only [Fin.lt_def, blockSum_tail_val, Nat.add_lt_add_iff_left] using hv
    · rintro rfl i j heq
      have hv := h (show Fin.castAdd n i < Fin.natAdd m j by
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega) heq
      simp only [Fin.lt_def, blockSum_head_val, blockSum_tail_val, ite_true, Nat.zero_add] at hv
      omega
  · rintro ⟨hl, hr, hd⟩ i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij heq
      have hv := hl (show i < j from hij) heq
      simpa only [Fin.lt_def, blockSum_head_val, Nat.add_lt_add_iff_left] using hv
    · intro _ heq
      cases skew
      · simp only [Fin.lt_def, blockSum_head_val, blockSum_tail_val,
          Bool.false_eq_true, ite_false, Nat.zero_add]
        omega
      · exact (hd rfl i j heq).elim
    · intro hij _
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij
      omega
    · intro hij heq
      have hv := hr (show i < j by simpa using hij) heq
      simpa only [Fin.lt_def, blockSum_tail_val, Nat.add_lt_add_iff_left] using hv

/-- Label the head by its chosen bin, and its tail by the other bins. -/

private def HasEqualIncreasingFibers {n : ℕ} (π : Equiv.Perm (Fin n)) (k d : ℕ) : Prop :=
  ∃ label : Fin n → Fin k, IncreasingFibers π label ∧ ∀ c, classSize label c = d

private theorem classSize_product {n l d : ℕ} (e : Fin n ≃ Fin l × Fin d) (c : Fin l) :
    classSize (fun i => (e i).1) c = d := by
  let f : {i : Fin n // (e i).1 = c} ≃ Fin d :=
    { toFun := fun i => (e i.val).2
      invFun := fun j => ⟨e.symm (c, j), by simp⟩
      left_inv := by
        intro i
        apply Subtype.ext
        change e.symm (c, (e i.val).2) = i.val
        calc
          e.symm (c, (e i.val).2) = e.symm (e i.val) :=
            congrArg e.symm (Prod.ext i.property.symm rfl)
          _ = i.val := e.symm_apply_apply _
      right_inv := by intro j; simp }
  have h := Fintype.card_congr f
  simpa [Fintype.card_subtype, classSize] using h

private theorem equalFibers_transport_iff {m n t d : ℕ} (h : m = n) (π : Equiv.Perm (Fin m)) :
    HasEqualIncreasingFibers (transportPerm h π) t d ↔ HasEqualIncreasingFibers π t d := by
  subst n
  rfl

private theorem equalFibers_refine {n k l d : ℕ} (π : Equiv.Perm (Fin n))
    (h : HasEqualIncreasingFibers π k (l * d)) :
    HasEqualIncreasingFibers π (k * l) d := by
  classical
  obtain ⟨label, hinc, hsize⟩ := h
  let f (c : Fin k) : {i : Fin n // label i = c} ≃ Fin l × Fin d :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_subtype, classSize] using hsize c)).trans
      finProdFinEquiv.symm
  let e : Fin n ≃ Fin k × (Fin l × Fin d) :=
    (Equiv.sigmaFiberEquiv label).symm.trans (Equiv.sigmaEquivProdOfEquiv f)
  let g : Fin n ≃ Fin (k * l) × Fin d :=
    e.trans ((Equiv.prodAssoc (Fin k) (Fin l) (Fin d)).symm.trans
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)))
  have first (i : Fin n) : (e i).1 = label i := rfl
  refine ⟨fun i => (g i).1, ?_, classSize_product g⟩
  intro i j hij heq
  apply hinc hij
  have heq' : ((e i).1, (e i).2.1) = ((e j).1, (e j).2.1) :=
    finProdFinEquiv.injective heq
  exact (first i).symm.trans ((congrArg Prod.fst heq').trans (first j))

/-- A root with positive label count dividing the permutation length. -/
private def FiberRoot {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) : Prop :=
  0 < t ∧ t ∣ n ∧ HasEqualIncreasingFibers π t (n / t)

private theorem increasingRoot_refine {n k t : ℕ} (π : Equiv.Perm (Fin n))
    (h : FiberRoot π k) (hkt : k ∣ t) (ht : t ∣ n) (htpos : 0 < t) :
    FiberRoot π t := by
  obtain ⟨hk, _, hf⟩ := h
  obtain ⟨l, rfl⟩ := hkt
  have hdiv : n / k = l * (n / (k * l)) := by
    have hn : n = k * (l * (n / (k * l))) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (k * l), Nat.div_mul_cancel ht]
    calc
      n / k = (k * (l * (n / (k * l)))) / k := congrArg (fun x => x / k) hn
      _ = _ := Nat.mul_div_cancel_left _ hk
  rw [hdiv] at hf
  exact ⟨htpos, ht, equalFibers_refine π hf⟩

private theorem increasingRoot_iff_paper_fibers {n k : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    IncreasingRoot π k ↔ FiberRoot π k := by
  classical
  constructor
  · rintro ⟨hk, hkd, P, hPk, hP⟩
    let e := P.parts.equivFinOfCardEq hPk
    let part (i : Fin n) : P.parts := ⟨P.part i, P.part_mem.mpr (mem_univ _)⟩
    let label (i : Fin n) := e (part i)
    have label_eq (i j : Fin n) (he : label i = label j) : P.part i = P.part j :=
      congrArg Subtype.val (e.injective he)
    refine ⟨hk, hkd, label, ?_, ?_⟩
    · intro i j hij hij'
      have hi := P.mem_part_self.mpr (mem_univ i)
      have hj := P.mem_part_self.mpr (mem_univ j)
      rw [← label_eq i j hij'] at hj
      exact (hP _ (part i).2).1 hi hj hij
    · intro c
      change (univ.filter fun i => label i = c).card = n / k
      have hf : (univ.filter fun i => label i = c) = (e.symm c).1 := by
        ext i
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hi
          have he : part i = e.symm c := e.eq_symm_apply.mpr hi
          exact he ▸ P.mem_part_self.mpr (mem_univ i)
        · intro hi
          apply e.eq_symm_apply.mp
          apply Subtype.ext
          exact P.part_eq_of_mem (e.symm c).2 hi
      rw [hf]
      exact (hP _ (e.symm c).2).2
  · rintro ⟨hk, hkd, label, hinc, hsize⟩
    let se : Setoid (Fin n) := Setoid.ker label
    let _ : DecidableRel se.r := fun i j => inferInstanceAs (Decidable (label i = label j))
    let P := Finpartition.ofSetoid se
    have hP (u : Finset (Fin n)) (hu : u ∈ P.parts) :
        StrictMonoOn π (u : Set (Fin n)) ∧ u.card = n / k := by
      change u ∈ univ.image (fun a => univ.filter (fun b => label a = label b)) at hu
      obtain ⟨x, _, rfl⟩ := mem_image.mp hu
      refine ⟨?_, ?_⟩
      swap
      · simpa only [classSize, eq_comm] using hsize (label x)
      intro i hi j hj hij
      have hi' : label x = label i := (mem_filter.mp hi).2
      have hj' : label x = label j := (mem_filter.mp hj).2
      exact hinc hij (hi'.symm.trans hj')
    refine ⟨hk, hkd, P, ?_, hP⟩
    have hc : P.parts.card * (n / k) = n := by
      rw [← sum_const_nat fun u hu => (hP u hu).2, P.sum_card_parts]
      simp
    have hpos : 0 < n / k := by
      have h := Nat.mul_div_cancel' hkd
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz, Nat.mul_zero] at h
      exact (Nat.ne_of_gt hn) h.symm
    exact Nat.eq_of_mul_eq_mul_right hpos (hc.trans (Nat.mul_div_cancel' hkd).symm)

private theorem paper_refinement {n k l : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    (h : IncreasingRoot π k) (hkl : k ∣ l) (hln : l ∣ n) (hl : 0 < l) :
    IncreasingRoot π l :=
  (increasingRoot_iff_paper_fibers hn π).mpr
    (increasingRoot_refine π ((increasingRoot_iff_paper_fibers hn π).mp h) hkl hln hl)

/-- A head element occupies a slot, and two head blocks cannot use the same label. -/
private theorem skew_head_slots_iff {ι : Type*} [Fintype ι] (w : ι → ℕ)
    {k t : ℕ} (ht : 0 < t) :
    (∃ f : (Σ i, Fin (w i)) ↪ (Fin k × Fin t),
      ∀ x y, (f x).1 = (f y).1 → x.1 = y.1) ↔
      (∑ i, w i ⌈/⌉ t) ≤ k := by
  classical
  constructor
  · rintro ⟨f, hblock⟩
    let used (i : ι) := univ.image (fun x : Fin (w i) => (f ⟨i, x⟩).1)
    have width_le (i : ι) : w i ≤ t * (used i).card := by
      let g (x : Fin (w i)) : (used i) × Fin t :=
        (⟨(f ⟨i, x⟩).1, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩, (f ⟨i, x⟩).2)
      have hg : Function.Injective g := by
        intro x y h
        have h' : (f ⟨i, x⟩) = f ⟨i, y⟩ :=
          Prod.ext (congrArg (fun z : used i × Fin t => z.1.val) h) (congrArg (fun z : used i × Fin t => z.2) h)
        cases f.injective h'
        rfl
      simpa [Nat.mul_comm] using Fintype.card_le_of_injective g hg
    have used_le : (∑ i, (used i).card) ≤ k := by
      let g (x : Σ i, used i) : Fin k := x.2.val
      have hg : Function.Injective g := by
        rintro ⟨i, x⟩ ⟨j, y⟩ (he : x.val = y.val)
        obtain ⟨p, _, hp⟩ := mem_image.mp x.property
        obtain ⟨q, _, hq⟩ := mem_image.mp y.property
        have h := hblock ⟨i, p⟩ ⟨j, q⟩ (hp.trans (he.trans hq.symm))
        change i = j at h
        subst j
        exact congrArg _ (Subtype.ext he)
      simpa [Fintype.card_sigma] using Fintype.card_le_of_injective g hg
    exact (Finset.sum_le_sum fun i _ => (ceilDiv_le_iff_le_mul ht).mpr (width_le i)).trans used_le
  · intro h
    let L := (Σ i, Fin (w i ⌈/⌉ t))
    have hc : Fintype.card L ≤ k := by simpa [L, Fintype.card_sigma] using h
    let e : L ↪ Fin k :=
      (Fintype.equivFin L).toEmbedding.trans ⟨Fin.castLE hc, Fin.castLE_injective hc⟩
    have hcap (i : ι) : w i ≤ (w i ⌈/⌉ t) * t := by
      have hs : w i ≤ t * (w i ⌈/⌉ t) := (ceilDiv_le_iff_le_mul ht).mp le_rfl
      simpa [Nat.mul_comm] using hs
    let g (i : ι) (x : Fin (w i)) : Fin (w i ⌈/⌉ t) × Fin t :=
      finProdFinEquiv.symm (Fin.castLE (hcap i) x)
    have hgi (i : ι) : Function.Injective (g i) := by
      intro x y he
      apply Fin.ext
      exact congrArg (fun z : Fin ((w i ⌈/⌉ t) * t) => z.val)
        (finProdFinEquiv.symm.injective he)
    let f (x : Σ i, Fin (w i)) : Fin k × Fin t :=
      (e ⟨x.1, (g x.1 x.2).1⟩, (g x.1 x.2).2)
    have hf {x y : Σ i, Fin (w i)} (he : (f x).1 = (f y).1) : x.1 = y.1 :=
      congrArg (fun z : L => z.1) (e.injective he)
    refine ⟨⟨f, ?_⟩, fun _ _ => hf⟩
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have heij := hf (congrArg Prod.fst he)
    change i = j at heij
    subst j
    have hl : e ⟨i, (g i x).1⟩ = e ⟨i, (g i y).1⟩ :=
      congrArg (fun z : Fin k × Fin t => z.1) he
    have hr : (g i x).2 = (g i y).2 := congrArg (fun z : Fin k × Fin t => z.2) he
    refine congrArg (Sigma.mk i) (hgi i (Prod.ext ?_ hr))
    exact eq_of_heq (Sigma.mk.inj_iff.mp (e.injective hl)).2

private theorem prefix_rank_lt {r : ℕ} (w : Fin r → ℕ)
    (x y : Σ i, Fin (w i)) (h : x.1 < y.1) :
    (finSigmaFinEquiv x : ℕ) < (finSigmaFinEquiv y : ℕ) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  let f : Fin (x.1.val + 1) ↪ Fin y.1.val :=
    ⟨Fin.castLE h, Fin.castLE_injective h⟩
  let F (i : Fin y.1.val) := w (Fin.castLE y.1.isLt.le i)
  have hf : (∑ i : Fin (x.1.val + 1), F (f i)) ≤ ∑ i, F i := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Nat.zero_le _)
  rw [Fin.sum_univ_castSucc] at hf
  change (∑ i : Fin x.1, w (Fin.castLE x.1.isLt.le i)) + w x.1 ≤ ∑ i, F i at hf
  exact (Nat.add_lt_add_left x.2.isLt _).trans_le (hf.trans (Nat.le_add_right _ _))

private def reverseIndex {r : ℕ} (w : Fin r → ℕ) :
    (Σ i, Fin (w i)) ≃ Σ i : Fin r, Fin (w (Fin.rev i)) :=
  Equiv.sigmaCongr (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Fin r ≃ Fin r)
    (fun i => finCongr (congrArg w (Fin.rev_rev i).symm))

private def headValue {r : ℕ} (w : Fin r → ℕ) :
    (Σ i, Fin (w i)) ≃ Fin (∑ i, w i) :=
  (reverseIndex w).trans (finSigmaFinEquiv.trans (finCongr
    (Equiv.sum_comp (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Fin r ≃ Fin r) w)))

private theorem headValue_rank {r : ℕ} (w : Fin r → ℕ) (x : Σ i, Fin (w i)) :
    (headValue w x).val =
      ∑ i : Fin x.1.rev, w ((Fin.castLE x.1.rev.isLt.le i).rev) + x.2.val := by
  rcases x with ⟨i, x⟩
  simp [headValue, reverseIndex, Equiv.sigmaCongr, Equiv.sigmaCongrRight]

private theorem headValue_lt_of_gt {r : ℕ} (w : Fin r → ℕ) (x y : Σ i, Fin (w i))
    (h : y.1 < x.1) : headValue w x < headValue w y := by
  apply prefix_rank_lt (fun i => w i.rev) (reverseIndex w x) (reverseIndex w y)
  change x.1.rev < y.1.rev
  simpa using h

/-- A skew sum of ascending blocks, followed by a higher ascending tail. -/
private def blockPermutation {r : ℕ} (w : Fin r → ℕ) (tail : ℕ) :
    Equiv.Perm (Fin ((∑ i, w i) + tail)) :=
  blockSum false (finSigmaFinEquiv.symm.trans (headValue w)) (Equiv.refl _)

private theorem block_fibers_iff {r k : ℕ} (w : Fin r → ℕ) (tail : ℕ)
    (label : Fin ((∑ i, w i) + tail) → Fin k) :
    IncreasingFibers (blockPermutation w tail) label ↔
      ∀ x y : (Σ i, Fin (w i)),
        label (Fin.castAdd tail (finSigmaFinEquiv x)) =
          label (Fin.castAdd tail (finSigmaFinEquiv y)) → x.1 = y.1 := by
  rw [blockPermutation, blockSum_increasingFibers_iff]
  simp only [Bool.false_eq_true, false_implies, and_true]
  have hi : IncreasingFibers (Equiv.refl (Fin tail)) (label ∘ Fin.natAdd (∑ i, w i)) :=
    fun _ _ h _ => h
  rw [and_iff_left hi]
  constructor
  · intro h x y he
    apply le_antisymm
    · by_contra! hgt
      have hxy : finSigmaFinEquiv y < finSigmaFinEquiv x := prefix_rank_lt w y x hgt
      have hv := h hxy he.symm
      have hv' : headValue w y < headValue w x := by simpa using hv
      exact (not_lt_of_gt (headValue_lt_of_gt w x y hgt)) hv'
    · by_contra! hgt
      have hxy : finSigmaFinEquiv x < finSigmaFinEquiv y := prefix_rank_lt w x y hgt
      have hv := h hxy he
      have hv' : headValue w x < headValue w y := by simpa using hv
      exact (not_lt_of_gt (headValue_lt_of_gt w y x hgt)) hv'
  · intro h i j hij he
    obtain ⟨x, rfl⟩ := finSigmaFinEquiv.surjective i
    obtain ⟨y, rfl⟩ := finSigmaFinEquiv.surjective j
    have hxy := h x y he
    rcases x with ⟨i, x⟩
    rcases y with ⟨j, y⟩
    change i = j at hxy
    subst j
    have hu : x.val < y.val := by
      change (finSigmaFinEquiv ⟨i, x⟩).val < (finSigmaFinEquiv ⟨i, y⟩).val at hij
      rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply] at hij
      simp only [Nat.add_lt_add_iff_left] at hij
      exact hij
    have hv : headValue w ⟨i, x⟩ < headValue w ⟨i, y⟩ := by
      change (headValue w ⟨i, x⟩).val < (headValue w ⟨i, y⟩).val
      rw [headValue_rank, headValue_rank]
      simp only [Nat.add_lt_add_iff_left]
      exact hu
    simpa using hv

private theorem equal_fibers_iff_slots {n k t : ℕ} (π : Equiv.Perm (Fin n)) :
    HasEqualIncreasingFibers π k t ↔
      ∃ e : Fin n ≃ Fin k × Fin t, IncreasingFibers π (fun i => (e i).1) := by
  classical
  constructor
  · rintro ⟨label, hinc, hsz⟩
    let f (c : Fin k) : {i : Fin n // label i = c} ≃ Fin t :=
      Fintype.equivFinOfCardEq (by simpa [classSize, Fintype.card_subtype] using hsz c)
    let e := (Equiv.sigmaFiberEquiv label).symm.trans (Equiv.sigmaEquivProdOfEquiv f)
    exact ⟨e, fun _ _ hij he => hinc hij he⟩
  · rintro ⟨e, hinc⟩
    refine ⟨fun i => (e i).1, hinc, fun c => ?_⟩
    let f : {i : Fin n // (e i).1 = c} ≃ Fin t :=
      (e.subtypeEquiv (p := fun i => (e i).1 = c)
        (q := fun j => j.1 = c) (fun _ => Iff.rfl)).trans
        { toFun := fun j => j.1.2
          invFun := fun t => ⟨(c, t), rfl⟩
          left_inv := by rintro ⟨⟨j, t⟩, rfl⟩; rfl
          right_inv := fun _ => rfl }
    simpa [classSize, Fintype.card_subtype] using Fintype.card_congr f

private theorem fill_tail {α β : Type*} [Fintype α] [Fintype β] {tail : ℕ}
    (h : Fintype.card β = Fintype.card α + tail) (f : α ↪ β) :
    ∃ e : α ⊕ Fin tail ≃ β, ∀ a, e (.inl a) = f a := by
  classical
  let s := Set.range f
  let ef : α ≃ s := Equiv.ofInjective f f.injective
  have hs : Fintype.card s = Fintype.card α := (Fintype.card_congr ef).symm
  have ht : Fintype.card (↥sᶜ : Type _) = tail := by
    rw [Fintype.card_compl_set, hs, h]
    omega
  let et : Fin tail ≃ (↥sᶜ : Type _) := (Fintype.equivFinOfCardEq ht).symm
  exact ⟨(ef.sumCongr et).trans (Equiv.Set.sumCompl s), fun _ => rfl⟩

/-- On an actual ascending-block permutation with a high ascending tail, the ceiling sum
is the exact test for an equal-size increasing partition. -/
private theorem block_permutation_equal_fibers_iff {r k t tail : ℕ} (w : Fin r → ℕ)
    (ht : 0 < t) (hn : (∑ i, w i) + tail = k * t) :
    HasEqualIncreasingFibers (blockPermutation w tail) k t ↔
      (∑ i, w i ⌈/⌉ t) ≤ k := by
  rw [equal_fibers_iff_slots, ← skew_head_slots_iff w ht]
  constructor
  · rintro ⟨e, he⟩
    let f := finSigmaFinEquiv.toEmbedding.trans
      ((⟨Fin.castAdd tail, Fin.castAdd_injective (∑ i, w i) tail⟩ :
        Fin (∑ i, w i) ↪ Fin ((∑ i, w i) + tail)).trans e.toEmbedding)
    exact ⟨f, (block_fibers_iff w tail _).mp he⟩
  · rintro ⟨f, hf⟩
    have hc : Fintype.card (Fin k × Fin t) = Fintype.card (Σ i, Fin (w i)) + tail := by
      simpa [Fintype.card_sigma] using hn.symm
    obtain ⟨e, he⟩ := fill_tail hc f
    let a := ((finSigmaFinEquiv (n := w)).sumCongr (Equiv.refl (Fin tail))).trans finSumFinEquiv
    refine ⟨a.symm.trans e, (block_fibers_iff w tail _).mpr ?_⟩
    intro x y h
    have ha (z : Σ i, Fin (w i)) : a (.inl z) = Fin.castAdd tail (finSigmaFinEquiv z) := by
      simp [a]
    simp only [Equiv.trans_apply, ← ha, Equiv.symm_apply_apply, he] at h
    exact hf x y h

private def properDivisors (n : ℕ) : List ℕ :=
  (List.range n).filter fun k => decide (1 < k) && n % k == 0

private def upsets (n : ℕ) : List (List ℕ) :=
  let ds := properDivisors n
  ds.sublists.filter fun u =>
    u.all fun a => ds.all fun b => b % a != 0 || u.contains b

/-- The widths of a skew sum of ascending blocks, together with the length of its higher ascending tail. -/
structure Shape where
  widths : List ℕ
  tail : ℕ

/-- The total length of the blocks and tail encoded by a shape. -/
def Shape.length (w : Shape) : ℕ := w.widths.sum + w.tail

/-- The sum over the block widths of the ceiling of each width divided by `size`. -/
def Shape.cutCount (w : Shape) (size : ℕ) : ℕ :=
  (w.widths.map fun width => (width + size - 1) / size).sum

/-- The nontrivial proper divisors `k` of `n` whose cut count at size `n / k` is at most `k`. -/
def Shape.profile (n : ℕ) (w : Shape) : List ℕ :=
  (properDivisors n).filter fun k => w.cutCount (n / k) ≤ k

private def standard (n : ℕ) : List Shape :=
  ⟨List.replicate n 1, 0⟩ :: ⟨[n], 0⟩ ::
    (properDivisors n).map fun d => ⟨List.replicate d (n / d), 0⟩

private def extra (n : ℕ) : List Shape :=
  match n with
  | 12 => [⟨[2, 9], 1⟩, ⟨[3, 8], 1⟩]
  | 18 => [⟨[2, 15], 1⟩, ⟨[8, 9], 1⟩]
  | 20 => [⟨[5, 14], 1⟩, ⟨[4, 15], 1⟩]
  | 24 => [⟨[2, 21], 1⟩, ⟨[3, 20], 1⟩, ⟨[8, 15], 1⟩, ⟨[4, 18], 2⟩, ⟨[6, 16], 2⟩]
  | 28 => [⟨[6, 21], 1⟩, ⟨[7, 20], 1⟩]
  | _ => []

private def shapesThirty : List Shape :=
  [⟨[1, 29], 0⟩, ⟨[5, 25], 0⟩, ⟨[3, 27], 0⟩, ⟨[5, 9, 15], 1⟩,
   ⟨[15, 15], 0⟩, ⟨[2, 28], 0⟩, ⟨[4, 25], 1⟩, ⟨[10, 20], 0⟩,
   ⟨[2, 27], 1⟩, ⟨[6, 24], 0⟩, ⟨[3, 25], 2⟩, ⟨[14, 15], 1⟩,
   ⟨[9, 20], 1⟩, ⟨[5, 24], 1⟩, ⟨[12, 15], 3⟩, ⟨[10, 18], 2⟩, ⟨[30], 0⟩]

private def valid (n : ℕ) (ws : List Shape) : Bool :=
  ws.all fun w => decide (w.length = n) && w.widths.all fun x => decide (0 < x)

private def covers (targets supplied : List (List ℕ)) : Bool :=
  targets.all supplied.contains && supplied.all targets.contains

private theorem small_arithmetic_certificates :
    ((List.range 30).drop 1).all (fun n =>
      valid n (standard n ++ extra n) &&
      covers (upsets n) ((standard n ++ extra n).map (Shape.profile n))) = true := by
  decide

private theorem thirty_arithmetic_certificates :
    let omitted := [2, 3, 6, 10, 15]
    let profiles := shapesThirty.map (Shape.profile 30)
    valid 30 shapesThirty = true ∧ (upsets 30).length = 18 ∧ profiles.length = 17 ∧
      profiles.Nodup ∧ (upsets 30).contains omitted = true ∧
      covers ((upsets 30).filter (· != omitted)) profiles = true := by
  decide

/-- An upset of the nontrivial proper divisors of `n`, ordered by divisibility. -/
def ProperDivisorUpset (n : ℕ) (U : Set ℕ) : Prop :=
  U ⊆ { k | 1 < k ∧ k < n ∧ k ∣ n } ∧
    ∀ ⦃a b⦄, a ∈ U → b ∈ { k | 1 < k ∧ k < n ∧ k ∣ n } → a ∣ b → b ∈ U

/-- The scorer's divisor list contains exactly the divisors strictly between one and `n`. -/
theorem proper_mem (n k : ℕ) :
    k ∈ properDivisors n ↔ 1 < k ∧ k < n ∧ k ∣ n := by
  simp [properDivisors, Nat.dvd_iff_mod_eq_zero, and_left_comm]

private theorem actual_upset {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    ProperDivisorUpset n (RootProfile π) := by
  constructor
  · intro k h
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩
  · intro a b ha hb hab
    exact ⟨hb.1, hb.2.1, paper_refinement hn π ha.2.2 hab hb.2.2 (Nat.zero_lt_one.trans hb.1)⟩

private noncomputable def encode (n : ℕ) (U : Set ℕ) : List ℕ := by
  classical
  exact (properDivisors n).filter fun k => decide (k ∈ U)

private theorem mem_encode {n : ℕ} {U : Set ℕ} (hU : ProperDivisorUpset n U) {k : ℕ} :
    k ∈ encode n U ↔ k ∈ U := by
  classical
  simp only [encode, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨(proper_mem n k).mpr (hU.1 h), h⟩⟩

private theorem encode_mem_upsets {n : ℕ} {U : Set ℕ} (hU : ProperDivisorUpset n U) :
    encode n U ∈ upsets n := by
  classical
  apply List.mem_filter.mpr
  refine ⟨List.mem_sublists.mpr (List.filter_sublist ..), ?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  by_cases hd : a ∣ b
  · have hm : b ∈ encode n U :=
      mem_encode hU |>.mpr (hU.2 (mem_encode hU |>.mp ha) ((proper_mem n b).mp hb) hd)
    simpa using (Or.inr hm : ¬b % a = 0 ∨ b ∈ encode n U)
  · have hmod : b % a ≠ 0 := fun hh => hd (Nat.dvd_iff_mod_eq_zero.mpr hh)
    simp [hmod]

private theorem width_sum (ws : List ℕ) :
    (∑ i : Fin ws.length, ws.get i) = ws.sum := by
  rw [← List.sum_ofFn, List.ofFn_get]

/-- The real permutation of the encoded widths and high tail, transported to length `n`. -/
def shapePermutation (n : ℕ) (w : Shape) (h : w.length = n) : Equiv.Perm (Fin n) :=
  transportPerm (by simpa [Shape.length, width_sum] using h)
    (blockPermutation w.widths.get w.tail)

private theorem ceiling_sum (w : Shape) (t : ℕ) :
    (∑ i : Fin w.widths.length, w.widths.get i ⌈/⌉ t) = w.cutCount t := by
  rw [← List.sum_ofFn]
  simp only [Shape.cutCount, Nat.ceilDiv_eq_add_pred_div]
  exact congrArg List.sum (List.ofFn_getElem_eq_map w.widths (fun a => (a + t - 1) / t))

/-- The compressed integer scorer gives the full profile of the actual permutation. -/
theorem shape_profile {n : ℕ} (hn : 0 < n) (w : Shape) (hw : w.length = n) :
    RootProfile (shapePermutation n w hw) = {k | k ∈ w.profile n} := by
  have hn' : (∑ i : Fin w.widths.length, w.widths.get i) + w.tail = n := by
    rw [width_sum, ← Shape.length, hw]
  ext k
  constructor
  · intro hk
    have hproper : k ∈ properDivisors n := (proper_mem n k).mpr ⟨hk.1, hk.2.1, hk.2.2.2.1⟩
    have hdiv := Nat.mul_div_cancel' hk.2.2.2.1
    have ht : 0 < n / k := Nat.pos_of_ne_zero fun hz => by
      rw [hz, Nat.mul_zero] at hdiv
      exact hn.ne' hdiv.symm
    have hx := ((increasingRoot_iff_paper_fibers hn _).mp hk.2.2).2.2
    have heq := (equalFibers_transport_iff hn'
      (blockPermutation w.widths.get w.tail)).mp hx
    have hh := (block_permutation_equal_fibers_iff w.widths.get ht
      (by rw [width_sum, ← Shape.length, hw, hdiv])).mp heq
    exact List.mem_filter.mpr ⟨hproper, decide_eq_true (by rwa [ceiling_sum] at hh)⟩
  · intro hk
    obtain ⟨hd, hscore⟩ := List.mem_filter.mp hk
    obtain ⟨h₁, h₂, h₃⟩ := (proper_mem n k).mp hd
    have hdiv := Nat.mul_div_cancel' h₃
    have ht : 0 < n / k := Nat.pos_of_ne_zero fun hz => by
      rw [hz, Nat.mul_zero] at hdiv
      exact hn.ne' hdiv.symm
    have hc : (∑ i : Fin w.widths.length, w.widths.get i ⌈/⌉ (n / k)) ≤ k := by
      rw [ceiling_sum]
      exact of_decide_eq_true hscore
    have heq := (block_permutation_equal_fibers_iff w.widths.get ht
      (by rw [width_sum, ← Shape.length, hw, hdiv])).mpr hc
    have hx := (equalFibers_transport_iff hn'
      (blockPermutation w.widths.get w.tail)).mpr heq
    exact ⟨h₁, h₂, (increasingRoot_iff_paper_fibers hn _).mpr ⟨by omega, h₃, hx⟩⟩

/-- Realize a proper-divisor profile from an exact shape score. -/
theorem realize_shape {n : ℕ} (hn : 0 < n) (U : Set ℕ)
    (hU : U ⊆ {k | 1 < k ∧ k < n ∧ k ∣ n}) (w : Shape) (hw : Shape.length w = n)
    (hscore : ∀ k, (1 < k ∧ k < n ∧ k ∣ n) → (Shape.cutCount w (n / k) ≤ k ↔ k ∈ U)) :
    ∃ π : Equiv.Perm (Fin n), RootProfile π = U := by
  refine ⟨shapePermutation n w hw, ?_⟩
  rw [shape_profile hn w hw]
  ext k
  change (k ∈ Shape.profile n w) ↔ k ∈ U
  have hfilter : k ∈ Shape.profile n w ↔
      (1 < k ∧ k < n ∧ k ∣ n) ∧ Shape.cutCount w (n / k) ≤ k := by
    simp only [Shape.profile, List.mem_filter, decide_eq_true_eq, proper_mem]
  rw [hfilter]
  exact ⟨fun h => (hscore k h.1).mp h.2, fun h => ⟨hU h, (hscore k (hU h)).mpr h⟩⟩

/-- Realize the proper divisors that are multiples of a fixed divisor. -/
theorem realize_principal {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n)
    (U : Set ℕ) (hU : U ⊆ {k | 1 < k ∧ k < n ∧ k ∣ n})
    (hprincipal : ∀ k, (1 < k ∧ k < n ∧ k ∣ n) → (d ∣ k ↔ k ∈ U)) :
    ∃ π : Equiv.Perm (Fin n), RootProfile π = U := by
  let w := Shape.mk (List.replicate d (n / d)) 0
  have hwidth := Nat.mul_div_cancel' hdn
  have hw : Shape.length w = n := by simpa [w, Shape.length] using hwidth
  apply realize_shape hn U hU w hw
  intro k hk
  rw [← hprincipal k hk]
  have ht := Nat.mul_div_cancel' hk.2.2
  have htpos : 0 < n / k := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at ht
    exact hn.ne' ht.symm
  let c := (n / d) ⌈/⌉ (n / k)
  have hc : n / d ≤ (n / k) * c := (ceilDiv_le_iff_le_mul htpos).mp le_rfl
  have hbound : k ≤ d * c := by
    refine Nat.le_of_mul_le_mul_left ?_ htpos
    calc
        (n / k) * k = n := by simpa [Nat.mul_comm] using ht
        _ = d * (n / d) := hwidth.symm
        _ ≤ d * ((n / k) * c) := Nat.mul_le_mul_left d hc
        _ = (n / k) * (d * c) := by ac_rfl
  change Shape.cutCount w (n / k) ≤ k ↔ d ∣ k
  simp only [Shape.cutCount, w, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  change d * c ≤ k ↔ d ∣ k
  constructor
  · intro h
    exact ⟨c, Nat.le_antisymm hbound h⟩
  · rintro ⟨m, hm⟩
    have hsize : n / d = (n / k) * m := by
      apply Nat.eq_of_mul_eq_mul_left hd
      calc
        d * (n / d) = n := hwidth
        _ = k * (n / k) := ht.symm
        _ = (d * m) * (n / k) := congrArg (· * (n / k)) hm
        _ = d * ((n / k) * m) := by ac_rfl
    have hcm : c ≤ m := (ceilDiv_le_iff_le_mul htpos).mpr hsize.le
    rw [hm]
    exact Nat.mul_le_mul_left d hcm

private theorem from_shapes {n : ℕ} (hn : 0 < n) {ws : List Shape} (hv : valid n ws = true)
    {U : Set ℕ} (hU : ProperDivisorUpset n U)
    (hm : encode n U ∈ ws.map (Shape.profile n)) :
    ∃ π : Equiv.Perm (Fin n), RootProfile π = U := by
  obtain ⟨w, hw, hcode⟩ := List.mem_map.mp hm
  have hlen : w.length = n := by
    have h := List.all_eq_true.mp hv w hw
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  refine ⟨shapePermutation n w hlen, ?_⟩
  rw [shape_profile hn, hcode]
  exact Set.ext (fun _ => mem_encode hU)

private theorem all_upsets_below_thirty {n : ℕ} (hn : 0 < n) (hn' : n < 30) {U : Set ℕ}
    (hU : ProperDivisorUpset n U) : ∃ π : Equiv.Perm (Fin n), RootProfile π = U := by
  have hl : n ∈ (List.range 30).drop 1 := by
    have hr : List.range 30 = 0 :: (List.range 30).drop 1 := by decide
    have h : n ∈ List.range 30 := List.mem_range.mpr hn'
    rw [hr, List.mem_cons] at h
    exact h.resolve_left hn.ne'
  have hh := List.all_eq_true.mp small_arithmetic_certificates n hl
  obtain ⟨hv, hc⟩ := Bool.and_eq_true_iff.mp hh
  have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 _ (encode_mem_upsets hU)
  exact from_shapes hn hv hU (List.contains_iff_mem.mp hm)

private theorem profile_thirty_iff (U : Set ℕ) :
    (∃ π : Equiv.Perm (Fin 30), RootProfile π = U) ↔
      ProperDivisorUpset 30 U ∧ U ≠ excludedProfile := by
  constructor
  · rintro ⟨π, rfl⟩
    refine ⟨actual_upset (by decide) π, fun h => ?_⟩
    exact D5.S3.Combinatorics.Permutation.IncreasingRoots.result ⟨π, h⟩
  · rintro ⟨hU, hne⟩
    have hncode : encode 30 U ≠ [2, 3, 6, 10, 15] := by
      intro he
      apply hne
      ext k
      rw [← mem_encode hU, he]
      simp [excludedProfile]
    have hm : encode 30 U ∈ (upsets 30).filter (· != [2, 3, 6, 10, 15]) :=
      List.mem_filter.mpr ⟨encode_mem_upsets hU, by simpa using hncode⟩
    obtain ⟨hv, _, _, _, _, hc⟩ := thirty_arithmetic_certificates
    have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).1 _ hm
    exact from_shapes (by decide) hv hU (List.contains_iff_mem.mp hh)

private theorem decode_upset {n : ℕ} {l : List ℕ} (hl : l ∈ upsets n) :
    ProperDivisorUpset n {k | k ∈ l} := by
  obtain ⟨hs, hc⟩ := List.mem_filter.mp hl
  have hsub := List.mem_sublists.mp hs
  constructor
  · intro k hk
    exact (proper_mem n k).mp (hsub.subset hk)
  · intro a b ha hb hab
    have h := List.all_eq_true.mp (List.all_eq_true.mp hc a ha) b ((proper_mem n b).mpr hb)
    have hd := Nat.dvd_iff_mod_eq_zero.mp hab
    simpa [hd] using h

private theorem encode_decode {n : ℕ} {l : List ℕ} (hl : l ∈ upsets n) :
    encode n {k | k ∈ l} = l := by
  have hd : (properDivisors n).SortedLT := by
    exact ((List.sortedLT_range n).pairwise.sublist (List.filter_sublist ..)).sortedLT
  have hs : List.Sublist l (properDivisors n) := List.mem_sublists.mp (List.mem_filter.mp hl).1
  have he : List.Sublist (encode n {k | k ∈ l}) (properDivisors n) := by
    unfold encode
    exact List.filter_sublist ..
  exact (hd.pairwise.sublist he).sortedLT.eq_of_mem_iff
    (hd.pairwise.sublist hs).sortedLT (fun _ => mem_encode (decode_upset hl))

private theorem encode_injOn (n : ℕ) :
    Set.InjOn (encode n) {U | ProperDivisorUpset n U} := by
  intro U hU V hV he
  ext k
  rw [← mem_encode hU, ← mem_encode hV, he]

private theorem encode_image_upsets (n : ℕ) :
    encode n '' {U | ProperDivisorUpset n U} = {l | l ∈ upsets n} := by
  ext l
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact encode_mem_upsets hU
  · intro hl
    exact ⟨{k | k ∈ l}, decode_upset hl, encode_decode hl⟩

private theorem encode_image_profiles :
    encode 30 '' {U | ∃ π : Equiv.Perm (Fin 30), RootProfile π = U} =
      {l | l ∈ (upsets 30).filter (· != [2, 3, 6, 10, 15])} := by
  have hx : ∀ U, ProperDivisorUpset 30 U →
      (encode 30 U = [2, 3, 6, 10, 15] ↔ U = excludedProfile) := by
    intro U hU
    constructor
    · intro h
      ext k
      rw [← mem_encode hU, h]
      simp [excludedProfile]
    · intro h
      subst U
      have he : [2, 3, 6, 10, 15] ∈ upsets 30 := by decide
      have hset : {k | k ∈ [2, 3, 6, 10, 15]} = excludedProfile := by
        ext k
        simp [excludedProfile]
      rw [← hset]
      exact encode_decode he
  ext l
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨hu, hne⟩ := (profile_thirty_iff U).mp hU
    exact List.mem_filter.mpr ⟨encode_mem_upsets hu, by simpa using fun h => hne ((hx U hu).mp h)⟩
  · intro hl
    obtain ⟨hu, hn⟩ := List.mem_filter.mp hl
    have hne : l ≠ [2, 3, 6, 10, 15] := by simpa using hn
    have hh := decode_upset hu
    have he := encode_decode hu
    refine ⟨{k | k ∈ l}, (profile_thirty_iff _).mpr ⟨hh, fun h => hne ?_⟩, he⟩
    exact he.symm.trans ((hx _ hh).mpr h)

private theorem thirty_exact_counts :
    Set.ncard {U | ProperDivisorUpset 30 U} = 18 ∧
      Set.ncard {U | ∃ π : Equiv.Perm (Fin 30), RootProfile π = U} = 17 := by
  have h := (encode_injOn 30).ncard_image
  rw [encode_image_upsets] at h
  have hset : {l | l ∈ upsets 30} = ((upsets 30).toFinset : Set (List ℕ)) := by
    ext l
    simp
  rw [hset, Set.ncard_coe_finset] at h
  constructor
  · rw [← h]
    decide
  · have hi : Set.InjOn (encode 30) {U | ∃ π : Equiv.Perm (Fin 30), RootProfile π = U} :=
      (encode_injOn 30).mono fun U hu => ((profile_thirty_iff U).mp hu).1
    have hp := hi.ncard_image
    rw [encode_image_profiles] at hp
    have hx : {l | l ∈ (upsets 30).filter (· != [2, 3, 6, 10, 15])} =
        (((upsets 30).filter (· != [2, 3, 6, 10, 15])).toFinset : Set (List ℕ)) := by
      ext l
      simp
    rw [hx, Set.ncard_coe_finset] at hp
    rw [← hp]
    decide

/-- A defect in the bounded classification of increasing-root profiles. -/
def claim : Prop :=
  (∃ n : ℕ, 0 < n ∧ n < 30 ∧ ∃ U : Set ℕ, ProperDivisorUpset n U ∧
    ¬ (∃ π : Equiv.Perm (Fin n), RootProfile π = U)) ∨
  (∃ U : Set ℕ, ¬ ((∃ π : Equiv.Perm (Fin 30), RootProfile π = U) ↔
    ProperDivisorUpset 30 U ∧ U ≠ excludedProfile)) ∨
  Set.ncard {U | ProperDivisorUpset 30 U} ≠ 18 ∨
  Set.ncard {U | ∃ π : Equiv.Perm (Fin 30), RootProfile π = U} ≠ 17

/-- Every upset occurs below thirty, and exactly seventeen of eighteen occur at thirty. -/
theorem result : ¬ claim := by
  rintro (⟨n, hn, hn', U, hU, hfail⟩ | ⟨U, hfail⟩ | hcount | hcount)
  · exact hfail (all_upsets_below_thirty hn hn' hU)
  · exact hfail (profile_thirty_iff U)
  · exact hcount thirty_exact_counts.1
  · exact hcount thirty_exact_counts.2


end D5.S3.Combinatorics.Permutation.IncreasingRoots.ExactClassification
