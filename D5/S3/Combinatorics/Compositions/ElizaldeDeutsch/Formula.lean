/- GID: D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/ElizaldeDeutsch/Formula
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The bivariate generating function for unimodal compositions, coefficient by coefficient. -/

import D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Reconstruction
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.Coefficients
import Mathlib.Data.Finset.Prod

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

private def reflectData (d : List (Nat × Nat) × List Nat) :
    List (Nat × Nat) × List Nat :=
  (d.1.map Prod.swap, d.2.reverse)

private theorem reflectData_involutive : Function.Involutive reflectData := by
  rintro ⟨pairs, residual⟩
  simp only [reflectData, map_swap_map_swap, List.reverse_reverse]

private def reflectShape : CoefficientShape → CoefficientShape
  | .singleton => .singleton
  | .equal => .equal
  | .increasing => .decreasing
  | .decreasing => .increasing

private theorem reflect_matches {shape : CoefficientShape}
    {pairs : List (Nat × Nat)} {residual : List Nat}
    (h : shape.Matches pairs residual) :
    (reflectShape shape).Matches (pairs.map Prod.swap) residual.reverse := by
  cases h with
  | singleton a pairs ha chain =>
      change CoefficientShape.Matches .singleton (pairs.map Prod.swap) [a]
      exact .singleton a _ ha chain.swap
  | equal a pairs ha chain =>
      rw [reverse_surround]
      exact .equal a _ ha chain.swap
  | increasing a b middle pairs ha hab chain bounded =>
      rw [reverse_surround]
      exact .decreasing a b middle pairs ha hab chain bounded
  | decreasing a b middle pairs ha hab chain bounded =>
      rw [map_swap_map_swap, reverse_surround, List.reverse_reverse]
      exact .increasing a b middle pairs ha hab chain bounded

private theorem reflectData_mem_and_shape {n k : Nat}
    {d : List (Nat × Nat) × List Nat} (hd : d ∈ dataFiber n k) :
    reflectData d ∈ dataFiber n k ∧
      CoefficientShape.ofResidual (reflectData d).2 =
        reflectShape (CoefficientShape.ofResidual d.2) := by
  rcases d with ⟨pairs, residual⟩
  obtain ⟨hadmissible, hsum, hdegree, hpairs, hresidual⟩ := mem_dataFiber.mp hd
  have hpositive := (positive_rebuild_iff pairs residual).mpr ⟨hresidual, hpairs⟩
  obtain ⟨shape, hshape, _⟩ :=
    positive_admissibleReconstruction_iff_existsUnique_shape.mp ⟨hadmissible, hpositive⟩
  have hmatch := reflect_matches hshape
  obtain ⟨hreflected, hpositive'⟩ := hmatch.admissible_and_positive
  obtain ⟨hresidual', hpairs'⟩ :=
    (positive_rebuild_iff (pairs.map Prod.swap) residual.reverse).mp hpositive'
  have hweight := coefficientWeight_reverse (rebuild pairs residual)
  rw [reverse_rebuild] at hweight
  obtain ⟨hsum_original, hdegree_original⟩ := rebuild_weight pairs residual
  obtain ⟨hsum_reflected, hdegree_reflected⟩ :=
    rebuild_weight (pairs.map Prod.swap) residual.reverse
  have hsum' : pairSum (pairs.map Prod.swap) + residual.reverse.sum = n :=
    hsum_reflected.symm.trans
      ((congrArg Prod.fst hweight).trans (hsum_original.trans hsum))
  have hdegree' : pairAsymmetry (pairs.map Prod.swap) +
      degreeOfAsymmetry residual.reverse = k :=
    hdegree_reflected.symm.trans
      ((congrArg Prod.snd hweight).trans (hdegree_original.trans hdegree))
  refine ⟨mem_dataFiber.mpr ⟨hreflected, hsum', hdegree', hpairs', hresidual'⟩, ?_⟩
  change CoefficientShape.ofResidual residual.reverse =
    reflectShape (CoefficientShape.ofResidual residual)
  rw [hshape.shape_eq]
  exact hmatch.shape_eq

/-- Reflection is a bijection between the two strict terminal branches. -/
theorem card_decreasing_data (n k : Nat) :
    ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .decreasing).card =
      ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .increasing).card := by
  refine Finset.card_nbij' reflectData reflectData ?_ ?_ ?_ ?_
  · intro d hd
    change d ∈ (dataFiber n k).filter
      (fun d => CoefficientShape.ofResidual d.2 = .decreasing) at hd
    change reflectData d ∈ (dataFiber n k).filter
      (fun d => CoefficientShape.ofResidual d.2 = .increasing)
    obtain ⟨hmem, hshape⟩ := Finset.mem_filter.mp hd
    obtain ⟨hmem', hshape'⟩ := reflectData_mem_and_shape hmem
    exact Finset.mem_filter.mpr ⟨hmem', by simpa only [hshape, reflectShape] using hshape'⟩
  · intro d hd
    change d ∈ (dataFiber n k).filter
      (fun d => CoefficientShape.ofResidual d.2 = .increasing) at hd
    change reflectData d ∈ (dataFiber n k).filter
      (fun d => CoefficientShape.ofResidual d.2 = .decreasing)
    obtain ⟨hmem, hshape⟩ := Finset.mem_filter.mp hd
    obtain ⟨hmem', hshape'⟩ := reflectData_mem_and_shape hmem
    exact Finset.mem_filter.mpr ⟨hmem', by simpa only [hshape, reflectShape] using hshape'⟩
  · intro d _
    exact reflectData_involutive d
  · intro d _
    exact reflectData_involutive d

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

open scoped BigOperators

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

/-- The four residual shapes partition the reconstruction data at fixed size and degree. -/
theorem card_shape_partition (n k : Nat) :
    (dataFiber n k).card =
      ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .singleton).card +
      ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .equal).card +
      ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .increasing).card +
      ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .decreasing).card := by
  have hcard : (dataFiber n k).card =
      ∑ shape ∈ ({.singleton, .equal, .increasing, .decreasing} : Finset CoefficientShape),
        ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = shape).card := by
    apply Finset.card_eq_sum_card_fiberwise
      (f := fun d : List (Nat × Nat) × List Nat => CoefficientShape.ofResidual d.2)
    intro d _
    cases hshape : CoefficientShape.ofResidual d.2 <;> simp [hshape]
  simpa [Finset.sum_insert, Nat.add_assoc] using hcard

/-- A unimodal list of positive parts has positive size. -/
private theorem unimodalFiber_zero_size (k : Nat) : unimodalFiber 0 k = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro l hl
  simp only [unimodalFiber, Finset.mem_filter] at hl
  have hlength : l.length ≤ 0 := (Finiteness.mem_positiveLists.mp hl.1).2.2
  obtain ⟨left, peak, right, hshape, _, _⟩ := hl.2.1
  simp [hshape] at hlength <;> omega

@[simp] theorem card_unimodalFiber_zero_size (k : Nat) : (unimodalFiber 0 k).card = 0 :=
  Finset.card_eq_zero.mpr (unimodalFiber_zero_size k)

private theorem three_mul_degree_le_sum (l : List Nat) (hpos : ∀ x ∈ l, 0 < x) :
    3 * degreeOfAsymmetry l ≤ l.sum := by
  suffices ∀ len (xs : List Nat), xs.length = len →
      (∀ x ∈ xs, 0 < x) → 3 * degreeOfAsymmetry xs ≤ xs.sum from
    this l.length l rfl hpos
  intro len
  refine Nat.strongRecOn len ?_
  intro size ih xs hlength hpositive
  cases xs with
  | nil => simp [degreeOfAsymmetry]
  | cons a tail =>
      rcases List.eq_nil_or_concat' tail with rfl | ⟨middle, b, rfl⟩
      · simp [degreeOfAsymmetry]
      · have hshort : middle.length < size := by
          rw [← hlength]
          simp only [List.length_cons, List.length_append, List.length_nil]
          omega
        change (∀ x ∈ surround a b middle, 0 < x) at hpositive
        have ha := hpositive a (by simp [surround])
        have hb := hpositive b (by simp [surround])
        have hmiddle : 3 * degreeOfAsymmetry middle ≤ middle.sum :=
          ih middle.length hshort middle rfl (fun x hx => hpositive x (by simp [surround, hx]))
        change 3 * degreeOfAsymmetry (surround a b middle) ≤ (surround a b middle).sum
        rw [degreeOfAsymmetry_surround]
        simp only [surround, List.sum_cons, List.sum_append_nat, List.sum_nil, Nat.add_zero]
        by_cases hab : a = b <;> simp [mismatch, hab] <;> omega

/-- Each unequal mirrored pair contributes at least three to the total size. -/
theorem unimodalFiber_degree_support {n k : Nat} {l : List Nat}
    (hl : l ∈ unimodalFiber n k) : 3 * k ≤ n := by
  classical
  simp only [unimodalFiber, Finset.mem_filter] at hl
  obtain ⟨hsum, hpos, _⟩ := Finiteness.mem_positiveLists.mp hl.1
  simpa only [hsum, hl.2.2] using three_mul_degree_le_sum l hpos

/-- The size-degree coefficient vanishes below the minimum size for its degree. -/
private theorem card_unimodalFiber_eq_zero_of_lt_three_mul {n k : Nat} (h : n < 3 * k) :
    (unimodalFiber n k).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro l hl
  exact (Nat.not_le_of_lt h) (unimodalFiber_degree_support hl)

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

open scoped BigOperators

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

private theorem card_diagonal_data
    (shape : CoefficientShape) (residual : Nat → List Nat) (shift : Nat → Nat)
    (head : ∀ a, (residual a).head?.getD 0 = a)
    (le_shift : ∀ a, a ≤ shift a)
    (classify : ∀ {pairs middle}, shape.Matches pairs middle →
      ∃ a, middle = residual a ∧ 0 < a ∧ PairChains.IsBounded a a pairs)
    (mkMatch : ∀ {a pairs}, 0 < a → PairChains.IsBounded a a pairs →
      shape.Matches pairs (residual a))
    (weight : ∀ pairs a,
      ((rebuild pairs (residual a)).sum, degreeOfAsymmetry (rebuild pairs (residual a))) =
        (pairSum pairs + shift a, pairAsymmetry pairs))
    (n k : Nat) :
    ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = shape).card =
      ∑ a ∈ Finset.range (n + 1),
        if 0 < a ∧ shift a ≤ n then PairChains.pairCoeff a a (n - shift a) k else 0 := by
  let selected := (dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = shape
  let endpoint (d : List (Nat × Nat) × List Nat) := d.2.head?.getD 0
  let fiber (a : Nat) := selected.filter fun d => endpoint d = a
  have residualWeight (pairs : List (Nat × Nat)) (a : Nat) :
      pairSum pairs + (residual a).sum = pairSum pairs + shift a ∧
        pairAsymmetry pairs + degreeOfAsymmetry (residual a) = pairAsymmetry pairs := by
    obtain ⟨hsum, hdegree⟩ := rebuild_weight pairs (residual a)
    exact ⟨hsum.symm.trans (congrArg Prod.fst (weight pairs a)),
      hdegree.symm.trans (congrArg Prod.snd (weight pairs a))⟩
  have selected_spec {d : List (Nat × Nat) × List Nat} (hd : d ∈ selected) :
      ∃ a, d.2 = residual a ∧ 0 < a ∧ PairChains.IsBounded a a d.1 ∧
        pairSum d.1 + shift a = n ∧ pairAsymmetry d.1 = k := by
    obtain ⟨hdata, hshape⟩ := Finset.mem_filter.mp hd
    obtain ⟨hadmissible, hsum, hdegree, hpairs, hresidual⟩ := mem_dataFiber.mp hdata
    have hpositive := (positive_rebuild_iff d.1 d.2).mpr ⟨hresidual, hpairs⟩
    obtain ⟨other, hmatch, _⟩ :=
      positive_admissibleReconstruction_iff_existsUnique_shape.mp ⟨hadmissible, hpositive⟩
    have htag : other = shape := hmatch.shape_eq.symm.trans hshape
    have hmatch' : shape.Matches d.1 d.2 := by
      rw [← htag]
      exact hmatch
    obtain ⟨a, hr, ha, hchain⟩ := classify hmatch'
    rw [hr, (residualWeight d.1 a).1] at hsum
    rw [hr, (residualWeight d.1 a).2] at hdegree
    exact ⟨a, hr, ha, hchain, hsum, hdegree⟩
  have fiber_spec {d : List (Nat × Nat) × List Nat} {a : Nat} (hd : d ∈ fiber a) :
      d.2 = residual a ∧ 0 < a ∧ PairChains.IsBounded a a d.1 ∧
        pairSum d.1 + shift a = n ∧ pairAsymmetry d.1 = k := by
    obtain ⟨hselected, hhead⟩ := Finset.mem_filter.mp hd
    obtain ⟨b, hr, hb, hchain, hsum, hdegree⟩ := selected_spec hselected
    change d.2.head?.getD 0 = a at hhead
    have hba : b = a := by simpa only [hr, head] using hhead
    subst b
    exact ⟨hr, hb, hchain, hsum, hdegree⟩
  have hmap : (selected : Set (List (Nat × Nat) × List Nat)).MapsTo
      endpoint (Finset.range (n + 1)) := by
    intro d hd
    obtain ⟨a, hr, _, _, hsum, _⟩ := selected_spec (Finset.mem_coe.mp hd)
    change d.2.head?.getD 0 ∈ Finset.range (n + 1)
    rw [hr, head, Finset.mem_range]
    have hale := le_shift a
    omega
  have card_fiber (a : Nat) : (fiber a).card =
      if 0 < a ∧ shift a ≤ n then PairChains.pairCoeff a a (n - shift a) k else 0 := by
    by_cases hguard : 0 < a ∧ shift a ≤ n
    · rw [if_pos hguard, PairChains.pairCoeff]
      symm
      refine Finset.card_nbij' (s := PairChains.pairFiber a a (n - shift a) k) (t := fiber a)
        (fun pairs => (pairs, residual a)) Prod.fst ?_ ?_ ?_ ?_
      · intro pairs hpairs
        obtain ⟨hsum, hchain, hdegree⟩ := PairChains.mem_pairFiber.mp (Finset.mem_coe.mp hpairs)
        have hmatch := mkMatch hguard.1 hchain
        obtain ⟨hadmissible, hpositive⟩ := hmatch.admissible_and_positive
        obtain ⟨hresidual, hpairPositive⟩ :=
          (positive_rebuild_iff pairs (residual a)).mp hpositive
        have hdata : (pairs, residual a) ∈ dataFiber n k := by
          apply mem_dataFiber.mpr
          refine ⟨hadmissible, ?_, ?_, hpairPositive, hresidual⟩
          · change pairSum pairs + (residual a).sum = n
            rw [(residualWeight pairs a).1, hsum]
            exact Nat.sub_add_cancel hguard.2
          · change pairAsymmetry pairs + degreeOfAsymmetry (residual a) = k
            exact (residualWeight pairs a).2.trans hdegree
        apply Finset.mem_coe.mpr
        have hselected : (pairs, residual a) ∈ selected :=
          Finset.mem_filter.mpr ⟨hdata, hmatch.shape_eq⟩
        exact Finset.mem_filter.mpr ⟨hselected, head a⟩
      · intro d hd
        obtain ⟨_, _, hchain, hsum, hdegree⟩ := fiber_spec (Finset.mem_coe.mp hd)
        exact Finset.mem_coe.mpr (PairChains.mem_pairFiber.mpr ⟨by omega, hchain, hdegree⟩)
      · intro pairs _
        rfl
      · intro d hd
        change (d.1, residual a) = d
        exact Prod.ext rfl (fiber_spec (Finset.mem_coe.mp hd)).1.symm
    · rw [if_neg hguard, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨_, ha, _, hsum, _⟩ := fiber_spec hd
      exact hguard ⟨ha, by omega⟩
  calc
    selected.card = ∑ a ∈ Finset.range (n + 1), (fiber a).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = _ := Finset.sum_congr rfl (fun a _ => card_fiber a)

theorem card_singleton_data (n k : Nat) :
    ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .singleton).card =
      ∑ a ∈ Finset.range (n + 1), if 0 < a then PairChains.pairCoeff a a (n - a) k else 0 := by
  have hclassify {pairs : List (Nat × Nat)} {middle : List Nat}
      (h : CoefficientShape.Matches .singleton pairs middle) :
      ∃ a, middle = [a] ∧ 0 < a ∧ PairChains.IsBounded a a pairs := by
    cases h with
    | singleton a pairs ha hchain => exact ⟨a, rfl, ha, hchain⟩
  rw [card_diagonal_data .singleton (fun a => [a]) (fun a => a)
    (fun _ => rfl) (fun _ => le_rfl) (fun {pairs middle} h => @hclassify pairs middle h)
    (fun {a pairs} ha hchain => CoefficientShape.Matches.singleton a pairs ha hchain)
    rebuild_singleton_coefficientWeight n k]
  apply Finset.sum_congr rfl
  intro a ha
  have hale : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  simp only [hale, and_true]

theorem card_equal_data (n k : Nat) :
    ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .equal).card =
      ∑ a ∈ Finset.range (n + 1),
        if 0 < a ∧ a + a ≤ n then PairChains.pairCoeff a a (n - (a + a)) k else 0 := by
  refine card_diagonal_data .equal (fun a => surround a a []) (fun a => a + a)
    (fun _ => rfl) (fun a => by omega) ?_ ?_ rebuild_equal_coefficientWeight n k
  · intro pairs middle h
    cases h with
    | equal a pairs ha hchain => exact ⟨a, rfl, ha, hchain⟩
  · intro a pairs ha hchain
    exact CoefficientShape.Matches.equal a pairs ha hchain

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

open PairChains BoundedMonotone
open scoped BigOperators

private def increasingDataKey (d : List (Nat × Nat) × List Nat) :
    (Nat × Nat) × (Nat × Nat) :=
  ((d.2.head?.getD 0, d.2.getLast?.getD 0), (pairSum d.1, pairAsymmetry d.1))

private theorem increasingDataKey_surround (pairs : List (Nat × Nat))
    (a b : Nat) (middle : List Nat) :
    increasingDataKey (pairs, surround a b middle) =
      ((a, b), (pairSum pairs, pairAsymmetry pairs)) := by
  have hlast : (surround a b middle).getLast? = some b :=
    List.getLast?_eq_some_iff.mpr ⟨a :: middle, rfl⟩
  change ((a, (surround a b middle).getLast?.getD 0), (pairSum pairs, pairAsymmetry pairs)) = _
  rw [hlast]
  rfl

private theorem increasing_data_weights {a b : Nat} (hab : a < b)
    (pairs : List (Nat × Nat)) (middle : List Nat) (n k : Nat) :
    (pairSum pairs + (surround a b middle).sum = n ∧
      pairAsymmetry pairs + degreeOfAsymmetry (surround a b middle) = k) ↔
    (pairSum pairs + (a + b + middle.sum) = n ∧
      pairAsymmetry pairs + (1 + degreeOfAsymmetry middle) = k) := by
  obtain ⟨hsum, hdegree⟩ := rebuild_weight pairs (surround a b middle)
  have hweight := rebuild_increasing_coefficientWeight pairs a b middle hab
  have hs : pairSum pairs + (surround a b middle).sum =
      pairSum pairs + (a + b + middle.sum) :=
    hsum.symm.trans (congrArg Prod.fst hweight)
  have hk : pairAsymmetry pairs + degreeOfAsymmetry (surround a b middle) =
      pairAsymmetry pairs + (1 + degreeOfAsymmetry middle) :=
    hdegree.symm.trans (congrArg Prod.snd hweight)
  rw [hs, hk]

private theorem increasing_data_parameters {n k : Nat}
    {pairs : List (Nat × Nat)} {residual : List Nat}
    (hd : (pairs, residual) ∈ dataFiber n k)
    (hshape : CoefficientShape.ofResidual residual = .increasing) :
    ∃ a b middle, residual = surround a b middle ∧ 0 < a ∧ a < b ∧
      PairChains.IsBounded a b pairs ∧ middle ∈ BoundedMonotone.M a (b - 1) ∧
      pairSum pairs + (a + b + middle.sum) = n ∧
      pairAsymmetry pairs + (1 + degreeOfAsymmetry middle) = k := by
  obtain ⟨hadmissible, hsum, hdegree, hpairs, hresidual⟩ := mem_dataFiber.mp hd
  obtain ⟨shape, hmatch, _⟩ := positive_admissibleReconstruction_iff_existsUnique_shape.mp
    ⟨hadmissible, (positive_rebuild_iff pairs residual).mpr ⟨hresidual, hpairs⟩⟩
  have htag : shape = .increasing := hmatch.shape_eq.symm.trans hshape
  subst shape
  cases hmatch with
  | increasing a b middle pairs ha hab chain bounded =>
      exact ⟨a, b, middle, rfl, ha, hab, chain, bounded,
        (increasing_data_weights hab pairs middle n k).mp ⟨hsum, hdegree⟩⟩

private noncomputable def increasingDataBin (n k : Nat) (key : (Nat × Nat) × (Nat × Nat)) :
    Finset (List (Nat × Nat) × List Nat) :=
  ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .increasing).filter
    fun d => increasingDataKey d = key

private theorem increasing_bin_parameters {n k a b p q : Nat}
    {pairs : List (Nat × Nat)} {residual : List Nat}
    (hd : (pairs, residual) ∈ increasingDataBin n k ((a, b), (p, q))) :
    ∃ middle, residual = surround a b middle ∧ 0 < a ∧ a < b ∧
      PairChains.IsBounded a b pairs ∧ middle ∈ BoundedMonotone.M a (b - 1) ∧
      pairSum pairs = p ∧ pairAsymmetry pairs = q ∧
      p + (a + b + middle.sum) = n ∧ q + (1 + degreeOfAsymmetry middle) = k := by
  unfold increasingDataBin at hd
  obtain ⟨hd', hkey⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdata, hshape⟩ := Finset.mem_filter.mp hd'
  obtain ⟨left, right, middle, rfl, ha, hab, chain, bounded, hsum, hdegree⟩ :=
    increasing_data_parameters hdata hshape
  rw [increasingDataKey_surround] at hkey
  have hleft : left = a := congrArg (fun key : (Nat × Nat) × (Nat × Nat) => key.1.1) hkey
  have hright : right = b := congrArg (fun key : (Nat × Nat) × (Nat × Nat) => key.1.2) hkey
  have hp : pairSum pairs = p := congrArg (fun key : (Nat × Nat) × (Nat × Nat) => key.2.1) hkey
  have hq : pairAsymmetry pairs = q := congrArg (fun key : (Nat × Nat) × (Nat × Nat) => key.2.2) hkey
  subst left
  subst right
  exact ⟨middle, rfl, ha, hab, chain, bounded, hp, hq,
    by simpa only [hp] using hsum, by simpa only [hq] using hdegree⟩

/-- Fixing both endpoints and the pair weights leaves independent pair and middle fibers. -/
private theorem card_increasing_bin (n k a b p q : Nat) :
    (increasingDataBin n k ((a, b), (p, q))).card =
      if 0 < a ∧ a < b ∧ a + b + p ≤ n ∧ 1 + q ≤ k then
        pairCoeff a b p q * BoundedMonotone.m a (b - 1) (n - (a + b + p)) (k - (1 + q))
      else 0 := by
  by_cases hguard : 0 < a ∧ a < b ∧ a + b + p ≤ n ∧ 1 + q ≤ k
  · rw [if_pos hguard, pairCoeff, BoundedMonotone.m, ← Finset.card_product]
    obtain ⟨ha, hab, hn, hk⟩ := hguard
    symm
    refine Finset.card_nbij' (fun d => (d.1, surround a b d.2))
      (fun d => (d.1, d.2.tail.dropLast)) ?_ ?_ ?_ ?_
    · rintro ⟨pairs, middle⟩ hd
      have ⟨hpair, hmiddle⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hd)
      obtain ⟨hp, chain, hq⟩ := mem_pairFiber.mp hpair
      obtain ⟨bounded, hsum, hdegree⟩ := mem_middleFiber.mp hmiddle
      change pairSum pairs = p at hp
      change pairAsymmetry pairs = q at hq
      change middle.sum = n - (a + b + p) at hsum
      change degreeOfAsymmetry middle = k - (1 + q) at hdegree
      have hmatch := CoefficientShape.Matches.increasing a b middle pairs ha hab chain bounded
      obtain ⟨hadmissible, hpositive⟩ := hmatch.admissible_and_positive
      obtain ⟨hresidual, hpairs⟩ := (positive_rebuild_iff pairs (surround a b middle)).mp hpositive
      have hweights : pairSum pairs + (a + b + middle.sum) = n ∧
          pairAsymmetry pairs + (1 + degreeOfAsymmetry middle) = k := by
        rw [hp, hq, hsum, hdegree]
        exact ⟨by omega, by omega⟩
      obtain ⟨hsum', hdegree'⟩ := (increasing_data_weights hab pairs middle n k).mpr hweights
      apply Finset.mem_coe.mpr
      unfold increasingDataBin
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨mem_dataFiber.mpr ?_, hmatch.shape_eq⟩, ?_⟩
      · exact ⟨hadmissible, hsum', hdegree', hpairs, hresidual⟩
      · rw [increasingDataKey_surround, hp, hq]
    · rintro ⟨pairs, residual⟩ hd
      obtain ⟨middle, rfl, _, _, chain, bounded, hp, hq, hsum, hdegree⟩ :=
        increasing_bin_parameters (Finset.mem_coe.mp hd)
      apply Finset.mem_coe.mpr
      apply Finset.mem_product.mpr
      refine ⟨mem_pairFiber.mpr ⟨hp, chain, hq⟩, mem_middleFiber.mpr ?_⟩
      change (middle ++ [b]).dropLast ∈ BoundedMonotone.M a (b - 1) ∧
        (middle ++ [b]).dropLast.sum = n - (a + b + p) ∧
        degreeOfAsymmetry (middle ++ [b]).dropLast = k - (1 + q)
      rw [List.dropLast_concat]
      exact ⟨bounded, by omega, by omega⟩
    · rintro ⟨pairs, middle⟩ _
      change (pairs, (middle ++ [b]).dropLast) = (pairs, middle)
      rw [List.dropLast_concat]
    · rintro ⟨pairs, residual⟩ hd
      obtain ⟨middle, rfl, _⟩ := increasing_bin_parameters (Finset.mem_coe.mp hd)
      change (pairs, surround a b (middle ++ [b]).dropLast) = (pairs, surround a b middle)
      rw [List.dropLast_concat]
  · rw [if_neg hguard, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨pairs, residual⟩ hd
    obtain ⟨middle, _, ha, hab, _, _, _, _, hsum, hdegree⟩ := increasing_bin_parameters hd
    exact hguard ⟨ha, hab, by omega, by omega⟩

private def increasingKeyRange (n k : Nat) :
    Finset ((Nat × Nat) × (Nat × Nat)) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ
    (Finset.range (n + 1) ×ˢ Finset.range (k + 1))

private theorem increasingDataKey_mapsTo (n k : Nat) :
    (((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .increasing) :
      Set (List (Nat × Nat) × List Nat)).MapsTo increasingDataKey (increasingKeyRange n k) := by
  rintro ⟨pairs, residual⟩ hd
  have ⟨hdata, hshape⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
  obtain ⟨a, b, middle, hresidual, _, _, _, _, hsum, hdegree⟩ :=
    increasing_data_parameters hdata hshape
  subst residual
  rw [increasingDataKey_surround]
  apply Finset.mem_coe.mpr
  simp only [increasingKeyRange, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- The increasing branch coefficient as a finite sum over endpoint and pair weights. -/
noncomputable def increasingCoeff (n k : Nat) : Nat :=
  ∑ key ∈ increasingKeyRange n k,
    if 0 < key.1.1 ∧ key.1.1 < key.1.2 ∧
        key.1.1 + key.1.2 + key.2.1 ≤ n ∧ 1 + key.2.2 ≤ k then
      pairCoeff key.1.1 key.1.2 key.2.1 key.2.2 *
        BoundedMonotone.m key.1.1 (key.1.2 - 1)
          (n - (key.1.1 + key.1.2 + key.2.1)) (k - (1 + key.2.2))
    else 0

theorem card_increasing_data (n k : Nat) :
    ((dataFiber n k).filter fun d => CoefficientShape.ofResidual d.2 = .increasing).card =
      increasingCoeff n k := by
  rw [increasingCoeff]
  rw [Finset.card_eq_sum_card_fiberwise (increasingDataKey_mapsTo n k)]
  apply Finset.sum_congr rfl
  intro key hkey
  rcases key with ⟨⟨a, b⟩, ⟨p, q⟩⟩
  simpa only [increasingDataBin] using card_increasing_bin n k a b p q

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

open scoped BigOperators

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

/-- The coefficientwise form of the unimodal-composition decomposition. -/
theorem card_unimodalFiber_formula (n k : Nat) :
    (unimodalFiber n k).card =
      (∑ a ∈ Finset.range (n + 1),
        if 0 < a then PairChains.pairCoeff a a (n - a) k else 0) +
      (∑ a ∈ Finset.range (n + 1),
        if 0 < a ∧ a + a ≤ n then
          PairChains.pairCoeff a a (n - (a + a)) k else 0) +
      2 * increasingCoeff n k := by
  rw [card_unimodalFiber_eq_card_dataFiber, card_shape_partition,
    card_singleton_data, card_equal_data, card_decreasing_data,
    card_increasing_data]
  omega

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch
