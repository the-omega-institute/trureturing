/- GID: D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: Supported bijections correspond to vectors in a binary incidence kernel. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Supported bijections and binary incidence

Each row label has a reference column and an optional second column. A switch
at a missing endpoint temporarily leaves the row unassigned. In the kernel,
each column has odd occupancy. Counting the assigned rows forces every column
to have occupancy one and every row to be assigned.
-/

namespace ByunMatchingKernel

open scoped BigOperators

variable {E X : Type*}
variable (ref : E ≃ X) (other : E → Option X)

/-- Bijections that use one of the available endpoints at each row label. -/
abbrev SupportedBijection : Type _ :=
  {f : E ≃ X // ∀ e, f e = ref e ∨ other e = some (f e)}

variable [DecidableEq X]

/-- Zero keeps the reference endpoint and one selects the optional endpoint. -/
private def switchVector (f : E ≃ X) (e : E) : ZMod 2 :=
  if f e = ref e then 0 else 1

/-- The partial assignment obtained by applying the switch vector to the reference. -/
private def selectedEndpoint (w : E → ZMod 2) (e : E) : Option X :=
  if w e = 0 then some (ref e) else other e

private theorem eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  have hlt : z.val < 2 := z.val_lt
  have hne : z.val ≠ 0 := by
    intro h
    apply hz
    simpa [h] using (ZMod.natCast_zmod_val z).symm
  have hone : z.val = 1 := by omega
  simpa [hone] using (ZMod.natCast_zmod_val z).symm

private theorem selectedEndpoint_switchVector (f : SupportedBijection ref other) (e : E) :
    selectedEndpoint ref other (switchVector ref f.val) e = some (f.val e) := by
  by_cases he : f.val e = ref e
  · simp [selectedEndpoint, switchVector, he]
  · simpa [selectedEndpoint, switchVector, he] using (f.property e).resolve_left he

private theorem switchVector_of_selectedEndpoint
    (hOther : ∀ e, other e ≠ some (ref e)) {w : E → ZMod 2} {f : E ≃ X}
    (hf : ∀ e, selectedEndpoint ref other w e = some (f e)) : switchVector ref f = w := by
  funext e
  by_cases hw : w e = 0
  · have h := hf e
    rw [selectedEndpoint, ite_eq_left hw] at h
    simp [switchVector, (Option.some.inj h).symm, hw]
  · have he : f e ≠ ref e := by
      intro h
      exact hOther e (by simpa [selectedEndpoint, hw, h] using hf e)
    rw [switchVector, ite_eq_right he]
    exact (eq_one_of_ne_zero hw).symm

variable [Fintype E]

/-- The binary incidence map sums the coordinates of the labels incident with a column. -/
def incidence : (E → ZMod 2) →ₗ[ZMod 2] (X → ZMod 2) where
  toFun w x := ∑ e, if ref e = x ∨ other e = some x then w e else 0
  map_add' w z := by
    funext x
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split <;> simp
  map_smul' c w := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split <;> simp

private def countAt (chosen : E → Option X) (x : X) : ℕ :=
  (Finset.univ.filter fun e => chosen e = some x).card

private theorem countAt_equiv (f : E ≃ X) (x : X) :
    countAt (fun e => some (f e)) x = 1 := by
  unfold countAt
  apply (Fintype.existsUnique_iff_card_one (fun e => some (f e) = some x)).mp
  refine ⟨f.symm x, congrArg some (f.apply_symm_apply x), ?_⟩
  intro e he
  exact f.injective ((Option.some.inj he).trans (f.apply_symm_apply x).symm)

/-- Modulo two, an incident switch toggles the contribution of that row to a column. -/
private theorem countAt_selectedEndpoint (hOther : ∀ e, other e ≠ some (ref e))
    (w : E → ZMod 2) (x : X) :
    (countAt (selectedEndpoint ref other w) x : ZMod 2) =
      (countAt (fun e => some (ref e)) x : ZMod 2) + incidence ref other w x := by
  change _ = _ + ∑ e, if ref e = x ∨ other e = some x then w e else 0
  simp only [countAt, Finset.natCast_card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hw : w e = 0
  · simp [selectedEndpoint, hw]
  have hone := eq_one_of_ne_zero hw
  rw [selectedEndpoint, ite_eq_right hw, hone]
  by_cases hr : ref e = x
  · have ho : other e ≠ some x := by simpa only [hr] using hOther e
    simp [hr, ho, CharTwo.add_self_eq_zero]
  · by_cases ho : other e = some x <;> simp [hr, ho]

private theorem switchVector_mem_ker (hOther : ∀ e, other e ≠ some (ref e))
    (f : SupportedBijection ref other) : switchVector ref f.val ∈ LinearMap.ker (incidence ref other) := by
  rw [LinearMap.mem_ker]
  funext x
  have hChosen : selectedEndpoint ref other (switchVector ref f.val) = fun e => some (f.val e) :=
    funext (selectedEndpoint_switchVector ref other f)
  have hCount := countAt_selectedEndpoint ref other hOther (switchVector ref f.val) x
  simp only [hChosen, countAt_equiv, Nat.cast_one] at hCount
  change incidence ref other (switchVector ref f.val) x = 0
  exact add_left_cancel (hCount.symm.trans (add_zero (1 : ZMod 2)).symm)

variable [Fintype X]

/-- Odd occupancy and equal cardinalities force a partial assignment to be a bijection. -/
private theorem exists_equiv_of_odd_count (hCard : Fintype.card E = Fintype.card X)
    (chosen : E → Option X)
    (hOdd : ∀ x, Odd (countAt chosen x)) : ∃ f : E ≃ X, ∀ e, chosen e = some (f e) := by
  let columns : Finset (Option X) := (Finset.univ : Finset X).map Function.Embedding.some
  let used : Finset E := Finset.univ.filter fun e => chosen e ∈ columns
  have hSum : (∑ x : X, countAt chosen x) = used.card := by
    calc
      _ = ∑ x ∈ columns, (Finset.univ.filter fun e => chosen e = x).card := by
        simp only [columns, Finset.sum_map, Function.Embedding.some_apply, countAt]
      _ = _ := Finset.sum_card_fiberwise_eq_card_filter Finset.univ columns chosen
  have hLower (x : X) : 1 ≤ countAt chosen x := by
    obtain ⟨k, hk⟩ := hOdd x
    omega
  have hUpper : (∑ x : X, countAt chosen x) ≤ Fintype.card X := calc
    _ = used.card := hSum
    _ ≤ Fintype.card E := Finset.card_le_univ used
    _ = Fintype.card X := hCard
  have hOne (x : X) : countAt chosen x = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hLower x) (Ne.symm hne)
    have hStrict : (∑ _ : X, (1 : ℕ)) < ∑ y : X, countAt chosen y :=
      Finset.sum_lt_sum (fun y _ => hLower y) ⟨x, Finset.mem_univ x, hlt⟩
    exact (not_lt_of_ge hUpper) (by simpa using hStrict)
  have hUsed : used = Finset.univ := used.eq_univ_of_card (calc
    _ = ∑ x : X, countAt chosen x := hSum.symm
    _ = Fintype.card X := by simp [hOne]
    _ = Fintype.card E := hCard.symm)
  have hExists (e : E) : ∃ x, chosen e = some x := by
    have he : e ∈ used := by simpa only [hUsed] using Finset.mem_univ e
    have hMem : chosen e ∈ columns := (Finset.mem_filter.mp he).2
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hMem
    exact ⟨x, hx.symm⟩
  let f (e : E) : X := Classical.choose (hExists e)
  have hf (e : E) : chosen e = some (f e) := Classical.choose_spec (hExists e)
  have hUnique (x : X) : ∃! e, chosen e = some x :=
    (Fintype.existsUnique_iff_card_one (fun e => chosen e = some x)).mpr (hOne x)
  have hBijective : Function.Bijective f := by
    constructor
    · intro e₁ e₂ h
      obtain ⟨e, _, he⟩ := hUnique (f e₂)
      exact (he e₁ ((hf e₁).trans (congrArg some h))).trans (he e₂ (hf e₂)).symm
    · intro x
      obtain ⟨e, he, _⟩ := hUnique x
      exact ⟨e, Option.some.inj ((hf e).symm.trans he)⟩
  exact ⟨Equiv.ofBijective f hBijective, hf⟩

private theorem exists_matching_of_ker (hOther : ∀ e, other e ≠ some (ref e))
    (w : ↥(LinearMap.ker (incidence ref other))) :
    ∃ f : SupportedBijection ref other, ∀ e, selectedEndpoint ref other w.val e = some (f.val e) := by
  have hOdd (x : X) : Odd (countAt (selectedEndpoint ref other w.val) x) := by
    have hZero : incidence ref other w.val x = 0 :=
      congrFun (LinearMap.mem_ker.mp w.property) x
    apply ZMod.natCast_eq_one_iff_odd.mp
    simp only [countAt_selectedEndpoint ref other hOther, countAt_equiv, Nat.cast_one,
      hZero, add_zero]
  obtain ⟨f, hf⟩ :=
    exists_equiv_of_odd_count (Fintype.card_congr ref) (selectedEndpoint ref other w.val) hOdd
  refine ⟨⟨f, ?_⟩, hf⟩
  intro e
  have h := hf e
  by_cases hw : w.val e = 0
  · rw [selectedEndpoint, ite_eq_left hw] at h
    exact Or.inl (Option.some.inj h).symm
  · rw [selectedEndpoint, ite_eq_right hw] at h
    exact Or.inr h

/-- The keep/switch vector identifies supported bijections with the binary incidence kernel. -/
noncomputable def supportedBijectionEquivKer (hOther : ∀ e, other e ≠ some (ref e)) :
    SupportedBijection ref other ≃ ↥(LinearMap.ker (incidence ref other)) := by
  let encode (f : SupportedBijection ref other) : ↥(LinearMap.ker (incidence ref other)) :=
    ⟨switchVector ref f.val, switchVector_mem_ker ref other hOther f⟩
  let recover (w : ↥(LinearMap.ker (incidence ref other))) :=
    Classical.choose (exists_matching_of_ker ref other hOther w)
  have hRecover (w : ↥(LinearMap.ker (incidence ref other))) (e : E) :
      selectedEndpoint ref other w.val e = some ((recover w).val e) :=
    Classical.choose_spec (exists_matching_of_ker ref other hOther w) e
  refine { toFun := encode, invFun := recover, left_inv := ?_, right_inv := ?_ }
  · intro f
    apply Subtype.ext
    exact Equiv.ext fun e => Option.some.inj
      ((hRecover (encode f) e).symm.trans (selectedEndpoint_switchVector ref other f e))
  · intro w
    exact Subtype.ext (switchVector_of_selectedEndpoint ref other hOther (hRecover w))

end ByunMatchingKernel

namespace ByunPrimalMatchingExistence

open scoped Matrix

/-- A binary square matrix with no zero rows and right kernel consisting of
the constant vectors has a supported row-to-column bijection. -/
theorem exists_supported_equiv {ι : Type*} [Fintype ι] [Nonempty ι]
    (A : Matrix ι ι (ZMod 2))
    (hrow : ∀ i, ∃ j, A i j ≠ 0)
    (hones : A *ᵥ (1 : ι → ZMod 2) = 0)
    (hconstant : ∀ x : ι → ZMod 2, A *ᵥ x = 0 → ∀ i j, x i = x j) :
    ∃ σ : ι ≃ ι, ∀ i, A i (σ i) ≠ 0 := by
  classical
  have hone : (1 : ι → ZMod 2) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro h
    have hi : (1 : ZMod 2) = 0 := congrFun h i
    exact one_ne_zero hi
  have hAdet : A.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨1, hone, hones⟩
  obtain ⟨y, hy, hyA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hAdet
  obtain ⟨e, hye⟩ : ∃ e, y e ≠ 0 := Function.ne_iff.mp hy
  obtain ⟨j, hej⟩ := hrow e

  let M := A - Matrix.single e j (A e j)
  have hsupport (r c : ι) (h : A r c = 0) : M r c = 0 := by
    change A r c - Matrix.single e j (A e j) r c = 0
    by_cases hrc : e = r ∧ j = c
    · obtain ⟨rfl, rfl⟩ := hrc
      simp only [Matrix.single_apply_same, sub_self]
    · simp only [Matrix.single_apply, ite_eq_right hrc, sub_zero, h]

  have hMdet : M.det ≠ 0 := by
    intro hdet
    obtain ⟨x, hxne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    change (A - Matrix.single e j (A e j)) *ᵥ x = 0 at hx
    rw [Matrix.sub_mulVec] at hx
    have hAx : A *ᵥ x = Pi.single e (A e j * x j) :=
      (sub_eq_zero.mp hx).trans (Matrix.single_mulVec e j (A e j) x)
    have hpair : y e * (A e j * x j) = 0 := calc
      y e * (A e j * x j) = y ⬝ᵥ (A *ᵥ x) := by rw [hAx, dotProduct_single]
      _ = 0 := by rw [Matrix.dotProduct_mulVec, hyA, zero_dotProduct]
    have hxj : x j = 0 :=
      (mul_eq_zero_iff_left hej).mp ((mul_eq_zero_iff_left hye).mp hpair)
    have hAx0 : A *ᵥ x = 0 := by
      simpa only [hxj, mul_zero, Pi.single_zero] using hAx
    exact hxne (funext fun i => (hconstant x hAx0 i j).trans hxj)

  rw [Matrix.det_apply] at hMdet
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hMdet
  refine ⟨σ.symm, ?_⟩
  intro i hi
  apply hσ
  rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)), smul_zero]
  simpa only [σ.apply_symm_apply] using hsupport i (σ.symm i) hi

end ByunPrimalMatchingExistence
