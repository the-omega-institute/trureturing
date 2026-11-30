/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockUpper
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockUpper
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: The cyclic stacked relative cone has a depth-two cover in the balanced range. -/

import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockFence
import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedFold
import D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedLower
import D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization

/-! The small-face fold, nested anchor carriers and intrinsic complement
fence give the two regions of the required categorical cover. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockUpper

open CyclicStackedWindows CyclicStackedBlockProfile CyclicStackedBlockComplexes
open CyclicStackedBlockFence
open RelativeConeNestedCarriers (NestedFaceCarriers embedded_subcone_categorical)
open RelativeConeSubcomplexGluing (OldComplement complementInclusion two_cover_of_subcomplex_complement)
open RelativeConeDominatedBase (ConeCoverAt)
open BarycentricGraphDistance (Face)
open Relation (EqvGen)
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (cone)
open RelativeDerivedContiguity (relativeDerived OutsideFace)

variable {D n : ℕ} [NeZero n]

private theorem anchor_mod_index (P : Profile D n) (j : ℕ) :
    label n (P.a j) = label n (P.a (j % P.k)) := by
  have h := P.anchor_period_mul (j % P.k) (j / P.k)
  rw [Nat.mod_add_div] at h
  apply Fin.ext
  simp only [label_val, h, Nat.add_mul_mod_self_left]

private theorem block_anchor_label (P : Profile D n) (j : ℕ) :
    P.block (label n (P.a j)).val = j % P.k := by
  rw [anchor_mod_index P j, label_val]
  have hk : 0 < P.k := by have := P.six; omega
  have hlt := P.widths.strict (Nat.mod_lt j hk)
  have hp := P.period 0
  rw [Nat.zero_add, P.zero, Nat.zero_add] at hp
  rw [Nat.mod_eq_of_lt (hlt.trans_eq hp), P.block_anchor]

/-- Even anchors use a singleton carrier, odd anchors the adjacent triple. -/
def anchorCarrier (P : Profile D n) (v : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  if P.block v.val % 2 = 0 then {v} else
    {label n (P.a (P.block v.val - 1)), v, label n (P.a (P.block v.val + 1))}

private theorem carrier_chart (P : Profile D n) (j : ℕ) :
    anchorCarrier P (label n (P.a j)) =
      if j % 2 = 0 then {label n (P.a j)} else
        {label n (P.a (j-1)), label n (P.a j), label n (P.a (j+1))} := by
  unfold anchorCarrier
  rw [block_anchor_label P, Nat.mod_mod_of_dvd j P.even.two_dvd]
  split
  · rfl
  · rename_i hodd
    have hbmod : j % P.k % 2 = j % 2 := Nat.mod_mod_of_dvd j P.even.two_dvd
    have hb : 1 ≤ j % P.k := by omega
    have hj := Nat.mod_add_div j P.k
    have hprev : j - 1 = j % P.k - 1 + P.k * (j / P.k) := by omega
    have hnext : j + 1 = j % P.k + 1 + P.k * (j / P.k) := by omega
    have ha : label n (P.a (j - 1)) = label n (P.a (j % P.k - 1)) := by
      rw [hprev, P.anchor_period_mul]
      apply Fin.ext
      simp only [label_val, Nat.add_mul_mod_self_left]
    have hc : label n (P.a (j + 1)) = label n (P.a (j % P.k + 1)) := by
      rw [hnext, P.anchor_period_mul]
      apply Fin.ext
      simp only [label_val, Nat.add_mul_mod_self_left]
    rw [ha, hc]

private theorem carrier_self (P : Profile D n) (v : Fin (n + 1)) :
    v ∈ anchorCarrier P v := by
  unfold anchorCarrier
  split <;> simp

private theorem carrier_face (P : Profile D n) (hD : 5 ≤ D) (hn : D < n) (j : ℕ) :
    anchorCarrier P (label n (P.a j)) ∈ cyclicStacked D n := by
  rw [carrier_chart P]
  split
  · apply face_of_small_window (i := Fin.ofNat n (P.a j)) (by omega) hn (by simp) (by simp; omega)
    intro v hv
    simp only [Finset.mem_singleton] at hv
    subst v
    exact label_mem_window (p := P.a j) (Finset.mem_Icc.mpr (by omega)) hn
  · rename_i hj
    have hj' : 1 ≤ j := by omega
    have hw : P.a (j + 1) ≤ P.a (j - 1) + D := by
      have hp := P.widths.pairWidth (j - 1)
      rwa [show j - 1 + 2 = j + 1 by omega] at hp
    have hle := P.widths.strict.monotone (show j - 1 ≤ j by omega)
    have hle' := P.widths.strict.monotone (show j ≤ j + 1 by omega)
    apply face_of_small_window (i := Fin.ofNat n (P.a (j-1))) (by omega) hn (by simp)
    · have h1 := Finset.card_insert_le (label n (P.a (j-1)))
        ({label n (P.a j), label n (P.a (j+1))} : Finset _)
      have h2 := Finset.card_insert_le (label n (P.a j)) ({label n (P.a (j+1))} : Finset _)
      simp only [Finset.card_singleton] at h2
      omega
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;>
        exact label_mem_window (p := P.a (j-1)) (Finset.mem_Icc.mpr (by omega)) hn

private theorem carriers_on_edge (P : Profile D n) (j : ℕ) :
    anchorCarrier P (label n (P.a j)) ⊆ anchorCarrier P (label n (P.a (j+1))) ∨
      anchorCarrier P (label n (P.a (j+1))) ⊆ anchorCarrier P (label n (P.a j)) := by
  rw [carrier_chart P, carrier_chart P]
  by_cases h : j % 2 = 0
  · have hnext : (j + 1) % 2 ≠ 0 := by omega
    rw [if_pos h, if_neg hnext, show j + 1 - 1 = j by omega]
    exact Or.inl (by simp)
  · have hnext : (j + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos hnext]
    exact Or.inr (by simp)

private theorem edge_carriers_nested (P : Profile D n) {j : ℕ} {x y : Fin (n + 1)}
    (hx : x ∈ anchorEdge P j) (hy : y ∈ anchorEdge P j) :
    anchorCarrier P x ⊆ anchorCarrier P y ∨ anchorCarrier P y ⊆ anchorCarrier P x := by
  simp only [anchorEdge, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl Finset.Subset.rfl
  · exact carriers_on_edge P j
  · exact (carriers_on_edge P j).symm
  · exact Or.inl Finset.Subset.rfl

/-- Nested carriers over the actual cyclic anchor graph. -/
def carriers (P : Profile D n) (hD : 5 ≤ D) (hn : D < n) :
    NestedFaceCarriers (anchorCycle P) (cyclicStacked D n) where
  carrier := anchorCarrier P
  face := by
    intro x hx
    obtain ⟨_, j, hj⟩ := hx
    have h := hj (Finset.mem_singleton_self x)
    simp only [anchorEdge, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact carrier_face P hD hn j
    · exact carrier_face P hD hn (j+1)
  nested := by
    intro s hs x hx y hy
    obtain ⟨_, j, hj⟩ := hs
    exact edge_carriers_nested P (hj hx) (hj hy)

noncomputable section

private def startRow (P : Profile D n) (hD : 5 ≤ D) (hn : 2 * D < n) :
    OldComplement (smallComplex P) (cyclicStacked D n) →o Face (cyclicStacked D n) where
  toFun s := ⟨row P (firstVertex P hn) s.val.val,
    ((cyclicStacked D n).isRelLowerSet_faces (rows_land P hD hn s.val.property s.property).1).2
      Finset.subset_union_left (row_nonempty P hD _ s.val.property s.property)⟩
  monotone' := fun _ _ h => row_mono P _ h

private def middleRow (P : Profile D n) (hD : 5 ≤ D) (hn : 2 * D < n) :
    OldComplement (smallComplex P) (cyclicStacked D n) →o Face (cyclicStacked D n) where
  toFun s := ⟨_, (rows_land P hD hn s.val.property s.property).1⟩
  monotone' := by
    intro s t h
    change row P (firstVertex P hn) s.val.val ∪ row P (lastVertex P hn) s.val.val ⊆
      row P (firstVertex P hn) t.val.val ∪ row P (lastVertex P hn) t.val.val
    exact Finset.union_subset_union (row_mono P _ h) (row_mono P _ h)

private def endRow (P : Profile D n) (hD : 5 ≤ D) (hn : 2 * D < n) (hn' : D < n) :
    OldComplement (smallComplex P) (cyclicStacked D n) →o Face (cyclicStacked D n) where
  toFun s := ⟨_, anchorCycle_le P hD hn' (rows_land P hD hn s.val.property s.property).2⟩
  monotone' := fun _ _ h => row_mono P _ h

private theorem fence (P : Profile D n) (hD : 5 ≤ D) (hn : 2 * D < n) (hn' : D < n) :
    EqvGen (· ≤ ·) (complementInclusion (smallComplex P) (cyclicStacked D n))
      (endRow P hD hn hn') := by
  have ha : startRow P hD hn ≤ complementInclusion (smallComplex P) (cyclicStacked D n) :=
    fun s => by
      change row P (firstVertex P hn) s.val.val ⊆ s.val.val
      exact firstRow_subset P hn s.val.val
  have hb : startRow P hD hn ≤ middleRow P hD hn := fun s => by
    change row P (firstVertex P hn) s.val.val ⊆
      row P (firstVertex P hn) s.val.val ∪ row P (lastVertex P hn) s.val.val
    exact Finset.subset_union_left
  have hc : endRow P hD hn hn' ≤ middleRow P hD hn := fun s => by
    change row P (lastVertex P hn) s.val.val ⊆
      row P (firstVertex P hn) s.val.val ∪ row P (lastVertex P hn) s.val.val
    exact Finset.subset_union_right
  exact .trans _ _ _ (.symm _ _ (.rel _ _ ha))
    (.trans _ _ _ (.rel _ _ hb) (.symm _ _ (.rel _ _ hc)))

-- The dependent classical equality instance in the relative cone must
-- agree with the one used by the gluing and nested-carrier theorems.
/-- Exact depth-two upper bound for any admissible cyclic block profile. -/
theorem profile_two_cover (P : Profile D n) (hD : 5 ≤ D) (hn : 2 * D < n) :
    ConeCoverAt (Fin.last n) (cyclicStacked D n) 2 2 := by
  have hn' : D < n := by omega
  let η := carriers P hD hn'
  have fresh : D5.S3.Geometry.FiniteRelativeSimplicialCollapse.Fresh
      (Fin.last n) (cyclicStacked D n) := fun _ hs => apex_fresh hs
  have select : ∀ v, ({v} : Finset (Fin (n + 1))) ∈ anchorCycle P → v ∈ η.carrier v :=
    fun v _ => carrier_self P v
  have lands (s : Finset (Fin (n + 1))) (hs : s ∈ smallComplex P) :
      @Finset.image _ _ (Classical.decEq (Fin (n + 1))) (fold P) s ∈ anchorCycle P := by
    let imageWith (d : DecidableEq (Fin (n+1))) := @Finset.image _ _ d (fold P) s
    have he : imageWith (Classical.decEq _) = imageWith (inferInstance : DecidableEq _) :=
      congrArg imageWith (Subsingleton.elim _ _)
    change imageWith (Classical.decEq _) ∈ anchorCycle P
    rw [he]
    exact (fold_small P hn' hs).1
  have catG := CyclicStackedFold.categorical_folded_subcone (by omega : 2 ≤ D) hn'
    (smallComplex_le P) (fold P) (fun s hs => hs.2.1)
    (fun s hs => (fold_small P hn' hs).2) lands η select
  have catC := embedded_subcone_categorical fresh (anchorCycle_le P hD hn') id .refl η select
  exact two_cover_of_subcomplex_complement fresh catG catC (endRow P hD hn hn')
    (fence P hD hn hn') (fun s => (rows_land P hD hn s.val.property s.property).2)

/-- All balanced-width periods in the nonexceptional range admit the
depth-two cover of the original relative cone. -/
theorem balanced_two_cover (hD : 5 ≤ D) (hn : 2 * D < n) (hsize : 12 ≤ n) :
    ConeCoverAt (Fin.last n) (cyclicStacked D n) 2 2 := by
  exact profile_two_cover (balancedProfile hD hn hsize) hD hn

/-- The stable category is exactly two throughout that range. -/
theorem balanced_stable_category_two (hD : 5 ≤ D) (hn : 2 * D < n) (hsize : 12 ≤ n) :
    IsLeast {k : ℕ | ∃ depth, ConeCoverAt (Fin.last n) (cyclicStacked D n) depth k} 2 := by
  refine ⟨⟨2, balanced_two_cover hD hn hsize⟩, ?_⟩
  rintro k ⟨depth, cover⟩
  exact CyclicStackedLower.two_le_cyclic_stacked_cover (by omega) hn depth k cover

open D5.S3.Geometry.FiniteSimplicialJoin (Space)
open D5.S3.Topology.RelativeSubdivision.RelativeDerivedRealization (contractibleSpace_relativeCone)
open BarycentricBaseRigidity (sd)

/-- The order complex of the original relative cone is contractible, and
its stable category is exactly two throughout the balanced range. -/
theorem balanced_weak_one_and_stable_two (hD : 5 ≤ D) (hn : 2 * D < n) (hsize : 12 ≤ n) :
    let _ : DecidableEq (Fin (n + 1)) := Classical.decEq _
    let L := cone (Fin.last n) (cyclicStacked D n)
    let _ : Fintype (OutsideFace L (cyclicStacked D n)) := Fintype.ofFinite _
    let K := relativeDerived L (cyclicStacked D n)
    let _ : Fintype (Face K) := Fintype.ofFinite _
    ContractibleSpace (Space (sd K)) ∧
      IsLeast {k : ℕ | ∃ depth, ConeCoverAt (Fin.last n) (cyclicStacked D n) depth k} 2 := by
  intro _ L _ K _
  let _ : ContractibleSpace (Space K) := contractibleSpace_relativeCone (Fin.last n) (cyclicStacked D n)
  exact ⟨(BarycentricRealization.realizationHomeomorph K).contractibleSpace,
    balanced_stable_category_two hD hn hsize⟩

end

run_cmd do
  for decl in [``anchorCarrier, ``carriers, ``profile_two_cover, ``balanced_two_cover, ``balanced_stable_category_two, ``balanced_weak_one_and_stable_two] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedBlockUpper
