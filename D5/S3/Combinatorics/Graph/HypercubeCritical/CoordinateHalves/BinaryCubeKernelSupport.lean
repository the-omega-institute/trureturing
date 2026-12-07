/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryCubeKernelSupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryCubeKernelSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Combinatorics.Graph.Hypercube.BinaryKernelMinimum, lake/module/D5.S3.Combinatorics.Graph.Hypercube.BinaryAdjacencyWeight]
   utility: none
   digest: Minimum binary kernel support and weight divisibility in Boolean coordinates. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.BinaryCubeHalfKernel
import D5.S3.Combinatorics.Graph.Hypercube.BinaryAdjacencyWeight
import D5.S3.Combinatorics.Graph.Hypercube.BinaryKernelMinimum

/-! Transport the binary adjacency and weight theorems from symmetric differences
of coordinate sets to the Boolean-coordinate cube used by the Q9 fold. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryCubeKernelSupport

open scoped BigOperators symmDiff
open Finset
open D5.S3.Combinatorics.Graph.Hypercube
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.BinaryCubeHalfKernel (adjacency)
open private cubeParity cubeParity_ne_of_adj evenVertex from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum

/-- The support of a binary word on a finite type. -/
def binarySites {α : Type*} [Fintype α] (f : α → ZMod 2) : Finset α :=
  Finset.univ.filter fun x => f x ≠ 0

/-- Adding two binary words loses precisely twice the number of shared
support sites. For opposite cube sections this is the equality test for
whether their sum is as large as the two sections counted together. -/
theorem add_sites_card_add_twice_inter {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → ZMod 2) :
    (binarySites (f + g)).card + 2 * (binarySites f ∩ binarySites g).card =
      (binarySites f).card + (binarySites g).card := by
  have hone : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hd :
      binarySites (f + g) = (binarySites f ∪ binarySites g) \ (binarySites f ∩ binarySites g) := by
    ext x
    simp only [binarySites, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    by_cases hf : f x = 0 <;> by_cases hg : g x = 0
    · simp [hf, hg]
    · simp [hf, hg]
    · simp [hf, hg]
    · simp [hone _ hf, hone _ hg, ZModModule.add_self]
  have hi := Finset.card_union_add_card_inter (binarySites f) (binarySites g)
  have hs :=
    Finset.card_sdiff_add_card_eq_card
      (Finset.inter_subset_union (s := binarySites f) (t := binarySites g))
  rw [← hd] at hs
  omega

def cubeFinsetEquiv (n : ℕ) : Q n ≃ Finset (Fin n) where
  toFun x := univ.filter fun i => x i = true
  invFun s i := decide (i ∈ s)
  left_inv x := by
    funext i
    change decide (i ∈ univ.filter (fun j => x j = true)) = x i
    cases h : x i <;> simp [h]
  right_inv s := by
    ext i
    change i ∈ univ.filter (fun j => decide (j ∈ s) = true) ↔ i ∈ s
    simp

theorem cubeFinsetEquiv_flip {n : ℕ} (x : Q n) (i : Fin n) :
    cubeFinsetEquiv n (flip x i) = cubeFinsetEquiv n x ∆ {i} := by
  ext j
  change j ∈ univ.filter (fun k => flip x i k = true) ↔
    j ∈ (univ.filter (fun k => x k = true)) ∆ {i}
  by_cases h : j = i
  · subst j
    cases hxi : x i <;> simp [mem_symmDiff, hxi]
  · simp only [mem_filter, mem_univ, true_and]
    simp [mem_symmDiff, BalancedCriticalSpectrum.flip, h]

private theorem adjacency_to_finsets {n : ℕ} (f : Q n → ZMod 2) :
    BinaryKernelCoordinateMoment.adjacency (f ∘ (cubeFinsetEquiv n).symm) =
      adjacency f ∘ (cubeFinsetEquiv n).symm := by
  funext s
  obtain ⟨x, rfl⟩ := (cubeFinsetEquiv n).surjective s
  simp only [BinaryKernelCoordinateMoment.adjacency, adjacency, Function.comp_apply,
    ← cubeFinsetEquiv_flip, Equiv.symm_apply_apply]

private theorem weight_to_finsets {n : ℕ} (f : Q n → ZMod 2) :
    BinaryAdjacencyWeight.weight (f ∘ (cubeFinsetEquiv n).symm) = (binarySites f).card := by
  unfold BinaryAdjacencyWeight.weight
  calc
    _ = ∑ x : Q n, (f x).val :=
      Fintype.sum_equiv (cubeFinsetEquiv n).symm _ _ (fun _ => rfl)
    _ = ∑ x : Q n, if f x ≠ 0 then (1 : ℕ) else 0 := by
      have hval : ∀ a : ZMod 2, a.val = if a ≠ 0 then 1 else 0 := by decide
      exact sum_congr rfl fun x _ => hval (f x)
    _ = _ := by rw [← sum_filter, ← card_eq_sum_ones]; rfl

private theorem even_rows_of_kernel {n : ℕ} {f : Q n → ZMod 2}
    (hf : adjacency f = 0) (x : Finset (Fin n)) :
    Even (BinaryKernelCrossing.neighborDirections
      ((binarySites f).map (cubeFinsetEquiv n).toEmbedding) x).card := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  let e := cubeFinsetEquiv n
  let g := f ∘ e.symm
  have hg : BinaryKernelCoordinateMoment.adjacency g = 0 := by
    change BinaryKernelCoordinateMoment.adjacency (f ∘ e.symm) = 0
    rw [adjacency_to_finsets, hf]
    rfl
  have hsum : (∑ i : Fin n, g (x ∆ {i})) = 0 := congrFun hg x
  have hbinary : ∀ z : ZMod 2, (if z ≠ 0 then 1 else 0) = z := by decide
  unfold BinaryKernelCrossing.neighborDirections
  calc
    _ = ∑ i ∈ univ.filter (fun i : Fin n => x ∆ {i} ∈
        (binarySites f).map e.toEmbedding), (1 : ZMod 2) := by simp [e]
    _ = ∑ i : Fin n, (if g (x ∆ {i}) ≠ 0 then 1 else 0) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      simp [mem_map_equiv, binarySites, g, e]
    _ = _ := by simpa only [hbinary] using hsum

/-- Equality in the binary kernel minimum transported to Boolean coordinates.
In even dimensions at least six, a nonzero kernel word of weight at most
the dimension is a single flip neighbourhood. -/
theorem minimum_kernel_support {n : ℕ} (hn : 6 ≤ n) (he : Even n)
    (f : Q n → ZMod 2) (hf : adjacency f = 0) (hne : f ≠ 0)
    (hw : (binarySites f).card ≤ n) :
    ∃ p : Q n, (binarySites f).card = n ∧ binarySites f = univ.image (flip p) := by
  classical
  let e := cubeFinsetEquiv n
  let S := (binarySites f).map e.toEmbedding
  have hpos : (binarySites f).Nonempty := by
    by_contra h
    apply hne
    funext x
    by_contra hx
    exact h ⟨x, by simpa [binarySites] using hx⟩
  have hSpos : S.Nonempty := hpos.map
  have hrows : ∀ x, Even (BinaryKernelCrossing.neighborDirections S x).card :=
    even_rows_of_kernel hf
  have hcardS : S.card = (binarySites f).card := card_map _
  have hsmin := BinaryKernelCrossing.card_ge_dimension S hSpos hrows
  have hweight : (binarySites f).card = n := by omega
  obtain ⟨s, hs⟩ := (BinaryKernelMinimum.minimum_support_iff hn he S).mp
    ⟨hcardS.trans hweight, hrows⟩
  refine ⟨e.symm s, hweight, ?_⟩
  apply Finset.map_injective e.toEmbedding
  change S = (univ.image (flip (e.symm s))).map e.toEmbedding
  rw [hs, map_eq_image, image_image]
  congr 1
  funext i
  change s ∆ {i} = e (flip (e.symm s) i)
  rw [cubeFinsetEquiv_flip, Equiv.apply_symm_apply]

private theorem cubeParity_flip {n : ℕ} (x : Q n) (i : Fin n) :
    cubeParity (flip x i) = !(cubeParity x) := by
  have h := cubeParity_ne_of_adj (BalancedCriticalSpectrum.flip_adj x i)
  cases hx : cubeParity x <;> cases hy : cubeParity (flip x i) <;> simp_all

private def parityLift {n : ℕ} (f : Q n → ZMod 2) (z : Q (n + 1)) : ZMod 2 :=
  if z 0 = cubeParity (Fin.tail z) then f (Fin.tail z) else 0

private theorem parityLift_kernel {n : ℕ} (ho : Odd n) (f : Q n → ZMod 2)
    (hf : adjacency f = f) : adjacency (parityLift f) = 0 := by
  apply (ComponentBoundary.BinaryCubeHalfKernel.adjacency_eq_zero_iff_half ho _).mpr
  funext x
  change (if true = cubeParity x then f x else 0) =
    ∑ i : Fin n, if false = cubeParity (flip x i) then f (flip x i) else 0
  simp_rw [cubeParity_flip]
  cases hp : cubeParity x
  · simp
  · simpa only [Bool.not_true, ↓reduceIte, adjacency] using (congrFun hf x).symm

private theorem parityLift_sites {n : ℕ} (f : Q n → ZMod 2) :
    binarySites (parityLift f) = (binarySites f).image (@evenVertex n) := by
  classical
  ext z
  simp only [binarySites, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hz
    have hp : z 0 = cubeParity (Fin.tail z) := by
      by_contra hp
      simp [parityLift, hp] at hz
    refine ⟨Fin.tail z, ?_, ?_⟩
    · simpa [parityLift, hp] using hz
    · change Fin.cons (cubeParity (Fin.tail z)) (Fin.tail z) = z
      rw [← hp, Fin.cons_self_tail]
  · rintro ⟨x, hx, rfl⟩
    simpa [parityLift, evenVertex, cubeParity] using hx

private theorem tail_flip_neighborhood {n : ℕ} (p : Q (n + 1)) :
    (univ.image (flip p)).image (Fin.tail (α := fun _ => Bool)) =
      insert (Fin.tail p) (univ.image (flip (Fin.tail p))) := by
  classical
  have hzero : Fin.tail (flip p 0) = Fin.tail p := by
    funext j
    simp [Fin.tail, BalancedCriticalSpectrum.flip]
  have hsucc (i : Fin n) : Fin.tail (flip p i.succ) = flip (Fin.tail p) i := by
    funext j
    by_cases h : j = i <;> simp [Fin.tail, BalancedCriticalSpectrum.flip, h]
  rw [image_image]
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.cases with
    | zero => exact Or.inl hzero
    | succ i => exact Or.inr ⟨i, (hsucc i).symm⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, hzero⟩
    · exact ⟨i.succ, hsucc i⟩

/-- In odd dimensions at least five, a nonzero binary adjacency fixed word
of weight at most one more than the dimension is a closed flip neighbourhood. -/
theorem minimum_closed_kernel_support {n : ℕ} (hn : 5 ≤ n) (ho : Odd n)
    (f : Q n → ZMod 2) (hf : adjacency f = f) (hne : f ≠ 0)
    (hw : (binarySites f).card ≤ n + 1) :
    ∃ c : Q n, (binarySites f).card = n + 1 ∧
      binarySites f = insert c (univ.image (flip c)) := by
  classical
  have hinj : Function.Injective (@evenVertex n) := by
    intro x y h
    simpa only [evenVertex, Fin.tail_cons] using
      congrArg (Fin.tail (α := fun _ => Bool)) h
  have hcard : (binarySites (parityLift f)).card = (binarySites f).card := by
    rw [parityLift_sites, card_image_of_injective _ hinj]
  have hlift : parityLift f ≠ 0 := by
    intro h
    apply hne
    funext x
    have hx := congrFun h (evenVertex x)
    simpa [parityLift, evenVertex, cubeParity] using hx
  have he : Even (n + 1) := by
    obtain ⟨k, rfl⟩ := ho
    exact ⟨k + 1, by omega⟩
  obtain ⟨p, hpweight, hpsites⟩ := minimum_kernel_support (n := n + 1)
    (by omega) he (parityLift f) (parityLift_kernel ho f hf) hlift (by omega)
  refine ⟨Fin.tail p, hcard.symm.trans hpweight, ?_⟩
  have htail := congrArg (Finset.image (Fin.tail (α := fun _ => Bool))) hpsites
  rw [tail_flip_neighborhood, parityLift_sites, image_image] at htail
  change (binarySites f).image (fun x => x) = _ at htail
  simpa only [show (fun x : Q n => x) = id from rfl, image_id] using htail

/-- Every binary adjacency kernel word on a positive 4m-dimensional cube
has support size divisible by four. -/
theorem four_dvd_binarySites_card {m : ℕ} (hm : 0 < m) {f : Q (4 * m) → ZMod 2}
    (hf : adjacency f = 0) : 4 ∣ (binarySites f).card := by
  have hkernel : BinaryKernelCoordinateMoment.adjacency
      (f ∘ (cubeFinsetEquiv (4 * m)).symm) = 0 := by
    rw [adjacency_to_finsets, hf]
    rfl
  rw [← weight_to_finsets f]
  exact BinaryAdjacencyWeight.four_dvd_weight_of_adjacency_eq_zero ⟨m, rfl⟩
    ⟨0, by omega⟩ _ hkernel

#print axioms four_dvd_binarySites_card
#print axioms minimum_kernel_support
#print axioms minimum_closed_kernel_support

end D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryCubeKernelSupport
