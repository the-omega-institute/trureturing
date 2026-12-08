/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryKernels/BinaryCubeClosedKernelSupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/BinaryKernels/BinaryCubeClosedKernelSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Combinatorics.Graph.Hypercube.BinaryKernelMinimum]
   utility: none
   digest: Classify minimum binary closed adjacency kernel supports in odd dimensions. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryCubeKernelSupport

/-! The parity lift turns the odd-dimensional closed adjacency equation into
the even-dimensional adjacency kernel equation. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryKernels.BinaryCubeClosedKernelSupport

open Finset
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.BinaryCubeHalfKernel (adjacency)
open D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryCubeKernelSupport (binarySites minimum_kernel_support)
open private cubeParity cubeParity_ne_of_adj evenVertex from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum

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

#print axioms minimum_closed_kernel_support

end D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.BinaryKernels.BinaryCubeClosedKernelSupport
