/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/EndpointTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove endpoint transport preserves the subdivision constraints. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.CoverageCore

open SimpleGraph MostafaSubdivision Finset
open scoped BigOperators

namespace MostafaLeaf

structure EndpointMove {k m : ℕ} (a b : Fin m → Endpoints k)
    (q : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) : Prop where
  endpoints : ∀ i, endpointTuple (recode (blockCode a (fun _ => 0)) q p flip) i = b i
  loop_iff : ∀ i, (b i).1 = (b i).2 ↔ (a (p i)).1 = (a (p i)).2
  parallel_iff : ∀ i j, b i = b j ↔ a (p i) = a (p j)
  order : ∀ i j, i < j → b i = b j → p i < p j

theorem EndpointMove.eq_recode {k m : ℕ} {a b : Fin m → Endpoints k}
    {q : Equiv.Perm (Fin k)} {p : Equiv.Perm (Fin m)} {flip}
    (h : EndpointMove a b q p flip) (x : Fin m → ℕ) :
    recode (blockCode a x) q p flip = blockCode b (x ∘ p) := by
  unfold recode blockCode
  congr
  · exact funext fun i => congrArg Prod.fst (h.endpoints i)
  · exact funext fun i => congrArg Prod.snd (h.endpoints i)

theorem EndpointMove.lengthCompatible {k m : ℕ} {a b : Fin m → Endpoints k}
    {q : Equiv.Perm (Fin k)} {p : Equiv.Perm (Fin m)} {flip}
    (h : EndpointMove a b q p flip) {x : Fin m → ℕ} (hx : lengthCompatible a x) :
    lengthCompatible b (x ∘ p) :=
  ⟨fun i hi => hx.1 (p i) ((h.loop_iff i).mp hi), fun i j hij he =>
    hx.2 (p i) (p j) (h.order i j hij he) ((h.parallel_iff i j).mp he)⟩

open private bareParallel from D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaTriangle

theorem triangleTrace_blockCode {k m : ℕ} {a : Fin m → Endpoints k}
    {x : Fin m → ℕ} {i : Fin m} :
    triangleTrace (blockCode a x) i = true ↔
      (x i = 2 ∧ (a i).1 = (a i).2) ∨
        ((x i = 1 ∧ (a i).1 ≠ (a i).2) ∧ ∃ j, x j = 0 ∧ a j = a i) := by
  simp [triangleTrace, bareParallel, List.any_eq_true, blockCode, List.mem_finRange,
    Prod.ext_iff, and_assoc]

theorem EndpointMove.triangleTrace {k m : ℕ} {a b : Fin m → Endpoints k}
    {q : Equiv.Perm (Fin k)} {p : Equiv.Perm (Fin m)} {flip}
    (h : EndpointMove a b q p flip) (x : Fin m → ℕ) (i : Fin m) :
    triangleTrace (blockCode b (x ∘ p)) i = triangleTrace (blockCode a x) (p i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [triangleTrace_blockCode, Function.comp_apply, h.loop_iff, ne_eq]
  have he : (∃ j, x (p j) = 0 ∧ b j = b i) ↔ ∃ j, x j = 0 ∧ a j = a (p i) := by
    simp only [h.parallel_iff]
    exact p.exists_congr (fun _ => Iff.rfl)
  rw [he]

theorem EndpointMove.guard_eq {k : ℕ} {a b : Fin (k+1) → Endpoints k}
    {q : Equiv.Perm (Fin k)} {p : Equiv.Perm (Fin (k+1))} {flip}
    (h : EndpointMove a b q p flip) (x : Fin (k+1) → ℕ) :
    passesTriangleGuard (blockCode b (x ∘ p)) = passesTriangleGuard (blockCode a x) := by
  unfold passesTriangleGuard
  change decide (Residual (k + ∑ i, x (p i)) _ _ _
    (triangleCount (blockCode b (x ∘ p)))) = decide
      (Residual (k + ∑ i, x i) _ _ _ (triangleCount (blockCode a x)))
  rw [Equiv.sum_comp p x]
  have hc : triangleCount (blockCode b (x ∘ p)) = triangleCount (blockCode a x) := by
    unfold triangleCount
    simp only [h.triangleTrace]
    change (∑ i, if MostafaLeaf.triangleTrace (blockCode a x) (p i) then x (p i) else 0) = _
    exact Equiv.sum_comp p (fun i => if MostafaLeaf.triangleTrace (blockCode a x) i then x i else 0)
  rw [hc]

theorem EndpointMove.covered {k : ℕ} {a b : Fin (k+1) → Endpoints k}
    {q : Equiv.Perm (Fin k)} {p : Equiv.Perm (Fin (k+1))} {flip}
    (h : EndpointMove a b q p flip) (keys : List (List ℕ))
    (hcover : ∀ c ∈ survivorBlock b, Covered keys c)
    {c : Code k (k+1)} (hc : c ∈ survivorBlock a) : Covered keys c := by
  obtain ⟨hm,hg⟩ := List.mem_filter.mp hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  change passesTriangleGuard (blockCode a x) = true at hg
  change x ∈ (residualBudgets k).filter _ at hx
  have hb : x ∘ p ∈ residualBudgets k := by
    obtain ⟨total,ht,he⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
    exact List.mem_flatMap.mpr ⟨total,ht,mem_budgets.mpr
      ((Equiv.sum_comp p x).trans (mem_budgets.mp he))⟩
  have hr : blockCode b (x ∘ p) ∈ survivorBlock b := by
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hb,?_⟩,rfl⟩,?_⟩
    · exact decide_eq_true (h.lengthCompatible (of_decide_eq_true (List.mem_filter.mp hx).2))
    · rw [EndpointMove.guard_eq h, hg]
  obtain ⟨r,hr',⟨e⟩⟩ := hcover _ hr
  rw [← h.eq_recode] at e
  exact ⟨r,hr',⟨e.trans (recodeIso _ q p flip)⟩⟩

theorem residual_mem_survivorBlock {k : ℕ} {c : Code k (k+1)}
    (hc : c ∈ residualCoreCover k) :
    endpointTuple c ∈ coreEndpoints k ∧
    hasCoreCut (endpointTuple c) = false ∧ c ∈ survivorBlock (endpointTuple c) := by
  unfold residualCoreCover at hc
  obtain ⟨hm,hg⟩ := List.mem_filter.mp hc
  rw [connectedCoreCover_eq_filter] at hm
  obtain ⟨hm,hcut⟩ := List.mem_filter.mp hm
  obtain ⟨ha,hb,hl⟩ := mem_cover.mp hm
  exact ⟨ha, (by simpa using hcut),
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hb,decide_eq_true hl⟩,
      (by cases c; rfl)⟩,hg⟩⟩

end MostafaLeaf
