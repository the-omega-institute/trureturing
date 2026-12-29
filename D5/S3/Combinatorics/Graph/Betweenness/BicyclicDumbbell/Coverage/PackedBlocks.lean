/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/PackedBlocks
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_residual4_of_scores; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Families/Four/Family4Case2Data.f4_2Witness
   digest: Prove soundness of the packed subdivision enumerator and move certificates. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.CoverageCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open SimpleGraph MostafaSubdivision Finset
open scoped BigOperators

namespace MostafaLeaf

def rawBudgets : ℕ → ℕ → List (List ℕ)
  | 0, total => if total = 0 then [[]] else []
  | m+1, total => (List.range (total+1)).flatMap fun first =>
      (rawBudgets m (total-first)).map (first :: ·)

theorem mem_rawBudgets {m total : ℕ} (x : Fin m → ℕ) (h : ∑ i, x i = total) :
    List.ofFn x ∈ rawBudgets m total := by
  induction m generalizing total with
  | zero =>
    have ht : total = 0 := by simpa using h.symm
    simp [ht, rawBudgets]
  | succ m ih =>
    rw [Fin.sum_univ_succ] at h
    rw [rawBudgets, List.ofFn_succ]
    exact List.mem_flatMap.mpr ⟨x 0, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨_, ih (fun i => x i.succ) (by omega), rfl⟩⟩

structure BlockShape (a : Fin m → Endpoints k) where
  loops : List (Fin m)
  parallels : List (Fin m × Fin m)
  loop_spec : ∀ i, i ∈ loops ↔ (a i).1 = (a i).2
  parallel_spec : ∀ i j, (i,j) ∈ parallels ↔ i < j ∧ a i = a j

def rawExtra (xs : List ℕ) (i : Fin m) : ℕ := xs.getD i.val 0

@[simp] theorem rawExtra_ofFn (x : Fin m → ℕ) (i : Fin m) : rawExtra (List.ofFn x) i = x i := by
  rw [rawExtra, List.getD_eq_getElem _ _ (by simp)]
  simp

def BlockShape.rawCompatible {a : Fin m → Endpoints k} (s : BlockShape a)
    (xs : List ℕ) : Bool :=
  s.loops.all (fun i => 2 ≤ rawExtra xs i) &&
  s.parallels.all (fun (i,j) => rawExtra xs i ≤ rawExtra xs j && 0 < rawExtra xs j)

theorem BlockShape.rawCompatible_of {a : Fin m → Endpoints k} (s : BlockShape a)
    {x : Fin m → ℕ} (h : lengthCompatible a x) :
    s.rawCompatible (List.ofFn x) = true := by
  simp only [rawCompatible, Bool.and_eq_true, List.all_eq_true, rawExtra_ofFn,
    decide_eq_true_eq]
  refine ⟨fun i hi => h.1 i ((s.loop_spec i).mp hi), ?_⟩
  rintro ⟨i,j⟩ hij
  exact h.2 i j ((s.parallel_spec i j).mp hij).1 ((s.parallel_spec i j).mp hij).2

def BlockShape.rawTrace {a : Fin m → Endpoints k} (s : BlockShape a) (xs : List ℕ)
    (i : Fin m) : Bool :=
  (rawExtra xs i == 2 && s.loops.contains i) ||
    (rawExtra xs i == 1 && !s.loops.contains i &&
      s.parallels.any (fun (j,l) => l == i && rawExtra xs j == 0))

theorem BlockShape.rawTrace_sound {a : Fin m → Endpoints k} (s : BlockShape a)
    (x : Fin m → ℕ) (i : Fin m) (h : s.rawTrace (List.ofFn x) i = true) :
    triangleTrace (blockCode a x) i = true := by
  simp only [rawTrace, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, rawExtra_ofFn,
    List.contains_iff_mem, List.any_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨h₁,hn⟩,⟨⟨j,l⟩,hl,heq,hj⟩⟩
  · have hloop := (s.loop_spec i).mp h.2
    simp [triangleTrace, blockCode, h.1, hloop]
  · change l = i at heq
    subst l
    have hne : (a i).1 ≠ (a i).2 := by
      intro he
      have hmem := (s.loop_spec i).mpr he
      exact (by simpa using hn : i ∉ s.loops) hmem
    have he := ((s.parallel_spec j i).mp hl).2
    have hb : bareParallel (blockCode a x) i = true := by
      apply List.any_eq_true.mpr
      exact ⟨j, List.mem_finRange _, by simp [blockCode, hj, he]⟩
    change bareParallel (blockCode a x) i = true at hb
    simp only [triangleTrace, show (blockCode a x).extra i = x i from rfl,
      show (blockCode a x).left i = (a i).1 from rfl,
      show (blockCode a x).right i = (a i).2 from rfl]
    simp [h₁, hne, hb]

def BlockShape.rawTriangles {a : Fin m → Endpoints k} (s : BlockShape a)
    (xs : List ℕ) : ℕ :=
  (List.ofFn fun i => if s.rawTrace xs i then rawExtra xs i else 0).sum

theorem BlockShape.rawTriangles_le {a : Fin (k+1) → Endpoints k} (s : BlockShape a)
    (x : Fin (k+1) → ℕ) :
    s.rawTriangles (List.ofFn x) ≤ triangleCount (blockCode a x) := by
  unfold rawTriangles triangleCount
  rw [List.sum_ofFn]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i h
    simp only [s.rawTrace_sound x i h, ite_true, rawExtra_ofFn]
    rfl
  · exact Nat.zero_le _

def rawTriangleLimit (k total : ℕ) : ℕ :=
  if k = 4 ∧ total ≤ 8 then 1 else 0

theorem rawTriangleLimit_sound {k total : ℕ} (hk : k = 4 ∨ k = 6)
    {c : Code k (k+1)} (h : ∑ i, c.extra i = total) (hg : passesTriangleGuard c = true) :
    triangleCount c ≤ rawTriangleLimit k total := by
  unfold passesTriangleGuard at hg
  simp only [decide_eq_true_eq, h] at hg
  rcases hk with rfl | rfl <;>
    simp [Residual, rawTriangleLimit] at hg ⊢
  · split <;> omega
  · omega

def packedInputs {k : ℕ} {a : Fin (k+1) → Endpoints k}
    (s : BlockShape a) (total first : ℕ) : List (List ℕ) :=
  (((rawBudgets k (total-first)).map (first :: ·)).filter fun xs =>
    s.rawCompatible xs && s.rawTriangles xs ≤ rawTriangleLimit k total)

theorem mem_packedInputs {k : ℕ} {a : Fin (k+1) → Endpoints k}
    {c : Code k (k+1)} {total : ℕ} (s : BlockShape a) (hk : k = 4 ∨ k = 6)
    (ha : endpointTuple c = a) (hb : ∑ i, c.extra i = total)
    (hl : lengthCompatible a c.extra) (hg : passesTriangleGuard c = true) :
    List.ofFn c.extra ∈ packedInputs s total (c.extra 0) := by
  have he : blockCode a c.extra = c := by
    rw [← ha]
    cases c
    rfl
  apply List.mem_filter.mpr
  refine ⟨?_, ?_⟩
  · rw [List.ofFn_succ]
    apply List.mem_map.mpr
    refine ⟨_, mem_rawBudgets _ ?_, rfl⟩
    rw [Fin.sum_univ_succ] at hb
    exact Nat.eq_sub_of_add_eq' hb
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨s.rawCompatible_of hl,
      (s.rawTriangles_le c.extra).trans (by rw [he]; exact rawTriangleLimit_sound hk hb hg)⟩

def checkPackedMoves {k : ℕ} (a : Fin (k+1) → Endpoints k) (xs : List (List ℕ))
    (ps : List (Equiv.Perm (Fin k))) (ws : List ℕ) (t : RepTree) : Bool :=
  pairedCheck (fun row w => match ps[w]? with
    | none => false
    | some q => t.contains (movedCode (blockCode a (rawExtra row)) q)) xs ws

theorem covered_of_checkPackedMoves {k : ℕ} {a : Fin (k+1) → Endpoints k}
    {xs : List (List ℕ)} {ps : List (Equiv.Perm (Fin k))} {ws : List ℕ} {t : RepTree}
    (h : checkPackedMoves a xs ps ws t = true) {c : Code k (k+1)}
    (ha : endpointTuple c = a) (hc : List.ofFn c.extra ∈ xs)
    (hk : k ≤ 16) (hx : ∀ i, c.extra i < 16) : Covered t.keys c := by
  obtain ⟨w,_,hw⟩ := pairedCheck_sound h hc
  split at hw
  · simp at hw
  · rename_i q _
    apply covered_of_moved_mem hk hx q
    have hcode : blockCode a (rawExtra (List.ofFn c.extra)) = c := by
      rw [show rawExtra (List.ofFn c.extra) = c.extra from funext (rawExtra_ofFn c.extra)]
      rw [← ha]
      cases c
      rfl
    rw [hcode] at hw
    exact t.mem_of_contains _ hw

end MostafaLeaf
