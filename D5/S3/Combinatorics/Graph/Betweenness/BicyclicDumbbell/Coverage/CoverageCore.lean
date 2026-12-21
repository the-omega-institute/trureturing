/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/CoverageCore
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove soundness of representative membership and code transport. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbitExact
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaBlocks

open SimpleGraph MostafaSubdivision
open scoped BigOperators

namespace MostafaLeaf

def blockCode {k m : ℕ} (a : Fin m → Endpoints k) (x : Fin m → ℕ) : Code k m :=
  ⟨fun i => (a i).1, fun i => (a i).2, x⟩

@[simp] theorem endpointTuple_blockCode {k m : ℕ} (a : Fin m → Endpoints k)
    (x : Fin m → ℕ) : endpointTuple (blockCode a x) = a := by
  funext i
  exact Prod.eta _

def survivorBlock {k : ℕ} (a : Fin (k+1) → Endpoints k) : List (Code k (k+1)) :=
  (endpointBlock k a).filter passesTriangleGuard

def windowInputs {k : ℕ} (a : Fin (k+1) → Endpoints k)
    (total first : ℕ) : List (Code k (k+1)) :=
  (((budgets k (total-first)).map (Fin.cons first)).filter fun x =>
    decide (lengthCompatible a x)).filterMap fun x =>
      let c := blockCode a x
      if passesTriangleGuard c then some c else none

theorem mem_windowInputs {k : ℕ} {a : Fin (k+1) → Endpoints k}
    {c : Code k (k+1)} {total : ℕ} (ha : endpointTuple c = a)
    (hb : ∑ i, c.extra i = total) (hl : lengthCompatible a c.extra)
    (hg : passesTriangleGuard c = true) :
    c ∈ windowInputs a total (c.extra 0) := by
  have he : blockCode a c.extra = c := by
    rw [← ha]
    cases c
    rfl
  apply List.mem_filterMap.mpr
  refine ⟨c.extra, List.mem_filter.mpr ⟨?_,decide_eq_true hl⟩,?_⟩
  · refine List.mem_map.mpr ⟨Fin.tail c.extra, mem_budgets.mpr ?_, Fin.cons_self_tail _⟩
    rw [Fin.sum_univ_succ] at hb
    exact Nat.eq_sub_of_add_eq' hb
  · simp [he,hg]

inductive RepTree where
  | empty
  | branch (left : RepTree) (key : List ℕ) (right : RepTree)

def RepTree.keys : RepTree → List (List ℕ)
  | .empty => []
  | .branch left key right => left.keys ++ key :: right.keys

def RepTree.contains (needle : List ℕ) : RepTree → Bool
  | .empty => false
  | .branch left key right => if needle < key then left.contains needle
    else if key < needle then right.contains needle else needle == key

theorem RepTree.mem_of_contains (needle : List ℕ) (t : RepTree)
    (h : t.contains needle = true) : needle ∈ t.keys := by
  induction t with
  | empty => simp [RepTree.contains] at h
  | branch left key right ihl ihr =>
    simp only [RepTree.contains] at h
    split at h
    · exact List.mem_append_left _ (ihl h)
    split at h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (ihr h))
    · have he := beq_iff_eq.mp h
      subst key
      exact List.mem_append_right _ (List.mem_cons_self)

def pairedCheck {α β : Type} (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, w :: ws => check x w && pairedCheck check xs ws
  | _, _ => false

theorem pairedCheck_sound {α β : Type} {check : α → β → Bool}
    {xs : List α} {ws : List β} (h : pairedCheck check xs ws = true)
    {x : α} (hx : x ∈ xs) : ∃ w ∈ ws, check x w = true := by
  induction xs generalizing ws with
  | nil => simp at hx
  | cons y ys ih =>
    cases ws with
    | nil => simp [pairedCheck] at h
    | cons w ws =>
      change (check y w && pairedCheck check ys ws) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨w,List.mem_cons_self,h₁⟩
      · obtain ⟨w',hw',hc⟩ := ih h₂ hx
        exact ⟨w',List.mem_cons_of_mem _ hw',hc⟩

def Covered {k : ℕ} (keys : List (List ℕ)) (c : Code k (k+1)) : Prop :=
  ∃ r ∈ keys.filterMap (decodeKey k), Nonempty (r.graph ≃g c.graph)

theorem covered_of_moved_mem {k : ℕ} {c : Code k (k+1)}
    {keys : List (List ℕ)} (hk : k ≤ 16) (hx : ∀ i, c.extra i < 16)
    (q : Equiv.Perm (Fin k)) (hm : movedCode c q ∈ keys) : Covered keys c := by
  obtain ⟨p,flip,he⟩ := movedCode_recode c q
  refine ⟨recode c q.symm p flip, List.mem_filterMap.mpr ⟨_,hm,?_⟩,
    ⟨recodeIso c q.symm p flip⟩⟩
  rw [he]
  exact decodeKey_serial _ hk (fun i => hx (p i))

theorem covered_of_orbit_mem {k : ℕ} {c : Code k (k+1)}
    {keys : List (List ℕ)} (hk : k ≤ 16) (hx : ∀ i, c.extra i < 16)
    (hm : orbitKey c ∈ keys) : Covered keys c := by
  obtain ⟨q,p,flip,_,he⟩ := orbitKey_recode c
  refine ⟨recode c q.symm p flip, List.mem_filterMap.mpr ⟨_,hm,?_⟩,
    ⟨recodeIso c q.symm p flip⟩⟩
  rw [he]
  exact decodeKey_serial _ hk (fun i => hx (p i))

def checkMoves {k : ℕ} (xs : List (Code k (k+1)))
    (ps : List (Equiv.Perm (Fin k))) (ws : List ℕ) (t : RepTree) : Bool :=
  pairedCheck (fun c w =>
    match ps[w]? with
    | none => false
    | some q => t.contains (movedCode c q)) xs ws

theorem covered_of_checkMoves {k : ℕ} {xs : List (Code k (k+1))}
    {ps : List (Equiv.Perm (Fin k))} {ws : List ℕ} {t : RepTree}
    (h : checkMoves xs ps ws t = true) {c : Code k (k+1)} (hc : c ∈ xs)
    (hk : k ≤ 16) (hx : ∀ i, c.extra i < 16) : Covered t.keys c := by
  obtain ⟨w,_,hw⟩ := pairedCheck_sound h hc
  split at hw
  · simp at hw
  · exact covered_of_moved_mem hk hx _ (t.mem_of_contains _ hw)

theorem Covered.mono {k : ℕ} {a b : List (List ℕ)} {c : Code k (k+1)}
    (h : Covered a c) (hab : a ⊆ b) : Covered b c := by
  obtain ⟨r,hr,hi⟩ := h
  obtain ⟨key,hk,he⟩ := List.mem_filterMap.mp hr
  exact ⟨r,List.mem_filterMap.mpr ⟨key,hab hk,he⟩,hi⟩

end MostafaLeaf
