/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPGoodSpokeFinite
   mirror-E: none(waiver:finite-good-spoke-certificate)
   anchors: []
   utility: none
   digest: Finite actual face-slot good-spoke count and monotone continuation-set pruning. -/
import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import Mathlib.Tactic
set_option autoImplicit false
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPGoodSpokeFinite
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

variable {T Owner : Type*} [Fintype T] [DecidableEq Owner]

/-- Paired-face incidence count. Each selected face slot is good when
both other edge slots on that actual face lie in the continuation set.
For genuine closed edge rings the geometric good-vertex count is half
this incidence count. -/
def goodDouble (label : Occurrence T→Owner) (H : Finset Owner) (e : Owner) : ℕ :=
  (Finset.univ.filter fun i : Slot T =>
    label (edge i)=e ∧ ∀ r : Fin 3, r≠i.2 → label (edge (i.1,r))∈H).card

theorem goodDouble_mono (label : Occurrence T→Owner) (e : Owner)
    {S H : Finset Owner} (h : S⊆H) :
    goodDouble label S e≤goodDouble label H e := by
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1,hi.2.1,fun r hr=>h (hi.2.2 r hr)⟩

/-- Remove all members that violate the doubled continuation threshold. -/
def prune (label : Occurrence T→Owner) (d : ℕ) (H : Finset Owner) : Finset Owner :=
  H.filter fun e=>2*d≤goodDouble label H e

theorem prune_subset (label : Occurrence T→Owner) (d : ℕ) (H : Finset Owner) :
    prune label d H⊆H := by
  intro e he
  exact (Finset.mem_filter.mp he).1

theorem prune_preserves_feasible (label : Occurrence T→Owner) (d : ℕ)
    {S H : Finset Owner} (hSH : S⊆H)
    (hS : ∀ e∈S,2*d≤goodDouble label S e) :
    S⊆prune label d H := by
  intro e he
  exact Finset.mem_filter.mpr ⟨hSH he,(hS e he).trans (goodDouble_mono label e hSH)⟩

theorem prune_eq_iff (label : Occurrence T→Owner) (d : ℕ) (H : Finset Owner) :
    prune label d H=H ↔ ∀ e∈H,2*d≤goodDouble label H e := by
  constructor
  · intro h e he
    have hp : e∈prune label d H := h.symm ▸ he
    exact (Finset.mem_filter.mp hp).2
  · intro h
    apply Finset.Subset.antisymm (prune_subset label d H)
    intro e he
    exact Finset.mem_filter.mpr ⟨he,h e he⟩

def pruneIter (label : Occurrence T→Owner) (d : ℕ) :
    ℕ→Finset Owner→Finset Owner
  | 0,H=>H
  | n+1,H=>pruneIter label d n (prune label d H)

theorem pruneIter_preserves_feasible (label : Occurrence T→Owner) (d n : ℕ)
    {S H : Finset Owner} (hSH : S⊆H)
    (hS : ∀ e∈S,2*d≤goodDouble label S e) :
    S⊆pruneIter label d n H := by
  induction n generalizing H with
  | zero => exact hSH
  | succ n ih =>
    exact ih (prune_preserves_feasible label d hSH hS)

theorem pruneIter_count_mono (label : Occurrence T→Owner) (d n : ℕ)
    {S H : Finset Owner} (hSH : S⊆H)
    (hS : ∀ e∈S,2*d≤goodDouble label S e) :
    ∀ e,goodDouble label S e≤goodDouble label (pruneIter label d n H) e := by
  intro e
  exact goodDouble_mono label e (pruneIter_preserves_feasible label d n hSH hS)

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPGoodSpokeFinite
