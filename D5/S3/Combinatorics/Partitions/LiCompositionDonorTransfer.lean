/- GID: D5/S3/Combinatorics/Partitions/LiCompositionDonorTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Partitions/LiCompositionDonorTransfer
   mirror-E: none(waiver:explicit-marked-composition-injection)
   anchors: []
   utility: none
   digest: Exact marked lower-tail transfer bound for actual fixed-length positive composition maximum counts. -/
import D5.S3.Combinatorics.Partitions.LiCompositionModeRefutation
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace D5.S3.Combinatorics.Partitions.LiCompositionDonorTransfer
open LiCompositionModeRefutation
set_option autoImplicit false

/-- A positive composition in coordinate form, with a selected capped
maximal part and a selected other part able to give one unit. The donor
index is in the actual complement of the selected maximum. -/
structure MarkedTransfer (n total bound : ℕ) where
  x : Fin (n+1) → ℕ
  receiver : Fin (n+1)
  donorIndex : Fin n
  positive : ∀ i, 0<x i
  sum_eq : ∑ i, x i = total
  capped : ∀ i, x i≤bound
  receiver_eq : x receiver=bound
  donor_gt : 1<x (receiver.succAbove donorIndex)

private def give {n total bound : ℕ} (a : MarkedTransfer n total bound)
    (i : Fin (n+1)) : ℕ :=
  if i=a.receiver then a.x i+1
  else if i=a.receiver.succAbove a.donorIndex then a.x i-1 else a.x i

private theorem give_receiver {n total bound : ℕ} (a : MarkedTransfer n total bound) :
    give a a.receiver=bound+1 := by simp [give,a.receiver_eq]

private theorem give_other {n total bound : ℕ} (a : MarkedTransfer n total bound)
    (i : Fin (n+1)) (hi : i≠a.receiver) : give a i≤bound := by
  unfold give
  rw [if_neg hi]
  split
  · exact le_trans (Nat.sub_le _ _) (a.capped i)
  · exact a.capped i

private theorem give_positive {n total bound : ℕ} (a : MarkedTransfer n total bound)
    (i : Fin (n+1)) : 0<give a i := by
  unfold give
  split
  · omega
  · split
    · rename_i h
      rw [h]
      have := a.donor_gt
      omega
    · exact a.positive i

private theorem give_sum {n total bound : ℕ} (a : MarkedTransfer n total bound) :
    ∑ i, give a i=total := by
  have he (i : Fin (n+1)) :
      give a i+(if i=a.receiver.succAbove a.donorIndex then 1 else 0) =
      a.x i+(if i=a.receiver then 1 else 0) := by
    by_cases hj : i=a.receiver
    · subst i
      simp [give,Fin.ne_succAbove]
    · by_cases hd : i=a.receiver.succAbove a.donorIndex
      · have hp := a.positive i
        simp only [give, if_neg hj, if_pos hd]
        omega
      · simp [give,hj,hd]
  have hsum : (∑ i : Fin (n+1), (give a i+(if i=a.receiver.succAbove a.donorIndex then 1 else 0))) =
      ∑ i : Fin (n+1), (a.x i+(if i=a.receiver then 1 else 0)) :=
    Finset.sum_congr rfl (fun i _ => he i)
  simp [Finset.sum_add_distrib] at hsum
  rw [a.sum_eq] at hsum
  omega

private def targetComposition {n total bound : ℕ} (a : MarkedTransfer n total bound) :
    Composition total where
  blocks := List.ofFn (give a)
  blocks_pos := by
    intro x hx
    obtain ⟨i,hi⟩ := (List.mem_ofFn' (give a) x).mp hx
    rw [←hi]
    exact give_positive a i
  blocks_sum := by rw [List.sum_ofFn,give_sum]

private theorem target_length {n total bound : ℕ} (a : MarkedTransfer n total bound) :
    (targetComposition a).length=n+1 := by
  simp [targetComposition,Composition.length]

private theorem target_maximum {n total bound : ℕ} (a : MarkedTransfer n total bound) :
    largestPart (targetComposition a)=bound+1 := by
  unfold largestPart targetComposition
  change (List.ofFn (give a)).foldr max 0=bound+1
  apply le_antisymm
  · apply List.max_le_of_forall_le
    intro x hx
    obtain ⟨i,hi⟩ := (List.mem_ofFn' (give a) x).mp hx
    rw [←hi]
    by_cases h : i=a.receiver
    · subst i
      rw [give_receiver]
    · exact Nat.le_succ_of_le (give_other a i h)
  · apply List.le_max_of_le' 0
      ((List.mem_ofFn' (give a) (give a a.receiver)).mpr ⟨a.receiver,rfl⟩)
    rw [give_receiver]

private def markedMap {n total bound : ℕ} (a : MarkedTransfer n total bound) :
    {c : Composition total // c.length=n+1 ∧ largestPart c=bound+1} × Fin n :=
  (⟨targetComposition a,target_length a,target_maximum a⟩,a.donorIndex)

private theorem markedMap_injective (n total bound : ℕ) :
    Function.Injective (@markedMap n total bound) := by
  intro a b h
  have hd : a.donorIndex=b.donorIndex := congrArg Prod.snd h
  have hc : targetComposition a=targetComposition b :=
    congrArg (fun p => p.1.val) h
  have hg : give a=give b :=
    List.ofFn_injective (congrArg Composition.blocks hc)
  have hj : a.receiver=b.receiver := by
    by_contra hne
    have h₁ := give_receiver a
    have h₂ := give_other b a.receiver hne
    rw [hg] at h₁
    omega
  have hx : a.x=b.x := by
    funext i
    have he := congrFun hg i
    have hp := a.positive i
    have hp' := b.positive i
    by_cases hi : i=b.receiver
    · simp only [give, hj, hd, if_pos hi] at he
      omega
    · by_cases hD : i=b.receiver.succAbove b.donorIndex
      · simp only [give, hj, hd, if_neg hi, if_pos hD] at he
        omega
      · simp only [give, hj, hd, if_neg hi, if_neg hD] at he
        exact he
  cases a
  cases b
  simp_all

/-- Exact donor double-counting for Li's actual positive composition
maximum count. Each capped input with a marked maximal part and an
eligible distinct donor produces a unique larger maximum. An output
has at most n possible donor indices (length n+1), not n+1. This is the
finite lower-tail injection behind eventual unimodality; it is not a
native proof of the asymptotic central profile. -/
theorem actual_marked_donor_bound (n total bound : ℕ) :
    Nat.card (MarkedTransfer n total bound) ≤
      n * count (n+1) total (bound+1) := by
  have h := Nat.card_le_card_of_injective (@markedMap n total bound) (markedMap_injective n total bound)
  rw [Nat.card_prod,Nat.card_fin] at h
  simpa [count,Nat.mul_comm] using h

end D5.S3.Combinatorics.Partitions.LiCompositionDonorTransfer
