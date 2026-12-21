/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathWordFibres
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/PathWordFibres
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: The path to word map preserves the number of south steps and the ranked or unranked endpoint condition. -/

import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.PathBlocks
import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.SignedWords

/-! The path to word map preserves the number of south steps and the ranked or unranked endpoint condition. -/

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset BigOperators PathBlock

def reserved : Option ℕ → Finset Bool
  | none => {false}
  | some _ => univ

def targetHeight : Option ℕ → ℕ
  | none => 1
  | some t => t + 1

theorem targetHeight_pos (rank : Option ℕ) : 0 < targetHeight rank := by
  cases rank <;> simp [targetHeight]

abbrev NegativeCounts (K h : ℕ) := Fin ((K-h)/2+1)

abbrev WordFibres (m K : ℕ) (rank : Option ℕ) :=
  Σ j : NegativeCounts K (targetHeight rank),
    RestrictedWord (m+1) K j.val (K-targetHeight rank-2*j.val) (reserved rank)

private theorem positive_iff {m K j L : ℕ} (b : Word (m+1) K j L) :
    Positive b ↔ ∀ q, 0 < q → q ≤ m+1 →
      0 < ∑ i with i.val < q, (b.val i).increment :=
  (positive_cycle_prefix b.val (by omega)).symm.trans (positive_indexed b.val)

private theorem lastIndex_succ (m : ℕ) : lastIndex (m+1) = Fin.last m := by
  apply Fin.ext
  simp [lastIndex]

private theorem reserved_iff (rank : Option ℕ) (b : Block) :
    (∀ c ∈ reserved rank, coordinate b c = 0) ↔
      b.y = 0 ∧ (∀ t ∈ rank, b.x = 0) := by
  cases rank with
  | none => simp [reserved, coordinate]
  | some t => simp [reserved, coordinate, Bool.forall_bool, and_comm]

private theorem finish_iff (rank : Option ℕ) (b : Fin (m+1) → Block) :
    IndexedOK m K rank b ↔
      (∀ q, 0 < q → q ≤ m+1 → 0 < ∑ i with i.val < q, (b i).increment) ∧
      (∑ i, (b i).vertical.used) = K ∧
      (∀ c ∈ reserved rank, coordinate (b (Fin.last m)) c = 0) ∧
      (∑ i, (b i).increment) = (targetHeight rank : ℤ) := by
  rw [reserved_iff]
  cases rank <;> simp [IndexedOK, targetHeight, and_assoc, Nat.cast_add]

private def toWordFibres (m K : ℕ) (rank : Option ℕ)
    (b : IndexedWords m K rank) : WordFibres m K rank := by
  have hb := (finish_iff rank b.val).mp b.property
  let j := ∑ i, (b.val i).vertical.negative
  let L := ∑ i, (b.val i).loss
  have bal := block_balance b.val
  rw [hb.2.1, hb.2.2.2] at bal
  change (targetHeight rank : ℤ) = (K : ℤ) - 2*(j : ℤ) - (L : ℤ) at bal
  have hL : L = K-targetHeight rank-2*j := by omega
  let w : Word (m+1) K j (K-targetHeight rank-2*j) := ⟨b.val,hb.2.1,rfl,hL⟩
  refine ⟨⟨j,by omega⟩,⟨⟨w,(positive_iff w).mpr hb.1⟩,?_⟩⟩
  simpa only [lastIndex_succ] using hb.2.2.1

private def ofWordFibres (m K : ℕ) (rank : Option ℕ)
    (hK : targetHeight rank ≤ K) (a : WordFibres m K rank) : IndexedWords m K rank := by
  let w := a.2.val.val
  refine ⟨w.val, (finish_iff rank w.val).mpr ⟨(positive_iff w).mp a.2.val.property,
    w.property.1, ?_, ?_⟩⟩
  · simpa only [lastIndex_succ] using a.2.property
  · rw [word_height w]
    have hj := a.1.isLt
    change a.1.val < (K-targetHeight rank)/2+1 at hj
    omega

private theorem fibres_ext {m K : ℕ} {rank : Option ℕ}
    {a b : WordFibres m K rank} (hj : a.1 = b.1)
    (hb : a.2.val.val.val = b.2.val.val.val) : a = b := by
  rcases a with ⟨i,a⟩
  rcases b with ⟨j,b⟩
  dsimp at hj
  cases hj
  exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext (Subtype.ext hb)))

/-- Partition a positive indexed word by its actual number of south steps. -/
def indexedFibresEquiv (m K : ℕ) (rank : Option ℕ) (hK : targetHeight rank ≤ K) :
    IndexedWords m K rank ≃ WordFibres m K rank where
  toFun := toWordFibres m K rank
  invFun := ofWordFibres m K rank hK
  left_inv _ := Subtype.ext rfl
  right_inv a :=
    fibres_ext (Fin.ext a.2.val.val.property.2.1) rfl

@[instance_reducible] noncomputable def indexedFintype (m K : ℕ) (rank : Option ℕ) (hK : targetHeight rank ≤ K) :
    Fintype (IndexedWords m K rank) :=
  Fintype.ofEquiv _ (indexedFibresEquiv m K rank hK).symm

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset PathBlock

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
open Finset BigOperators PathBlock

def rankedBracket (n m t j : ℕ) : ℤ :=
  let U := n+m-t-j-1
  let L := n-m-t-2*j
  ((t : ℤ)+1) * Nat.choose U L -
    2 * (if L = 0 then 0 else (Nat.choose U (L-1) : ℤ))

def unrankedBracket (n m j : ℕ) : ℤ :=
  (Nat.choose (n+m-j) (2*m+j) : ℤ) - Nat.choose (n+m-j) (2*m+j+1)

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
