/- GID: D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/ExclusionAllocations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/InversionSeq/KangKimKimSeo/ExclusionAllocations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/kang2026avoiding]
   utility: none
   digest: Selected empty slots give smaller positive words, with a stars and bars model for their allocations. -/

import D5.S3.Combinatorics.InversionSeq.KangKimKimSeo.MarkedRotations
import Mathlib.Data.Finset.Sort

/-! Selected empty slots give smaller positive words, with a stars and bars model for their allocations. -/

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

variable {N K j L : ℕ} [NeZero N]

def lastIndex (N : ℕ) [NeZero N] : Fin N := ⟨N-1, by have := NeZero.pos N; omega⟩

def coordinate (b : Block) (c : Bool) : ℕ := if c then b.x else b.y

def available (b : Word N K j L) (R : Finset Bool) : Finset Bool :=
  R.filter (fun c => 0 < coordinate (b.val (lastIndex N)) c)

private theorem bool_card (T : Finset Bool) :
    T.card = (if true ∈ T then 1 else 0) + (if false ∈ T then 1 else 0) := by
  classical
  have e : univ.filter (fun c : Bool => c ∈ T) = T := by ext; simp
  calc
    T.card = (univ.filter (fun c : Bool => c ∈ T)).card := congrArg Finset.card e.symm
    _ = (if true ∈ T then 1 else 0) + (if false ∈ T then 1 else 0) := by
      rw [card_filter, Fintype.sum_bool]

def lowerBlock (b : Block) (T : Finset Bool) : Block :=
  ⟨b.vertical, b.x - (if true ∈ T then 1 else 0), b.y - (if false ∈ T then 1 else 0)⟩

def raiseBlock (b : Block) (T : Finset Bool) : Block :=
  ⟨b.vertical, b.x + (if true ∈ T then 1 else 0), b.y + (if false ∈ T then 1 else 0)⟩

private theorem lower_raise (b : Block) (T : Finset Bool) : lowerBlock (raiseBlock b T) T = b := by
  cases b
  simp [lowerBlock, raiseBlock]

private theorem raise_lower (b : Block) (T : Finset Bool)
    (h : ∀ c ∈ T, 0 < coordinate b c) : raiseBlock (lowerBlock b T) T = b := by
  cases b with
  | mk v x y =>
    have hx := h true
    have hy := h false
    simp [coordinate] at hx hy
    have ex : x - (if true ∈ T then 1 else 0) + (if true ∈ T then 1 else 0) = x := by
      by_cases ht : true ∈ T <;> simp [ht] at *; omega
    have ey : y - (if false ∈ T then 1 else 0) + (if false ∈ T then 1 else 0) = y := by
      by_cases hf : false ∈ T <;> simp [hf] at *; omega
    simp only [lowerBlock, raiseBlock, ex, ey]

private theorem raise_loss (b : Block) (T : Finset Bool) :
    (raiseBlock b T).loss = b.loss + T.card := by
  rw [bool_card]
  simp only [raiseBlock, Block.loss]
  omega

private theorem lower_loss (b : Block) (T : Finset Bool)
    (h : ∀ c ∈ T, 0 < coordinate b c) :
    (lowerBlock b T).loss + T.card = b.loss := by
  have he := raise_loss (lowerBlock b T) T
  rw [raise_lower b T h] at he
  exact he.symm

def lowerWordFun (b : Word N K j L) (T : Finset Bool) : Fin N → Block :=
  fun i => if i = lastIndex N then lowerBlock (b.val i) T else b.val i

def raiseWordFun (b : Word N K j L) (T : Finset Bool) : Fin N → Block :=
  fun i => if i = lastIndex N then raiseBlock (b.val i) T else b.val i

theorem lowerWord_loss (b : Word N K j L) (T : Finset Bool)
    (h : ∀ c ∈ T, 0 < coordinate (b.val (lastIndex N)) c) :
    (∑ i, (lowerWordFun b T i).loss) + T.card = L := by
  have he : ∀ i : Fin N, (lowerWordFun b T i).loss +
      (if i = lastIndex N then T.card else 0) = (b.val i).loss := by
    intro i
    by_cases hi : i = lastIndex N
    · subst i
      simpa [lowerWordFun] using lower_loss (b.val (lastIndex N)) T h
    · simp [lowerWordFun, hi]
  have hs := sum_congr (s₁ := (univ : Finset (Fin N))) rfl (fun i _ => he i)
  rw [sum_add_distrib, b.property.2.2] at hs
  simpa using hs

private theorem raiseWord_loss (b : Word N K j L) (T : Finset Bool) :
    (∑ i, (raiseWordFun b T i).loss) = L + T.card := by
  have he : ∀ i : Fin N, (raiseWordFun b T i).loss =
      (b.val i).loss + (if i = lastIndex N then T.card else 0) := by
    intro i
    by_cases hi : i = lastIndex N
    · subst i
      simpa [raiseWordFun] using raise_loss (b.val (lastIndex N)) T
    · simp [raiseWordFun, hi]
  simp_rw [he]
  rw [sum_add_distrib, b.property.2.2]
  simp

def lowerWord (b : Word N K j L) (T : Finset Bool)
    (h : ∀ c ∈ T, 0 < coordinate (b.val (lastIndex N)) c) : Word N K j (L-T.card) :=
  ⟨lowerWordFun b T, by
    have hv : ∀ i, (lowerWordFun b T i).vertical = (b.val i).vertical := by
      intro i
      by_cases hi : i = lastIndex N <;> simp [lowerWordFun, hi, lowerBlock]
    refine ⟨by simp [hv, b.property.1], by simp [hv, b.property.2.1], ?_⟩
    have := lowerWord_loss b T h
    omega⟩

def raiseWord (b : Word N K j L) (T : Finset Bool) : Word N K j (L+T.card) :=
  ⟨raiseWordFun b T, by
    have hv : ∀ i, (raiseWordFun b T i).vertical = (b.val i).vertical := by
      intro i
      by_cases hi : i = lastIndex N <;> simp [raiseWordFun, hi, raiseBlock]
    exact ⟨by simp [hv, b.property.1], by simp [hv, b.property.2.1], raiseWord_loss b T⟩⟩

private theorem raise_available (b : Word N K j L) (T : Finset Bool) :
    ∀ c ∈ T, 0 < coordinate (raiseWord b T |>.val (lastIndex N)) c := by
  intro c hc
  cases c <;> simp [raiseWord, raiseWordFun, raiseBlock, coordinate, hc]

private theorem positive_of_prefix (b : Word N K j L)
    (hh : 0 < (K : ℤ)-2*j-L)
    (h : ∀ k, k+1 < N → 0 < ∑ i ∈ range (k+1),
      (b.val ⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩).increment) : Positive b := by
  intro k hk
  have hk' := mem_range.mp hk
  by_cases hlt : k+1 < N
  · exact h k hlt
  · have he : k+1 = N := by omega
    rw [he]
    rw [← word_height b] at hh
    rw [sum_fin_eq_sum_range] at hh
    convert hh using 1
    apply sum_congr rfl
    intro i hi
    simp [mem_range.mp hi, Nat.mod_eq_of_lt (mem_range.mp hi)]

private theorem lower_prefix (b : Word N K j L) (T : Finset Bool)
    (h : ∀ c ∈ T, 0 < coordinate (b.val (lastIndex N)) c)
    (k : ℕ) (hk : k+1 < N) :
    (∑ i ∈ range (k+1), ((lowerWord b T h).val ⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩).increment)
      = ∑ i ∈ range (k+1), (b.val ⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩).increment := by
  apply sum_congr rfl
  intro i hi
  have hil := mem_range.mp hi
  have hin : i < N := by omega
  have hne : (⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) ≠ lastIndex N := by
    intro e
    have ee := congrArg Fin.val e
    simp [lastIndex, Nat.mod_eq_of_lt hin] at ee
    omega
  simp [lowerWord, lowerWordFun, hne]

private theorem raise_prefix (b : Word N K j L) (T : Finset Bool)
    (k : ℕ) (hk : k+1 < N) :
    (∑ i ∈ range (k+1), ((raiseWord b T).val ⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩).increment)
      = ∑ i ∈ range (k+1), (b.val ⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩).increment := by
  apply sum_congr rfl
  intro i hi
  have hil := mem_range.mp hi
  have hin : i < N := by omega
  have hne : (⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) ≠ lastIndex N := by
    intro e
    have ee := congrArg Fin.val e
    simp [lastIndex, Nat.mod_eq_of_lt hin] at ee
    omega
  simp [raiseWord, raiseWordFun, hne]

abbrev SelectedPositive (N K j L : ℕ) [NeZero N] (T : Finset Bool) :=
  {b : PositiveWord N K j L // ∀ c ∈ T, 0 < coordinate (b.val.val (lastIndex N)) c}

noncomputable instance (T : Finset Bool) : Fintype (SelectedPositive N K j L T) :=
  Fintype.ofFinite _

/-- Subtract one from exactly the selected final coordinates. Raising those
coordinates is its inverse, with the last prefix checked by the total height. -/
def decrementEquiv (T : Finset Bool) (hT : T.card ≤ L)
    (hh : 0 < (K : ℤ)-2*j-L) :
    SelectedPositive N K j L T ≃ PositiveWord N K j (L-T.card) where
  toFun b := ⟨lowerWord b.val.val T b.property, by
    apply positive_of_prefix
    · omega
    · intro k hk
      rw [lower_prefix _ _ _ _ hk]
      exact b.val.property k (mem_range.mpr (by omega))⟩
  invFun b := by
    let a : Word N K j L := ⟨(raiseWord b.val T).val,
      (raiseWord b.val T).property.1, (raiseWord b.val T).property.2.1,
      by rw [(raiseWord b.val T).property.2.2]; omega⟩
    refine ⟨⟨a, ?_⟩, ?_⟩
    · apply positive_of_prefix _ hh
      intro k hk
      change 0 < ∑ i ∈ range (k+1), ((raiseWord b.val T).val ⟨i%N, Nat.mod_lt _ (NeZero.pos N)⟩).increment
      rw [raise_prefix _ _ _ hk]
      exact b.property k (mem_range.mpr (by omega))
    · exact raise_available b.val T
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i = lastIndex N
    · subst i
      simpa [lowerWord, raiseWord, lowerWordFun, raiseWordFun] using
        raise_lower (b.val.val.val (lastIndex N)) T b.property
    · simp [lowerWord, raiseWord, lowerWordFun, raiseWordFun, hi]
  right_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : i = lastIndex N
    · subst i
      simpa [lowerWord, raiseWord, lowerWordFun, raiseWordFun] using
        lower_raise (b.val.val (lastIndex N)) T
    · simp [lowerWord, raiseWord, lowerWordFun, raiseWordFun, hi]

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

variable {N K j L : ℕ} [NeZero N]

abbrev RestrictedWord (N K j L : ℕ) [NeZero N] (R : Finset Bool) :=
  {b : PositiveWord N K j L // ∀ c ∈ R, coordinate (b.val.val (lastIndex N)) c = 0}

noncomputable instance (R : Finset Bool) : Fintype (RestrictedWord N K j L R) :=
  Fintype.ofFinite _

theorem available_empty_iff (b : Word N K j L) (R : Finset Bool) :
    available b R = ∅ ↔ ∀ c ∈ R, coordinate (b.val (lastIndex N)) c = 0 := by
  simp [available, Finset.eq_empty_iff_forall_notMem]

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

abbrev Allocation (α : Type) [Fintype α] (L : ℕ) :=
  {f : α → ℕ // ∑ i, f i = L}

/-- A box allocation is represented by its multiset of box labels, with
one copy of a label for each unit in the corresponding box. -/
noncomputable def allocationEquiv {α : Type} [Fintype α] (L : ℕ) :
    Allocation α L ≃ Sym α L := by
  classical
  let m (f : α → ℕ) : Multiset α := ∑ i, Multiset.replicate (f i) i
  have hm (f : α → ℕ) : (m f).card = ∑ i, f i := by
    simp [m, Multiset.card_sum]
  have hcount (f : α → ℕ) (a : α) : (m f).count a = f a := by
    simp [m, Multiset.count_sum', Multiset.count_replicate]
  exact {
    toFun := fun f => ⟨m f.val, (hm f.val).trans f.property⟩
    invFun := fun s => ⟨fun i => s.val.count i,
      (Multiset.sum_count_eq_card (s := univ) (fun _ _ => mem_univ _)).trans s.property⟩
    left_inv := fun f => Subtype.ext (funext (hcount f.val))
    right_inv := fun s => Subtype.ext (Multiset.ext.mpr (hcount _)) }

noncomputable instance {α : Type} [Fintype α] (L : ℕ) : Fintype (Allocation α L) := by
  classical
  exact Fintype.ofEquiv (Sym α L) (allocationEquiv L).symm

abbrev Tags (N K j : ℕ) :=
  Σ A : (univ : Finset (Fin N)).powersetCard K, A.val.powersetCard j

abbrev Coordinates {N K j : ℕ} (t : Tags N K j) :=
  (Fin N × Bool) ⊕ t.2.val

def usedPositions {N : ℕ} (b : Fin N → Block) : Finset (Fin N) :=
  univ.filter (fun i => (b i).vertical.used = 1)

def negativePositions {N : ℕ} (b : Fin N → Block) : Finset (Fin N) :=
  univ.filter (fun i => (b i).vertical.negative = 1)

private theorem card_usedPositions {N : ℕ} (b : Fin N → Block) :
    (usedPositions b).card = ∑ i, (b i).vertical.used := by
  rw [usedPositions, card_filter]
  apply sum_congr rfl
  intro i _
  cases h : (b i).vertical <;> simp [Vertical.used]

private theorem card_negativePositions {N : ℕ} (b : Fin N → Block) :
    (negativePositions b).card = ∑ i, (b i).vertical.negative := by
  rw [negativePositions, card_filter]
  apply sum_congr rfl
  intro i _
  cases h : (b i).vertical <;> simp [Vertical.negative]

private theorem negative_subset_used {N : ℕ} (b : Fin N → Block) :
    negativePositions b ⊆ usedPositions b := by
  intro i hi
  simp [negativePositions, usedPositions] at *
  cases h : (b i).vertical <;> simp [h, Vertical.used, Vertical.negative] at *

def tagsOf {N K j L : ℕ} (b : Word N K j L) : Tags N K j :=
  ⟨⟨usedPositions b.val, mem_powersetCard.mpr ⟨subset_univ _,
    (card_usedPositions b.val).trans b.property.1⟩⟩,
    ⟨negativePositions b.val, mem_powersetCard.mpr ⟨negative_subset_used b.val,
      (card_negativePositions b.val).trans b.property.2.1⟩⟩⟩

private theorem slack_sum {N : ℕ} (b : Fin N → Block) :
    ∑ i : negativePositions b, (b i.val).vertical.slack = ∑ i, (b i).vertical.slack := by
  classical
  change (∑ i ∈ (negativePositions b).attach, (b i.val).vertical.slack) = _
  rw [sum_attach (f := fun i => (b i).vertical.slack), negativePositions, sum_filter]
  apply sum_congr rfl
  intro i _
  cases h : (b i).vertical <;> simp [Vertical.negative, Vertical.slack]

noncomputable def allocationsOf {N K j L : ℕ} (b : Word N K j L) :
    Allocation (Coordinates (tagsOf b)) L :=
  ⟨fun c => match c with
    | .inl (i, c) => coordinate (b.val i) c
    | .inr i => (b.val i.val).vertical.slack,
    by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, coordinate, Bool.false_eq_true, ↓reduceIte]
      change (∑ i, ((b.val i).x + (b.val i).y)) +
        (∑ i : negativePositions b.val, (b.val i.val).vertical.slack) = L
      rw [slack_sum, ← sum_add_distrib]
      refine Eq.trans ?_ b.property.2.2
      apply sum_congr rfl
      intro i _
      unfold Block.loss
      omega⟩

def reconstructBlock {N K j : ℕ} (t : Tags N K j) (f : Coordinates t → ℕ)
    (i : Fin N) : Block :=
  ⟨if hi : i ∈ t.2.val then .south (f (.inr ⟨i, hi⟩))
    else if i ∈ t.1.val then .north else .absent,
    f (.inl (i, true)), f (.inl (i, false))⟩

private theorem reconstruct_used {N K j : ℕ} (t : Tags N K j) (f : Coordinates t → ℕ) :
    usedPositions (reconstructBlock t f) = t.1.val := by
  ext i
  simp only [usedPositions, mem_filter, mem_univ, true_and]
  have hs := (mem_powersetCard.mp t.2.property).1
  by_cases hi : i ∈ t.2.val
  · simp [reconstructBlock, hi, Vertical.used, hs hi]
  · by_cases hu : i ∈ t.1.val <;> simp [reconstructBlock, hi, hu, Vertical.used]

private theorem reconstruct_negative {N K j : ℕ} (t : Tags N K j) (f : Coordinates t → ℕ) :
    negativePositions (reconstructBlock t f) = t.2.val := by
  ext i
  simp only [negativePositions, mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ t.2.val
  · simp [reconstructBlock, hi, Vertical.negative]
  · by_cases hu : i ∈ t.1.val <;> simp [reconstructBlock, hi, hu, Vertical.negative]

private theorem reconstruct_slack {N K j : ℕ} (t : Tags N K j) (f : Coordinates t → ℕ) :
    (∑ i, (reconstructBlock t f i).vertical.slack) = ∑ i : t.2.val, f (.inr i) := by
  classical
  let b := reconstructBlock t f
  have he : (∑ i, (b i).vertical.slack) =
      ∑ i : t.2.val, (b i.val).vertical.slack := by
    have hr := (slack_sum b).symm
    rw [show negativePositions b = t.2.val from reconstruct_negative t f] at hr
    exact hr
  rw [he]
  apply sum_congr rfl
  intro i _
  simp [b, reconstructBlock, i.property, Vertical.slack]

def reconstructWord {N K j L : ℕ} (t : Tags N K j) (f : Allocation (Coordinates t) L) :
    Word N K j L :=
  ⟨reconstructBlock t f.val, by
    refine ⟨?_,?_,?_⟩
    · rw [← card_usedPositions, reconstruct_used]
      exact (mem_powersetCard.mp t.1.property).2
    · rw [← card_negativePositions, reconstruct_negative]
      exact (mem_powersetCard.mp t.2.property).2
    · have hf := f.property
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hf
      simp only [Fintype.sum_bool] at hf
      refine Eq.trans ?_ hf
      simp only [Block.loss]
      -- split the two ordinary and one vertical contribution
      rw [sum_add_distrib]
      congr 1
      exact reconstruct_slack t f.val⟩

private theorem tags_reconstruct {N K j L : ℕ} (t : Tags N K j) (f : Allocation (Coordinates t) L) :
    tagsOf (reconstructWord t f) = t := by
  have ha : (tagsOf (reconstructWord t f)).1 = t.1 := Subtype.ext (reconstruct_used t f.val)
  apply Sigma.ext ha
  apply (Subtype.heq_iff_coe_eq (fun a => by rw [ha])).mpr
  exact reconstruct_negative t f.val

private theorem reconstruct_injective {N K j L : ℕ} :
    Function.Injective (fun a : (Σ t : Tags N K j, Allocation (Coordinates t) L) =>
      reconstructWord a.1 a.2) := by
  rintro ⟨t,f⟩ ⟨u,g⟩ he
  have ht : t = u := by
    have h := congrArg tagsOf he
    simpa only [tags_reconstruct] using h
  subst u
  have hg : f = g := by
    apply Subtype.ext
    funext c
    cases c with
    | inl c =>
      rcases c with ⟨i,c⟩
      cases c
      · exact congrArg (fun b : Word N K j L => (b.val i).y) he
      · exact congrArg (fun b : Word N K j L => (b.val i).x) he
    | inr i =>
      have h := congrArg (fun b : Word N K j L => (b.val i.val).vertical.slack) he
      simpa [reconstructWord, reconstructBlock, i.property, Vertical.slack] using h
  subst g
  rfl

private theorem reconstruct_read {N K j L : ℕ} (b : Word N K j L) :
    reconstructWord (tagsOf b) (allocationsOf b) = b := by
  apply Subtype.ext
  funext i
  have hu : i ∈ (tagsOf b).1.val ↔ (b.val i).vertical.used = 1 := by
    change i ∈ usedPositions b.val ↔ _
    simp only [usedPositions, mem_filter, mem_univ, true_and]
  have hn : i ∈ (tagsOf b).2.val ↔ (b.val i).vertical.negative = 1 := by
    change i ∈ negativePositions b.val ↔ _
    simp only [negativePositions, mem_filter, mem_univ, true_and]
  cases h : b.val i with
  | mk v x y =>
    cases v <;> simp [h, Vertical.negative, Vertical.used] at hn hu
    all_goals simp [reconstructWord, reconstructBlock, allocationsOf, coordinate, h, hn, hu, Vertical.slack]

/-- Split the actual block word into vertical-position sets and distance allocations. -/
noncomputable def wordAllocationEquiv {N K j L : ℕ} :
    Word N K j L ≃ (Σ t : Tags N K j, Allocation (Coordinates t) L) where
  toFun b := ⟨tagsOf b, allocationsOf b⟩
  invFun a := reconstructWord a.1 a.2
  left_inv := reconstruct_read
  right_inv a := reconstruct_injective (reconstruct_read (reconstructWord a.1 a.2))

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

open Finset BigOperators
namespace D5.S3.Combinatorics.InversionSeq.KangKimKimSeo

/-- The i-th star is placed at its (zero-based) box index plus i.
Repeated box labels become distinct positions. -/
def starIndex {q k : ℕ} (s : Sym (Fin q) k) (i : Fin k) : Fin (q+k-1) :=
  let a := s.val.sort[i.val]'(by rw [Multiset.length_sort, s.property]; exact i.isLt)
  ⟨a.val+i.val, by have := a.isLt; have := i.isLt; omega⟩

private theorem starIndex_strict {q k : ℕ} (s : Sym (Fin q) k) :
    StrictMono (starIndex s) := by
  intro i j hij
  have hsort := List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s.val (· ≤ ·))
  have h := hsort i.val j.val (by rw [Multiset.length_sort, s.property]; exact i.isLt)
    (by rw [Multiset.length_sort, s.property]; exact j.isLt) hij
  change _ + i.val < _ + j.val
  exact Nat.add_lt_add_of_le_of_lt h hij

def starPositions {q k : ℕ} (s : Sym (Fin q) k) :
    (univ : Finset (Fin (q+k-1))).powersetCard k :=
  ⟨univ.image (starIndex s), mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_image_of_injective _ (starIndex_strict s).injective, card_univ, Fintype.card_fin]⟩⟩

private theorem starPositions_injective {q k : ℕ} : Function.Injective (@starPositions q k) := by
  intro s t h
  have hset : (starPositions s).val = (starPositions t).val := congrArg Subtype.val h
  have hi (s : Sym (Fin q) k) : starIndex s = (starPositions s).val.orderEmbOfFin
      (mem_powersetCard.mp (starPositions s).property).2 :=
    orderEmbOfFin_unique _ (fun i => mem_image.mpr ⟨i, mem_univ _, rfl⟩) (starIndex_strict s)
  have he : ∀ i, starIndex s i = starIndex t i := by
    intro i
    have ht : starIndex t = (starPositions s).val.orderEmbOfFin
        (mem_powersetCard.mp (starPositions s).property).2 :=
      orderEmbOfFin_unique _ (fun j => by rw [hset]; exact mem_image.mpr ⟨j, mem_univ _, rfl⟩)
        (starIndex_strict t)
    exact congrFun ((hi s).trans ht.symm) i
  have hl : s.val.sort = t.val.sort := by
    apply List.ext_getElem
    · rw [Multiset.length_sort, Multiset.length_sort, s.property, t.property]
    · intro n hs ht
      have hn : n < k := by rwa [Multiset.length_sort, s.property] at hs
      have e := congrArg Fin.val (he ⟨n, hn⟩)
      apply Fin.ext
      change (s.val.sort[n]'hs).val + n = (t.val.sort[n]'ht).val + n at e
      omega
  apply Subtype.ext
  have e := congrArg (fun l : List (Fin q) => (l : Multiset (Fin q))) hl
  simpa using e

/-- Stars and bars into actual subsets, using sorted box labels as positions. -/
noncomputable def starsBars {q k : ℕ} :
    Sym (Fin q) k ≃ (univ : Finset (Fin (q+k-1))).powersetCard k :=
  Equiv.ofBijective starPositions (by
    classical
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨starPositions_injective, ?_⟩
    rw [Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_coe, card_powersetCard,
      card_univ, Fintype.card_fin])

end D5.S3.Combinatorics.InversionSeq.KangKimKimSeo
