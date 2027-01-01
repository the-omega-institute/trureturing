/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/EventualLengths
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A large-order fixed-row cutoff and exact minimum for unbounded base orders. -/
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.TranslationRigidity
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths

open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum (Positions CycleLabelAt sideSum signedOffsets shiftedLabels)

private theorem offsetSum_bounds {p L : ℕ} [NeZero L]
    {o : Positions p L → ℤ} (ho : IsConsecutiveLabeling o) (a : ℤ) :
    0 ≤ sideSum 0 o a ∧ sideSum 0 o a ≤ ((p * L : ℕ) : ℤ) * ((p * L : ℕ) : ℤ) := by
  have hcard : (signedOffsets o a).card ≤ p * L := by
    simpa [Positions] using Finset.card_le_univ (signedOffsets o a)
  have bounds (x : Positions p L) : 1 ≤ o x ∧ o x ≤ (p * L : ℕ) := by
    simpa [Positions] using ho.mapsTo (Set.mem_univ x)
  simp only [sideSum, shiftedLabels, Nat.cast_zero, zero_add]
  constructor
  · exact Finset.sum_nonneg fun x _ => le_trans (by decide : (0:ℤ) ≤ 1) (bounds x).1
  · calc
      _ ≤ ∑ _x ∈ signedOffsets o a, ((p * L : ℕ) : ℤ) :=
        Finset.sum_le_sum fun x _ => (bounds x).2
      _ = ((signedOffsets o a).card : ℤ) * ((p * L : ℕ) : ℤ) := by
        simp
      _ ≤ ((p * L : ℕ) : ℤ) * ((p * L : ℕ) : ℤ) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (by positivity)

-- Uses only the shared affine identity from #48557, not another implementation.
theorem stable_of_large_order {p L s n₀ : ℕ} [NeZero L]
    {o : Positions p L → ℤ} (h : CycleLabelAt s n₀ o)
    (large : (p * L) * (p * L) < n₀) :
    TranslationRigidity.StableRows s o := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro a ha
  have hb := (h.2.2 a ha).2
  rw [TranslationRigidity.sideSum_affine n₀ o a,
    TranslationRigidity.sideSum_affine n₀ o (-a)] at hb
  have boundA := offsetSum_bounds h.1 a
  have boundB := offsetSum_bounds h.1 (-a)
  have largeZ : ((p * L : ℕ) : ℤ) * ((p * L : ℕ) : ℤ) < (n₀ : ℤ) := by
    exact_mod_cast large
  have count : ((signedOffsets o a).card : ℤ) =
      ((signedOffsets o (-a)).card : ℤ) := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with hlt | hgt
    · have diff : (1:ℤ) ≤ ((signedOffsets o (-a)).card : ℤ) - ((signedOffsets o a).card : ℤ) := by omega
      have hm : (n₀ : ℤ) ≤ (n₀ : ℤ) *
          (((signedOffsets o (-a)).card : ℤ) - ((signedOffsets o a).card : ℤ)) := by
        simpa using mul_le_mul_of_nonneg_left diff (by positivity : (0:ℤ) ≤ n₀)
      have eq : (n₀ : ℤ) * (((signedOffsets o (-a)).card : ℤ) - ((signedOffsets o a).card : ℤ)) =
          sideSum 0 o a - sideSum 0 o (-a) := by
        linear_combination -hb
      rw [eq] at hm
      omega
    · have diff : (1:ℤ) ≤ ((signedOffsets o a).card : ℤ) - ((signedOffsets o (-a)).card : ℤ) := by omega
      have hm : (n₀ : ℤ) ≤ (n₀ : ℤ) *
          (((signedOffsets o a).card : ℤ) - ((signedOffsets o (-a)).card : ℤ)) := by
        simpa using mul_le_mul_of_nonneg_left diff (by positivity : (0:ℤ) ≤ n₀)
      have eq : (n₀ : ℤ) * (((signedOffsets o a).card : ℤ) - ((signedOffsets o (-a)).card : ℤ)) =
          sideSum 0 o (-a) - sideSum 0 o a := by
        linear_combination hb
      rw [eq] at hm
      omega
  have sums : sideSum 0 o a = sideSum 0 o (-a) := by
    rw [count] at hb
    omega
  exact ⟨by exact_mod_cast count,sums⟩

/-- One sufficiently high-order witness fixes the same rows at all larger orders. -/
private theorem fixed_after_large_order {p L s n₀ : ℕ} [NeZero L]
    {o : Positions p L → ℤ} (h : CycleLabelAt s n₀ o)
    (large : (p * L) * (p * L) < n₀) (n : ℕ) (hn : n₀ ≤ n) :
    CycleLabelAt s n o :=
  TranslationRigidity.cycleLabelAt_of_stable (stable_of_large_order h large)
    (fun a ha => (h.2.2 a ha).1.trans (by exact_mod_cast hn))

/-- At fixed base order n the existing core model agrees with actual attachment. -/
def ActualAt (n p L : ℕ) : Prop :=
  ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ)
      (h : Positions p L → ℤ),
      Fintype.card V = n ∧ Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        WeightedSum.UnshiftedAttachment 3 G g (WeightedSum.cycles p L) h

theorem actualAt_iff (n p L : ℕ) : ActualAt n p L ↔ IsCycleOrnament n p L := by
  constructor
  · rintro ⟨hL,V,_,G,g,h,order,hG,hg,ha⟩
    letI : NeZero L := ⟨by omega⟩
    obtain ⟨o,ho⟩ :=
      (WeightedSum.exists_cycleLabel_iff_attachment hL hG hg).mpr ⟨h,ha⟩
    obtain ⟨e,rfl⟩ := exists_oneBased ho.1
    rw [order] at ho
    exact ⟨hL,e,(cycleLabelAt_iff hL n e).mp ho⟩
  · rintro ⟨hL,e,he⟩
    letI : NeZero L := ⟨by omega⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hg : IsDDMLabeling G g := edgeless_ddm n
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hl : WeightedSum.CycleLabel (Fintype.card (Fin n)) (oneBased e) := by
      simpa [WeightedSum.CycleLabel] using (cycleLabelAt_iff hL n e).mpr he
    obtain ⟨h,hh⟩ := (WeightedSum.exists_cycleLabel_iff_attachment hL hG hg).mp ⟨_,hl⟩
    exact ⟨hL,Fin n,inferInstance,G,g,h,Fintype.card_fin n,hG,hg,hh⟩

def UnboundedOrders (p L : ℕ) : Prop := ∀ N, ∃ n, N ≤ n ∧ IsCycleOrnament n p L

def EventuallyFixed (p L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ e : Fin p × Fin L ≃ Fin (p*L), ∃ N : ℕ,
    ∀ n ≥ N, ThreeAttachments n e (rowWeight e)

/-- Strong graph formulation: one fixed labeling of the cyclic rows attaches
to every actual consecutive DDM-labeled oriented base beyond a threshold. -/
def ActualEventuallyFixed (p L : ℕ) : Prop :=
  ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ o : Positions p L → ℤ, ∃ N : ℕ,
      ∀ (V : Type) [Fintype V] (G : Digraph V) (g : V → ℤ),
        N ≤ Fintype.card V → Std.Asymm G.Adj → IsDDMLabeling G g →
          WeightedSum.UnshiftedAttachment 3 G g (WeightedSum.cycles p L)
            (shiftedLabels (Fintype.card V) o)

private theorem actual_fixed_iff (p L : ℕ) :
    ActualEventuallyFixed p L ↔ EventuallyFixed p L := by
  constructor
  · rintro ⟨hL,o,N,h⟩
    letI : NeZero L := ⟨by omega⟩
    have core (n : ℕ) (hn : N ≤ n) : WeightedSum.CycleLabel n o := by
      let G : Digraph (Fin n) := ⊥
      let g (i : Fin n) : ℤ := i.val + 1
      have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
      have hg : IsDDMLabeling G g := edgeless_ddm n
      have ha := h (Fin n) G g (by simpa using hn) hG hg
      have hc := (WeightedSum.cycleLabelAt_iff_attachment hL hG hg o).mpr ha
      simpa [WeightedSum.CycleLabel] using hc
    obtain ⟨e,he⟩ := exists_oneBased (core N le_rfl).1
    refine ⟨hL,e,N,?_⟩
    intro n hn
    apply (cycleLabelAt_iff hL n e).mp
    rw [he]
    exact core n hn
  · rintro ⟨hL,e,N,h⟩
    letI : NeZero L := ⟨by omega⟩
    refine ⟨hL,oneBased e,N,?_⟩
    intro V inst G g hn hG hg
    exact (WeightedSum.cycleLabelAt_iff_attachment hL hG hg (oneBased e)).mp
      ((cycleLabelAt_iff hL (Fintype.card V) e).mpr (h _ hn))

theorem unbounded_iff_fixed (p L : ℕ) :
    UnboundedOrders p L ↔ EventuallyFixed p L := by
  constructor
  · intro h
    obtain ⟨n₀,hn₀,hL,e,he⟩ := h ((p*L)*(p*L)+1)
    letI : NeZero L := ⟨by omega⟩
    have hLabel := (cycleLabelAt_iff hL n₀ e).mpr he
    refine ⟨hL,e,n₀,fun n hn => (cycleLabelAt_iff hL n e).mp ?_⟩
    exact fixed_after_large_order hLabel (by omega) n hn
  · rintro ⟨hL,e,N,h⟩ K
    exact ⟨max N K, le_max_right _ _, hL,e,h _ (le_max_left _ _)⟩

private theorem stable_triangles_four_dvd {p : ℕ} (h : EventuallyFixed p 3) :
    4 ∣ p := by
  obtain ⟨_,e,N,stable⟩ := h
  have h0 := stable N (le_refl _)
  have h1 := stable (N+1) (by omega)
  obtain ⟨a,ha⟩ :=
    even_label_sum_of_balanced e (rowWeight e) (fun v => (h0.1 v).1) h0.2.1
  obtain ⟨b,hb⟩ :=
    even_label_sum_of_balanced e (rowWeight e) (fun v => (h1.1 v).1) h1.2.1
  rw [Nat.mul_add, Nat.mul_one] at hb
  have evenP : p % 2 = 0 := by omega
  have notTwo : p % 4 ≠ 2 := fun htwo =>
    no_triangles_of_mod_four_two e (fun v => (h0.1 v).1) h0.2.1 htwo
  exact ⟨p / 4, by omega⟩

-- Reuses actual pre-existing four-triangle certificate (OrnamentBlocks.triangleFour).
private noncomputable def triangleFour :
    Fin 4 × Fin 3 ≃ Fin (4 * 3) :=
  OrnamentBlocks.table #v[0,1,3, 2,5,4, 6,9,7, 8,10,11] (by decide)

private theorem four_block (n : ℕ) : HasMagnitudes n 4 3 {1,2,3} := by
  refine ⟨triangleFour, balanced_of_sign_counts ?_ ?_ n, by decide⟩
  · decide
  · unfold Balanced
    decide

private theorem triangle_unbounded {p : ℕ} (hp : 4 ≤ p) (h4 : 4 ∣ p) :
    UnboundedOrders p 3 := by
  obtain ⟨k,rfl⟩ := h4
  have he : 4*k = 4+4*(k-1) := by omega
  rw [he]
  intro N
  let n := max N 3
  obtain ⟨e,bal,mags⟩ :=
    (four_block n).append_repeat four_block Finset.Subset.rfl (k-1)
  refine ⟨n,le_max_left _ _,by decide,e,?_,bal,?_⟩
  · intro v
    have hv : (rowWeight e v).natAbs ∈ magnitudes (rowWeight e) :=
      Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
    rw [mags] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    have h3 : 3 ≤ n := le_max_right _ _
    omega
  · rw [mags]; decide

private theorem quadrilateral_unbounded {p : ℕ} (hp : 5 ≤ p) :
    UnboundedOrders p 4 := by
  intro N
  let n := max N 3
  obtain ⟨e,he⟩ := OrnamentBlocks.quadrilaterals_upper_family
    (n := n) (le_max_right _ _) (by omega : p = 5 ∨ 6 ≤ p)
  exact ⟨n,le_max_left _ _,by decide,e,he⟩

private def unboundedLengths (p : ℕ) : Set ℕ := {L | UnboundedOrders p L}
private def fixedLengths (p : ℕ) : Set ℕ := {L | EventuallyFixed p L}
def actualFixedLengths (p : ℕ) : Set ℕ := {L | ActualEventuallyFixed p L}
def actualUnboundedLengths (p : ℕ) : Set ℕ :=
  {L | ∀ N, ∃ n, N ≤ n ∧ ActualAt n p L}

private theorem unbounded_lengths_eq_fixed (p : ℕ) :
    unboundedLengths p = fixedLengths p :=
  Set.ext fun L => unbounded_iff_fixed p L

private theorem actual_unbounded_eq (p : ℕ) :
    actualUnboundedLengths p = unboundedLengths p := by
  ext L
  constructor
  · intro h N
    obtain ⟨n,hn,ha⟩ := h N
    exact ⟨n,hn,(actualAt_iff n p L).mp ha⟩
  · intro h N
    obtain ⟨n,hn,ha⟩ := h N
    exact ⟨n,hn,(actualAt_iff n p L).mpr ha⟩

private theorem actual_fixed_eq (p : ℕ) : actualFixedLengths p = fixedLengths p :=
  Set.ext fun L => actual_fixed_iff p L

/-- Exact strengthened minimum in both quantifier forms of Requests #4706. -/
theorem eventual_minimum {p : ℕ} (hp : 4 ≤ p) :
    IsLeast (actualUnboundedLengths p) (if 4 ∣ p then 3 else 4) ∧
      IsLeast (actualFixedLengths p) (if 4 ∣ p then 3 else 4) := by
  rw [actual_unbounded_eq, actual_fixed_eq, ← unbounded_lengths_eq_fixed]
  suffices result : IsLeast (unboundedLengths p) (if 4 ∣ p then 3 else 4) by
    exact ⟨result,result⟩
  by_cases h4 : 4 ∣ p
  · rw [ite_eq_left h4]
    refine ⟨triangle_unbounded hp h4,?_⟩
    intro L hL
    obtain ⟨n,_,h⟩ := hL 0
    exact h.1
  · rw [ite_eq_right h4]
    have hp4 : p ≠ 4 := by
      intro eq
      subst p
      exact h4 (dvd_refl 4)
    refine ⟨quadrilateral_unbounded (by omega),?_⟩
    intro L hL
    obtain ⟨n,_,h⟩ := hL 0
    have ne : L ≠ 3 := by
      intro eq
      subst L
      exact h4 (stable_triangles_four_dvd ((unbounded_iff_fixed p 3).mp hL))
    have hmin := h.1
    omega

#print axioms stable_of_large_order
#print axioms actualAt_iff
#print axioms unbounded_iff_fixed
#print axioms eventual_minimum

end D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.EventualLengths
