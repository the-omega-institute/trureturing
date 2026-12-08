/- GID: D5/S3/Geometry/AngularReadouts/VisibleGateResidue
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/VisibleGateResidue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting distinct guarded visible histories with all slots allowed gives a directed nine-state interaction whose odd part detects proper three-colorings on reciprocal walks. -/
import D5.S3.Geometry.AngularReadouts.RawGateColorCount
import D5.S3.Geometry.AngularReadouts.DiagonalSlotBlocks

namespace D5.S3.Geometry.AngularReadouts.VisibleGateResidue
open RawGateColorCount DiagonalSlotBlocks DiagonalSlotWiring DiagonalSlotTransfer FreeSlotPrefixSum
open IntervalTape IntervalSlotReader FreeSlotUnique SlotVisibleFrame UnrestrictedSlotWindows
set_option autoImplicit false
variable {n m r : ℕ} {V : Type*}

noncomputable def visible (n : ℕ) (ws : List Window) := (histories (3*n) (compile n ws)).card

theorem visible_raw (n : ℕ) (ws : List Window) : visible n ws=raw (3*n) (compile n ws) := by
  classical
  have h := sum_ordered n ws (fun _ => (1:ℕ))
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at h
  refine h.trans ?_
  rw [orderedWords,raw,Fintype.card_subtype,Finset.filter_image]
  exact Finset.card_image_of_injective _ List.ofFn_injective

def triple (x y : Color) := factor x y * factor y (x+6) * factor (x+6) y

theorem values : ∀ x y : Color, triple x y=if x=y then 392 else if y=x+6 then 448 else 343 := by decide

theorem paths (n : ℕ) (ws : List Window) :
    visible n ws=∑ c : Path n, if allowed c ws then ∏ i : Fin n, triple (c i.castSucc) (c i.succ) else 0 := by
  rw [visible_raw,raw_paths,sum_guarded]
  apply Finset.sum_congr rfl
  intro c _
  split
  · rw [frame_product (fun j => factor (expand c j.castSucc) (expand c j.succ))]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Fin.prod_univ_three,(payload c i).1,(payload c i).2,(helpers c i).1,
      (helpers c i).2.1,(helpers c i).2.2.1,(helpers c i).2.2.2,triple]
  · rfl

def Good (hm : 0<m) (word : Fin m → V) (c : V → Color) := ∀ i : Fin m,
  triple (c (visit hm word i.val)) (c (visit hm word (i.val+1)))=343

abbrev Rooted (hm : 0<m) (word : Fin m → V) :=
  {c : V → Color // c (visit hm word 0)=1 ∧ Good hm word c}

def Reciprocal (hm : 0<m) (word : Fin m → V) := ∀ i : Fin m, ∃ j : Fin m,
  visit hm word j.val=visit hm word (i.val+1) ∧ visit hm word (j.val+1)=visit hm word i.val

def residue3 (x : Color) : Fin 3 := ⟨x.val%3,by omega⟩

theorem reciprocal_good (hm : 0<m) (word : Fin m → V) (rev : Reciprocal hm word) (c : V → Color) :
    Good hm word c ↔ ∀ i : Fin m, residue3 (c (visit hm word i.val)) ≠
      residue3 (c (visit hm word (i.val+1))) := by
  have both : ∀ a b : Color, triple a b=343 ∧ triple b a=343 ↔ residue3 a≠residue3 b := by decide
  constructor
  · intro h i
    obtain ⟨j,src,dst⟩ := rev i
    exact (both ..).mp ⟨h i,by simpa only [src,dst] using h j⟩
  · exact fun ok i => ((both ..).mpr (ok i)).1

variable [Fintype V] [DecidableEq V]

open scoped Classical in
theorem residue (hm : 0<m) (word : Fin m → V) (anchor : V → Fin (r*m+1))
    (rep : ∀ v, timeline hm word r (anchor v)=v) :
    visible (r*m) (ties (timeline hm word r) anchor) ≡
      343^(r*m)*Nat.card (Rooted hm word) [MOD 8^r] := by
  classical
  rw [paths]
  let name := timeline hm word r
  have contracted := contract_weight name anchor rep [] (fun p =>
    ∏ i : Fin (r*m), triple (p i.castSucc) (p i.succ))
  simp only [List.append_nil] at contracted
  rw [contracted]
  have counts : Nat.card (Rooted hm word) = ∑ c : V → Color,
      if c (visit hm word 0)=1 ∧ Good hm word c then 1 else 0 := by
    simp [Rooted,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole]
  rw [counts,Finset.mul_sum]
  apply Nat.ModEq.sum
  intro c _
  simp only [allowed,List.not_mem_nil,false_implies,implies_true,and_true,Function.comp_apply,name]
  rw [periods triple]
  change (if c (visit hm word 0)=1 then _ else _) ≡ _ [MOD 8^r]
  by_cases root : c (visit hm word 0)=1
  · by_cases safe : Good hm word c
    · simp [root,safe,show ∀ i : Fin m, _ from safe,pow_mul,Nat.mul_comm,Nat.ModEq]
    · obtain ⟨i,hi⟩ := not_forall.mp safe
      have even : ∀ a b : Color, triple a b≠343 → 8∣triple a b := by decide
      have div := (even _ _ hi).trans (Finset.dvd_prod_of_mem (fun j : Fin m => triple (c (visit hm word j.val)) (c (visit hm word (j.val+1)))) (Finset.mem_univ i))
      simpa [root,safe] using (pow_dvd_pow_of_dvd div r).modEq_zero_nat
  · simp [root,Nat.ModEq]

end D5.S3.Geometry.AngularReadouts.VisibleGateResidue
