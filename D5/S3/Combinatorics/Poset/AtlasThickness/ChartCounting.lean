/- GID: D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/AtlasThickness/ChartCounting
   mirror-E: none(waiver:symbolic-atlas-chart-counting-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset]
   utility: none
   digest: Each plane map is tight on at most two to the word length lower words. -/

import D5.S3.Combinatorics.Poset.AtlasThickness.WordOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
The plane map and tightness definitions follow Felsner, Hodor, Ortali and
Wolff, *Navigating Posets with Few Maps* (arXiv:2605.20877v3, §§1 and 6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Poset.AtlasThickness

/-- A word is tight when its upper set agrees with the weak coordinatewise upper
quadrant at its image. Coordinate ties are allowed. -/
def Tight {m : ℕ} (f : Word m → ℝ × ℝ) (x : Word m) : Prop :=
  ∀ y, wordLE m x y ↔ f x ≤ f y

/-- Every map is injective and every word is tight in at least one map. -/
def IsAtlas {m k : ℕ} (fs : Fin k → Word m → ℝ × ℝ) : Prop :=
  (∀ i, Function.Injective (fs i)) ∧ ∀ x, ∃ i, Tight (fs i) x

private def lowerWord : (m : ℕ) → (Fin m → Fin 3) → Word m
  | 0, _ => ()
  | m + 1, code => ((code 0, false), lowerWord m (Fin.tail code))

private noncomputable def tightCodes {m : ℕ} (f : Word m → ℝ × ℝ) :
    Finset (Fin m → Fin 3) := by
  classical
  exact Finset.univ.filter fun code => Tight f (lowerWord m code)

private theorem mem_tightCodes {m : ℕ} {f : Word m → ℝ × ℝ} {code : Fin m → Fin 3} :
    code ∈ tightCodes f ↔ Tight f (lowerWord m code) := by
  classical
  simp [tightCodes]

/-- Two diagonals failing in one coordinate would contradict the crossed
comparisons in that coordinate. -/
private theorem no_three_crossings (a b : Fin 3 → ℝ × ℝ)
    (cross : ∀ i j, i ≠ j → a i ≤ b j) (diagonal : ∀ i, ¬ a i ≤ b i) : False := by
  classical
  let axis (i : Fin 3) : Bool := decide ((b i).1 < (a i).1)
  have hinj : Function.Injective axis := by
    intro i j haxis
    by_contra hij
    have hijCross := cross i j hij
    have hjiCross := cross j i (Ne.symm hij)
    by_cases hi : (b i).1 < (a i).1
    · have hj : (b j).1 < (a j).1 := by simpa [axis, hi] using haxis.symm
      exact (not_lt_of_ge (le_trans hijCross.1 (le_of_lt hj)))
        (lt_of_le_of_lt hjiCross.1 hi)
    · have hj : ¬ (b j).1 < (a j).1 := by simpa [axis, hi] using haxis.symm
      have hi' : (b i).2 < (a i).2 :=
        lt_of_not_ge (fun hle => diagonal i ⟨le_of_not_gt hi, hle⟩)
      have hj' : (b j).2 < (a j).2 :=
        lt_of_not_ge (fun hle => diagonal j ⟨le_of_not_gt hj, hle⟩)
      exact (not_lt_of_ge (le_trans hijCross.2 (le_of_lt hj')))
        (lt_of_le_of_lt hjiCross.2 hi')
  have hcard := Fintype.card_le_of_injective axis hinj
  simp at hcard

private theorem exists_missing_lower_fiber {m : ℕ} (f : Word (m + 1) → ℝ × ℝ) :
    ∃ i : Fin 3, ¬ ∃ code : Fin m → Fin 3,
      Tight f (((i, false), lowerWord m code) : Word (m + 1)) := by
  classical
  apply not_forall.mp
  intro h
  let lower (i : Fin 3) : Word (m + 1) :=
    ((i, false), lowerWord m (Classical.choose (h i)))
  let upper (i : Fin 3) : Word (m + 1) := ((i, true), lowerWord m (fun _ => 0))
  have htight (i : Fin 3) : Tight f (lower i) := Classical.choose_spec (h i)
  apply no_three_crossings (fun i => f (lower i)) (fun i => f (upper i))
  · intro i j hij
    exact (htight i (upper j)).mp (Or.inl ⟨rfl, rfl, hij⟩)
  · intro i hdom
    have hword := (htight i (upper i)).mpr hdom
    simp [wordLE, lower, upper] at hword

private theorem tightCodes_card_le (m : ℕ) (f : Word m → ℝ × ℝ) :
    (tightCodes f).card ≤ 2 ^ m := by
  classical
  induction m with
  | zero =>
    calc
      (tightCodes f).card ≤ (Finset.univ : Finset (Fin 0 → Fin 3)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ 0 := by simp
  | succ m ih =>
    obtain ⟨missing, hmissing⟩ := exists_missing_lower_fiber f
    let indices := Finset.univ.erase missing
    let restrict (i : Fin 3) (x : Word m) := f ((i, false), x)
    let fiber (i : Fin 3) : Finset (Fin (m + 1) → Fin 3) :=
      (tightCodes (restrict i)).image (Fin.cons i)
    have hcover : tightCodes f ⊆ indices.biUnion fiber := by
      intro code hcode
      have htight : Tight f (((code 0, false), lowerWord m (Fin.tail code)) :
          Word (m + 1)) := mem_tightCodes.mp hcode
      have hhead : code 0 ≠ missing := by
        intro heq
        exact hmissing ⟨Fin.tail code, heq ▸ htight⟩
      have htail : Fin.tail code ∈ tightCodes (restrict (code 0)) := by
        apply mem_tightCodes.mpr
        intro y
        simpa [wordLE, restrict] using htight (((code 0, false), y) : Word (m + 1))
      have hi : code 0 ∈ indices := Finset.mem_erase.mpr ⟨hhead, Finset.mem_univ _⟩
      refine Finset.mem_biUnion.mpr ⟨code 0, hi, ?_⟩
      exact Finset.mem_image.mpr ⟨Fin.tail code, htail, Fin.cons_self_tail code⟩
    have hsize : indices.card = 2 := by
      simp [indices, Finset.card_erase_of_mem (Finset.mem_univ missing)]
    calc
      (tightCodes f).card ≤ (indices.biUnion fiber).card := Finset.card_le_card hcover
      _ ≤ indices.card * 2 ^ m := Finset.card_biUnion_le_card_mul _ _ _ (fun i _ =>
        Finset.card_image_le.trans (ih (restrict i)))
      _ = 2 ^ (m + 1) := by rw [hsize, pow_succ, Nat.mul_comm]

/-- Any atlas of the length-`m` words needs at least `(3/2)^m` maps. -/
theorem atlas_card_bound {m k : ℕ} {fs : Fin k → Word m → ℝ × ℝ} (h : IsAtlas fs) :
    3 ^ m ≤ k * 2 ^ m := by
  classical
  let codes (i : Fin k) := tightCodes (fs i)
  have hcover : (Finset.univ : Finset (Fin m → Fin 3)) ⊆ Finset.univ.biUnion codes := by
    intro code _
    obtain ⟨i, hi⟩ := h.2 (lowerWord m code)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_tightCodes.mpr hi⟩
  calc
    3 ^ m = (Finset.univ : Finset (Fin m → Fin 3)).card := by simp
    _ ≤ (Finset.univ.biUnion codes).card := Finset.card_le_card hcover
    _ ≤ k * 2 ^ m := by
      simpa using Finset.card_biUnion_le_card_mul Finset.univ codes (2 ^ m)
        (fun i _ => tightCodes_card_le m (fs i))

end D5.S3.Combinatorics.Poset.AtlasThickness
