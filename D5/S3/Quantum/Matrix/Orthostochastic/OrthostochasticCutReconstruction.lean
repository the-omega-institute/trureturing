/- GID: D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/OrthostochasticCutReconstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual local sign witnesses induce binary cut defects, triangle constraints, and complete reconstruction from nine anchor bits. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

open scoped BigOperators

set_option autoImplicit false
noncomputable section
namespace D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticCutReconstruction

abbrev Bit := ZMod 2

@[local simp] private theorem bit_two_zero : (2 : Bit) = 0 := by decide
@[local simp] private theorem bit_one_ne_zero : (1 : Bit) ≠ 0 := by decide
@[local simp] private theorem bit_one_add_one : (1 : Bit) + 1 = 0 := by decide

private theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bit_add_self (x : Bit) : x + x = 0 := by
  calc
    x+x = 2*x := by ring
    _ = 0 := by simp


/-- A two-valued sign encoding, with bit zero denoting the positive sign. -/
def bitSign (b : Bit) : ℝ := if b = 0 then 1 else -1

/-- Normalize a literal real sign to its binary bit. -/
def signBit (s : ℝ) : Bit := if s = 1 then 0 else 1

theorem bitSign_signBit {s : ℝ} (hs : s = 1 ∨ s = -1) : bitSign (signBit s) = s := by
  rcases hs with rfl|rfl <;> norm_num [bitSign,signBit]

/-- Binary addition exactly represents multiplication of the underlying real
signs. -/
theorem bitSign_add (x y : Bit) : bitSign (x+y) = bitSign x * bitSign y := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;> simp [bitSign]

theorem bitSign_injective : Function.Injective bitSign := by
  intro x y h
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;> simp [bitSign] at h ⊢ <;> norm_num at h

/-- a contains one local row-pair bit vector per pair, and b likewise for
column pairs; the third index is the coordinate of that witness. -/
def rectangleDefect
    (a b : Fin 4 → Fin 4 → Fin 4 → Bit)
    (i k j l : Fin 4) : Bit :=
  a i k j + a i k l + b j l i + b j l k

/-- A zero binary defect is exactly equality of the two actual real relative
parities, not merely a formal support bit. -/
theorem rectangleDefect_zero_iff_real_parity
    (a b : Fin 4 → Fin 4 → Fin 4 → Bit) (i k j l : Fin 4) :
    rectangleDefect a b i k j l = 0 ↔
      bitSign (a i k j) * bitSign (a i k l) =
        bitSign (b j l i) * bitSign (b j l k) := by
  rw [← bitSign_add, ← bitSign_add]
  constructor
  · intro h
    have hh : a i k j + a i k l = b j l i + b j l k := by
      have h' : (a i k j + a i k l) + (b j l i + b j l k) = 0 := by
        simpa [rectangleDefect,add_assoc] using h
      have hb := bit_add_self (b j l i + b j l k)
      calc
        _ = (a i k j + a i k l) + ((b j l i + b j l k) + (b j l i + b j l k)) := by rw [hb,add_zero]
        _ = b j l i + b j l k := by rw [← add_assoc,h',zero_add]
    rw [hh]
  · intro h
    have hh := bitSign_injective h
    have h' : (a i k j + a i k l) + (b j l i + b j l k) = 0 := by
      rw [hh, bit_add_self]
    simpa [rectangleDefect,add_assoc] using h'

/-- Cartesian product of any two triangles imposes a true nine-rectangle
binary cut constraint. The orientation of each triangle is the ordered list
ij,ik,jk and likewise for column indices; no symmetry of a,b is assumed. -/
theorem triangle_cartesian_defect_zero
    (a b : Fin 4 → Fin 4 → Fin 4 → Bit)
    (i j k p q r : Fin 4) :
    rectangleDefect a b i j p q + rectangleDefect a b i j p r +
      rectangleDefect a b i j q r +
    rectangleDefect a b i k p q + rectangleDefect a b i k p r +
      rectangleDefect a b i k q r +
    rectangleDefect a b j k p q + rectangleDefect a b j k p r +
      rectangleDefect a b j k q r = 0 := by
  unfold rectangleDefect
  ring_nf
  simp

/-- Normalized local row witnesses at the three reference-row pairs force
every remaining row-pair bit from exactly the corresponding three defect
bits. This is the actual reconstruction equation used by the finite chart
enumerator. -/
theorem reconstruct_row_bit
    (a b : Fin 4 → Fin 4 → Fin 4 → Bit)
    (ha : ∀ i k, a i k 0 = 0) (hb : ∀ j l, b j l 0 = 0)
    (i k l : Fin 4) :
    a i k l =
      a 0 i l + a 0 k l + rectangleDefect a b i k 0 l +
      rectangleDefect a b 0 i 0 l + rectangleDefect a b 0 k 0 l := by
  simp only [rectangleDefect,ha,hb,zero_add,add_zero]
  ring_nf
  simp

/-- Once row bits and rectangle defects are fixed, the normalized column
witness is forced by the reference-row pair of the rectangle. -/
theorem reconstruct_column_bit
    (a b : Fin 4 → Fin 4 → Fin 4 → Bit)
    (hb : ∀ j l, b j l 0 = 0) (i j l : Fin 4) :
    b j l i = a 0 i j + a 0 i l + rectangleDefect a b 0 i j l := by
  simp only [rectangleDefect,hb]
  ring_nf
  simp

/-- For literal real local sign witnesses, the encoded rectangle defect
vanishes if and only if their two genuine relative parities coincide. -/
theorem actual_real_signs_defect_zero_iff
    (s t : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i k j, s i k j = 1 ∨ s i k j = -1)
    (ht : ∀ j l i, t j l i = 1 ∨ t j l i = -1)
    (i k j l : Fin 4) :
    rectangleDefect (fun i k j => signBit (s i k j))
      (fun j l i => signBit (t j l i)) i k j l = 0 ↔
      s i k j * s i k l = t j l i * t j l k := by
  rw [rectangleDefect_zero_iff_real_parity]
  simp only [bitSign_signBit (hs i k j),bitSign_signBit (hs i k l),
    bitSign_signBit (ht j l i),bitSign_signBit (ht j l k)]


/-- The four triangles in the ordered pair list 01,02,03,12,13,23. -/
def triangleEdges (t : Fin 4) : Fin 3 → Fin 6 :=
  ![![0,1,3], ![0,2,4], ![1,2,5], ![3,4,5]] t

/-- The binary triangle-product syndrome actually tested on the 6×6
rectangle support. -/
def triangleSyndrome (e : Fin 6 → Fin 6 → Bit) (t u : Fin 4) : Bit :=
  ∑ i : Fin 3, ∑ j : Fin 3, e (triangleEdges t i) (triangleEdges u j)

/-- In the first coordinate the fourth triangle-product syndrome is the
binary sum of the first three. -/
theorem fourth_row_triangle_syndrome (e : Fin 6 → Fin 6 → Bit) (u : Fin 4) :
    triangleSyndrome e 3 u =
      triangleSyndrome e 0 u + triangleSyndrome e 1 u + triangleSyndrome e 2 u := by
  fin_cases u <;> simp [triangleSyndrome,triangleEdges,Fin.sum_univ_succ] <;>
    ring_nf <;> simp

/-- In the second coordinate the fourth triangle-product syndrome is the
binary sum of the first three. -/
theorem fourth_col_triangle_syndrome (e : Fin 6 → Fin 6 → Bit) (t : Fin 4) :
    triangleSyndrome e t 3 =
      triangleSyndrome e t 0 + triangleSyndrome e t 1 + triangleSyndrome e t 2 := by
  fin_cases t <;> simp [triangleSyndrome,triangleEdges,Fin.sum_univ_succ] <;>
    ring_nf <;> simp

/-- The nine Cartesian products of the three reference-vertex triangles
suffice to enforce all sixteen triangle-product syndromes. This exactly
justifies the nine-bit syndrome filter in the support enumeration. -/
theorem nine_triangle_syndromes_suffice (e : Fin 6 → Fin 6 → Bit)
    (h : ∀ t u : Fin 4, t ≠ 3 → u ≠ 3 → triangleSyndrome e t u = 0) :
    ∀ t u : Fin 4, triangleSyndrome e t u = 0 := by
  have hrow (t u : Fin 4) (hu : u ≠ 3) : triangleSyndrome e t u = 0 := by
    by_cases ht : t = 3
    · subst t
      rw [fourth_row_triangle_syndrome, h 0 u (by decide) hu,
        h 1 u (by decide) hu, h 2 u (by decide) hu, add_zero,add_zero]
    · exact h t u ht hu
  intro t u
  by_cases hu : u = 3
  · subst u
    rw [fourth_col_triangle_syndrome, hrow t 0 (by decide),
      hrow t 1 (by decide), hrow t 2 (by decide),add_zero,add_zero]
  · exact hrow t u hu

/-- Two complete normalized witness systems with the same support bits and
same nine reference-row signs have identical bits on all increasing pairs.
Thus the actual chart enumeration of the 512 anchor choices is exhaustive,
not a heuristic choice of gauges. -/
theorem witness_system_determined_by_anchor
    (a b a' b' : Fin 4 → Fin 4 → Fin 4 → Bit)
    (ha : ∀ i k, a i k 0 = 0) (ha' : ∀ i k, a' i k 0 = 0)
    (hb : ∀ j l, b j l 0 = 0) (hb' : ∀ j l, b' j l 0 = 0)
    (hdef : ∀ i k j l : Fin 4, i < k → j < l →
      rectangleDefect a b i k j l = rectangleDefect a' b' i k j l)
    (hanchor : ∀ i l : Fin 4, 0 < i → 0 < l → a 0 i l = a' 0 i l) :
    (∀ i k l : Fin 4, i < k → a i k l = a' i k l) ∧
      (∀ j l i : Fin 4, j < l → b j l i = b' j l i) := by
  have hrow : ∀ i k l : Fin 4, i < k → a i k l = a' i k l := by
    intro i k l hik
    by_cases hl : l = 0
    · subst l
      rw [ha,ha']
    · have hl' : 0 < l := by omega
      by_cases hi : i = 0
      · subst i
        exact hanchor k l hik hl'
      · have hi' : 0 < i := by omega
        have hk' : 0 < k := lt_trans hi' hik
        rw [reconstruct_row_bit a b ha hb, reconstruct_row_bit a' b' ha' hb',
          hanchor i l hi' hl', hanchor k l hk' hl',
          hdef i k 0 l hik hl', hdef 0 i 0 l hi' hl', hdef 0 k 0 l hk' hl']
  refine ⟨hrow,?_⟩
  intro j l i hjl
  by_cases hi : i = 0
  · subst i
    rw [hb,hb']
  · have hi' : 0 < i := by omega
    rw [reconstruct_column_bit a b hb, reconstruct_column_bit a' b' hb',
      hrow 0 i j hi', hrow 0 i l hi', hdef 0 i j l hi' hjl]


/-- Actual ordered unordered-pair labels used by the finite support table. -/
def pairLeft : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def pairRight : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

/-- Literal 6×6 rectangle-support bits generated from normalized local
witness bits. -/
def finiteSupport (a b : Fin 4 → Fin 4 → Fin 4 → Bit) : Fin 6 → Fin 6 → Bit :=
  fun i j => rectangleDefect a b (pairLeft i) (pairRight i) (pairLeft j) (pairRight j)

/-- The exact data domain of the support classifier always satisfies all
triangle-product syndromes. -/
theorem finiteSupport_triangle_syndromes_zero
    (a b : Fin 4 → Fin 4 → Fin 4 → Bit) :
    ∀ t u : Fin 4, triangleSyndrome (finiteSupport a b) t u = 0 := by
  intro t u
  fin_cases t <;> fin_cases u <;>
    simp [triangleSyndrome,triangleEdges,finiteSupport,pairLeft,pairRight,
      Fin.sum_univ_succ,rectangleDefect] <;>
    ring_nf <;> simp

/-- There are exactly 512 choices for the nine reference-row witness bits. -/
theorem reference_anchor_chart_count : Fintype.card (Fin 3 → Fin 3 → Bit) = 512 := by
  simp [ZMod.card]


/-- The reference-row signs form a literal nine-bit finite chart. -/
def anchorChart (a : Fin 4 → Fin 4 → Fin 4 → Bit) : Fin 3 → Fin 3 → Bit :=
  fun i j => a 0 i.succ j.succ

private theorem increasing_pair_label_exists (i k : Fin 4) (h : i < k) :
    ∃ p : Fin 6, pairLeft p = i ∧ pairRight p = k := by
  fin_cases i <;> fin_cases k <;> norm_num at h
  all_goals first
  | exact ⟨0, rfl, rfl⟩
  | exact ⟨1, rfl, rfl⟩
  | exact ⟨2, rfl, rfl⟩
  | exact ⟨3, rfl, rfl⟩
  | exact ⟨4, rfl, rfl⟩
  | exact ⟨5, rfl, rfl⟩

/-- Equality of the actual finite support table and its nine-bit chart
determines both complete normalized real-sign bit systems on all increasing
pairs. This is the native injectivity bridge for the chart loop. -/
theorem support_and_chart_determine_witness_system
    (a b a' b' : Fin 4 → Fin 4 → Fin 4 → Bit)
    (ha : ∀ i k, a i k 0 = 0) (ha' : ∀ i k, a' i k 0 = 0)
    (hb : ∀ j l, b j l 0 = 0) (hb' : ∀ j l, b' j l 0 = 0)
    (hf : finiteSupport a b = finiteSupport a' b')
    (hc : anchorChart a = anchorChart a') :
    (∀ i k l : Fin 4, i < k → a i k l = a' i k l) ∧
      (∀ j l i : Fin 4, j < l → b j l i = b' j l i) := by
  apply witness_system_determined_by_anchor a b a' b' ha ha' hb hb'
  · intro i k j l hik hjl
    obtain ⟨p,hpi,hpk⟩ := increasing_pair_label_exists i k hik
    obtain ⟨q,hqj,hql⟩ := increasing_pair_label_exists j l hjl
    have h := congrFun (congrFun hf p) q
    simpa [finiteSupport,hpi,hpk,hqj,hql] using h
  · intro i l hi hl
    obtain ⟨i',rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt hi)
    obtain ⟨l',rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt hl)
    exact congrFun (congrFun hc i') l'


#print axioms bitSign_signBit
#print axioms bitSign_add
#print axioms bitSign_injective
#print axioms rectangleDefect_zero_iff_real_parity
#print axioms triangle_cartesian_defect_zero
#print axioms reconstruct_row_bit
#print axioms reconstruct_column_bit
#print axioms actual_real_signs_defect_zero_iff
#print axioms fourth_row_triangle_syndrome
#print axioms fourth_col_triangle_syndrome
#print axioms nine_triangle_syndromes_suffice
#print axioms witness_system_determined_by_anchor
#print axioms finiteSupport_triangle_syndromes_zero
#print axioms reference_anchor_chart_count
#print axioms support_and_chart_determine_witness_system

end D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticCutReconstruction
