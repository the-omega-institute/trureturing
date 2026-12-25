/- GID: D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/TwoContrastRigidity
   mirror-E: none(waiver:symbolic-five-index-criterion)
   anchors: []
   utility: none
   digest: Column constancy and paired gap rigidity from signed tests on five indices. -/

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Omega original.

Column constraints forced by uniform signs of two competing contrasts.
-/

set_option autoImplicit false

open Finset

namespace D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity

variable {I K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sign selected by absolute magnitude, with priority for the first score. -/
def Good (d e : K) : Prop := (|e| ≤ |d| ∧ 0 < d) ∨ (|d| < |e| ∧ 0 < e)

private theorem good_iff (d e : K) : Good d e ↔ 0 < d + e ∨ (d + e = 0 ∧ 0 < d) := by
  rcases le_or_gt 0 d with hd | hd <;> rcases le_or_gt 0 e with he | he
  · simp only [Good, abs_of_nonneg hd, abs_of_nonneg he]
    constructor
    · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact Or.inl (by linarith)
    · intro h
      have hp : 0 < d + e := h.elim id (fun h => by linarith [h.1,h.2])
      rcases le_or_gt e d with h | h
      · exact Or.inl ⟨h,by linarith⟩
      · exact Or.inr ⟨h,by linarith⟩
  · simp only [Good, abs_of_nonneg hd, abs_of_neg he, he.not_gt, and_false, or_false]
    constructor
    · intro h
      rcases h.1.eq_or_lt with hv | hv
      · exact Or.inr ⟨by linarith, h.2⟩
      · exact Or.inl (by linarith)
    · rintro (h | ⟨h,_⟩) <;> constructor <;> linarith
  · simp only [Good, abs_of_neg hd, abs_of_nonneg he, hd.not_gt, and_false, false_or]
    constructor
    · intro h
      exact Or.inl (by linarith [h.1])
    · intro h
      exact h.elim (fun h => ⟨by linarith,by linarith⟩) False.elim
  · simp [Good, hd.not_gt, he.not_gt, add_nonpos hd.le he.le]

/-- The first contrast, using the first output column of each table. -/
def first (L R : I → I → K) (x y w t : I) : K :=
  L x x - L y x + R y t - R w t

/-- The second contrast, on the complementary columns. -/
def second (L R : I → I → K) (x y w z : I) : K :=
  L x y - L y y + R y z - R w z

/-- All five indices of a test are distinct. -/
def Distinct (x y w t z : I) : Prop :=
  x ≠ y ∧ x ≠ w ∧ x ≠ t ∧ x ≠ z ∧ y ≠ w ∧ y ≠ t ∧ y ≠ z ∧
    w ≠ t ∧ w ≠ z ∧ t ≠ z

/-- The test succeeds for every ordered selection of five distinct indices. -/
def Uniform (L R : I → I → K) : Prop :=
  ∀ x y w t z, Distinct x y w t z → Good (first L R x y w t) (second L R x y w z)

/-- Off the diagonal, each column has one constant value. -/
def ColumnFlat (R : I → I → K) : Prop :=
  ∀ t x y, x ≠ t → y ≠ t → R x t = R y t

/-- Every two labels have the same strictly positive gap in their respective columns. -/
def PairedGaps (L : I → I → K) : Prop :=
  ∀ x y, x ≠ y → L x x - L y x = L y y - L x y ∧ 0 < L x x - L y x

/-- A column offset and one common positive diagonal increment. -/
def ColumnForm (L : I → I → K) : Prop :=
  ∃ b : I → K, ∃ s : K, 0 < s ∧
    (∀ x, L x x = b x + s) ∧ (∀ x y, x ≠ y → L x y = b y)

/-- The six ways to order the first three indices, written cyclic pairs first. -/
def orderings (x y w : I) : Fin 6 → I × I × I :=
  ![(x,y,w),(y,x,w),(y,w,x),(w,y,x),(w,x,y),(x,w,y)]

def firstAt (L R : I → I → K) (t : I) (p : I × I × I) : K :=
  first L R p.1 p.2.1 p.2.2 t

def secondAt (L R : I → I → K) (z : I) (p : I × I × I) : K :=
  second L R p.1 p.2.1 p.2.2 z

private theorem all_tied (L R : I → I → K) (x y w t z : I)
    (h : ∀ i, Good (firstAt L R t (orderings x y w i)) (secondAt L R z (orderings x y w i))) :
    ∀ i, firstAt L R t (orderings x y w i) + secondAt L R z (orderings x y w i) = 0 ∧
      0 < firstAt L R t (orderings x y w i) := by
  have hp (i : Fin 6) :
      0 ≤ firstAt L R t (orderings x y w i) + secondAt L R z (orderings x y w i) :=
    ((good_iff _ _).mp (h i)).elim le_of_lt (fun h => h.1 ▸ le_rfl)
  have hz (i : Fin 6) : firstAt L R t (orderings x y w i) +
      secondAt L R z (orderings x y w i) = 0 := by
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h4 := hp 4
    have h5 := hp 5
    fin_cases i <;> simp [firstAt, secondAt, orderings, first, second] at h0 h1 h2 h3 h4 h5 ⊢ <;>
      linarith only [h0,h1,h2,h3,h4,h5]
  intro i
  refine ⟨hz i,?_⟩
  exact ((good_iff _ _).mp (h i)).elim (fun h => ((hz i).not_gt h).elim) And.right

private theorem order_distinct (x y w t z : I) (h : Distinct x y w t z) (i : Fin 6) :
    Distinct (orderings x y w i).1 (orderings x y w i).2.1 (orderings x y w i).2.2 t z := by
  fin_cases i <;> simp [orderings] <;> unfold Distinct at * <;> grind

private theorem uniform_tied (L R : I → I → K) (h : Uniform L R)
    (x y w t z : I) (hx : Distinct x y w t z) :
    first L R x y w t + second L R x y w z = 0 ∧ 0 < first L R x y w t :=
  all_tied L R x y w t z
    (fun i => h _ _ _ _ _ (order_distinct x y w t z hx i)) 0

/-- The ordering labels for which the signed test succeeds. -/
noncomputable def successful (L R : I → I → K) (x y w t z : I) : Finset (Fin 6) := by
  classical
  exact univ.filter (fun i =>
    Good (firstAt L R t (orderings x y w i)) (secondAt L R z (orderings x y w i)))

private theorem six_orderings_bound (L R : I → I → K) (x y w t z : I)
    (untied : ∃ i, |firstAt L R t (orderings x y w i)| ≠
      |secondAt L R z (orderings x y w i)|) :
    (successful L R x y w t z).card ≤ 5 := by
  classical
  let test (i : Fin 6) := Good (firstAt L R t (orderings x y w i))
    (secondAt L R z (orderings x y w i))
  by_cases h : ∀ i, test i
  · obtain ⟨i,hi⟩ := untied
    have hsum := (all_tied L R x y w t z h i).1
    rw [eq_neg_of_add_eq_zero_left hsum, abs_neg] at hi
    exact (hi rfl).elim
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hh : ((univ : Finset (Fin 6)).filter test) ⊆ univ.erase i := by
      intro j hj
      exact mem_erase.mpr ⟨fun h => hi (h ▸ (mem_filter.mp hj).2), mem_univ _⟩
    have hc := card_le_card hh
    unfold successful
    have hcard : (univ.erase i).card = 5 := by simp
    simpa only [test, hcard] using hc

/-- Six successes require and suffice for a zero sum and positive first
contrast in every ordering. If any two magnitudes differ, at most five succeed. -/
theorem six_orderings (L R : I → I → K) (x y w t z : I) :
    ((∃ i, |firstAt L R t (orderings x y w i)| ≠
      |secondAt L R z (orderings x y w i)|) → (successful L R x y w t z).card ≤ 5) ∧
    ((successful L R x y w t z).card = 6 ↔ ∀ i,
      firstAt L R t (orderings x y w i) + secondAt L R z (orderings x y w i) = 0 ∧
      0 < firstAt L R t (orderings x y w i)) := by
  classical
  refine ⟨six_orderings_bound L R x y w t z, ?_⟩
  constructor
  · intro h
    have he : successful L R x y w t z = univ := eq_univ_of_card _ (by simpa using h)
    apply all_tied L R x y w t z
    intro i
    have hi : i ∈ successful L R x y w t z := he.symm ▸ mem_univ i
    exact (mem_filter.mp hi).2
  · intro h
    have he : successful L R x y w t z = univ := by
      unfold successful
      exact filter_true_of_mem fun i _ => (good_iff _ _).mpr (Or.inr (h i))
    rw [he, card_univ, Fintype.card_fin]

private theorem fresh (hI : Nonempty (Fin 5 ↪ I)) (s : Finset I) (hs : s.card < 5) :
    ∃ i, i ∉ s := by
  classical
  by_contra! h
  obtain ⟨e⟩ := hI
  have hc := card_le_card (show (univ : Finset (Fin 5)).map e ⊆ s from fun i _ => h i)
  simp only [card_map, card_univ, Fintype.card_fin] at hc
  omega

private theorem pair_column_sum (R L : I → I → K) (hu : Uniform L R)
    (hI : Nonempty (Fin 5 ↪ I)) {x y t z : I} (htz : t ≠ z)
    (hxt : x ≠ t) (hxz : x ≠ z) (hyt : y ≠ t) (hyz : y ≠ z) :
    R x t + R x z = R y t + R y z := by
  classical
  by_cases hxy : x = y
  · rw [hxy]
  obtain ⟨w, hw⟩ := fresh hI {x,y,t,z} (by simp [hxy,hxt,hxz,hyt,hyz,htz])
  simp only [mem_insert, mem_singleton, not_or] at hw
  have h₀ := (uniform_tied L R hu x y w t z (by
    unfold Distinct
    tauto)).1
  have h₁ := (uniform_tied L R hu y x w t z (by unfold Distinct; grind)).1
  have h₂ := (uniform_tied L R hu y w x t z (by unfold Distinct; grind)).1
  have h₃ := (uniform_tied L R hu w y x t z (by unfold Distinct; grind)).1
  unfold first second at h₀ h₁ h₂ h₃
  linarith only [h₀,h₁,h₂,h₃]

private theorem flat_of_uniform (L R : I → I → K) (hu : Uniform L R)
    (hI : Nonempty (Fin 5 ↪ I)) : ColumnFlat R := by
  classical
  intro z x y hxz hyz
  by_cases hxy : x = y
  · simp [hxy]
  obtain ⟨t, ht⟩ := fresh hI {x,y,z} (by simp [hxy,hxz,hyz])
  simp only [mem_insert, mem_singleton, not_or] at ht
  obtain ⟨u, hu'⟩ := fresh hI {x,y,z,t} (by
    have hxt := (Ne.symm ht.1)
    have hyt := (Ne.symm ht.2.1)
    have hzt := (Ne.symm ht.2.2)
    simp [hxy,hxz,hyz,hxt,hyt,hzt])
  simp only [mem_insert, mem_singleton, not_or] at hu'
  have h₁ := pair_column_sum R L hu hI ht.2.2 (Ne.symm ht.1) hxz (Ne.symm ht.2.1) hyz
  have h₂ := pair_column_sum R L hu hI hu'.2.2.1 (Ne.symm hu'.1) hxz (Ne.symm hu'.2.1) hyz
  have h₃ := pair_column_sum R L hu hI hu'.2.2.2 (Ne.symm hu'.1) (Ne.symm ht.1) (Ne.symm hu'.2.1) (Ne.symm ht.2.1)
  linarith only [h₁,h₂,h₃]

private theorem gaps_of_uniform (L R : I → I → K) (hu : Uniform L R)
    (hI : Nonempty (Fin 5 ↪ I)) (hf : ColumnFlat R) : PairedGaps L := by
  classical
  intro x y hxy
  obtain ⟨w, hw⟩ := fresh hI {x,y} (by simp [hxy])
  simp only [mem_insert, mem_singleton, not_or] at hw
  obtain ⟨t, ht⟩ := fresh hI {x,y,w} (by simp [hxy,(Ne.symm hw.1),(Ne.symm hw.2)])
  simp only [mem_insert, mem_singleton, not_or] at ht
  obtain ⟨z,hz⟩ := fresh hI {x,y,w,t} (by
    simp [hxy,(Ne.symm hw.1),(Ne.symm hw.2),(Ne.symm ht.1),(Ne.symm ht.2.1),(Ne.symm ht.2.2)])
  simp only [mem_insert, mem_singleton, not_or] at hz
  have h := uniform_tied L R hu x y w t z (by unfold Distinct; grind)
  have he := hf t y w (Ne.symm ht.2.1) (Ne.symm ht.2.2)
  have hf' := hf z y w (Ne.symm hz.2.1) (Ne.symm hz.2.2.1)
  unfold first second at h
  exact ⟨by linarith only [h.1,he,hf'], by linarith only [h.2,he]⟩

/-- The five-index tests classify both the column background and the paired gaps. -/
theorem uniform_iff (L R : I → I → K) (hI : Nonempty (Fin 5 ↪ I)) :
    Uniform L R ↔ ColumnFlat R ∧ PairedGaps L := by
  constructor
  · intro h
    have hf := flat_of_uniform L R h hI
    exact ⟨hf,gaps_of_uniform L R h hI hf⟩
  · rintro ⟨hr, hL⟩ x y w t z h
    rcases h with ⟨hxy, _, _, _, _, hyt, hyz, hwt, hwz, _⟩
    obtain ⟨hg,hp⟩ := hL x y hxy
    have he := hr t y w hyt hwt
    have hf := hr z y w hyz hwz
    apply (good_iff _ _).mpr
    unfold first second
    exact Or.inr ⟨by linarith only [hg,he,hf], by linarith only [hp,he]⟩

private theorem column_form_iff (L : I → I → K) (hI : Nonempty (Fin 5 ↪ I)) :
    ColumnFlat L ∧ PairedGaps L ↔ ColumnForm L := by
  classical
  constructor
  · rintro ⟨hF,hG⟩
    have hex (y : I) : ∃ x, x ≠ y := by
      obtain ⟨x,hx⟩ := fresh hI {y} (by simp)
      exact ⟨x,by simpa using hx⟩
    choose next hnext using hex
    let b (y : I) := L (next y) y
    have hb (x y : I) (hxy : x ≠ y) : L x y = b y :=
      hF y x (next y) hxy (hnext y)
    have hg (x y : I) (hxy : x ≠ y) : L x x - b x = L y y - b y := by
      have hh := (hG x y hxy).1
      rwa [hb y x hxy.symm,hb x y hxy] at hh
    obtain ⟨a,_⟩ := fresh hI ∅ (by simp)
    have hpos : 0 < L a a - b a := by
      have hh := (hG a (next a) (hnext a).symm).2
      rwa [hb (next a) a (hnext a)] at hh
    refine ⟨b, L a a - b a, hpos, ?_, hb⟩
    intro x
    by_cases hx : x = a
    · subst x
      ring
    · linarith only [hg x a hx]
  · rintro ⟨b,s,hs,hD,hO⟩
    refine ⟨fun t x y hx hy => (hO x t hx).trans (hO y t hy).symm,?_⟩
    intro x y hxy
    rw [hD x,hD y,hO y x hxy.symm,hO x y hxy]
    exact ⟨by ring,by linarith only [hs]⟩

/-- Requiring both table orders characterizes a column background and a positive
diagonal increment in each table. The two increments can differ. -/
theorem both_orders_iff (L R : I → I → K) (hI : Nonempty (Fin 5 ↪ I)) :
    Uniform L R ∧ Uniform R L ↔ ColumnForm L ∧ ColumnForm R := by
  rw [uniform_iff L R hI,uniform_iff R L hI,← column_form_iff L hI,← column_form_iff R hI]
  tauto


end D5.S3.LinearAlgebra.Matrix.TwoContrastRigidity
