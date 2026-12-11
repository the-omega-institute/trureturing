/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.Analysis.Fourier.ZMod]
   utility: none
   digest: Exact low-weight character averages on an intersecting row and column phase space. -/

module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Finite Fourier orthogonality and short relations for the five-position rows. -/

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations

/-- The free coordinates, two for each intersection. -/
public abbrev Cell (b : ℕ) := Fin b × Fin 2 × Fin 2

/-- The private row pivots, private column pivots and free coordinates. -/
public abbrev Slot (b : ℕ) := Fin b ⊕ (Fin 2 ⊕ Cell b)

public abbrev rowPivot {b : ℕ} (a : Fin b) : Slot b := .inl a
public abbrev colPivot {b : ℕ} (j : Fin 2) : Slot b := .inr (.inl j)
public abbrev cell {b : ℕ} (a : Fin b) (j k : Fin 2) : Slot b := .inr (.inr (a, j, k))

/-- The slots in a row, with the private pivot first. -/
@[expose] public def rowSlots {b : ℕ} (a : Fin b) : (Unit ⊕ (Fin 2 × Fin 2)) ↪ Slot b where
  toFun := Sum.elim (fun _ => rowPivot a) (fun p => cell a p.1 p.2)
  inj' := by
    rintro (⟨⟩ | ⟨j,k⟩) (⟨⟩ | ⟨j',k'⟩) h <;> cases h <;> rfl

/-- The slots in a column, with the private pivot first. -/
@[expose] public def colSlots {b : ℕ} (j : Fin 2) : (Unit ⊕ (Fin b × Fin 2)) ↪ Slot b where
  toFun := Sum.elim (fun _ => colPivot j) (fun p => cell p.1 j p.2)
  inj' := by
    rintro (⟨⟩ | ⟨a,k⟩) (⟨⟩ | ⟨a',k'⟩) h <;> cases h <;> rfl

/-- The filled exponent vector of a draw of independent residues modulo eleven. -/
@[expose] public def fill {b : ℕ} (x : Cell b → ZMod 11) : Slot b → ZMod 11 :=
  Sum.elim (fun a => -∑ p : Fin 2 × Fin 2, x (a, p.1, p.2))
    (Sum.elim (fun j => -∑ p : Fin b × Fin 2, x (p.1, j, p.2)) x)

/-- The phase vector of a draw. -/
@[expose] public noncomputable def phase {b : ℕ} (x : Cell b → ZMod 11) (i : Slot b) : ℂ :=
  ZMod.stdAddChar (fill x i)

/-- The integer vector of row and column coefficients on the slots. -/
@[expose] public def relation {b : ℕ} (r : Fin b → ℤ) (c : Fin 2 → ℤ) : Slot b → ℤ :=
  Sum.elim r (Sum.elim c (fun p => r p.1 + c p.2.1))

/-- The incidence vector of a row. -/
@[expose] public def row {b : ℕ} (a : Fin b) : Slot b → ℤ :=
  relation (fun s => if s = a then 1 else 0) 0

/-- The total absolute exponent. -/
@[expose] public def weight {b : ℕ} (v : Slot b → ℤ) : ℤ := ∑ i, |v i|

/-- The sum of the exponents. -/
@[expose] public def augmentation {b : ℕ} (v : Slot b → ℤ) : ℤ := ∑ i, v i

/-- The uniform mean of a finite complex readout. -/
@[expose] public noncomputable def average {A : Type*} [Fintype A] (f : A → ℂ) : ℂ :=
  (∑ a, f a) / Fintype.card A

/-- The character readout on a vector of residues. -/
@[expose] public noncomputable def character {I : Type*} [Fintype I] (v : I → ℤ)
    (x : I → ZMod 11) : ℂ :=
  ZMod.stdAddChar (∑ i, (v i : ZMod 11) * x i)

private theorem weight_relation {b : ℕ} (r : Fin b → ℤ) (c : Fin 2 → ℤ) :
    weight (relation r c) =
      |c 0| + |c 1| + ∑ a, (|r a| + 2 * |r a + c 0| + 2 * |r a + c 1|) := by
  simp only [weight, relation, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]
  simp only [Finset.sum_add_distrib, two_mul]
  ring

private theorem augmentation_relation {b : ℕ} (r : Fin b → ℤ) (c : Fin 2 → ℤ) :
    augmentation (relation r c) = 5 * (∑ a, r a) + (2 * b + 1) * (c 0 + c 1) := by
  simp only [augmentation, relation, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two]
  have h (a : Fin b) :
      r a + c 0 + (r a + c 0) + (r a + c 1 + (r a + c 1)) =
        4 * r a + 2 * (c 0 + c 1) := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private def reduced {b : ℕ} (v : Slot b → ℤ) (p : Cell b) : ℤ :=
  v (cell p.1 p.2.1 p.2.2) - v (rowPivot p.1) - v (colPivot p.2.1)

private theorem reduced_bound {b : ℕ} (v : Slot b → ℤ) (p : Cell b) :
    |reduced v p| ≤ weight v := by
  calc
    _ ≤ |v (.inr (.inr p))| + |v (rowPivot p.1)| + |v (colPivot p.2.1)| := by
      unfold reduced
      exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by
      classical
      have h := Finset.sum_le_sum_of_subset_of_nonneg
        (show ({.inr (.inr p), rowPivot p.1, colPivot p.2.1} : Finset (Slot b)) ⊆
          Finset.univ from Finset.subset_univ _) (f := fun i => |v i|)
        (fun i _ _ => abs_nonneg (v i))
      simpa [weight, rowPivot, colPivot, add_assoc] using h

private theorem reduced_eq_zero_iff {b : ℕ} (v : Slot b → ℤ) :
    (∀ p, reduced v p = 0) ↔ ∃ r c, v = relation r c := by
  constructor
  · intro h
    refine ⟨v ∘ rowPivot, v ∘ colPivot, ?_⟩
    funext i
    rcases i with a | j | ⟨a, j, k⟩
    · rfl
    · rfl
    · have hp := h (a, j, k)
      simp only [reduced, cell, rowPivot, colPivot] at hp
      simp only [relation, Sum.elim_inr, Function.comp_apply, rowPivot, colPivot]
      omega
  · rintro ⟨r, c, rfl⟩ ⟨a, j, k⟩
    simp [reduced, relation]

private theorem fill_pairing {b : ℕ} (v : Slot b → ℤ) (x : Cell b → ZMod 11) :
    (∑ i, (v i : ZMod 11) * fill x i) = ∑ p, (reduced v p : ZMod 11) * x p := by
  simp only [Fintype.sum_sum_type, fill, Sum.elim_inl, Sum.elim_inr, mul_neg,
    Finset.sum_neg_distrib, reduced, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  simp_rw [Finset.mul_sum]
  have hr : (∑ a : Fin b, ∑ p : Fin 2 × Fin 2, (v (rowPivot a) : ZMod 11) *
        x (a, p.1, p.2)) = ∑ p : Cell b, (v (rowPivot p.1) : ZMod 11) * x p := by
    rw [Fintype.sum_prod_type]
  have hc : (∑ j : Fin 2, ∑ p : Fin b × Fin 2, (v (colPivot j) : ZMod 11) *
        x (p.1, j, p.2)) = ∑ p : Cell b, (v (colPivot p.2.1) : ZMod 11) * x p := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [hr, hc]
  abel

private theorem cast_eq_zero_iff {n : ℤ} (hn : |n| ≤ 10) :
    (n : ZMod 11) = 0 ↔ n = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  constructor
  · rintro ⟨k, hk⟩
    have := (abs_le.mp hn)
    omega
  · rintro rfl
    exact dvd_zero _

private noncomputable def pairing {I : Type*} [Fintype I] (v : I → ZMod 11) :
    (I → ZMod 11) →+ ZMod 11 where
  toFun x := ∑ i, v i * x i
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

open Classical in
private theorem average_pairing {I : Type*} [Fintype I] [DecidableEq I] (v : I → ZMod 11) :
    average (fun x => ZMod.stdAddChar (pairing v x)) = if v = 0 then 1 else 0 := by
  classical
  by_cases h : v = 0
  · subst v
    simp only [pairing, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, AddChar.map_zero_eq_one, average, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rw [ite_eq_right h, average]
    let ψ := (ZMod.stdAddChar : AddChar (ZMod 11) ℂ).compAddMonoidHom (pairing v)
    change (∑ x, ψ x) / _ = 0
    suffices ψ ≠ 0 by rw [AddChar.sum_eq_zero_iff_ne_zero.mpr this, zero_div]
    intro hψ
    apply h
    funext i
    have hi := DFunLike.congr_fun hψ (Pi.single i 1)
    have he : pairing v (Pi.single i 1) = v i := by
      change (∑ j, v j * Pi.single (M := fun _ => ZMod 11) i 1 j) = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    change ZMod.stdAddChar (pairing v (Pi.single i 1)) = 1 at hi
    rw [he] at hi
    exact (ZMod.injective_stdAddChar (N := 11)) (hi.trans ZMod.stdAddChar.map_zero_eq_one.symm)

open Classical in
/-- A character of weight at most ten has uniform mean one exactly on the integral
row and column lattice, and zero elsewhere. -/
public theorem average_filled_character {b : ℕ} (v : Slot b → ℤ) (hw : weight v ≤ 10) :
    average (fun x => character v (fill x)) = if (∃ r c, v = relation r c) then 1 else 0 := by
  classical
  simp only [character, fill_pairing]
  change average (fun x => ZMod.stdAddChar (pairing (fun p => (reduced v p : ZMod 11)) x)) = _
  rw [average_pairing, ← reduced_eq_zero_iff]
  congr 1
  apply propext
  constructor
  · intro h p
    exact (cast_eq_zero_iff ((reduced_bound v p).trans hw)).mp (congrFun h p)
  · intro h
    funext p
    simp [h p]

private theorem sum_abs_nonneg {b : ℕ} (r : Fin b → ℤ) : 0 ≤ ∑ a, |r a| :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem low_weight_columns {b : ℕ} (hb : 6 ≤ b) (r : Fin b → ℤ) (c : Fin 2 → ℤ)
    (hw : weight (relation r c) ≤ 10) :
    c = 0 ∨ ∃ t : ℤ, |t| = 1 ∧ (∀ j, c j = t) ∧ ∀ a, r a = -t := by
  have hb' : (6 : ℤ) ≤ b := by exact_mod_cast hb
  rw [weight_relation] at hw
  have heq : c 0 = c 1 := by
    by_contra h
    have hmin : 1 ≤ |c 0 - c 1| := by
      have := abs_pos.mpr (sub_ne_zero.mpr h)
      omega
    have hsum : (b : ℤ) * 2 ≤ ∑ a, (|r a| + 2 * |r a + c 0| + 2 * |r a + c 1|) := by
      calc
        _ = ∑ _a : Fin b, (2 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun a _ => by
          have htri := abs_sub (r a + c 0) (r a + c 1)
          rw [show r a + c 0 - (r a + c 1) = c 0 - c 1 by ring] at htri
          linarith [abs_nonneg (r a)]
    have hcols := hmin.trans (abs_sub (c 0) (c 1))
    omega
  let t := c 0
  have hc (j : Fin 2) : c j = t := by fin_cases j <;> first | rfl | exact heq.symm
  by_cases ht : t = 0
  · exact Or.inl (funext fun j => (hc j).trans ht)
  · right
    have ht1 : 1 ≤ |t| := by have := abs_pos.mpr ht; omega
    have hsum : (∑ a : Fin b, (|t| + 3 * |r a + t|)) ≤
        ∑ a, (|r a| + 2 * |r a + c 0| + 2 * |r a + c 1|) := by
      apply Finset.sum_le_sum
      intro a _
      have htri := abs_sub (r a + t) (r a)
      rw [show r a + t - r a = t by ring] at htri
      rw [hc, hc]
      linarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hbound : 8 * |t| + 3 * (∑ a, |r a + t|) ≤ 10 := by
      simp only [hc, Finset.sum_add_distrib, ← Finset.mul_sum] at hw hsum
      nlinarith only [hw, hsum, mul_nonneg (show 0 ≤ (b : ℤ) - 6 by omega) (abs_nonneg t)]
    have hnorm := sum_abs_nonneg (fun a => r a + t)
    have hz : ∑ a, |r a + t| = 0 := by omega
    refine ⟨t, by omega, hc, fun a => ?_⟩
    have hsingle := Finset.single_le_sum
      (f := fun a : Fin b => |r a + t|) (fun j _ => abs_nonneg (r j + t))
      (Finset.mem_univ a)
    rw [hz] at hsingle
    have := abs_eq_zero.mp (le_antisymm hsingle (abs_nonneg _))
    omega

private theorem short_row_coefficients {b : ℕ} (r : Fin b → ℤ)
    (hw : (∑ a, |r a|) ≤ 2) (hu : ∑ a, r a = 0) :
    r = 0 ∨ ∃ a s : Fin b, a ≠ s ∧
      r = fun j => (if j = a then 1 else 0) - (if j = s then 1 else 0) := by
  classical
  by_cases hr : r = 0
  · exact Or.inl hr
  · right
    have hpos : ∃ a, 0 < r a := by
      by_contra! hn
      apply hr
      funext a
      have h := Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun j : Fin b => -r j)
        (fun j _ => neg_nonneg.mpr (hn j))
      have hz := (h.mp (by simp [Finset.sum_neg_distrib, hu])) a (Finset.mem_univ a)
      simp only [Pi.zero_apply, neg_eq_zero] at hz ⊢
      exact hz
    have hneg : ∃ s, r s < 0 := by
      by_contra! hn
      apply hr
      funext a
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hu a (Finset.mem_univ a)
    obtain ⟨a, ha⟩ := hpos
    obtain ⟨s, hs⟩ := hneg
    have has : a ≠ s := by rintro rfl; omega
    have hp := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin b => |r j|)
      (show ({a, s} : Finset (Fin b)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun j _ _ => abs_nonneg (r j))
    simp [has, abs_of_nonneg ha.le, abs_of_nonpos hs.le] at hp
    have h1 : r a = 1 := by omega
    have h2 : r s = -1 := by omega
    refine ⟨a, s, has, funext fun j => ?_⟩
    by_cases hja : j = a
    · subst j
      simp [has, h1]
    by_cases hjs : j = s
    · subst j
      simp [has.symm, h2]
    have hj := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin b => |r j|)
      (show ({j, a, s} : Finset (Fin b)) ⊆ Finset.univ from Finset.subset_univ _)
      (fun k _ _ => abs_nonneg (r k))
    simp [hja, hjs, has, h1, h2] at hj
    have hj0 : r j = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (r j)])
    simp [hja, hjs, hj0]

/-- Short balanced lattice vectors are zero or an oriented difference of two rows.
There are no short lattice vectors of augmentation two or nonzero vectors of weight at most four. -/
public theorem short_relations {b : ℕ} (hb : 6 ≤ b) (r : Fin b → ℤ) (c : Fin 2 → ℤ)
    (hw : weight (relation r c) ≤ 10) :
    (augmentation (relation r c) = 0 →
      relation r c = 0 ∨ ∃ a s, a ≠ s ∧ relation r c = row a - row s) ∧
    augmentation (relation r c) ≠ 2 ∧
    (weight (relation r c) ≤ 4 → relation r c = 0) := by
  rcases low_weight_columns hb r c hw with hc | ⟨t, ht, hc, hr⟩
  · subst c
    have hw' : weight (relation r 0) = 5 * ∑ a, |r a| := by
      rw [weight_relation]
      simp only [Pi.zero_apply, abs_zero, add_zero, zero_add]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hu : augmentation (relation r 0) = 5 * ∑ a, r a := by
      simp [augmentation_relation]
    have hzero : r = 0 → relation r (0 : Fin 2 → ℤ) = 0 := by
      rintro rfl
      funext i
      rcases i with a | j | ⟨a, j, k⟩ <;> simp [relation]
    rw [hw'] at hw
    refine ⟨?_, by rw [hu]; omega, ?_⟩
    · intro hz
      rcases short_row_coefficients r (by omega) (by omega) with h | ⟨a, s, has, hh⟩
      · exact Or.inl (hzero h)
      · refine Or.inr ⟨a, s, has, funext fun i => ?_⟩
        rcases i with i | j | ⟨i, j, k⟩ <;> simp [row, relation, hh]
    · rw [hw']
      intro h
      apply hzero
      funext a
      have hsingle := Finset.single_le_sum (f := fun a : Fin b => |r a|)
        (fun j _ => abs_nonneg (r j)) (Finset.mem_univ a)
      exact abs_eq_zero.mp (by linarith [abs_nonneg (r a)])
  · have hb' : (6 : ℤ) ≤ b := by exact_mod_cast hb
    have hu : augmentation (relation r c) = (2 - b) * t := by
      rw [augmentation_relation, hc, hc]
      simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hbound : 8 ≤ weight (relation r c) := by
      rw [weight_relation, hc, hc]
      simp only [hr, neg_add_cancel, abs_zero, abs_neg, ht, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      omega
    rw [hu]
    have ht' : t = -1 ∨ t = 1 := by
      have hbnd := abs_le.mp ht.le
      have hn := abs_pos.mp (show 0 < |t| by rw [ht]; decide)
      omega
    rcases ht' with rfl | rfl <;> constructor
    all_goals first | (intro h; exfalso; omega) | (constructor <;> intro h <;> omega)

open Classical in
/-- Independent roots detect the zero exponent among all exponents of weight at most ten. -/
public theorem average_independent_character {b : ℕ} (v : Slot b → ℤ) (hw : weight v ≤ 10) :
    average (character v) = if v = 0 then 1 else 0 := by
  change average (fun x => ZMod.stdAddChar (pairing (fun i => (v i : ZMod 11)) x)) = _
  rw [average_pairing]
  congr 1
  apply propext
  constructor
  · intro h
    funext i
    have hi := Finset.single_le_sum (f := fun i => |v i|) (fun j _ => abs_nonneg (v j))
      (Finset.mem_univ i)
    exact (cast_eq_zero_iff (hi.trans hw)).mp (congrFun h i)
  · rintro rfl
    funext i
    simp

end D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseRelations
