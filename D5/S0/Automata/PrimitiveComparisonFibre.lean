/- GID: D5/S0/Automata/PrimitiveComparisonFibre
   generality: G
   mirror-B: D5/B/S0/Automata/PrimitiveComparisonFibre
   mirror-E: none(waiver:finite-period-comparison-fibres)
   anchors: []
   utility: none
   digest: Exact designated comparison and fixed-content factorization under a cyclic repetition. -/
import D5.S0.Automata.CyclicBoundedCut
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Automata.PrimitiveComparisonFibre

open CyclicBoundedCut

variable {α : Type} {d r q : ℕ}

/-- A position's residue in the repeated block. -/
def residue (hd : 0 < d) (i : Fin q) : Fin d :=
  ⟨i.val % d, Nat.mod_lt _ hd⟩

private theorem block_le (hr : 0 < r) : d ≤ d * r := by
  calc
    d = d * 1 := by simp
    _ ≤ d * r := Nat.mul_le_mul_left d (by omega)

/-- The first copy of the repeated block. -/
def sectionIndex (hr : 0 < r) (j : Fin d) : Fin (d * r) :=
  ⟨j.val, lt_of_lt_of_le j.isLt (block_le hr)⟩

theorem residue_section (hd : 0 < d) (hr : 0 < r) (j : Fin d) :
    residue hd (sectionIndex hr j) = j := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt j.isLt

/-- Literal repetition of a block with designated symbols and positions. -/
def repeatWord (hd : 0 < d) (u : Fin d → α) : Fin (d * r) → α :=
  fun i => u (residue hd i)

def firstBlock (hr : 0 < r) (w : Fin (d * r) → α) : Fin d → α :=
  fun j => w (sectionIndex hr j)

/-- Period factorization means equality with the canonical first representative. -/
def FactorsThrough (hd : 0 < d) (hr : 0 < r) (w : Fin (d * r) → α) : Prop :=
  ∀ i, w i = w (sectionIndex hr (residue hd i))

theorem first_repeat (hd : 0 < d) (hr : 0 < r) (u : Fin d → α) :
    firstBlock hr (repeatWord (r := r) hd u) = u := by
  funext j
  exact congrArg u (residue_section hd hr j)

theorem repeat_first (hd : 0 < d) (hr : 0 < r) (w : Fin (d * r) → α)
    (h : FactorsThrough hd hr w) :
    repeatWord hd (firstBlock hr w) = w := by
  funext i
  exact (h i).symm

theorem factors_repeat (hd : 0 < d) (hr : 0 < r) (u : Fin d → α) :
    FactorsThrough hd hr (repeatWord hd u) := by
  intro i
  change u (residue hd i) = u (residue hd (sectionIndex hr (residue hd i)))
  rw [residue_section hd hr]

/-- Exact characterization by all residue-fibre equalities, independent of the section. -/
theorem factors_iff_const (hd : 0 < d) (hr : 0 < r) (w : Fin (d * r) → α) :
    FactorsThrough hd hr w ↔
      ∀ i j, residue hd i = residue hd j → w i = w j := by
  constructor
  · intro h i j hij
    rw [h i, h j, hij]
  · intro h i
    apply h
    exact (residue_section hd hr (residue hd i)).symm

/-- Every repeated-table fibre has a unique actual root. -/
theorem factors_iff_unique_root (hd : 0 < d) (hr : 0 < r) (w : Fin (d * r) → α) :
    FactorsThrough hd hr w ↔ ∃! u : Fin d → α, repeatWord hd u = w := by
  constructor
  · intro h
    refine ⟨firstBlock hr w, repeat_first hd hr w h, ?_⟩
    intro u hu
    rw [← hu, first_repeat hd hr]
  · rintro ⟨u, hu, _⟩
    rw [← hu]
    exact factors_repeat hd hr u

/-- Actual cyclic-table extension, with positions reduced modulo the period. -/
def cyclicExtension (hq : 0 < q) (w : Fin q → α) (i : ℕ) : α :=
  w ⟨i % q, Nat.mod_lt _ hq⟩

/-- Literal repetition has period d in the actual CyclicBoundedCut interface. -/
theorem repeat_shiftPeriod (hd : 0 < d) (hr : 0 < r) (u : Fin d → α) :
    ShiftPeriod (cyclicExtension (Nat.mul_pos hd hr) (repeatWord hd u)) d := by
  intro i
  apply congrArg u
  apply Fin.ext
  have hdvd : d ∣ d * r := ⟨r, rfl⟩
  change ((i + d) % (d * r)) % d = (i % (d * r)) % d
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
  simp

/-- The cyclic translation condition is exactly the period-factorization slice. -/
theorem factors_iff_shiftPeriod (hd : 0 < d) (hr : 0 < r)
    (w : Fin (d * r) → α) :
    FactorsThrough hd hr w ↔
    ShiftPeriod (cyclicExtension (Nat.mul_pos hd hr) w) d := by
  constructor
  · intro h
    rw [← repeat_first hd hr w h]
    exact repeat_shiftPeriod hd hr _
  · intro hp i
    let f := cyclicExtension (Nat.mul_pos hd hr) w
    have hp' : ShiftPeriod f d := hp
    have hmul (j k : ℕ) : f (j + d * k) = f j := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp', ih]
    have hred : f i.val = f (i.val % d) := by
      calc
        f i.val = f (i.val % d + d * (i.val / d)) :=
          congrArg f (Nat.mod_add_div i.val d).symm
        _ = f (i.val % d) := hmul _ _
    change w ⟨i.val % (d * r), Nat.mod_lt _ (Nat.mul_pos hd hr)⟩ =
      w ⟨(i.val % d) % (d * r), Nat.mod_lt _ (Nat.mul_pos hd hr)⟩ at hred
    have hlt : i.val % d < d * r := lt_of_lt_of_le (Nat.mod_lt _ hd) (block_le hr)
    simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt hlt, sectionIndex, residue] using hred

/-- Position decomposition into residue and repetition index. -/
def splitIndex (hd : 0 < d) : Fin (d * r) ≃ Fin d × Fin r where
  toFun i := (residue hd i, ⟨i.val / d, by
    by_contra! h
    have hmul := Nat.mul_le_mul_left d h
    have hdiv := Nat.mod_add_div i.val d
    have hit := i.isLt
    omega⟩)
  invFun z := ⟨z.1.val + d * z.2.val, by
    have hk := z.2.isLt
    have hmul := Nat.mul_le_mul_left d (show z.2.val + 1 ≤ r by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hlt := z.1.isLt
    omega⟩
  left_inv i := by
    apply Fin.ext
    exact Nat.mod_add_div i.val d
  right_inv z := by
    have hmod : (z.1.val + d * z.2.val) % d = z.1.val := by
      rw [Nat.add_mod]
      simp [Nat.mod_eq_of_lt z.1.isLt]
    have hdecomp := Nat.mod_add_div (z.1.val + d * z.2.val) d
    rw [hmod] at hdecomp
    have hmul : d * ((z.1.val + d * z.2.val) / d) = d * z.2.val := by omega
    apply Prod.ext
    · apply Fin.ext
      exact hmod
    · apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left hd hmul

section Counting
variable [Fintype α] [DecidableEq α]

/-- Exact labelled content, not the unlabelled support histogram. -/
noncomputable def labelCount (w : Fin q → α) (a : α) : ℕ :=
  Fintype.card {i : Fin q // w i = a}

/-- Actual positions of one label split into its root positions and copy index. -/
def labelFibreEquiv (hd : 0 < d) (u : Fin d → α) (a : α) :
    {i : Fin (d * r) // repeatWord hd u i = a} ≃
      {j : Fin d // u j = a} × Fin r where
  toFun i := (⟨(splitIndex hd i.val).1, i.property⟩, (splitIndex hd i.val).2)
  invFun z := ⟨(splitIndex hd).symm (z.1.val, z.2), by
    have h := congrArg Prod.fst ((splitIndex hd : Fin (d * r) ≃ Fin d × Fin r).apply_symm_apply (z.1.val, z.2))
    change residue hd ((splitIndex hd).symm (z.1.val, z.2)) = z.1.val at h
    change u (residue hd ((splitIndex hd).symm (z.1.val, z.2))) = a
    rw [h]
    exact z.1.property⟩
  left_inv i := by
    apply Subtype.ext
    exact (splitIndex hd).symm_apply_apply i.val
  right_inv z := by
    have h := (splitIndex hd : Fin (d * r) ≃ Fin d × Fin r).apply_symm_apply (z.1.val, z.2)
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst h
    · change ((splitIndex hd : Fin (d * r) ≃ Fin d × Fin r) ((splitIndex hd).symm (z.1.val, z.2))).2 = z.2
      exact congrArg Prod.snd h

/-- Repetition multiplies every designated label frequency by the same factor. -/
theorem labelCount_repeat (hd : 0 < d) (u : Fin d → α) (a : α) :
    labelCount (repeatWord (r := r) hd u) a = r * labelCount u a := by
  simpa [labelCount, Nat.mul_comm] using
    (Fintype.card_congr (labelFibreEquiv (r := r) hd u a))

/-- Arbitrary designated pairwise equality readout (order, repeated edges and loops retained). -/
def signature (w : Fin q → α) (E : List (Fin q × Fin q)) : List Bool :=
  E.map (fun e => decide (w e.1 = w e.2))

def projectedEdges (hd : 0 < d) (E : List (Fin q × Fin q)) :
    List (Fin d × Fin d) := E.map (fun e => (residue hd e.1, residue hd e.2))

/-- Every designated equality or inequality bit is unchanged by reducing its indices. -/
theorem signature_repeat (hd : 0 < d) (u : Fin d → α)
    (E : List (Fin (d * r) × Fin (d * r))) :
    signature (repeatWord hd u) E = signature u (projectedEdges hd E) := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    change decide (u (residue hd e.1) = u (residue hd e.2)) ::
      signature (repeatWord hd u) E = decide (u (residue hd e.1) = u (residue hd e.2)) ::
        signature u (projectedEdges hd E)
    rw [ih]

/-- Actual ambient fixed-content, fixed-signature period fibre. -/
def AmbientFibre (hd : 0 < d) (hr : 0 < r) (F : α → ℕ)
    (E : List (Fin (d * r) × Fin (d * r))) (S : List Bool) :=
  {w : Fin (d * r) → α // FactorsThrough hd hr w ∧
    (∀ a, labelCount w a = r * F a) ∧ signature w E = S}

/-- Actual shorter word fibre with same signature on projected edges. -/
def RootFibre (hd : 0 < d) (F : α → ℕ)
    (E : List (Fin q × Fin q)) (S : List Bool) :=
  {u : Fin d → α // (∀ a, labelCount u a = F a) ∧
    signature u (projectedEdges hd E) = S}

/-- Fixed-content comparison fibres on the period-divisor slice are exactly the
    root fibres on the reduced graph; this is the finite object used in Möbius inversion. -/
noncomputable def periodFibreEquiv (hd : 0 < d) (hr : 0 < r) (F : α → ℕ)
    (E : List (Fin (d * r) × Fin (d * r))) (S : List Bool) :
    AmbientFibre hd hr F E S ≃ RootFibre hd F E S where
  toFun w := ⟨firstBlock hr w.val, by
    have hrep := repeat_first hd hr w.val w.property.1
    constructor
    · intro a
      have hm : r * labelCount (firstBlock hr w.val) a = r * F a := by
        rw [← labelCount_repeat (r := r) hd, hrep]
        exact w.property.2.1 a
      exact Nat.eq_of_mul_eq_mul_left hr hm
    · rw [← signature_repeat (r := r) hd, hrep]
      exact w.property.2.2⟩
  invFun u := ⟨repeatWord hd u.val,
    factors_repeat hd hr u.val,
    (by intro a; rw [labelCount_repeat, u.property.1 a]),
    (by rw [signature_repeat]; exact u.property.2)⟩
  left_inv w := Subtype.ext (repeat_first hd hr w.val w.property.1)
  right_inv u := Subtype.ext (first_repeat hd hr u.val)

/-- The exact labelled observation-fibre cardinality identity for a prescribed repetition. -/
theorem periodFibre_card (hd : 0 < d) (hr : 0 < r) (F : α → ℕ)
    (E : List (Fin (d * r) × Fin (d * r))) (S : List Bool) :
    Nat.card (AmbientFibre hd hr F E S) = Nat.card (RootFibre hd F E S) :=
  Nat.card_congr (periodFibreEquiv hd hr F E S)

end Counting

#print axioms residue_section
#print axioms first_repeat
#print axioms repeat_first
#print axioms factors_repeat
#print axioms factors_iff_const
#print axioms factors_iff_unique_root
#print axioms repeat_shiftPeriod
#print axioms factors_iff_shiftPeriod
#print axioms splitIndex
#print axioms labelFibreEquiv
#print axioms labelCount_repeat
#print axioms signature_repeat
#print axioms periodFibreEquiv
#print axioms periodFibre_card

end D5.S0.Automata.PrimitiveComparisonFibre
