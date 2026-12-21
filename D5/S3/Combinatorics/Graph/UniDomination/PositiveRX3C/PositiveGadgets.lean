/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveGadgets
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Gadgets for the binary uni-domination reduction. -/

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Foucaud45946.Positive

def One (a b c : Bool) : Prop := a.toNat + b.toNat + c.toNat = 1

instance (a b c : Bool) : Decidable (One a b c) := by
  unfold One
  infer_instance

def onTriple (value : Fin 3 → Bool) : Prop := One (value 0) (value 1) (value 2)

def Satisfies {V C : Type} (formula : C → Fin 3 → V) (value : V → Bool) : Prop :=
  ∀ c, onTriple (fun s => value (formula c s))

def Satisfiable {V C : Type} (formula : C → Fin 3 → V) : Prop :=
  ∃ value : V → Bool, Satisfies formula value

theorem eq_of_one_pair (a b u v : Bool) (hu : One u a b) (hv : One v a b) :
    u = v := by
  cases a <;> cases b <;> cases u <;> cases v <;> simp_all [One]

theorem one_complement (x : Bool) : One x false (!x) := by
  cases x <;> decide

theorem one_complement_rev (x : Bool) : One (!x) false x := by
  cases x <;> decide

/-- Original variables have tags 0, 1, 2. Their copies have tags 3, 4, 5. -/
def doubleTable : Fin 5 → Fin 3 → Fin 6 :=
  ![![0, 1, 5], ![3, 1, 2], ![0, 4, 5], ![3, 4, 2], ![3, 4, 5]]

theorem double_table_iff (v : Fin 6 → Bool) :
    Satisfies doubleTable v ↔
      One (v 0) (v 1) (v 2) ∧ v 3 = v 0 ∧ v 4 = v 1 ∧ v 5 = v 2 := by
  have ht : Satisfies doubleTable v ↔
      One (v 0) (v 1) (v 5) ∧ One (v 3) (v 1) (v 2) ∧
      One (v 0) (v 4) (v 5) ∧ One (v 3) (v 4) (v 2) ∧ One (v 3) (v 4) (v 5) := by
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2, h 3, h 4⟩
    · rintro ⟨h0, h1, h2, h3, h4⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
  rw [ht]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> cases v 3 <;> cases v 4 <;> cases v 5 <;> decide

/-- The wheel consumes two incidences of each of its three rim variables. -/
theorem wheel_iff (z a b c : Bool) :
    (One z a b ∧ One z b c ∧ One z a c) ↔
      (z = true ∧ a = false ∧ b = false ∧ c = false) := by
  cases z <;> cases a <;> cases b <;> cases c <;> decide

/-- A leg contains the two wheels and the three variables incident with each connector.
Tags 0-3 are the upper wheel, 4-7 the lower wheel, and 8 the middle variable.
Tags 9, 10, 11 are the external A, B, and unprimed double-clause variables. -/
def legTable : Fin 10 → Fin 3 → Fin 12 :=
  ![![0, 1, 2], ![0, 2, 3], ![0, 1, 3],
    ![4, 5, 6], ![4, 6, 7], ![4, 5, 7],
    ![8, 2, 6], ![8, 3, 7], ![8, 9, 5], ![10, 1, 11]]

theorem leg_table_iff (v : Fin 12 → Bool) :
    Satisfies legTable v ↔
      v 0 = true ∧ v 1 = false ∧ v 2 = false ∧ v 3 = false ∧
      v 4 = true ∧ v 5 = false ∧ v 6 = false ∧ v 7 = false ∧
      v 8 = true ∧ v 9 = false ∧ v 10 = !(v 11) := by
  change (∀ i : Fin 10, onTriple (fun s => v (legTable i s))) ↔ _
  constructor
  · intro h
    obtain ⟨hz, hp, hq, hr⟩ := (wheel_iff (v 0) (v 1) (v 2) (v 3)).mp
      ⟨h 0, h 1, h 2⟩
    obtain ⟨hz', hp', hq', hr'⟩ := (wheel_iff (v 4) (v 5) (v 6) (v 7)).mp
      ⟨h 3, h 4, h 5⟩
    have hm : One (v 8) (v 2) (v 6) := h 6
    have ha : One (v 8) (v 9) (v 5) := h 8
    have hb : One (v 10) (v 1) (v 11) := h 9
    rw [hq, hq'] at hm
    have ht : v 8 = true := by
      generalize v 8 = x at hm ⊢
      cases x <;> simp_all [One]
    rw [ht, hp'] at ha
    have hf : v 9 = false := by
      generalize v 9 = x at ha ⊢
      cases x <;> simp_all [One]
    rw [hp] at hb
    have hb' : v 10 = !(v 11) := by
      generalize v 10 = x at hb ⊢
      generalize v 11 = y at hb ⊢
      cases x <;> cases y <;> simp_all [One]
    exact ⟨hz, hp, hq, hr, hz', hp', hq', hr', ht, hf, hb'⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ i
    fin_cases i
    · change One (v 0) (v 1) (v 2)
      rw [h0, h1, h2]
      decide
    · change One (v 0) (v 2) (v 3)
      rw [h0, h2, h3]
      decide
    · change One (v 0) (v 1) (v 3)
      rw [h0, h1, h3]
      decide
    · change One (v 4) (v 5) (v 6)
      rw [h4, h5, h6]
      decide
    · change One (v 4) (v 6) (v 7)
      rw [h4, h6, h7]
      decide
    · change One (v 4) (v 5) (v 7)
      rw [h4, h5, h7]
      decide
    · change One (v 8) (v 2) (v 6)
      rw [h8, h2, h6]
      decide
    · change One (v 8) (v 3) (v 7)
      rw [h8, h3, h7]
      decide
    · change One (v 8) (v 9) (v 5)
      rw [h8, h9, h5]
      decide
    · change One (v 10) (v 1) (v 11)
      rw [h10, h1]
      exact one_complement_rev (v 11)

end Foucaud45946.Positive
