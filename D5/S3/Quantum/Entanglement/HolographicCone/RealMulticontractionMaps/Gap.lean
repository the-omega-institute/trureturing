/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Ternary midpoint distributions and the wheel cut minimum. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Model



/-! Ternary midpoint distributions and the wheel cut minimum. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A I J V E : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype E]
variable {X : I → Type} {Y : J → Type}
variable [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
variable [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)]

public abbrev T := Fin 3
public abbrev Six := Fin 6
public def tv {C : Type} [Fintype C] (p q : C → K) := (∑ i, |p i - q i|) / 2
public def Simplex {C : Type} [Fintype C] (p : C → K) :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
public def IsSimplexMulticontractionMap (s : Spec K A X Y)
    (f : Cube X → ∀ j, Y j → K) :=
  (∀ u j, Simplex (f u j)) ∧ (∀ a j, f (s.x a) j = atom (s.y a j)) ∧
  ∀ u v, ∑ j, s.β j * tv (f u j) (f v j) ≤ dist s u v

public def lab : Six → T := ![0, 1, 1, 2, 2, 0]
public def wheel (b : Six → A) : Graph ℚ A (A ⊕ T) (Fin 9) :=
  ⟨Sum.inl, ![.inl (b 0), .inl (b 1), .inl (b 2), .inl (b 3), .inl (b 4), .inl (b 5),
    .inr 0, .inr 1, .inr 2],
    ![.inr 0, .inr 0, .inr 1, .inr 1, .inr 2, .inr 2, .inr 1, .inr 2, .inr 0],
    ![2, 2, 2, 2, 2, 2, 1, 1, 1], by intro i; fin_cases i <;> norm_num⟩

set_option maxHeartbeats 2000000 in
-- Finite color enumeration expands the stated coordinate and edge sums.
private theorem tiny (x y z : T) : (8 : ℚ) ≤
    2 * δ (0 : T) x + (2 * δ (1 : T) x + (2 * δ (1 : T) y + (2 * δ (2 : T) y +
    (2 * δ (2 : T) z + (2 * δ (0 : T) z + (δ x y + (δ y z + δ z x))))))) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [δ]

public theorem wheel_exact (b : Six → A) (B : A → T) (h : ∀ i, B (b i) = lab i) :
    S (wheel b) B = 8 := by
  have m := minimum (wheel b) Sum.inl_injective B
  let c := opt (wheel b) B
  have e (i : Six) : c (.inl (b i)) = lab i := (m.1 _).trans (h i)
  apply le_antisymm
  · refine (m.2 (Sum.elim B (fun _ => 0)) (fun _ => rfl)).trans ?_
    norm_num [cut, wheel, Fin.sum_univ_succ, h, lab, δ]
  · change 8 ≤ cut (wheel b) c
    simp only [cut, wheel, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fintype.sum_empty, add_zero, one_mul]
    simpa [lab, e] using tiny (c (.inr 0)) (c (.inr 1)) (c (.inr 2))

public def mid (x y : T) (i : T) : ℚ := (atom x i + atom y i : ℚ) / 2

public theorem mid_simplex (x y : T) : Simplex (mid x y) := by
  constructor
  · intro i
    exact div_nonneg (add_nonneg (atom_nonneg _ _) (atom_nonneg _ _)) (by norm_num)
  · simpa only [mid, mul_one, add_self_div_two] using atom_average x y (fun _ => (1 : ℚ))

end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
