/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Projection certificates and deterministic versus distributional separations. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Model



/-! Projection certificates and deterministic versus distributional separations. -/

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

variable (s : Spec K A X Y)
public def Deterministic := ∃ p : ∀ j, Part s j, ∀ u v,
  ∑ j, s.β j * δ ((p j).val u) ((p j).val v) ≤ dist s u v

public def doubled (K C : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Spec K C (fun _ : Bool => C) (fun _ : Unit => C) :=
  ⟨fun a _ => a, fun a _ => a, fun _ => 1, fun _ => 2, by simp, by simp⟩

variable {C : Type} [Fintype C] [Nonempty C]

public def projectPart (K C : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (i : Bool) : Part (doubled K C) () := ⟨fun u => u i, fun _ => rfl⟩

public def halves (K C : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Law (doubled K C) := fun _ p =>
  (atom (projectPart K C true) p + atom (projectPart K C false) p : K) / 2

omit [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)] [Fintype A] in
public theorem two_laws (p q : ∀ j, Part s j)
    (h : ∀ u v, (∑ j, s.β j * ((δ ((p j).val u) ((p j).val v) +
      δ ((q j).val u) ((q j).val v)) / 2)) ≤ dist s u v) :
    IsDistributionalMulticontractionMap s (fun j z => (atom (p j) z + atom (q j) z) / 2) := by
  constructor
  · intro j z
    exact div_nonneg (add_nonneg (atom_nonneg _ _) (atom_nonneg _ _)) (by norm_num)
  constructor
  · intro j
    simpa only [mul_one, add_self_div_two] using atom_average (p j) (q j) (fun _ => (1 : K))
  · intro u v
    simp only [sep, atom_average]
    exact h u v

omit [Nonempty C] in
public theorem half_certificate :
    IsDistributionalMulticontractionMap (doubled K C) (halves K C) := by
  apply two_laws _ (fun _ => projectPart K C true) (fun _ => projectPart K C false)
  intro u v
  simp [projectPart, dist, doubled]
  linarith

public theorem deterministic_incomplete [Nontrivial C] :
    Valid (doubled K C) ∧ ¬ Deterministic (doubled K C) := by
  refine ⟨distributional_mcm_sound _ half_certificate, ?_⟩
  rintro ⟨p, h⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne C
  let u := fun b : Bool => if b then x else y
  have e (a : C) : (p ()).val (fun _ => a) = a := (p ()).property a
  have m := h u (fun _ => x)
  have n := h u (fun _ => y)
  simp only [univ_unique, PUnit.default_eq_unit, doubled, e, sum_singleton, dist,
    Fintype.univ_bool, one_mul, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert] at m n
  by_cases b : (p ()).val u = x
  · rw [b] at n
    norm_num [u, δ, hxy] at n
  · have d : (2 : K) * δ ((p ()).val u) x ≤ δ (u true) x + δ (u false) x := m
    rw [show (δ ((p ()).val u) x : K) = 1 by simp [δ, b]] at d
    norm_num [u, δ, Ne.symm hxy] at d

end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
