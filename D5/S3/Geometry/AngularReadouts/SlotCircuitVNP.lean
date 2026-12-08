/- GID: D5/S3/Geometry/AngularReadouts/SlotCircuitVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotCircuitVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomially bounded Boolean recognizers for complete visible words place their original rational slot polynomial family in the imported VNP model. -/
import D5.S3.Geometry.AngularReadouts.SlotCircuitWitness
import D5.S3.Combinatorics.AlgebraicComplexity.Statement
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.Final.CClasses

namespace D5.S3.Geometry.AngularReadouts.SlotCircuitVNP
open SlotCircuitWitness BooleanLookupFormula FreeSlotPolynomial PartialSlotFeasibility IntervalTape MvPolynomial
open Std.Sat
set_option autoImplicit false
variable {σ τ : Type} {n : ℕ}

/-- Count scalar and variable leaves. Each subtraction can be emitted with -1, a product and a sum. -/
theorem formula_leaf_size (f : Formula σ) (v : σ → MvPolynomial τ ℚ)
    (leaf : ∀ i, Nc.CSize (v i) 1 1) :
    Nc.CSize (f.eval C v) (4*f.gates+1) f.degree := by
  induction f with
  | var x => exact leaf x
  | scalar q => exact Nc.CSize.const _
  | add a b ha hb =>
    have h := (ha.mono le_rfl (le_max_left _ b.degree)).add (hb.mono le_rfl (le_max_right a.degree _))
    exact h.mono (by simp [Formula.gates]; omega) le_rfl
  | mul a b ha hb => exact (ha.mul hb).mono (by simp [Formula.gates]; omega) le_rfl
  | sub a b ha hb =>
    have neg := (Nc.CSize.const (X := τ) (-1:ℚ)).mul hb
    have h := (ha.mono le_rfl (le_max_left _ b.degree)).add
      (neg.mono le_rfl (by simp))
    simpa [Formula.eval,Formula.degree,sub_eq_add_neg] using
      h.mono (s' := 4*(a.sub b).gates+1) (by simp [Formula.gates]; omega) le_rfl

theorem formula_size (f : Formula σ) (ρ : σ → τ) :
    Nc.CSize (f.eval C (X ∘ ρ) : MvPolynomial τ ℚ) (4*f.gates+1) f.degree :=
  formula_leaf_size _ _ (fun _ => Nc.CSize.var _)

private noncomputable def relabel (o : Recognizer n) : Variable o → SlotVar n ⊕ Fin (Fintype.card (Guess o)) :=
  Sum.map id (Fintype.equivFin (Guess o))

noncomputable def summand (o : Recognizer n) : MvPolynomial (SlotVar n ⊕ Fin (Fintype.card (Guess o))) ℚ :=
  (body o).eval C (X ∘ relabel o)

theorem summand_size (o : Recognizer n) :
    Nc.CSize (summand o) (48*o.aig.decls.size+1012*n+13) (3*o.aig.decls.size+7*n+1) := by
  have h := SlotCircuitWitness.bounds o
  exact (formula_size (body o) (relabel o)).mono (by omega) h.2

theorem formula_map (f : Formula σ) (w : σ → MvPolynomial τ ℚ) {ι : Type} (v : τ → MvPolynomial ι ℚ) :
    aeval v (f.eval C w) = f.eval C (aeval v ∘ w) := by
  induction f with
  | scalar q => simp [Formula.eval]
  | var p => rfl
  | add a b ha hb => simp only [Formula.eval,map_add,ha,hb]
  | sub a b ha hb => simp only [Formula.eval,map_sub,ha,hb]
  | mul a b ha hb => simp only [Formula.eval,map_mul,ha,hb]

theorem formula_subst (f : Formula σ) (ρ : σ → τ) {ι : Type} (v : τ → MvPolynomial ι ℚ) :
    aeval v (f.eval C (X ∘ ρ)) = f.eval C (v ∘ ρ) := by
  simpa [Function.comp_def] using formula_map f (X ∘ ρ) v

theorem sum_fin (o : Recognizer n) (ws : List Window)
    (ok : ∀ s, AIG.denote (encode s) o = true ↔ feasible (fun i => some (s i)) ws) :
    unrestricted n ws = ∑ e : Fin (Fintype.card (Guess o)) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (summand o) := by
  rw [← sum_boolean o ws ok]
  let q := Fintype.equivFin (Guess o)
  apply Fintype.sum_equiv (q.arrowCongr (Equiv.refl Bool))
  intro b
  rw [summand,formula_subst]
  apply congrArg ((body o).eval C)
  funext v
  cases v with
  | inl v => rfl
  | inr j => change AIGWitnessFormula.scalarBit (b j) = AIGWitnessFormula.scalarBit (b (q.symm (q j)))
             rw [q.symm_apply_apply]

noncomputable def family (frames : ℕ → ℕ) (ws : ℕ → List Window) : Statement.Family ℚ where
  vars k := SlotVar (frames k)
  poly k := unrestricted (frames k) (ws k)

private theorem absorb (k a : ℕ) :
    1024*(k^a+a)+13 ≤ k^(1024*(a+2))+1024*(a+2) := by
  by_cases hk : k ≤ 1
  · have h : k^a ≤ 1 := (Nat.pow_le_pow_left hk a).trans (by simp)
    omega
  · have h : 1024 ≤ k^10 := (by simpa using Nat.pow_le_pow_left (show 2 ≤ k by omega) 10)
    have step : k^a * k^10 ≤ k^(1024*(a+2)) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have := (Nat.mul_le_mul_left (k^a) h).trans step
    omega

/-- A nonuniform recognizer sequence is sufficient. No correctness premise is required on invalid codes. -/
theorem member (frames : ℕ → ℕ) (ws : ℕ → List Window) (o : ∀ k, Recognizer (frames k))
    (ok : ∀ k s, AIG.denote (encode s) (o k) = true ↔ feasible (fun i => some (s i)) (ws k))
    (bounded : ∃ a : ℕ, ∀ k, frames k + (o k).aig.decls.size ≤ k^a+a) :
    family frames ws ∈ Statement.VNP ℚ := by
  obtain ⟨a,h⟩ := bounded
  refine ⟨fun k => Fintype.card (Guess (o k)),fun k => summand (o k),⟨1024*(a+2),?_⟩,?_⟩
  · intro k
    have ab := absorb k a
    have hk := h k
    have sz := summand_size (o k)
    refine ⟨?_,sz.2.trans (by omega),sz.1.mono (by omega)⟩
    change Fintype.card (SlotVar (frames k) ⊕ Fin (Fintype.card (Guess (o k)))) ≤ _
    simp only [Fintype.card_sum,Fintype.card_fin,SlotVar,Fintype.card_prod,FreeSlotPolynomial.names]
    omega
  · exact fun k => sum_fin (o k) (ws k) (ok k)

end D5.S3.Geometry.AngularReadouts.SlotCircuitVNP
