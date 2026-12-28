/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AxisRoutingCompleteness
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AxisRoutingCompleteness
   mirror-E: none(waiver:affine-word-routing-completeness)
   anchors: []
   utility: none
   digest: A cyclic axis gate makes the fixed affine word language complete at every finite arity. -/

import D5.S3.Quantum.Algebra.AffineWalsh.AxisTermCompleteness
import D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingTerm

namespace D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingCompleteness

open FiniteAffine AxisTermLocality AxisRoutingTerm AxisTermCompleteness
open XorFromComposition (withoutXor)

set_option autoImplicit false

private def assemble (a : Fin 3 → Fin 4 × Fin 4) : Affine :=
  ⟨((a 0).1, (a 1).1, (a 2).1), ((a 0).2, (a 1).2, (a 2).2)⟩

private theorem axisPair_assemble (a : Fin 3 → Fin 4 × Fin 4) (k : Fin 3) :
    axisPair k (assemble a) = a k := by
  fin_cases k <;> rfl

private theorem assemble_axisPairs (a : Affine) :
    assemble (fun k => axisPair k a) = a := by
  rcases a with ⟨⟨a₀, a₁, a₂⟩, ⟨b₀, b₁, b₂⟩⟩
  rfl

private def rotate (r : Fin 3) (a : Affine) : Affine :=
  ![a, cycleAxes a, cycleAxes (cycleAxes a)] r

private theorem axisPair_rotate (k i : Fin 3) (a : Affine) :
    axisPair k (rotate (k - i) a) = axisPair i a := by
  fin_cases k <;> fin_cases i <;> rfl

private abbrev slot {n : Nat} : Fin 3 × Fin n ≃ Fin (3 * n) :=
  finProdFinEquiv

private def expand {n : Nat} (u : Fin n → Affine) (x : Fin (3 * n)) : Affine :=
  let p := (slot (n := n)).symm x
  rotate p.1 (u p.2)

private def reconstruct {n : Nat} (k : Fin 3) (v : Fin (3 * n) → Affine) : Fin n → Affine :=
  fun j => assemble (fun i => axisPair k (v (slot (k - i, j))))

private theorem reconstruct_expand {n : Nat} (k : Fin 3) (u : Fin n → Affine) :
    reconstruct k (expand u) = u := by
  funext j
  calc
    reconstruct k (expand u) j =
        assemble (fun i => axisPair k (rotate (k - i) (u j))) := by
      simp only [reconstruct, expand, Equiv.symm_apply_apply]
    _ = assemble (fun i => axisPair i (u j)) :=
      congrArg assemble (funext fun i => axisPair_rotate k i (u j))
    _ = u j := assemble_axisPairs (u j)

private def lifted {n : Nat} (f : (Fin n → Affine) → Affine) (v : Fin (3 * n) → Affine) : Affine :=
  assemble (fun k => axisPair k (f (reconstruct k v)))

private theorem lifted_local {n : Nat} (f : (Fin n → Affine) → Affine)
    (k : Fin 3) (u v : Fin (3 * n) → Affine)
    (agree : ∀ x, axisPair k (u x) = axisPair k (v x)) :
    axisPair k (lifted f u) = axisPair k (lifted f v) := by
  have same : reconstruct k u = reconstruct k v := by
    funext j
    exact congrArg assemble (funext fun i => agree (slot (k - i, j)))
  simp only [lifted, axisPair_assemble, same]

private theorem lifted_expand {n : Nat} (f : (Fin n → Affine) → Affine) (u : Fin n → Affine) :
    lifted f (expand u) = f u := by
  simp only [lifted, reconstruct_expand, assemble_axisPairs]

private def rotateTerm {n : Nat} (r : Fin 3) (t : Term (Fin n)) : Term (Fin n) :=
  ![t, Term.route t, Term.route (Term.route t)] r

private def rotationLeaf {n : Nat} (x : Fin (3 * n)) : Term (Fin n) :=
  let p := (slot (n := n)).symm x
  rotateTerm p.1 (.variable p.2)

private theorem eval_rotateTerm {n : Nat} (r : Fin 3) (t : Term (Fin n)) (u : Fin n → Affine) :
    (rotateTerm r t).eval cycleAxes u = rotate r (t.eval cycleAxes u) := by
  fin_cases r <;> rfl

private theorem eval_rotationLeaf {n : Nat} (u : Fin n → Affine) (x : Fin (3 * n)) :
    (rotationLeaf x).eval cycleAxes u = expand u x := by
  simp only [rotationLeaf, eval_rotateTerm, Term.eval, expand]

private def substituteXorFree {m n : Nat} (leaf : Fin m → Term (Fin n)) :
    (t : WordTerm (Fin m)) → withoutXor t → Term (Fin n)
  | .variable x, _ => leaf x
  | .constant a, _ => .constant a
  | .comp l r, h => .comp (substituteXorFree leaf l h.1) (substituteXorFree leaf r h.2)
  | .xor _ _, h => False.elim h
  | .swap t, h => .swap (substituteXorFree leaf t h)

private theorem eval_substituteXorFree {m n : Nat} (leaf : Fin m → Term (Fin n))
    (t : WordTerm (Fin m)) (h : withoutXor t) (routing : Affine → Affine) (u : Fin n → Affine) :
    (substituteXorFree leaf t h).eval routing u =
      t.eval (fun x => (leaf x).eval routing u) := by
  induction t with
  | «variable» _ => rfl
  | constant _ => rfl
  | comp l r hl hr => exact congrArg₂ FiniteAffine.comp (hl h.1) (hr h.2)
  | xor _ _ _ _ => exact h.elim
  | swap t ih => exact congrArg HalfwordControl.swap (ih h)

/-- Composition, halfword exchange, and cycling all three axes suffice at every finite arity. -/
theorem representable_with_cycle (n : Nat) (f : (Fin n → Affine) → Affine) :
    ∃ t : Term (Fin n), ∀ u, t.eval cycleAxes u = f u := by
  obtain ⟨t, ht, computes⟩ :=
    (representable_iff_axis_local (3 * n) (lifted f)).mpr (lifted_local f)
  refine ⟨substituteXorFree rotationLeaf t ht, ?_⟩
  intro u
  calc
    (substituteXorFree rotationLeaf t ht).eval cycleAxes u =
        t.eval (fun x => (rotationLeaf x).eval cycleAxes u) :=
      eval_substituteXorFree rotationLeaf t ht cycleAxes u
    _ = t.eval (expand u) := congrArg (fun v => t.eval v) (funext (eval_rotationLeaf u))
    _ = lifted f (expand u) := computes (expand u)
    _ = f u := lifted_expand f u


private abbrev exchangeAxis : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- An output axis depends only on input pairs on its own orbit under the first-two exchange. -/
def ExchangeLocal {Var : Type*} (f : (Var → Affine) → Affine) : Prop :=
  ∀ (k : Fin 3) (u v : Var → Affine),
    (∀ x, axisPair k (u x) = axisPair k (v x) ∧
      axisPair (exchangeAxis k) (u x) = axisPair (exchangeAxis k) (v x)) →
    axisPair k (f u) = axisPair k (f v)

private theorem axisPair_exchange (k : Fin 3) (a : Affine) :
    axisPair k (exchangeFirstTwo a) = axisPair (exchangeAxis k) a := by
  fin_cases k <;> rfl

private theorem eval_exchange_local {Var : Type*} (t : Term Var) :
    ExchangeLocal (fun u => t.eval exchangeFirstTwo u) := by
  induction t with
  | «variable» x => exact fun _ _ _ h => (h x).1
  | constant _ => exact fun _ _ _ _ => rfl
  | comp l r hl hr =>
      intro k u v h
      let gate : WordTerm (Fin 2) := .comp (.variable 0) (.variable 1)
      exact gate.eval_axis_congr k
        ![l.eval exchangeFirstTwo u, r.eval exchangeFirstTwo u]
        ![l.eval exchangeFirstTwo v, r.eval exchangeFirstTwo v] (by
          intro i
          fin_cases i
          · exact hl k u v h
          · exact hr k u v h)
  | swap t ih =>
      intro k u v h
      let gate : WordTerm Unit := .swap (.variable ())
      exact gate.eval_axis_congr k
        (fun _ => t.eval exchangeFirstTwo u) (fun _ => t.eval exchangeFirstTwo v)
        (fun _ => ih k u v h)
  | route t ih =>
      intro k u v h
      change axisPair k (exchangeFirstTwo (t.eval exchangeFirstTwo u)) =
        axisPair k (exchangeFirstTwo (t.eval exchangeFirstTwo v))
      rw [axisPair_exchange, axisPair_exchange]
      exact ih (exchangeAxis k) u v (fun x => ⟨(h x).2, by simpa using (h x).1⟩)

private abbrev exchangeSlot {n : Nat} : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv

private def exchangeLeaf {n : Nat} (j : Fin (2 * n)) : Term (Fin n) :=
  let p := (exchangeSlot (n := n)).symm j
  if p.1 = 0 then .variable p.2 else .route (.variable p.2)

private def exchangeReconstruct {n : Nat} (k : Fin 3) (v : Fin (2 * n) → Affine) :
    Fin n → Affine :=
  fun j => assemble fun i =>
    axisPair k (v (exchangeSlot (if i = k then 0 else 1, j)))

private theorem exchangeReconstruct_agree {n : Nat} (k : Fin 3) (u : Fin n → Affine)
    (x : Fin n) :
    let v := fun j => (exchangeLeaf j).eval exchangeFirstTwo u
    axisPair k (exchangeReconstruct k v x) = axisPair k (u x) ∧
      axisPair (exchangeAxis k) (exchangeReconstruct k v x) =
        axisPair (exchangeAxis k) (u x) := by
  constructor
  · simp [exchangeReconstruct, axisPair_assemble, exchangeLeaf, Term.eval]
  · by_cases h : exchangeAxis k = k
    · simp [exchangeReconstruct, axisPair_assemble, exchangeLeaf, Term.eval, h]
    · simp [exchangeReconstruct, axisPair_assemble, exchangeLeaf, Term.eval, h, axisPair_exchange]

/-- With first-two exchange as the sole router, the representable functions are precisely
those local to the two axis orbits. The same term works on all assignments. -/
theorem representable_iff_exchange_local (n : Nat) (f : (Fin n → Affine) → Affine) :
    (∃ t : Term (Fin n), ∀ u, t.eval exchangeFirstTwo u = f u) ↔ ExchangeLocal f := by
  constructor
  · rintro ⟨t, ht⟩
    have he : (fun u => t.eval exchangeFirstTwo u) = f := funext ht
    exact he ▸ eval_exchange_local t
  · intro hf
    let g (v : Fin (2 * n) → Affine) := assemble fun k =>
      axisPair k (f (exchangeReconstruct k v))
    have hg (k : Fin 3) (u v : Fin (2 * n) → Affine)
        (h : ∀ x, axisPair k (u x) = axisPair k (v x)) :
        axisPair k (g u) = axisPair k (g v) := by
      have hr : exchangeReconstruct k u = exchangeReconstruct k v := by
        funext x
        exact congrArg assemble (funext fun i => h (exchangeSlot (_, x)))
      simp only [g, axisPair_assemble, hr]
    obtain ⟨t, ht, he⟩ := (representable_iff_axis_local (2 * n) g).mpr hg
    refine ⟨substituteXorFree exchangeLeaf t ht, fun u => ?_⟩
    rw [eval_substituteXorFree, he]
    change assemble (fun k =>
      axisPair k (f (exchangeReconstruct k (fun j => (exchangeLeaf j).eval exchangeFirstTwo u)))) = f u
    calc
      _ = assemble (fun k => axisPair k (f u)) :=
        congrArg assemble (funext fun k => hf k _ u (exchangeReconstruct_agree k u))
      _ = f u := assemble_axisPairs _

end D5.S3.Quantum.Algebra.AffineWalsh.AxisRoutingCompleteness
