/- GID: D5/S3/Geometry/AngularReadouts/TetrahedralThreeLiteral
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TetrahedralThreeLiteral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered even-parity faces with constant pins compile three-literal CNF with a unique extension for each satisfying assignment. -/
import D5.S3.Geometry.AngularReadouts.TetrahedralPrefixWindow
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWireContraction

namespace D5.S3.Geometry.AngularReadouts.TetrahedralThreeLiteral
open TetrahedralPrefixWindow ThreeLiteralWireContraction

set_option autoImplicit false
variable {n m : ℕ}

/-- A single four-face cell checks only parity and two face comparisons. -/
def cell (a x z h : Bool) : Prop := h = fourth a x z ∧ h ≤ a ∧ a ≤ z

private theorem negCell (a b : Bool) : cell a b true false ↔ b = !a := by
  simp only [cell, face_order_iff]
  cases a <;> cases b <;> decide

/-- One complement wire per input; each clause has a partial OR and two private AND outputs. -/
abbrev Aux (n m : ℕ) := (Fin n → Bool) × (Fin m → Bool × Bool × Bool)

def literal (a b : Fin n → Bool) (l : Lit n) : Bool := if l.2 then a l.1 else b l.1

private theorem literal_reads (a : Assignment n) (l : Lit n) :
    literal a (fun i => !(a i)) l = reads a l := by
  obtain ⟨i, v⟩ := l
  cases v <;> cases e : a i <;> simp [literal, reads, e]

/-- The two sorted cells for a clause use the true pin as the second high output. -/
def clause (p q r : Bool) (v : Bool × Bool × Bool) : Prop :=
  cell p q v.1 v.2.1 ∧ cell v.1 r true v.2.2

def outputs (p q r : Bool) : Bool × Bool × Bool := (p || q, p && q, (p || q) && r)

private theorem clause_iff (p q r : Bool) (v : Bool × Bool × Bool) :
    clause p q r v ↔ (p || q || r) = true ∧ v = outputs p q r := by
  simp only [clause, cell, face_order_iff]
  obtain ⟨j,k,l⟩ := v
  cases p <;> cases q <;> cases r <;> cases j <;> cases k <;> cases l <;> decide

def valid (F : Formula n m) (a : Assignment n) (u : Aux n m) : Prop :=
  (∀ i, cell (a i) (u.1 i) true false) ∧ ∀ c : Fin m,
    let r := fun j : Fin 3 => literal a u.1 (F (c,j))
    clause (r 0) (r 1) (r 2) (u.2 c)

def extend (F : Formula n m) (a : Assignment n) : Aux n m :=
  (fun i => !(a i), fun c =>
    let r := fun j : Fin 3 => reads a (F (c,j))
    outputs (r 0) (r 1) (r 2))

private theorem triple_iff (b : Fin 3 → Bool) :
    (b 0 || b 1 || b 2) = true ↔ ∃ j, b j = true := by
  simp [Fin.exists_fin_succ, or_assoc]

theorem valid_iff (F : Formula n m) (a : Assignment n) (u : Aux n m) :
    valid F a u ↔ (toCNF F).eval a = true ∧ u = extend F a := by
  rw [eval_iff]
  obtain ⟨b,v⟩ := u
  constructor
  · rintro ⟨neg, gates⟩
    have hb : b = fun i => !(a i) := funext fun i => (negCell _ _).1 (neg i)
    subst b
    simp only [literal_reads, clause_iff] at gates
    exact ⟨fun c => (triple_iff _).1 (gates c).1, Prod.ext rfl (funext fun c => (gates c).2)⟩
  · rintro ⟨sat, hu⟩
    have hb : b = _ := congrArg Prod.fst hu
    have hv : v = _ := congrArg Prod.snd hu
    change b = (fun i => !(a i)) at hb
    subst b
    subst v
    refine ⟨fun i => (negCell _ _).2 rfl, fun c => ?_⟩
    simp only [literal_reads, clause_iff]
    exact ⟨(triple_iff _).2 (sat c), rfl⟩

/-- Forgetting the private wires preserves each individual witness. -/
def assignmentEquiv (F : Formula n m) :
    {s : Assignment n × Aux n m // valid F s.1 s.2} ≃
      {a : Assignment n // (toCNF F).eval a = true} where
  toFun s := ⟨s.val.1, ((valid_iff _ _ _).1 s.property).1⟩
  invFun a := ⟨(a.val, extend F a.val), (valid_iff _ _ _).2 ⟨a.property, rfl⟩⟩
  left_inv s := Subtype.ext (Prod.ext rfl ((valid_iff _ _ _).1 s.property).2.symm)
  right_inv _ := rfl

open scoped Classical in
theorem weighted_sum {R : Type*} [AddCommMonoid R] (F : Formula n m) (w : Assignment n → R) :
    (∑ s : {t : Assignment n × Aux n m // valid F t.1 t.2}, w s.val.1) =
      ∑ a : {t : Assignment n // (toCNF F).eval t = true}, w a.val := by
  exact (assignmentEquiv F).sum_comp (fun a => w a.val)

end D5.S3.Geometry.AngularReadouts.TetrahedralThreeLiteral
