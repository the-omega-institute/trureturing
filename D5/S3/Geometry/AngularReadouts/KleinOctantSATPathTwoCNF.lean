/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathTwoCNF
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathTwoCNF
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two optional axis slots per public vertex give an explicit unary-indexed 2-CNF for a paired path network. Empty lists, duplicated axes and self-loops are allowed. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathProduct
import D5.S0.Computability.BinaryMachine.LiteralListSAT

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathTwoCNF
open KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct Complexity.SAT
set_option autoImplicit false
variable {n m : ℕ}
abbrev Slots (n : ℕ) := Fin n → Bool → Option Axis
private theorem length_pairs {A B : Type} (xs : List A) (ys : List B) :
    (xs.product ys).length=xs.length*ys.length := List.length_product xs ys

private theorem mem_pairs {A B : Type} {xs : List A} {ys : List B} {x : A} {y : B} :
    (x,y)∈xs.product ys ↔ x∈xs ∧ y∈ys := List.mem_product

private def bits := [false,true]
private theorem mem_bits (x : Bool) : x∈bits := by cases x <;> decide

def deny (v : Fin n) (b : Bool) : Literal := ⟨v.val,!b⟩
private theorem deny_iff (a : Assignment) (v : Fin n) (b : Bool) :
    evalLiteral a (deny v b)=true ↔ a v.val≠b := by cases b <;> cases h : a v.val <;> simp [deny,evalLiteral,h]

variable (D : Slots n) (d : Fin m → Fin n × Fin n) (σ : Fin m → Equiv.Perm Axis)

def missing := (((List.finRange n).product bits).filter (fun p => (D p.1 p.2).isNone)).map
  (fun p => [deny p.1 p.2])

def clashes := (((List.finRange m).product (bits.product bits)).filter (fun p =>
  D (d p.1).1 p.2.1 == some (σ p.1 1) && D (d p.1).2 p.2.2 == some (σ p.1 0))).map
  (fun p => [deny (d p.1).1 p.2.1,deny (d p.1).2 p.2.2])

def formula := missing D ++ clashes D d σ

theorem size : (formula D d σ).length ≤ 2*n+4*m := by
  have h₁ := List.length_filter_le (fun p : Fin n × Bool => (D p.1 p.2).isNone) ((List.finRange n).product bits)
  have h₂ := List.length_filter_le (fun p : Fin m × Bool × Bool =>
    D (d p.1).1 p.2.1 == some (σ p.1 1) && D (d p.1).2 p.2.2 == some (σ p.1 0)) ((List.finRange m).product (bits.product bits))
  simp only [formula,missing,clashes,List.length_append,List.length_map]
  have h := Nat.add_le_add h₁ h₂
  simpa only [length_pairs,List.length_finRange,show bits.length=2 by rfl,Nat.mul_comm n 2,Nat.mul_comm m (2*2)] using h

theorem width (c : Clause) (hc : c∈formula D d σ) : c.length≤2 := by
  rcases List.mem_append.mp hc with h|h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp

private theorem active (a : Assignment) : evalCNF a (missing D)=true ↔ ∀ v,D v (a v.val)≠none := by
  simp only [evalCNF,List.all_eq_true,missing,List.forall_mem_map,Prod.forall,List.mem_filter,mem_pairs,
    List.mem_finRange,true_and,and_imp,Option.isNone_iff_eq_none,evalClause,List.any_cons,List.any_nil,Bool.or_false,deny_iff]
  constructor
  · intro h v eq
    exact (h v (a v.val) (mem_bits _) eq) rfl
  · intro h v b _ eq same
    exact h v (same ▸ eq)

private theorem no_clash (a : Assignment) : evalCNF a (clashes D d σ)=true ↔
    ∀ e,¬(D (d e).1 (a (d e).1.val)=some (σ e 1) ∧ D (d e).2 (a (d e).2.val)=some (σ e 0)) := by
  simp only [evalCNF,List.all_eq_true,clashes,List.forall_mem_map,Prod.forall,List.mem_filter,mem_pairs,
    List.mem_finRange,true_and,and_imp,Bool.and_eq_true,beq_iff_eq,evalClause,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,deny_iff]
  constructor
  · intro h e bad
    rcases h e _ _ (mem_bits _) (mem_bits _) bad.1 bad.2 with h|h <;> exact h rfl
  · intro h e x y _ _ hx hy
    by_contra! both
    exact h e ⟨both.1 ▸ hx,both.2 ▸ hy⟩

theorem eval_iff (a : Assignment) : evalCNF a (formula D d σ)=true ↔
    ∃ z : Model d σ, ∀ v,D v (a v.val)=some (relative d σ z v) := by
  change (missing D ++ clashes D d σ).all (evalClause a)=true ↔ _
  rw [List.all_append,Bool.and_eq_true]
  change evalCNF a (missing D)=true ∧ evalCNF a (clashes D d σ)=true ↔ _
  rw [active,no_clash]
  constructor
  · rintro ⟨on,ok⟩
    let p := fun v => (D v (a v.val)).getD 0
    have val (v : Fin n) : D v (a v.val)=some (p v) := by
      cases eq : D v (a v.val) with
      | none => exact False.elim (on v eq)
      | some x => simp [p,eq]
    obtain ⟨z,eq⟩ := (possible d σ p).mpr (fun e h => ok e ⟨(val _).trans (congrArg some h.1),(val _).trans (congrArg some h.2)⟩)
    exact ⟨z,fun v => eq ▸ val v⟩
  · rintro ⟨z,h⟩
    refine ⟨fun v => by simp [h v],?_⟩
    have ok := (possible d σ _).mp ⟨z,rfl⟩
    intro e bad
    exact ok e ⟨Option.some.inj ((h _).symm.trans bad.1),Option.some.inj ((h _).symm.trans bad.2)⟩

theorem satisfiable : Satisfiable (formula D d σ) ↔
    ∃ z : Model d σ,∀ v,∃ b,D v b=some (relative d σ z v) := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨z,h⟩ := (eval_iff D d σ a).mp ok
    exact ⟨z,fun v => ⟨_,h v⟩⟩
  · rintro ⟨z,h⟩
    choose b hb using h
    let a : Assignment := fun i => if hi : i<n then b ⟨i,hi⟩ else false
    exact ⟨a,(eval_iff D d σ a).mpr ⟨z,fun v => by simpa [a,v.isLt] using hb v⟩⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathTwoCNF
