/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseMonotonePermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseMonotonePermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three disjoint cyclic permutation matrices rule out every nonnegative variable-or-constant projection of any width-two model sum to the generic permanent of order at least three, already at the level of Boolean positivity. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClausePositiveSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseMonotonePermanent
open Complexity.SAT MvPolynomial Finset
open KleinOctantSATFirstTrueCircuit (Label modelSum)
open KleinOctantSATTwoClausePositiveSupport (value Nonnegative closed)
open KleinOctantRookMajority (maj)
set_option autoImplicit false
abbrev Cell (k : ℕ) := Fin k × Fin k
private def entry {k : ℕ} (a : Cell k → Bool) (i : Cell k) : ℚ := if a i then 1 else 0
private def mask {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Cell k) := decide (i.1=σ i.2)

private theorem mask_pos {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    0<MvPolynomial.eval (entry (mask σ)) (Statement.perm ℚ k) := by
  simp only [Statement.perm,map_sum,map_prod,eval_X]
  apply (sum_pos_iff_of_nonneg (fun p _ => prod_nonneg (fun j _ => by
    change 0≤(if mask σ (p j,j) then (1:ℚ) else 0); split <;> norm_num))).mpr
  refine ⟨σ,mem_univ _,?_⟩
  simp [entry,mask]

private theorem disjoint (k : ℕ) (u : Cell (k+3)) :
    maj (mask (Equiv.addRight (0 : Fin (k+3))) u) (mask (Equiv.addRight (1 : Fin (k+3))) u)
      (mask (Equiv.addRight (2 : Fin (k+3))) u)=false := by
  have h01 : (0 : Fin (k+3))≠1 := by intro e; have := congrArg Fin.val e; simp at this
  have h02 : (0 : Fin (k+3))≠2 := by intro e; have t := congrArg Fin.val e; change 0=2%(k+3) at t; rw [Nat.mod_eq_of_lt (by omega)] at t; contradiction
  have h12 : (1 : Fin (k+3))≠2 := by intro e; have t := congrArg Fin.val e; change 1%(k+3)=2%(k+3) at t; rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at t; contradiction
  have neq {a b : Fin (k+3)} (h : a≠b) : ¬(u.1=u.2+a ∧ u.1=u.2+b) :=
    fun ⟨x,y⟩ => h (add_left_cancel (x.symm.trans y))
  simp only [maj,mask,Equiv.coe_addRight,Bool.or_eq_false_iff,Bool.and_eq_false_imp]
  exact ⟨⟨fun x => decide_eq_false (fun y => neq h01 ⟨of_decide_eq_true x,y⟩),fun x => decide_eq_false (fun y => neq h02 ⟨of_decide_eq_true x,y⟩)⟩,fun x => decide_eq_false (fun y => neq h12 ⟨of_decide_eq_true x,y⟩)⟩

theorem no_positive_equivalence (f : CNF) (width : ∀ c∈f,c.length≤2) (k : ℕ)
    (ρ : Label f → Cell (k+3) ⊕ ℚ) (nonneg : Nonnegative ρ) :
    ¬∀ a : Cell (k+3) → Bool, (0<MvPolynomial.eval (value a ∘ ρ) (modelSum f)) ↔
      0<MvPolynomial.eval (entry a) (Statement.perm ℚ (k+3)) := by
  intro allBoards
  let b (r : Fin (k+3)) := mask (Equiv.addRight r)
  have yes (r) := (allBoards (b r)).mpr (mask_pos _)
  have h := (allBoards _).mp (closed f width ρ nonneg _ _ _ (yes 0) (yes 1) (yes 2))
  have empty : (fun i => maj (b 0 i) (b 1 i) (b 2 i))=fun _ => false := funext (disjoint k)
  rw [empty] at h
  simp [entry,Statement.perm] at h

theorem no_projection (f : CNF) (width : ∀ c∈f,c.length≤2) (k : ℕ)
    (ρ : Label f → Cell (k+3) ⊕ ℚ) (nonneg : Nonnegative ρ) :
    bind₁ (OmegaMatching.leaf ∘ ρ) (modelSum f)≠Statement.perm ℚ (k+3) := by
  intro eq
  apply no_positive_equivalence f width k ρ nonneg
  intro a
  have proj := congrArg (MvPolynomial.eval (entry a)) eq
  have atLeaf : (fun p => MvPolynomial.eval (entry a) ((OmegaMatching.leaf ∘ ρ) p))=value a ∘ ρ := by
    funext p
    cases h : ρ p <;> simp [value,entry,OmegaMatching.leaf,h]
  change MvPolynomial.eval₂Hom (RingHom.id ℚ) (entry a) _=_ at proj
  rw [MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℚ) (entry a) (OmegaMatching.leaf ∘ ρ)] at proj
  change MvPolynomial.eval (fun p => MvPolynomial.eval (entry a) ((OmegaMatching.leaf ∘ ρ) p)) (modelSum f)=_ at proj
  rw [atLeaf] at proj
  rw [proj]

/-- Read the actual encoded face and directory files with the proposed external weights. -/
theorem no_file_test (f : CNF) (width : ∀ c∈f,c.length≤2) (k : ℕ)
    (ρ : ℕ → Bool → Cell (k+3) ⊕ ℚ)
    (h : ∀ i b q, ρ i b=.inr q → 0≤q) :
    ¬∀ a : Cell (k+3) → Bool,
      (∃ q, KleinOctantSATFirstTruePairReadout.interpret (fun i b => value a (ρ i b))
        (KleinOctantSATFirstTrueMeshEmitter.target (encode f))=some q ∧ 0<q) ↔
      0<MvPolynomial.eval (entry a) (Statement.perm ℚ (k+3)) := by
  let leaves := fun p : Label f => ρ p.1.val p.2
  apply fun test => no_positive_equivalence f width k leaves (fun p => h p.1.val p.2) ?_
  intro a
  change (0<MvPolynomial.eval (fun p : Label f => value a (ρ p.1.val p.2)) (modelSum f)) ↔ _
  simpa only [KleinOctantSATFirstTrueMeshEmitter.weighted,Option.some.injEq,exists_eq_left'] using test a

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseMonotonePermanent
