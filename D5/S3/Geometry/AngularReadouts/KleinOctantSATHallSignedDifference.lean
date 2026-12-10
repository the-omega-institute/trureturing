/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallSignedDifference
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallSignedDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A selector combines two CNFs over the same variables into one ternary Hall matrix. Its value is one plus the difference of their model counts; strict positivity compares the two counts including equality. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWeightedCNF

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedDifference
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATHallWeightedCNF KleinOctantSATHallThreshold
open KleinOctantSATHallCNF (dim)
open scoped Classical
variable {n : ℕ}
abbrev Formula (n : ℕ) := Std.Sat.CNF (Fin n)

def branch (b : Bool) (F : Formula n) :=
  F.clauses.map fun c => (c.relabel Fin.succ).add 0 b

def switch (F G : Formula n) : Formula (n+1) := ⟨branch true F ++ branch false G⟩

theorem evaluates (F G : Formula n) (b : Bool) (a : Fin n → Bool) :
    (switch F G).eval (Fin.cons b a) = if b then G.eval a else F.eval a := by
  cases b <;> simp [Std.Sat.CNF.eval,switch,branch,Function.comp_def]

def signed (w : Fin n → Bool → ℚ) : Fin (n+1) → Bool → ℚ :=
  Fin.cons (fun b => if b then -1 else 1) w

def total (F : Formula n) (w : Fin n → Bool → ℚ) : ℚ :=
  ∑ a ∈ univ.filter (fun a => F.eval a=true),∏ i,w i (a i)

theorem difference (F G : Formula n) (w : Fin n → Bool → ℚ) :
    aeval (encoded (switch F G) (signed w) (-1))
      (polynomial (bank (dim (switch F G)) (dim (switch F G)))) = 1+total F w-total G w := by
  rw [exact_sum,sum_filter,←(Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Fin.consEquiv_apply,Fin.prod_univ_succ,signed,Fin.cons_zero,Fin.cons_succ]
  simp only [Bool.false_eq_true,ite_true,ite_false,one_mul,neg_one_mul,total,sum_filter]
  have neg (a : Fin n → Bool) :
      (if G.eval a=true then -(∏ i,w i (a i)) else 0) =
        -(if G.eval a=true then ∏ i,w i (a i) else 0) := by split <;> simp
  have gate (b : Bool) (a : Fin n → Bool) :
      (switch F G).eval ((Fin.consEquiv (fun _ : Fin (n+1) => Bool)) (b,a)) =
        if b then G.eval a else F.eval a := evaluates F G b a
  simp only [gate,ite_true,Bool.false_eq_true,ite_false]
  simp_rw [neg]
  rw [sum_neg_distrib]
  ring

def reduced (F G : Formula n) := encoded (switch F G) (signed (fun _ _ => 1)) (-1)
def models (F : Formula n) := (univ.filter (fun a => F.eval a=true)).card

theorem value (F G : Formula n) :
    aeval (reduced F G) (polynomial (bank (dim (switch F G)) (dim (switch F G)))) =
      1+(models F:ℚ)-(models G:ℚ) := by
  simpa [reduced,total,models] using difference F G (fun _ _ => 1)

theorem compare_counts (F G : Formula n) :
    0 < aeval (reduced F G) (polynomial (bank (dim (switch F G)) (dim (switch F G)))) ↔
      models G ≤ models F := by
  rw [value,sub_pos,add_comm]
  exact_mod_cast Nat.lt_succ_iff

theorem alphabet (F G : Formula n) (c : KleinOctantSATBalancedCellPacking.Cell (dim (switch F G))) :
    reduced F G c=0 ∨ reduced F G c=1 ∨ reduced F G c=2 := by
  apply ternary
  intro i b
  induction i using Fin.cases with
  | zero => cases b <;> simp [signed]
  | succ i => simp [signed]

theorem order (F G : Formula n) : dim (switch F G)=4*(n+1)+F.clauses.size+G.clauses.size+1 := by
  rw [KleinOctantSATHallCNF.order]
  simp [switch,branch,Nat.add_assoc]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSignedDifference
