/- GID: D5/S3/Geometry/AngularReadouts/NestedWindowRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NestedWindowRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The true compatibility table of nested windows is the Kronecker product for the difference and the inner target, with sharp rank on sixteen frames. -/
import D5.S3.Geometry.AngularReadouts.NestedWindowStates
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace D5.S3.Geometry.AngularReadouts.NestedWindowRank
open SingleWindowStates SingleWindowRank NestedWindowStates IntervalTape LaminarSlotWindows
open FreeSlotPolynomial PartialSlotFeasibility IntervalRayColoring
open scoped Kronecker
set_option autoImplicit false

def residue (c : Fin 3) := obs c-1
theorem difference : ∀ a b : Fin 3, residue (a-b)=residue a-residue b := by decide

abbrev Index (a b : Fin 3) := Fin (width (a-b)) × Fin (width b)
def boundary (a b : Fin 3) := table (residue (a-b)) ⊗ₖ table (residue b)
def leftEntry (a b : Fin 3) (s : Pair) (k : Index a b) :=
  leftFactor (a-b) s.1 k.1 * leftFactor b s.2 k.2
def rightEntry (a b : Fin 3) (k : Index a b) (s : Pair) :=
  rightFactor (a-b) k.1 s.1 * rightFactor b k.2 s.2

theorem separated (a b : Fin 3) (s u : Pair) :
    boundary a b s u=∑ k, leftEntry a b s k * rightEntry a b k u := by
  change table (residue (a-b)) s.1 u.1 * table (residue b) s.2 u.2 = _
  rw [residue,residue,SingleWindowRank.separated,SingleWindowRank.separated,Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold leftEntry rightEntry
  ring

theorem rank (a b : Fin 3) : (boundary a b).rank=width (a-b)*width b := by
  apply Nat.le_antisymm
  · have eq : boundary a b=Matrix.of (leftEntry a b)*Matrix.of (rightEntry a b) := Matrix.ext (separated a b)
    rw [eq]
    simpa [Index] using (Matrix.rank_mul_le_left (Matrix.of (leftEntry a b)) (Matrix.of (rightEntry a b))).trans
      (Matrix.of (leftEntry a b)).rank_le_card_width
  · obtain ⟨p,m,hm⟩ := native_minor (a-b)
    obtain ⟨q,n,hn⟩ := native_minor b
    let pick (k : Index a b) := (p k.1,q k.2)
    have sub : (boundary a b).submatrix pick pick =
        (table (residue (a-b))).submatrix p p ⊗ₖ (table (residue b)).submatrix q q := rfl
    have inv : (m ⊗ₖ n)*(boundary a b).submatrix pick pick=1 := by
      rw [sub,←Matrix.mul_kronecker_mul,residue,residue,hm,hn,
        Matrix.one_kronecker_one]
    have le := (Matrix.rank_mul_le_right (m ⊗ₖ n) _).trans ((boundary a b).rank_submatrix_le pick pick)
    simpa only [inv,Matrix.rank_one,Fintype.card_prod,Fintype.card_fin] using le

theorem reads {c n : ℕ} (o w : Window) (l : Fin c → Name) (r : Fin n → Name) :
    boundary o.color w.color (classifyPair 0 o w l) (classifyPair c o w r)=
      if NestedWindowStates.accepts o w l r then 1 else 0 := by
  simp only [boundary,Matrix.kroneckerMap_apply,table,difference]
  simp only [residue,NestedWindowStates.accepts,target]
  split_ifs <;> simp_all
  congr 1

def leftWord (s : Pair) := Fin.append (representative s.1) (representative s.2)
def rightWord (s : Pair) := Fin.append (representative s.2) (representative s.1)

private theorem color_irrel (a : ℕ) (o w : Window) {n : ℕ} (s : Fin n → Name) :
    classifyPair a o w s=classifyPair a {o with color:=0} {w with color:=0} s := by
  have same (b : ℕ) (u : Window) (ss : List Name) : classify b u ss=classify b {u with color:=0} ss := by
    induction ss generalizing b with
    | nil => rfl
    | cons v vs ih => simp only [classify]; rw [ih (b+1)]
  exact Prod.ext (same a o _) (same a w _)

theorem witnesses (a b : Fin 3) (s : Pair) :
    classifyPair 0 ⟨0,16,a⟩ ⟨4,12,b⟩ (leftWord s)=s ∧
    classifyPair 8 ⟨0,16,a⟩ ⟨4,12,b⟩ (rightWord s)=s := by
  rw [color_irrel 0,color_irrel 8]
  change classifyPair 0 ⟨0,16,0⟩ ⟨4,12,0⟩ (leftWord s)=s ∧
    classifyPair 8 ⟨0,16,0⟩ ⟨4,12,0⟩ (rightWord s)=s
  have shell : ∀ i : State,
      (classifyPair 0 ⟨0,16,0⟩ ⟨4,12,0⟩ (leftWord (i,0))).1=i ∧
      (classifyPair 8 ⟨0,16,0⟩ ⟨4,12,0⟩ (rightWord (i,0))).1=i := by decide
  have inner : ∀ j : State,
      (classifyPair 0 ⟨0,16,0⟩ ⟨4,12,0⟩ (leftWord (0,j))).2=j ∧
      (classifyPair 8 ⟨0,16,0⟩ ⟨4,12,0⟩ (rightWord (0,j))).2=j := by decide
  constructor <;> apply Prod.ext
  · refine Eq.trans (sameShell _ _ _ _ (leftWord (s.1,0)) ?_) (shell s.1).1
    intro i; fin_cases i <;> first | exact fun _ _ => rfl | exact fun _ h => absurd h (by decide)
  · refine Eq.trans (sameInner _ _ _ _ (leftWord (0,s.2)) ?_) (inner s.2).1
    intro i; fin_cases i <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)
  · refine Eq.trans (sameShell _ _ _ _ (rightWord (s.1,0)) ?_) (shell s.1).2
    intro i; fin_cases i <;> first | exact fun _ _ => rfl | exact fun _ h => absurd h (by decide)
  · refine Eq.trans (sameInner _ _ _ _ (rightWord (0,s.2)) ?_) (inner s.2).2
    intro i; fin_cases i <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)

theorem sixteen (a b : Fin 3) (s u : Pair) :
    (if NestedWindowStates.accepts ⟨0,16,a⟩ ⟨4,12,b⟩ (leftWord s) (rightWord u) then (1:ℚ) else 0) =
      boundary a b s u := by
  rw [←reads,(witnesses a b s).1,(witnesses a b u).2]

end D5.S3.Geometry.AngularReadouts.NestedWindowRank
