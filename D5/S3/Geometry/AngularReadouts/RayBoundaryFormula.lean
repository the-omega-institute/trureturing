/- GID: D5/S3/Geometry/AngularReadouts/RayBoundaryFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayBoundaryFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Carry legality, terminal coordinates and arbitrary rectangular root caps have explicit arithmetic tests on the original tableau bits. -/
import Mathlib.Data.List.ProdSigma
import D5.S3.Geometry.AngularReadouts.RayDynamicGeometry
import D5.S3.Geometry.AngularReadouts.RayFieldComparison
import D5.S3.Geometry.AngularReadouts.RectangularRayCertificate

namespace D5.S3.Geometry.AngularReadouts.RayBoundaryFormula
open BooleanLookupFormula RayLiftWiring RayTableauBits RayFieldComparison RayDynamicGeometry
open BlueprintRayAddress BinaryLiftTrace RectangularRayCertificate
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R]

def cells (n : ℕ) : List (CarryCell (3*n)) :=
  List.finRange (3*n) ×ˢ (List.finRange 3 ×ˢ List.finRange (3*n+4))

def legal (k : CarryCell (3*n)) : Expr n :=
  Formula.lookup 2 (fun j => .var (.inr (.inr (k,j)))) (fun x =>
    if (pack x).val<3 then .scalar 1 else .scalar 0)

def legalCarries (n : ℕ) := every (cells n) (legal (n:=n))

open scoped Classical in
theorem legal_eval (b : Index n → Bool) (c : ℚ →+* R) :
    (legalCarries n).eval c (assign b)=if regular b then 1 else 0 := by
  let value (k : CarryCell (3*n)) := pack (fun j => b (.inr (.inr (k,j))))
  have each (k : CarryCell (3*n)) : (legal k).eval c (assign b)=if (value k).val<3 then 1 else 0 := by
    rw [legal,Formula.eval_lookup _ _ _ _ _ (fun j => b (.inr (.inr (k,j)))) (fun _ => rfl)]
    change Formula.eval c (assign b) (if (value k).val<3 then .scalar 1 else .scalar 0)=_
    split <;> simp [Formula.eval]
  rw [legalCarries,every_eval _ _ (fun k => (value k).val<3) _ _ (by intro k; rw [each k]; split <;> simp_all)]
  have mem (k : CarryCell (3*n)) : k∈cells n := by obtain ⟨i,a,j⟩ := k; simp [cells,List.mem_product]
  simp only [mem,forall_const]
  congr 1

theorem legal_bounds (n : ℕ) :
    (legalCarries n).gates≤13*((3*n)*(3*(3*n+4))) ∧ (legalCarries n).degree≤2*((3*n)*(3*(3*n+4))) := by
  have each (k : CarryCell (3*n)) : (legal k).gates≤12 ∧ (legal k).degree≤2 := by
    have e := Formula.lookup_bounds (σ:=Index n) 2 (fun j => .var (.inr (.inr (k,j))))
      (fun x => if (pack x).val<3 then .scalar 1 else .scalar 0) 0 0
      (fun _ => ⟨rfl,le_rfl⟩) (fun x => by split <;> exact ⟨le_rfl,le_rfl⟩)
    change (legal k).gates+4≤16 ∧ (legal k).degree≤2 at e
    exact ⟨by omega,e.2⟩
  simpa [legalCarries,cells,List.length_product] using every_bounds (cells n) _ _ _ each

def cap (i : Fin (3*n+1)) (a : Fin 3) (v : ℕ) := within (field i a) v (3*n+2)

theorem cap_eval (b : Index n → Bool) (c : ℚ →+* R) (i : Fin (3*n+1)) (a : Fin 3) (v : ℕ) :
    (cap i a v).eval c (assign b)=if (readState b i a).val≤v then 1 else 0 :=
  within_eval _ _ _ _ _ _ (readState b i a).isLt (field_eval b c i a)

theorem cap_bounds (i : Fin (3*n+1)) (a : Fin 3) (v : ℕ) :
    (cap i a v).gates≤3*(3*n+2) ∧ (cap i a v).degree≤3*n+2 := by
  apply within_bounds
  intro j; unfold field; split <;> exact ⟨rfl,by first | exact le_rfl | exact Nat.zero_le _⟩

def boxCheck (n : ℕ) (p : Ray) := every (List.finRange 3) fun a => cap (n:=n) 0 a (coord p a)
def terminal (n : ℕ) := every (List.finRange 3) fun a =>
  Formula.mul (cap (Fin.last (3*n)) a 1) (.sub (.scalar 1) (cap (Fin.last (3*n)) a 0))

open scoped Classical in
theorem box_eval (b : Index n → Bool) (c : ℚ →+* R) (p : Ray) :
    (boxCheck n p).eval c (assign b)=if root b≤p then 1 else 0 := by
  rw [boxCheck,every_eval _ _ (fun a => (readState b 0 a).val≤coord p a) _ _ (by intro a; rw [cap_eval]; split <;> simp_all)]
  have eq : (∀ a : Fin 3, (readState b 0 a).val≤coord p a) ↔ root b≤p := by
    constructor
    · intro h; exact ⟨h 0,h 1,h 2⟩
    · intro h a; fin_cases a
      · exact h.1
      · exact h.2.1
      · exact h.2.2
  simp [eq]

open scoped Classical in
theorem terminal_eval (b : Index n → Bool) (c : ℚ →+* R) :
    (terminal n).eval c (assign b)=if ray (readState b (Fin.last (3*n)))=(1,1,1) then 1 else 0 := by
  let i := Fin.last (3*n)
  have each (a : Fin 3) :
      (Formula.mul (cap i a 1) (.sub (.scalar 1) (cap i a 0))).eval c (assign b)=
        if (readState b i a).val=1 then 1 else 0 := by
    simp only [Formula.eval,cap_eval,map_one]
    generalize (readState b i a).val=t
    rcases t with _|_|t <;> simp
  have eq : (∀ a : Fin 3, (readState b i a).val=1) ↔ ray (readState b i)=(1,1,1) := by
    constructor
    · intro h; exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))
    · intro h a; have h' := congrArg (fun p => coord p a) h
      rw [coord_ray] at h'
      fin_cases a <;> exact h'
  rw [terminal,every_eval _ _ (fun a => (readState b i a).val=1) _ _ (by intro k; rw [each k]; split <;> simp_all)]
  simp [eq,i]

theorem box_bounds (n : ℕ) (p : Ray) :
    (boxCheck n p).gates≤(3*(3*n+2)+1)*3 ∧ (boxCheck n p).degree≤(3*n+2)*3 := by
  simpa [boxCheck] using every_bounds (List.finRange 3) _ _ _ (fun a => cap_bounds (n:=n) 0 a (coord p a))

theorem terminal_bounds (n : ℕ) :
    (terminal n).gates≤(6*(3*n+2)+3)*3 ∧ (terminal n).degree≤2*(3*n+2)*3 := by
  unfold terminal
  let f (a : Fin 3) := Formula.mul (cap (Fin.last (3*n)) a 1) (.sub (.scalar 1) (cap (Fin.last (3*n)) a 0))
  suffices h : ∀ a, (f a).gates≤6*(3*n+2)+2 ∧ (f a).degree≤2*(3*n+2) by
    simpa [f] using every_bounds (List.finRange 3) f _ _ h
  intro a
  have h := cap_bounds (Fin.last (3*n)) a 1
  have z := cap_bounds (Fin.last (3*n)) a 0
  simp only [f,Formula.gates,Formula.degree,Nat.zero_add,Nat.zero_max]
  constructor <;> omega

end D5.S3.Geometry.AngularReadouts.RayBoundaryFormula
