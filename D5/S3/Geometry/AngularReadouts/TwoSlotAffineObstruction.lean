/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotAffineObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotAffineObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A product of rational affine forms cannot restrict to x squared plus one, excluding the two-by-two permanent for the 427 deterministic or empty guarded palettes. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotDifferenceClasses
import D5.S3.Geometry.AngularReadouts.OneSlotVisiblePolynomial

namespace D5.S3.Geometry.AngularReadouts.TwoSlotAffineObstruction
open TwoSlotGuardedPaths TwoSlotDifferenceClasses TwoSlotOrbit FreeSlotPolynomial
open IntervalTape SlotVisibleFrame DiagonalSlotWiring OneSlotVisiblePolynomial MvPolynomial
set_option autoImplicit false

theorem not_affine_product {n : ℕ} (u v : Fin n → ℚ) :
    ¬∀ x : ℚ, (∏ i, (u i*x+v i))=x*x+1 := by
  intro all
  have zero (i : Fin n) : u i=0 := by
    by_contra ne
    let x := -(v i)/(u i)
    have root : u i*x+v i=0 := by dsimp [x]; field_simp; ring
    have gone := Finset.prod_eq_zero (f:=fun j => u j*x+v j) (Finset.mem_univ i) root
    rw [all] at gone
    nlinarith [sq_nonneg x]
  have z := all 0
  have o := all 1
  simp only [zero,zero_mul,zero_add] at z o
  linarith

private def matrix (x : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i=j then x else 1

private theorem permanent (x : ℚ) : (matrix x).permanent=x*x+1 := by
  let swap := Equiv.swap (0 : Fin 2) 1
  have perms : (Finset.univ : Finset (Equiv.Perm (Fin 2)))={1,swap} := by decide
  have ne : (1 : Equiv.Perm (Fin 2))≠swap := by decide
  rw [Matrix.permanent,perms,Finset.sum_pair ne]
  simp [Fin.prod_univ_two,swap,matrix,pow_two]

private def slope : Entry → ℚ := Sum.elim (fun _ => 0) (fun p => if p.1=p.2 then 1 else 0)
private def intercept : Entry → ℚ := Sum.elim id (fun p => if p.1=p.2 then 0 else 1)

private theorem affine (x : ℚ) (e : Entry) : entry (matrix x) e=slope e*x+intercept e := by
  rcases e with q|⟨i,j⟩
  · simp [entry,slope,intercept]
  · by_cases h : i=j <;> simp [entry,slope,intercept,matrix,h]

theorem no_permanent {m : ℕ} (a b : Name) (cls : kind a b=.empty ∨ kind a b=.single) (ws : List Window) :
    ¬∃ σ : Fin (3*m) × Bool → Entry, ∀ A : Matrix (Fin 2) (Fin 2) ℚ,
      aeval (labels a b (fun j => entry A (σ j))) (unrestricted (3*m) (compile m ws))=A.permanent := by
  rintro ⟨σ,proj⟩
  have single (d) (h : possible a b d) : d=3 := by
    have diff := (table a b d).mp h
    rcases cls with cls|cls
    · simp [cls,differences] at diff
    · simpa [cls,differences] using diff
  have eval (x : ℚ) := proj (matrix x)
  simp only [singleton a b single,permanent] at eval
  split_ifs at eval with ok
  · let u := fun (j : Fin (3*m)) => linear a b (fun p => slope (σ p)) j 3
    let v := fun (j : Fin (3*m)) => linear a b (fun p => intercept (σ p)) j 3
    apply not_affine_product u v
    intro x
    rw [← eval x]
    apply Finset.prod_congr rfl
    intro j _
    by_cases ha : admits a 3 <;> by_cases hb : admits b 3 <;> simp [linear,affine,u,v,ha,hb]
    ring
  · have z := eval 0
    norm_num at z

end D5.S3.Geometry.AngularReadouts.TwoSlotAffineObstruction
