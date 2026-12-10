/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClausePositiveSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClausePositiveSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The positive support of any nonnegative variable-or-constant specialization of any rational two-CNF model sum is closed under Boolean majority. Both weights may depend on arbitrary input cells and zero constants are allowed. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueMeshEmitter
import D5.S3.Geometry.AngularReadouts.KleinOctantRookMajority

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClausePositiveSupport
open Complexity.SAT MvPolynomial Finset
open KleinOctantSATFirstTrueCircuit (modelSum Label)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATClauseFreeVariables (Var assign)
open KleinOctantRookMajority (maj inherits₂)
set_option autoImplicit false
variable {I : Type}

private def merge {J : Type} (a b c : J → Bool) := fun i => maj (a i) (b i) (c i)

private theorem lit_merge (a b c : Assignment) (l : Literal) :
    evalLiteral (merge a b c) l=maj (evalLiteral a l) (evalLiteral b l) (evalLiteral c l) := by
  rcases l with ⟨i,s⟩
  cases s <;> cases x : a i <;> cases y : b i <;> cases z : c i <;> simp [merge,maj,evalLiteral,x,y,z]

private theorem clause_closed (s : Clause) (width : s.length≤2) (a b c : Assignment)
    (ha : evalClause a s=true) (hb : evalClause b s=true) (hc : evalClause c s=true) :
    evalClause (merge a b c) s=true := by
  cases s with
  | nil => contradiction
  | cons l s =>
    cases s with
    | nil =>
      simp only [evalClause,List.any_cons,List.any_nil,Bool.or_false] at *
      simp [lit_merge,ha,hb,hc,maj]
    | cons r s =>
      have empty : s=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width; omega)
      subst s
      simp only [evalClause,List.any_cons,List.any_nil,Bool.or_false] at *
      rw [lit_merge,lit_merge]
      exact inherits₂ (fun x y => (x || y)=true) ha hb hc

private def combine (f : CNF) (hw : ∀ c∈f,c.length≤2) (a b c : Sat f) : Sat f := by
  let m := merge a.val b.val c.val
  have ext : assign f m=merge (assign f a.val) (assign f b.val) (assign f c.val) := by
    funext i
    by_cases h : i∈KleinOctantSATClauseFreeVariables.names f <;> simp [assign,m,merge,h,maj]
  refine ⟨m,?_⟩
  rw [ext]
  have xa := a.property
  have xb := b.property
  have xc := c.property
  simp only [evalCNF,List.all_eq_true] at xa xb xc ⊢
  exact fun s hs => clause_closed s (hw s hs) _ _ _ (xa s hs) (xb s hs) (xc s hs)

def value (x : I → Bool) : I ⊕ ℚ → ℚ := Sum.elim (fun i => if x i then 1 else 0) id

def Nonnegative {f : CNF} (ρ : Label f → I ⊕ ℚ) := ∀ p q, ρ p=.inr q → 0≤q

private theorem nn {f : CNF} (ρ : Label f → I ⊕ ℚ) (h : Nonnegative ρ) (x : I → Bool) (p : Label f) :
    0≤value x (ρ p) := by
  cases eq : ρ p with
  | inl i => cases hx : x i <;> simp [value,hx]
  | inr q => exact h _ _ eq

theorem positive_iff (f : CNF) (ρ : Label f → I ⊕ ℚ) (h : Nonnegative ρ) (x : I → Bool) :
    0<MvPolynomial.eval (value x ∘ ρ) (modelSum f) ↔ ∃ a : Sat f, ∀ i, 0<value x (ρ (i,a.val i)) := by
  classical
  rw [modelSum,map_sum]
  simp only [map_prod,eval_X,Function.comp_apply]
  rw [sum_pos_iff_of_nonneg (fun a _ => prod_nonneg (fun i _ => nn ρ h x (i,a.val i)))]
  simp only [mem_univ,true_and]
  apply exists_congr
  intro a
  constructor
  · intro hp i
    exact lt_of_le_of_ne (nn ρ h x _) (Ne.symm ((prod_ne_zero_iff.mp hp.ne') i (mem_univ _)))
  · exact fun hit => prod_pos fun i _ => hit i

private theorem permitted (s : Bool) (u : I ⊕ ℚ) (a b c : Bool) (x y z : I → Bool)
    (hx : a=s → 0<value x u) (hy : b=s → 0<value y u) (hz : c=s → 0<value z u) :
    maj a b c=s → 0<value (merge x y z) u := by
  cases u with
  | inl i =>
    apply inherits₂ (fun p q => p=s → 0<(if q then (1:ℚ) else 0))
      (a:=a) (c:=b) (e:=c) (b:=x i) (d:=y i) (f:=z i) hx hy hz
  | inr q => exact inherits₂ (fun p _ => p=s → 0<q) (b:=false) (d:=false) (f:=false) hx hy hz

theorem closed (f : CNF) (hw : ∀ c∈f,c.length≤2) (ρ : Label f → I ⊕ ℚ) (h : Nonnegative ρ)
    (x y z : I → Bool) (hx : 0<MvPolynomial.eval (value x ∘ ρ) (modelSum f))
    (hy : 0<MvPolynomial.eval (value y ∘ ρ) (modelSum f)) (hz : 0<MvPolynomial.eval (value z ∘ ρ) (modelSum f)) :
    0<MvPolynomial.eval (value (fun i => maj (x i) (y i) (z i)) ∘ ρ) (modelSum f) := by
  obtain ⟨a,ha⟩ := (positive_iff f ρ h x).mp hx
  obtain ⟨b,hb⟩ := (positive_iff f ρ h y).mp hy
  obtain ⟨c,hc⟩ := (positive_iff f ρ h z).mp hz
  let m := combine f hw a b c
  refine (positive_iff f ρ h _).mpr ⟨m,fun i => ?_⟩
  let s := maj (a.val i) (b.val i) (c.val i)
  change 0<value (merge x y z) (ρ (i,s))
  exact permitted s _ _ _ _ x y z (fun eq => eq ▸ ha i) (fun eq => eq ▸ hb i) (fun eq => eq ▸ hc i) rfl

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClausePositiveSupport
