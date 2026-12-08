/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotDirectionCopy
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotDirectionCopy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A private copy of an edge endpoint, constrained only modulo three, reads either ternary orientation with eighteen extensions independently on every edge. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotDirections

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotDirectionCopy
open VisibleGateResidue ThreeSlotDirections
set_option autoImplicit false
variable {R : Type*} [CommRing R]

abbrev Site := Fin 5
abbrev Private := Fin 9 × (Fin 9 × Fin 9)

/-- Walk from source 0 to target 1 via the copy 2 and two distinct common neighbors 3 and 4. -/
def itinerary : Fin 9 → Site := ![0,2,3,4,1,3,2,4,1]
def mode (x y : R) (i : Fin 8) : Option (R × R) := if i=0 then some (x,y) else none

def ternary (x y : R) (a b : Fin 3) := if b-a=1 then x else if b-a=2 then y else 0

private def compatible (w b : Fin 9) (p : Fin 9 × Fin 9) : Prop :=
  let u := residue3 p.1
  let v := residue3 p.2
  u≠v ∧ u≠residue3 w ∧ v≠residue3 w ∧ u≠residue3 b ∧ v≠residue3 b
private instance (w b : Fin 9) (p : Fin 9 × Fin 9) : Decidable (compatible w b p) := by
  unfold compatible; infer_instance

def term (x y : R) (a b : Fin 9) (p : Private) : R :=
  if compatible p.1 b p.2 then kernel (some (x,y)) a p.1 else 0

theorem walk_term (x y : R) (c : Site → Fin 9) :
    (∏ i : Fin 8, kernel (mode x y i) (c (itinerary i.castSucc)) (c (itinerary i.succ))) =
      term x y (c 0) (c 1) (c 2,c 3,c 4) := by
  let k := kernel (some (x,y)) (c 0) (c 2)
  change _=if compatible (c 2) (c 1) (c 3,c 4) then k else 0
  simp only [Fin.prod_univ_succ]
  change k * ((if residue3 (c 2)=residue3 (c 3) then 0 else 1) * ((if residue3 (c 3)=residue3 (c 4) then 0 else 1) *
    ((if residue3 (c 4)=residue3 (c 1) then 0 else 1) * ((if residue3 (c 1)=residue3 (c 3) then 0 else 1) *
    ((if residue3 (c 3)=residue3 (c 2) then 0 else 1) * ((if residue3 (c 2)=residue3 (c 4) then 0 else 1) *
    ((if residue3 (c 4)=residue3 (c 1) then 0 else 1) * 1)))))))=_
  unfold compatible
  simp only [mul_ite,mul_zero,mul_one]
  split_ifs <;> grind

private theorem copies (w b : Fin 9) :
    (Finset.univ.filter (compatible w b)).card=if residue3 w=residue3 b then 18 else 0 := by
  have h : ∀ s t : Fin 3, (Finset.univ.filter (fun p : Fin 9 × Fin 9 =>
      residue3 p.1≠residue3 p.2 ∧ residue3 p.1≠s ∧ residue3 p.2≠s ∧
      residue3 p.1≠t ∧ residue3 p.2≠t)).card=if s=t then 18 else 0 := by decide +kernel
  exact h _ _

theorem boundary (x y : R) (a b : Fin 9) :
    (∑ p : Private, term x y a b p)=18*ternary x y (residue3 a) (residue3 b) := by
  rw [Fintype.sum_prod_type]
  have inner (w : Fin 9) : (∑ p : Fin 9 × Fin 9, term x y a b (w,p)) =
      if residue3 w=residue3 b then 18*kernel (some (x,y)) a w else 0 := by
    simp only [term,← Finset.sum_filter,Finset.sum_const,copies,nsmul_eq_mul]
    split <;> simp
  simp only [inner]
  have select (w : Fin 9) :
      (if residue3 w=residue3 b then 18*kernel (some (x,y)) a w else 0) =
      (if w=a+1 then (if residue3 b-residue3 a=1 then 18*x else 0) else 0) +
      (if w=a+8 then (if residue3 b-residue3 a=2 then 18*y else 0) else 0) := by
    have facts : ∀ u v k : Fin 9,
        (k-u=1 ↔ k=u+1) ∧ (k-u=8 ↔ k=u+8) ∧
        (k=u+1 → (residue3 k=residue3 v ↔ residue3 v-residue3 u=1)) ∧
        (k=u+8 → (residue3 k=residue3 v ↔ residue3 v-residue3 u=2)) ∧
        u+1≠u+8 := by decide +kernel
    obtain ⟨plus,minus,lowPlus,lowMinus,distinct⟩ := facts a b w
    simp only [kernel,plus,minus]
    by_cases p : w=a+1
    · simp [p,← lowPlus p,distinct]
    · by_cases q : w=a+8
      · simp [q,← lowMinus q,Ne.symm distinct]
      · simp [p,q]
  simp only [select,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,ternary]
  split_ifs <;> simp_all

/-- Summing independent private sites on every marked edge removes all nine-state cycle constraints. -/
theorem edge_product {E : Type*} [Fintype E] [DecidableEq E] (x y : E → R) (a b : E → Fin 9) :
    (∑ p : E → Private, ∏ e, term (x e) (y e) (a e) (b e) (p e)) =
      18^Fintype.card E * ∏ e, ternary (x e) (y e) (residue3 (a e)) (residue3 (b e)) := by
  classical
  rw [← Fintype.prod_sum]
  simp only [boundary,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

end D5.S3.Geometry.AngularReadouts.ThreeSlotDirectionCopy
