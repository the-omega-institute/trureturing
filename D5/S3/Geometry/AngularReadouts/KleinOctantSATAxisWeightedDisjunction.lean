/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisWeightedDisjunction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisWeightedDisjunction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An arbitrary signed CNF contributes exactly its satisfying-assignment polynomial to a three-axis triangle sum, using one helper per clause and complementary literal vertices. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisNineTriangleClause

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWeightedDisjunction
open Finset KleinOctantSATSharedAxisFaces
open KleinOctantSATAxisIncidenceSum (bit vertex binary_sum)
open KleinOctantSATAxisNineTriangleClause (triangleSum colors helper)
open scoped Classical
set_option autoImplicit false
variable {n m : ℕ} {R : Type} [CommRing R]

abbrev Formula (n m : ℕ) := Fin m → List (Fin n × Bool)
abbrev Rail (n : ℕ) := Fin n ⊕ Fin n
abbrev Site (n m : ℕ) := Rail n ⊕ Fin m
abbrev Wire (f : Formula n m) := Fin n ⊕ (Σ j : Fin m, Fin (f j).length)

def rail (l : Fin n × Bool) : Rail n := if l.2 then .inl l.1 else .inr l.1
def ends (f : Formula n m) : Wire f → Site n m × Site n m
  | .inl i => (.inl (.inl i),.inl (.inr i))
  | .inr ⟨j,t⟩ => (.inl (rail ((f j).get t)),.inr j)

def satisfied (f : Formula n m) (a : Fin n → Bool) : Bool :=
  (List.finRange m).all fun j => (f j).any fun l => a l.1==l.2

noncomputable def witness (f : Formula n m) (w : Fin n → R) : R :=
  ∑ a : Fin n → Bool, if satisfied f a then (∏ i,if a i then w i else 1) else 0

def weights (w : Fin n → R) : Site n m → Axis → R :=
  Sum.elim (Sum.elim (fun i => vertex (w i)) (fun _ => vertex (1:R))) (fun _ t => (helper none t : ℤ))

private def allowed (f : Formula n m) (p q : Fin n → Axis) (j : Fin m) (t : Axis) :=
  ∀ l∈f j, Sum.elim p q (rail l)≠t

private theorem incidence (f : Formula n m) (p q : Fin n → Axis) (z : Fin m → Axis) :
    Proper (ends f) (Sum.elim (Sum.elim p q) z) ↔ (∀ i, p i≠q i) ∧ ∀ j, allowed f p q j (z j) := by
  constructor
  · intro h
    refine ⟨fun i => h (.inl i),?_⟩
    intro j l hl
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hl
    exact h (.inr ⟨j,⟨i,hi⟩⟩)
  · rintro ⟨pair,row⟩ (i|⟨j,t⟩)
    · exact pair i
    · exact row j _ (List.get_mem _ _)

private noncomputable def mass (f : Formula n m) (p q : Fin n → Axis) (j : Fin m) (t : Axis) : R :=
  if allowed f p q j t then (helper none t : ℤ) else 0

private noncomputable def localProduct (f : Formula n m) (p q : Fin n → Axis) : R :=
  if ∀ i, p i≠q i then ∏ j, ∑ t : Axis, mass f p q j t else 0

private theorem contract (f : Formula n m) (w : Fin n → R) : triangleSum (ends f) (weights w) =
    ∑ p : Fin n → Axis, (∏ i,vertex (w i) (p i))*
      ∑ q : Fin n → Axis,(∏ i,vertex (1:R) (q i))*localProduct f p q := by
  classical
  let : DecidableEq (Site n m) := Classical.decEq _
  let contribution (a : Site n m → Axis) := if Proper (ends f) a then ∏ s,weights w s (a s) else 0
  have root := colors (ends f) (weights w)
  change triangleSum (ends f) (weights w)=∑ a, contribution a at root
  rw [root,←(Equiv.sumArrowEquivProdArrow (Rail n) (Fin m) Axis).symm.sum_comp contribution,Fintype.sum_prod_type]
  let byRails (x : Rail n → Axis) := ∑ z : Fin m → Axis,contribution (Sum.elim x z)
  change (∑ x,byRails x)=_
  rw [←(Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Axis).symm.sum_comp byRails,Fintype.sum_prod_type]
  apply sum_congr rfl; intro p _
  rw [mul_sum]
  apply sum_congr rfl; intro q _
  change (∑ z,contribution (Sum.elim (Sum.elim p q) z))=_
  by_cases comp : ∀ i,p i≠q i
  · simp only [localProduct,ite_eq_left comp,Fintype.prod_sum,mul_sum]
    apply sum_congr rfl; intro z _
    simp only [contribution,incidence,Fintype.prod_sum_type,weights,Sum.elim_inl,Sum.elim_inr,
      mass,Fintype.prod_ite_zero,mul_ite_zero,mul_assoc]
    by_cases ok : ∀ j, allowed f p q j (z j)
    · rw [ite_eq_left ⟨comp,ok⟩,ite_eq_left ok]
    · rw [ite_eq_right (fun h => ok h.2),ite_eq_right ok]
  · simp [contribution,incidence,comp,localProduct]

private theorem bool_rail (a : Fin n → Bool) (l : Fin n × Bool) :
    Sum.elim (bit ∘ a) (bit ∘ (fun i => !(a i))) (rail l)=bit (a l.1==l.2) := by
  obtain ⟨i,s⟩ := l; cases s <;> cases h : a i <;> simp [rail,h,Function.comp_def]

private theorem row_value (f : Formula n m) (a : Fin n → Bool) (j : Fin m) :
    (∑ t : Axis, mass (R:=R) f (bit ∘ a) (bit ∘ (fun i => !(a i))) j t) =
      if (f j).any (fun l => a l.1==l.2) then 1 else 0 := by
  have two : allowed f (bit ∘ a) (bit ∘ (fun i => !(a i))) j 2 := by
    intro l _; rw [bool_rail]; cases (a l.1==l.2) <;> decide
  have one : allowed f (bit ∘ a) (bit ∘ (fun i => !(a i))) j 1 ↔
      ¬(f j).any (fun l => a l.1==l.2)=true := by
    simp only [allowed,bool_rail,List.any_eq_true,not_exists,not_and]
    have eq (b : Bool) : bit b≠1 ↔ ¬ b=true := by cases b <;> decide
    simp only [eq]
  simp only [Fin.sum_univ_three,mass,ite_eq_left two]
  by_cases anyTrue : (f j).any (fun l => a l.1==l.2)=true <;> simp [one,anyTrue,helper]

private theorem contracted (f : Formula n m) (a b : Fin n → Bool) :
    localProduct (R:=R) f (bit ∘ a) (bit ∘ b)=
      if b=(fun i => !(a i)) then (if satisfied f a then 1 else 0) else 0 := by
  have complement : (∀ i,(bit ∘ a) i≠(bit ∘ b) i) ↔ b=(fun i => !(a i)) := by
    constructor
    · intro h; funext i
      have neq := h i
      cases ha : a i <;> cases hb : b i <;> simp_all [bit]
    · rintro rfl i; cases h : a i <;> simp [bit,h]
  by_cases eq : b=(fun i => !(a i))
  · subst b
    simp only [localProduct,ite_eq_left (complement.mpr rfl),ite_true,row_value,Fintype.prod_ite_zero,prod_const_one]
    simp [satisfied,List.all_eq_true]
  · simp only [localProduct,ite_eq_right (fun h => eq (complement.mp h)),ite_eq_right eq]

theorem exact (f : Formula n m) (w : Fin n → R) : triangleSum (ends f) (weights w)=witness f w := by
  rw [contract,binary_sum,witness]
  apply sum_congr rfl; intro a _
  rw [binary_sum]
  simp only [contracted,ite_self,prod_const_one,one_mul,Finset.sum_ite_eq',mem_univ,ite_true]
  by_cases h : satisfied f a=true <;> simp [h]

/-- Two literal positions determine all three helper constants for an exact disjunction. -/
def binaryMass (w : Axis → ℚ) (x y : Bool) : ℚ :=
  ∑ t : Axis, if bit x≠t ∧ bit y≠t then w t else 0

theorem unique_binary_weights (w : Axis → ℚ) :
    (∀ x y : Bool, binaryMass w x y=if x || y then 1 else 0) ↔ w= ![0,-1,1] := by
  constructor
  · intro h
    have ff := h false false
    have ft := h false true
    have tt := h true true
    simp [binaryMass,Fin.sum_univ_three,bit] at ff ft tt
    funext i; fin_cases i <;> dsimp <;> linarith
  · rintro rfl x y
    cases x <;> cases y <;> norm_num [binaryMass,Fin.sum_univ_three,bit]

theorem no_nonnegative_binary_weights :
    ¬ ∃ w : Axis → ℚ, (∀ t, 0≤w t) ∧ ∀ x y : Bool, binaryMass w x y=if x || y then 1 else 0 := by
  rintro ⟨w,pos,exactness⟩
  have neg := pos 1
  rw [(unique_binary_weights w).mp exactness] at neg
  norm_num at neg

/-- Disregarding the signed weights, every formula in this construction has a legal assignment. -/
theorem unweighted_feasible (f : Formula n m) : ∃ a, ∀ e, Legal (triangle (ends f) e) a := by
  apply (feasible (ends f)).mpr
  refine ⟨Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2),?_⟩
  apply (incidence ..).mpr
  refine ⟨fun _ => by decide,?_⟩
  intro j l _
  cases l with
  | mk i sign => cases sign <;> simp [rail]

theorem faces_count (f : Formula n m) : Fintype.card (Wire f)=n+∑ j,(f j).length := by
  simp [Fintype.card_sigma]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisWeightedDisjunction
