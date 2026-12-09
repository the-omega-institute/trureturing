/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFullClauseSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFullClauseSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Replacing forbidden local bit weights by zero in the original full grid transfer selects exactly the clause arrays. Unit permitted weights count satisfying assignments without multiplicity. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedSum
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFullClauseSum
set_option autoImplicit false

open KleinOctantClauseLayout KleinOctantClauseReduction KleinOctantClauseBits KleinOctantGridReadback
open KleinOctantClauseWeights KleinOctantUnrestrictedSum KleinOctantGridClauseSelection KleinOctantClausePinTable
variable {m n : ℕ} {R : Type*} [CommSemiring R]

noncomputable def maskWeight (s : Clauses m n) (pos : Fin (m+1) → Bool) (W : Weight m n R) : Weight m n R := by
  classical
  exact fun i j h v => if permits s pos i j h.val v then W i j h v else 0

open scoped Classical in
theorem masked_term (s : Clauses m n) (pos : Fin (m+1) → Bool) (W : Weight m n R)
    (a : Grids m (3*scale m n)) :
    term (maskWeight s pos W) a.val=if keeps s pos a.val then term W a.val else 0 := by
  by_cases ok : keeps s pos a.val
  · have all := (selected s pos a.val a.property).2 ok
    simp [term,maskWeight,ok,all]
  · have bad := mt (selected s pos a.val a.property).1 ok
    push Not at bad
    obtain ⟨i,j,h,no⟩ := bad
    simp only [ok,ite_false]
    unfold term
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    apply Finset.prod_eq_zero (Finset.mem_univ h)
    simp [maskWeight,no]

private def retained (s : Clauses m n) (pos : Fin (m+1) → Bool) :
    {a : Grids m (3*scale m n) // keeps s pos a.val} ≃ Arrays s pos where
  toFun a := ⟨a.val.val,a.property⟩
  invFun a := ⟨⟨a.val,by obtain ⟨f,hf,hg,eq,_⟩ := a.property; exact ⟨f,hf,hg,eq⟩⟩,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem restrict_sum (s : Clauses m n) (pos : Fin (m+1) → Bool) (ne : ∀ i, 0<full (s i))
    (W : Weight m n R) :
    letI : Fintype (Solutions s pos) := Fintype.ofFinite _
    letI : Fintype (Arrays s pos) := Fintype.ofEquiv _ (correspond _ _ ne)
    eval (maskWeight s pos W)=∑ a : Arrays s pos, term W a.val := by
  classical
  let : Fintype (Solutions s pos) := Fintype.ofFinite _
  let : Fintype (Arrays s pos) := Fintype.ofEquiv _ (correspond _ _ ne)
  let : Fintype (Grids m (3*scale m n)) := Fintype.ofEquiv _ grids
  rw [expansion]; simp_rw [masked_term]
  rw [←Finset.sum_filter]
  let p (a : Grids m (3*scale m n)) := keeps s pos a.val
  refine (Finset.sum_subtype _ (p:=p) (F:=inferInstanceAs (Fintype {a // p a})) (fun a => by simp [p])
    (fun a => term W a.val)).trans ?_
  exact Fintype.sum_equiv (retained s pos) _ _ (fun _ => rfl)

theorem counts (s : Clauses m n) (pos : Fin (m+1) → Bool) (ne : ∀ i, 0<full (s i)) :
    eval (maskWeight s pos (fun _ _ _ _ => (1:ℕ)))=Nat.card (Solutions s pos) := by
  classical
  let : Fintype (Solutions s pos) := Fintype.ofFinite _
  let : Fintype (Arrays s pos) := Fintype.ofEquiv _ (correspond _ _ ne)
  rw [restrict_sum s pos ne,←Nat.card_congr (correspond s pos ne).symm,Nat.card_eq_fintype_card]
  simp [term]


end D5.S3.Geometry.AngularReadouts.KleinOctantFullClauseSum
