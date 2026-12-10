/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisClassBudget
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisClassBudget
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The number of computed opposite-corner classes bounds circuit size on arbitrary tables. A monomial realization of an order n+1 permanent requires at least n squared over two classes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClassEnumeration
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPermanentRank

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClassBudget
open Finset MvPolynomial Nc KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisClassEnumeration KleinOctantSATAxisSurfaceSupport KleinOctantSATAxisLinkExcess
open KleinOctantSATAxisPermanentRank
set_option autoImplicit false

open scoped Classical in
theorem solution_count (T : Table 3) : Fintype.card (Solution T.atIndex)≤3^(representatives T).card := by
  rw [←Fintype.card_congr (solutions T),←choices T]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

open scoped Classical in
theorem gates_of_count {X : Type} (T : Table 3) (w : Fin T.vertices → Axis → X ⊕ ℚ) (k : ℕ)
    (bound : Fintype.card (Solution T.atIndex)≤k) :
    Computes (weighted T (fun v a => OmegaMatching.leaf (w v a))) (k*(2*T.vertices+2)+1) := by
  classical
  let term (a : Solution T.atIndex) := ∏ v,OmegaMatching.leaf (w v (a.val v))
  have each (a : Solution T.atIndex) : CSize (term a) (2*T.vertices+1) (univ.sup fun b => (term b).totalDegree) :=
    ⟨KleinOctantSATAxisConnectedBounds.term_cost _,le_sup (f:=fun b => (term b).totalDegree) (mem_univ a)⟩
  rw [weighted_eq]
  apply (CSize.sum univ (fun a _ => each a)).1.mono
  rw [card_univ]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) 1

theorem class_gates {X : Type} (T : Table 3) (w : Fin T.vertices → Axis → X ⊕ ℚ) :
    Computes (weighted T (fun v a => OmegaMatching.leaf (w v a))) (3^(representatives T).card*(2*T.vertices+2)+1) :=
  gates_of_count T w _ (solution_count T)

theorem sector_gates {X : Type} (T : Table 3) (w : Fin T.vertices → Axis → X ⊕ ℚ)
    {e : Fin T.vertices → ℕ} (sectors : Sectors T.atIndex e) (seed : Fin T.rows)
    (conn : ∀ t,Relation.ReflTransGen (Meet T.atIndex) seed t) :
    Computes (weighted T (fun v a => OmegaMatching.leaf (w v a)))
      (min (3^(representatives T).card) (6*2^(∑ v,e v))*(2*T.vertices+2)+1) := by
  apply gates_of_count
  apply le_min (solution_count T)
  convert count sectors seed conn using 2

private theorem last_flag : ∀ x : Axis,flag x 2=1-flag x 0-flag x 1 := by decide +kernel

theorem permanent_classes (T : Table 3) {n : ℕ} (e : Fin T.vertices → Axis → Cell (n+1) →₀ ℕ)
    (q : Fin T.vertices → Axis → ℚ) (eq : weightSum T.atIndex e q=Statement.perm ℚ (n+1)) :
    n^2≤2*(representatives T).card := by
  have generate (a b : Cell n → Solution T.atIndex) :
      ∃ g : Rep T × Fin 2 → Cell n → ℚ, ∀ v t, difference a b v t ∈ Submodule.span ℚ (Set.range g) := by
    let g (j : Rep T × Fin 2) := difference a b j.1.val j.2.castSucc
    let U := Submodule.span ℚ (Set.range g)
    refine ⟨g,?_⟩
    intro v t
    have same (c : Axis) : difference a b v c=difference a b (rep T v).val c := by
      funext i
      unfold difference
      rw [show (a i).val ((rep T v).val)=(a i).val v from
        KleinOctantSATAxisOppositeClasses.solution_class T (a i).val (a i).property v,
        show (b i).val ((rep T v).val)=(b i).val v from
        KleinOctantSATAxisOppositeClasses.solution_class T (b i).val (b i).property v]
    have first (k : Fin 2) : difference a b v k.castSucc ∈ U := by
      rw [same]
      exact Submodule.subset_span ⟨(rep T v,k),rfl⟩
    fin_cases t
    · exact first 0
    · exact first 1
    · have last : difference a b v 2 = -difference a b v 0 - difference a b v 1 := by
        funext i; simp only [difference,last_flag,Pi.neg_apply,Pi.sub_apply]; ring
      change difference a b v 2 ∈ U
      rw [last]
      exact U.sub_mem (U.neg_mem (first 0)) (first 1)
  have h := rank_of_generators e q eq generate
  simpa [KleinOctantSATAxisClassEnumeration.Rep,Nat.mul_comm] using h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisClassBudget
