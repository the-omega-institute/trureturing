/- GID: D5/S3/Geometry/AngularReadouts/SharedColorConnector
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SharedColorConnector
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Identifying every third private site with the dummy neighbor leaves exactly two extensions for each original three-coloring. -/
import D5.S3.Geometry.AngularReadouts.VisibleConnectorWeights
import D5.S3.Geometry.AngularReadouts.VisibleGraphWalk

namespace D5.S3.Geometry.AngularReadouts.SharedColorConnector
open VisibleColorConnector VisibleConnectorWeights RawThreeColorPalette VisibleGraphWalk
open RawGateColorCount VisibleGateResidue VisibleWalkThreeColor
set_option autoImplicit false
variable {n : ℕ}

abbrev Sites (n : ℕ) := Bool ⊕ (Fin n × Fin 3)
def merge : VisibleColorConnector.Vertex n → Sites n :=
  Sum.elim Sum.inl (fun p => ![Sum.inr (p.1,0),Sum.inr (p.1,1),Sum.inl true,Sum.inr (p.1,2)] p.2)

theorem onto_merge : Function.Surjective (merge (n:=n)) := by
  intro site
  cases site with
  | inl b => exact ⟨.inl b,rfl⟩
  | inr p =>
    obtain ⟨v,i⟩ := p
    fin_cases i
    · exact ⟨internal v 0,rfl⟩
    · exact ⟨internal v 1,rfl⟩
    · exact ⟨original v,rfl⟩

def walk (es : Edges n) := merge ∘ tour es
theorem covers (es : Edges n) : Function.Surjective (walk es) := onto_merge.comp (onto es)
theorem reciprocal (es : Edges n) : Reciprocal (pos es) (walk es) := by
  intro i
  obtain ⟨j,h,k⟩ := VisibleGraphWalk.reciprocal es i
  exact ⟨j,congrArg merge h,congrArg merge k⟩

abbrev Choice := {z : Color // z≠1}
abbrev Shared (es : Edges n) := {c : Sites n → Color // valid es (c ∘ merge)}
private def decode {es : Edges n} (c : Shared es) : Choice × Three es :=
  (⟨c.val (.inl true),c.property.2.1⟩,⟨fun v => c.val (.inr (v,2)),c.property.2.2.1⟩)

private noncomputable def paint {es : Edges n} (d : Choice × Three es) : Sites n → Color :=
  Sum.elim (fun b => if b then d.1.val else 1) (fun p =>
    let x := d.2.val p.1
    let cell := ((choices 1 x).symm d.1).val
    ![cell 0,cell 1,x] p.2)

private theorem read_back (x : Color) (z : Choice) : ((choices 1 x).symm z).val 2=z.val :=
  congrArg Subtype.val ((choices 1 x).apply_symm_apply z)

private theorem painted {es : Edges n} (d : Choice × Three es) : valid es (paint d ∘ merge) := by
  refine ⟨rfl,d.1.property,d.2.property,?_⟩
  intro v
  let p := (choices 1 (d.2.val v)).symm d.1
  have eq : (fun i => (paint d ∘ merge) (internal v i))=p.val := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (read_back _ _).symm
  rw [eq]
  exact p.property

noncomputable def assignments (es : Edges n) : Shared es ≃ Choice × Three es where
  toFun := decode
  invFun d := ⟨paint d,painted d⟩
  right_inv d := by
    obtain ⟨z,a⟩ := d
    rfl
  left_inv c := by
    apply Subtype.ext
    funext s
    cases s with
    | inl b =>
      cases b with
      | false => exact c.property.1.symm
      | true => rfl
    | inr j =>
      obtain ⟨v,i⟩ := j
      let x := c.val (.inr (v,2))
      let cell : Cell 1 x := ⟨fun k => c.val (merge (internal v k)),c.property.2.2.2 v⟩
      have eq : (choices 1 x).symm (decode c).1=cell :=
        (choices 1 x).symm_apply_eq.mpr (Subtype.ext rfl)
      have coord (k : Fin 3) := congrArg (fun p : Cell 1 x => p.val k) eq
      fin_cases i
      · exact coord 0
      · exact coord 1
      · rfl

noncomputable def ternary (es : Edges n) : Ternary (pos es) (walk es) ≃ Choice × Three es :=
  (Equiv.subtypeEquivProp (funext (fun c => propext (VisibleGraphWalk.ternary_iff es (c ∘ merge))))).trans
    (assignments es)

theorem count (es : Edges n) : Nat.card (Ternary (pos es) (walk es))=2*Nat.card (Three es) := by
  rw [Nat.card_congr (ternary es),Nat.card_prod,Nat.card_eq_fintype_card (α:=Choice),
    show Fintype.card Choice=2 by decide]

open scoped Classical in
/-- The weighted sum over the two extensions retains the weight of each original coloring. -/
theorem weighted {R : Type*} [AddCommMonoid R] (es : Edges n) (W : Three es → R) :
    (∑ c : Ternary (pos es) (walk es), W ((ternary es c).2)) = 2 • ∑ a, W a := by
  classical
  rw [(ternary es).sum_comp (fun p => W p.2),Fintype.sum_prod_type]
  simp [show Fintype.card Choice=2 by decide]

end D5.S3.Geometry.AngularReadouts.SharedColorConnector
