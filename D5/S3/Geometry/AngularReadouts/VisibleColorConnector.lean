/- GID: D5/S3/Geometry/AngularReadouts/VisibleColorConnector
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/VisibleColorConnector
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A connected five-vertex three-coloring gadget has exactly two internal assignments for every endpoint assignment, giving a uniform connected extension of every graph. -/
import D5.S3.Geometry.AngularReadouts.RawThreeColorPalette

namespace D5.S3.Geometry.AngularReadouts.VisibleColorConnector
open RawThreeColorPalette
set_option autoImplicit false
variable {n : ℕ}

abbrev Color := Fin 3
abbrev Inside := Fin 3 → Color
def allows (h x : Color) (p : Inside) : Prop :=
  h≠p 1 ∧ h≠p 2 ∧ x≠p 0 ∧ x≠p 1 ∧ p 0≠p 1 ∧ p 0≠p 2
instance (h x : Color) (p : Inside) : Decidable (allows h x p) := by unfold allows; infer_instance

theorem local_count : ∀ h x : Color, Fintype.card {p : Inside // allows h x p}=2 := by decide

/-- A hub, a dummy neighbor, and four vertices per original vertex (the three private colors first). -/
abbrev Vertex (n : ℕ) := Bool ⊕ (Fin n × Fin 4)
def hub : Vertex n := .inl false
def dummy : Vertex n := .inl true
def internal (v : Fin n) (i : Fin 3) : Vertex n := .inr (v,i.castSucc)
def original (v : Fin n) : Vertex n := .inr (v,Fin.last 3)

def valid (es : List (Fin n × Fin n)) (c : Vertex n → Color) : Prop :=
  c hub=1 ∧ c dummy≠1 ∧ Valid es (c ∘ original) ∧
    ∀ v, allows 1 (c (original v)) (fun i => c (internal v i))
abbrev Assignments (es : List (Fin n × Fin n)) := {c : Vertex n → Color // valid es c}

private abbrev Data (es : List (Fin n × Fin n)) :=
  (a : Three es) × ({x : Color // x≠1} × ((v : Fin n) → {p : Inside // allows 1 (a.val v) p}))

private def paint {es : List (Fin n × Fin n)} (d : Data es) : Vertex n → Color :=
  Sum.elim (fun b => if b then d.2.1.val else 1)
    (fun p => Fin.lastCases (d.1.val p.1) (d.2.2 p.1).val p.2)

private theorem painted {es : List (Fin n × Fin n)} (d : Data es) : valid es (paint d) := by
  simp only [valid,paint,hub,dummy,internal,original,Sum.elim_inl,Sum.elim_inr,
    Fin.lastCases_last,Fin.lastCases_castSucc,Function.comp_def]
  exact ⟨rfl,d.2.1.property,d.1.property,fun v => (d.2.2 v).property⟩

private def dataEquiv (es : List (Fin n × Fin n)) : Assignments es ≃ Data es where
  toFun c := ⟨⟨c.val ∘ original,c.property.2.2.1⟩,
    ⟨c.val dummy,c.property.2.1⟩,fun v => ⟨fun i => c.val (internal v i),c.property.2.2.2 v⟩⟩
  invFun d := ⟨paint d,painted d⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    cases v with
    | inl b => cases b with
               | false => exact c.property.1.symm
               | true => rfl
    | inr p =>
      obtain ⟨j,i⟩ := p
      cases i using Fin.lastCases with
      | last => simp only [paint,original,Sum.elim_inr,Fin.lastCases_last,Function.comp_apply]
      | cast i => simp [paint,internal]
  right_inv d := by
    obtain ⟨a,b,f⟩ := d
    have aeq : paint (es:=es) ⟨a,b,f⟩ ∘ original = a.val := funext (fun _ => by simp only [Function.comp_apply,paint,original,Sum.elim_inr,Fin.lastCases_last])
    apply Sigma.ext (Subtype.ext aeq)
    apply heq_of_eq
    apply Prod.ext
    · rfl
    · funext v
      apply Subtype.ext
      funext i
      simp [paint,internal]

theorem count (es : List (Fin n × Fin n)) :
    Nat.card (Assignments es)=2^(n+1)*Nat.card (Three es) := by
  classical
  rw [Nat.card_congr (dataEquiv es),Nat.card_sigma]
  have each (a : Three es) : Nat.card ({x : Color // x≠1} × ((v : Fin n) → {p : Inside // allows 1 (a.val v) p}))=2^(n+1) := by
    simp [Nat.card_eq_fintype_card,local_count,pow_succ,Nat.mul_comm]
  simp only [each,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
  exact Nat.mul_comm ..

end D5.S3.Geometry.AngularReadouts.VisibleColorConnector
