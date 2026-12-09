/- GID: D5/S3/Geometry/AngularReadouts/ColorFaceTwoSAT
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorFaceTwoSAT
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For any finite ternary color-conflict system with initial exclusions, construct a 2-CNF on three bits per vertex. Its satisfying assignments reconstruct compatible fifths faces after singleton propagation. -/
import D5.S3.Geometry.AngularReadouts.ColorFacePropagation

namespace D5.S3.Geometry.AngularReadouts.ColorFaceTwoSAT
open ColorFaceFifths ColorFacePropagation
set_option autoImplicit false
variable {n : ℕ}
abbrev Literal (n : ℕ) := Position n × Bool
abbrev Clause (n : ℕ) := Literal n × Literal n
def conflict (e : Position n × Position n) : Clause n := ((e.1,false),(e.2,false))
def exclude (p : Position n) : Clause n := ((p,false),(p,false))
def alternative (p : Position n) : Clause n := (((p.1,p.2+1),true),((p.1,p.2+2),true))
def formula (E : Conflicts n) (B : Bans n) :=
  let D := close E B
  E.image conflict ∪ D.image exclude ∪ D.image alternative
def models (C : Finset (Clause n)) (a : Position n → Bool) :=
  ∀ c ∈ C, a c.1.1=c.1.2 ∨ a c.2.1=c.2.2

theorem size (E : Conflicts n) (B : Bans n) : (formula E B).card≤E.card+6*n := by
  let D := close E B
  have cap : D.card≤3*n := by simpa [Position,Nat.mul_comm] using D.card_le_univ
  have h := Finset.card_union_le (E.image conflict ∪ D.image exclude) (D.image alternative)
  have h' := Finset.card_union_le (E.image conflict) (D.image exclude)
  have e := Finset.card_image_le (s:=E) (f:=conflict)
  have b := Finset.card_image_le (s:=D) (f:=exclude)
  have c := Finset.card_image_le (s:=D) (f:=alternative)
  change (E.image conflict ∪ D.image exclude ∪ D.image alternative).card≤_
  omega

def chosen (g : Grade) : Bool := decide (g=.unit ∨ g=.heavy)
private theorem choice_on_face (f : Face) (k : Color) (absent : grade f k=.absent) :
    chosen (grade f k)=false ∧ (chosen (grade f (k+1))=true ∨ chosen (grade f (k+2))=true) := by
  revert absent k; cases f with
  | full => decide +kernel
  | point i => revert i; decide +kernel
  | side i b => revert i b; decide +kernel

private theorem choice_on_edge (x y : Grade) (h : admissible x y) : chosen x=false ∨ chosen y=false := by
  revert h; cases x <;> cases y <;> unfold admissible <;> decide

private def rebuild (ban a : Color → Bool) : Face :=
  let side (i : Color) := if ban (i+1) then Face.point (i+2) else if ban (i+2) then .point (i+1)
    else .side i (a (i+1))
  if ban 0 then side 0 else if ban 1 then side 1 else if ban 2 then side 2 else .full

private theorem rebuild_spec (ban a : Color → Bool)
    (ok : ∀ k, ban k=true → a k=false ∧ (a (k+1)=true ∨ a (k+2)=true)) (k : Color) :
    let g := grade (rebuild ban a) k
    (ban k=true → g=.absent) ∧ (g=.heavy → a k=true) ∧ (g=.unit → ban (k+1)=true ∧ ban (k+2)=true) := by
  revert k ok a ban; decide +kernel

theorem reduction (E : Conflicts n) (B : Bans n) :
    (∃ f, respects B f ∧ legal E f) ↔ ∃ a, models (formula E B) a := by
  classical
  let D := close E B
  constructor
  · rintro ⟨f,input,edges⟩
    have bans : respects D f := sound edges input
    refine ⟨fun p => chosen (atFace f p),?_⟩
    intro c hc
    rcases Finset.mem_union.mp hc with first|rest
    · rcases Finset.mem_union.mp first with edge|off
      · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp edge
        exact choice_on_edge _ _ (edges e he)
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp off
        exact Or.inl (choice_on_face _ _ (bans p hp)).1
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp rest
      exact (choice_on_face _ _ (bans p hp)).2
  · rintro ⟨a,h⟩
    let ban (v : Fin n) (k : Color) := decide ((v,k)∈D)
    let f (v : Fin n) := rebuild (ban v) (fun k => a (v,k))
    have fromD (p : Position n) (hp : p∈D) : a p=false ∧ (a (p.1,p.2+1)=true ∨ a (p.1,p.2+2)=true) := by
      have no := h (exclude p) (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
      exact ⟨no.elim id id,h (alternative p) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩
    have spec (p : Position n) : (p∈D → atFace f p=.absent) ∧ (atFace f p=.heavy → a p=true) ∧
        (atFace f p=.unit → forced D p=true) := by
      have s := rebuild_spec (ban p.1) (fun k => a (p.1,k))
        (fun k hk => fromD (p.1,k) (of_decide_eq_true hk)) p.2
      exact ⟨fun hp => s.1 (decide_eq_true hp),s.2.1,fun one =>
        decide_eq_true ⟨of_decide_eq_true ((s.2.2 one).1),of_decide_eq_true ((s.2.2 one).2)⟩⟩
    refine ⟨f,fun p hp => (spec p).1 (contains E B hp),?_⟩
    intro e he
    have edge := closed_edge (stable E B) he
    refine ⟨fun h1 => (spec _).1 (edge.1 ((spec _).2.2 h1)),fun h2 => (spec _).1 (edge.2 ((spec _).2.2 h2)),?_⟩
    rintro ⟨l,r⟩
    have no := h (conflict e) (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))
    rcases no with no|no
    · exact Bool.noConfusion (((spec _).2.1 l).symm.trans no)
    · exact Bool.noConfusion (((spec _).2.1 r).symm.trans no)

end D5.S3.Geometry.AngularReadouts.ColorFaceTwoSAT
