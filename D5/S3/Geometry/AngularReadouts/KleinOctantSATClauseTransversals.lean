/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseTransversals
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseTransversals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A quota-sized independent set chooses exactly one occurrence per clause. Its literals have a common Boolean extension, while any assignment can select one of its true occurrences in each clause. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictGraph

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseTransversals
open Complexity.SAT KleinOctantSATClauseConflictGraph
open KleinOctantSATPathIndependentQuota (size)
set_option autoImplicit false
variable (f : CNF)
abbrev Top := {s : Occ f → Bool // Compatible f s ∧ f.length ≤ size s}
abbrev Chosen (s : Occ f → Bool) := {i // s i=true}

theorem chosen_card (s : Occ f → Bool) : Fintype.card (Chosen f s)=size s := Fintype.card_subtype _

private theorem row_inj (s : Top f) : Function.Injective (fun i : Chosen f s.val => row f i.val) := by
  intro i j eq
  apply Subtype.ext
  by_contra ne
  exact s.property.1 i j i.property j.property ⟨ne,Or.inl eq⟩

noncomputable def rowEquiv (s : Top f) : Chosen f s.val ≃ Fin f.length :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨row_inj f s,le_antisymm (Fintype.card_le_of_injective _ (row_inj f s)) (by simpa [chosen_card] using s.property.2)⟩)

def mark (pick : Fin f.length → Occ f) (i : Occ f) := decide (pick (row f i)=i)

def markedRows (pick : Fin f.length → Occ f) (hr : ∀ r,row f (pick r)=r) :
    Chosen f (mark f pick) ≃ Fin f.length where
  toFun i := row f i
  invFun r := ⟨pick r,by simp [mark,hr]⟩
  left_inv i := Subtype.ext (of_decide_eq_true i.property)
  right_inv := hr

theorem truth (a : Assignment) (l : Literal) : evalLiteral a l=true ↔ a l.var=l.positive := by
  cases l with | mk v b => cases b <;> cases h : a v <;> simp [evalLiteral,h]

abbrev Picks (a : Assignment) := (r : Fin f.length) → {i : Occ f // row f i=r ∧ evalLiteral a (lit f i)=true}

def fromPicks {a : Assignment} (p : Picks f a) : Top f := by
  let pick := fun r => (p r).val
  have hr (r) : row f (pick r)=r := (p r).property.1
  refine ⟨mark f pick,?_,?_⟩
  · intro i j hi hj bad
    have ei := of_decide_eq_true hi
    have ej := of_decide_eq_true hj
    change pick (row f i)=i at ei
    change pick (row f j)=j at ej
    rcases bad with ⟨ne,same|⟨v,opp⟩⟩
    · exact ne (ei.symm.trans ((congrArg pick same).trans ej))
    · have ti := (truth a _).mp (p (row f i)).property.2
      have tj := (truth a _).mp (p (row f j)).property.2
      change a (lit f (pick (row f i))).var=(lit f (pick (row f i))).positive at ti
      change a (lit f (pick (row f j))).var=(lit f (pick (row f j))).positive at tj
      rw [ei,v] at ti
      rw [ej] at tj
      exact opp (ti.symm.trans tj)
  · have eq := Fintype.card_congr (markedRows f pick hr)
    simpa only [chosen_card,Fintype.card_fin] using eq.ge

theorem extend_assignment (s : Top f) : ∃ a : Assignment,∀ i,s.val i=true → evalLiteral a (lit f i)=true := by
  classical
  let a : Assignment := fun v => decide (∃ i,s.val i=true ∧ (lit f i).var=v ∧ (lit f i).positive=true)
  refine ⟨a,fun i hi => (truth a _).mpr ?_⟩
  cases polarity : (lit f i).positive with
  | true => exact decide_eq_true ⟨i,hi,rfl,polarity⟩
  | false =>
    apply decide_eq_false
    rintro ⟨j,hj,eq,hpos⟩
    have ne : (lit f j).positive≠(lit f i).positive := by simp [hpos,polarity]
    exact s.property.1 j i hj hi ⟨fun e => ne (congrArg (fun v => (lit f v).positive) e),Or.inr ⟨eq,ne⟩⟩

theorem eval_iff (a : Assignment) : evalCNF a f=true ↔ Nonempty (Picks f a) := by
  constructor
  · intro h
    have per (r : Fin f.length) : ∃ i : Occ f,row f i=r ∧ evalLiteral a (lit f i)=true := by
      obtain ⟨l,hl,yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp h _ (List.get_mem f r))
      obtain ⟨i,hr,eq⟩ := occurs f hl
      exact ⟨i,hr,eq ▸ yes⟩
    exact ⟨fun r => ⟨(per r).choose,(per r).choose_spec⟩⟩
  · rintro ⟨p⟩
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hc
    have mem := literal_mem f (p r).val
    rw [(p r).property.1] at mem
    exact List.any_eq_true.mpr ⟨_,mem,(p r).property.2⟩

theorem satisfiable : Satisfiable f ↔ Nonempty (Top f) := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨p⟩ := (eval_iff f a).mp h
    exact ⟨fromPicks f p⟩
  · rintro ⟨s⟩
    obtain ⟨a,ha⟩ := extend_assignment f s
    refine ⟨a,(eval_iff f a).mpr ?_⟩
    refine ⟨fun r => ⟨((rowEquiv f s).symm r).val,(rowEquiv f s).apply_symm_apply r,ha _ ((rowEquiv f s).symm r).property⟩⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseTransversals
