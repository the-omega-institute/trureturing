/- GID: D5/S3/Geometry/AngularReadouts/ColorFacePropagation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorFacePropagation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On finite lists of ternary color conflicts, singleton propagation deletes only coordinates already forced to zero in every compatible face assignment. Its bounded iteration reaches a closed superset of the input exclusions. -/
import D5.S3.Geometry.AngularReadouts.ColorFaceFifths

namespace D5.S3.Geometry.AngularReadouts.ColorFacePropagation
open ColorFaceFifths
set_option autoImplicit false
abbrev Position (n : ℕ) := Fin n × Color
abbrev Conflicts (n : ℕ) := Finset (Position n × Position n)
abbrev Bans (n : ℕ) := Finset (Position n)
variable {n : ℕ}
def atFace (f : Fin n → Face) (p : Position n) := grade (f p.1) p.2
def respects (B : Bans n) (f : Fin n → Face) := ∀ p ∈ B, atFace f p=.absent
def legal (E : Conflicts n) (f : Fin n → Face) := ∀ e ∈ E, admissible (atFace f e.1) (atFace f e.2)
def forced (B : Bans n) (p : Position n) : Bool :=
  decide ((p.1,p.2+1)∈B ∧ (p.1,p.2+2)∈B)

def consequences (B : Bans n) (e : Position n × Position n) : Bans n :=
  (if forced B e.1 then {e.2} else ∅) ∪ (if forced B e.2 then {e.1} else ∅)
def step (E : Conflicts n) (B : Bans n) := B ∪ E.biUnion (consequences B)
def rounds (E : Conflicts n) : ℕ → Bans n → Bans n
  | 0,B => B
  | t+1,B => if step E B=B then B else rounds E t (step E B)
def close (E : Conflicts n) (B : Bans n) := rounds E (3*n) B

theorem step_contains (E : Conflicts n) (B : Bans n) : B⊆step E B := Finset.subset_union_left
theorem contains (E : Conflicts n) (B : Bans n) : B⊆close E B := by
  have all (t : ℕ) : ∀ D : Bans n, D⊆rounds E t D := by
    induction t with
    | zero => exact fun _ => Finset.Subset.refl _
    | succ t ih =>
      intro D; unfold rounds; split
      · exact Finset.Subset.refl _
      · exact (step_contains E D).trans (ih _)
  exact all _ _

private theorem growth (E : Conflicts n) (B : Bans n) (h : step E B≠B) : B.card<(step E B).card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step_contains E B,Ne.symm h⟩)

theorem stable (E : Conflicts n) (B : Bans n) : step E (close E B)=close E B := by
  have cap (D : Bans n) : D.card≤3*n := by simpa [Position,Nat.mul_comm] using D.card_le_univ
  have all (t : ℕ) : ∀ D : Bans n, 3*n≤t+D.card → step E (rounds E t D)=rounds E t D := by
    induction t with
    | zero =>
      intro D ht
      change step E D=D
      by_contra h
      have big := growth E D h
      have bound := cap (step E D)
      omega
    | succ t ih =>
      intro D ht; simp only [rounds]; split
      next h => exact h
      next h =>
        apply ih; have big := growth E D h; omega
  exact all _ _ (by omega)

private theorem unit_of_two (f : Face) (k : Color) (h1 : grade f (k+1)=.absent)
    (h2 : grade f (k+2)=.absent) : grade f k=.unit := by
  revert h1 h2 k; cases f with
  | full => decide +kernel
  | point i => revert i; decide +kernel
  | side i b => revert i b; decide +kernel

theorem forced_unit {B : Bans n} {f : Fin n → Face} (ok : respects B f) {p : Position n}
    (h : forced B p=true) : atFace f p=.unit := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact unit_of_two _ _ (ok _ a) (ok _ b)

theorem consequence_iff (B : Bans n) (e : Position n × Position n) (p : Position n) :
    p∈consequences B e ↔ (forced B e.1=true ∧ p=e.2) ∨ (forced B e.2=true ∧ p=e.1) := by
  cases h : forced B e.1 <;> cases g : forced B e.2 <;> simp [consequences,h,g]

theorem sound {E : Conflicts n} {B : Bans n} {f : Fin n → Face} (edges : legal E f)
    (initial : respects B f) : respects (close E B) f := by
  have single {D : Bans n} (ok : respects D f) : respects (step E D) f := by
    intro p hp
    rcases Finset.mem_union.mp hp with old|added
    · exact ok p old
    obtain ⟨e,he,hit⟩ := Finset.mem_biUnion.mp added
    rcases (consequence_iff D e p).mp hit with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact (edges e he).1 (forced_unit ok h)
    · exact (edges e he).2.1 (forced_unit ok h)
  have all (t : ℕ) : ∀ D : Bans n, respects D f → respects (rounds E t D) f := by
    induction t with
    | zero => exact fun _ ok => ok
    | succ t ih => intro D ok; unfold rounds; split <;> first | exact ok | exact ih _ (single ok)
  exact all _ _ initial

theorem closed_edge {E : Conflicts n} {D : Bans n} (closed : step E D=D) {e : Position n × Position n}
    (he : e∈E) : (forced D e.1=true → e.2∈D) ∧ (forced D e.2=true → e.1∈D) := by
  have put {p} (h : p∈consequences D e) : p∈D := by
    rw [←closed]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,h⟩)
  exact ⟨fun h => put ((consequence_iff _ _ _).mpr (Or.inl ⟨h,rfl⟩)),
    fun h => put ((consequence_iff _ _ _).mpr (Or.inr ⟨h,rfl⟩))⟩

end D5.S3.Geometry.AngularReadouts.ColorFacePropagation
