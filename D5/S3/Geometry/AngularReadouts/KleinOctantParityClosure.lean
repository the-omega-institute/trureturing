/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantParityClosure
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantParityClosure
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Testing each singleton winner against the full binary parity relaxation gives a monotone closure of variables forced false. Its least fixed point is reached in at most the number of variables and preserves every compatible assignment. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantParityBranches

namespace D5.S3.Geometry.AngularReadouts.KleinOctantParityClosure
open ExactOneRookBlocks KleinOctantParityBranches KleinOctantPartialReadings
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (U : Fin v → Bool → Prop)

def odd (g : Fin 3 → Bool) := (g 0 ^^ g 1 ^^ g 2)=true
def Relax (D : Finset (Fin v)) (a : Fin v → Bool) :=
  (∀ c, odd (a ∘ F c)) ∧ (∀ x, U x (a x)) ∧ ∀ x ∈ D, a x=false
def Supports (D : Finset (Fin v)) (c : Fin m) (j : Fin 3) :=
  ∃ a, Relax F U D a ∧ ∀ s, a (F c s)=decide (s=j)

noncomputable def step (D : Finset (Fin v)) := open scoped Classical in
  D ∪ Finset.univ.filter (fun x => ∃ c j, F c j=x ∧ ¬Supports F U D c j)

theorem mem_step (D : Finset (Fin v)) (x : Fin v) :
    x ∈ step F U D ↔ x∈D ∨ ∃ c j, F c j=x ∧ ¬Supports F U D c j := by
  classical
  simp [step]

theorem grows (D : Finset (Fin v)) : D ⊆ step F U D := fun x hx => (mem_step F U D x).mpr (.inl hx)

theorem monotone : Monotone (step F U) := by
  intro A B sub x hx
  rcases (mem_step ..).mp hx with old|⟨c,j,rfl,no⟩
  · exact grows F U B (sub old)
  · apply (mem_step ..).mpr
    exact .inr ⟨c,j,rfl,fun ⟨a,⟨parity,dom,zeros⟩,win⟩ =>
      no ⟨a,⟨parity,dom,fun y hy => zeros y (sub hy)⟩,win⟩⟩

private theorem singleton (g : Fin 3 → Bool) (valid : ∃! t, g t=true) :
    odd g ∧ ∀ j, g j=true → ∀ s, g s=decide (s=j) := by
  revert valid; revert g; unfold odd ExistsUnique; decide +kernel

theorem preserves {a : Fin v → Bool} (ha : Satisfies F a) (ok : ∀ x, U x (a x))
    {D : Finset (Fin v)} (zeros : ∀ x∈D, a x=false) :
    ∀ x∈step F U D, a x=false := by
  intro x hx
  rcases (mem_step ..).mp hx with old|⟨c,j,rfl,no⟩
  · exact zeros x old
  · cases h : a (F c j) with
    | false => rfl
    | true =>
      exact False.elim (no ⟨a,⟨fun k => (singleton _ (ha k)).1,ok,zeros⟩,(singleton _ (ha c)).2 j h⟩)

noncomputable def rounds : ℕ → Finset (Fin v)
  | 0 => ∅
  | n+1 => step F U (rounds n)
noncomputable def closed := rounds F U v

theorem least {D : Finset (Fin v)} (fix : step F U D=D) (n : ℕ) : rounds F U n ⊆ D := by
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih => exact (monotone F U ih).trans (le_of_eq fix)

theorem stable : step F U (closed F U)=closed F U := by
  suffices cardBound : ∀ n, rounds F U (n+1)≠rounds F U n → n < (rounds F U (n+1)).card by
    by_contra h
    have lt := cardBound v h
    have cap := Finset.card_le_univ (rounds F U (v+1))
    simp at cap
    omega
  intro n
  induction n with
  | zero =>
    intro h
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  | succ n ih =>
    intro h
    have prev : rounds F U (n+1)≠rounds F U n := fun eq => h (congrArg (step F U) eq)
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows F U _,Ne.symm h⟩)
    exact lt_of_le_of_lt (ih prev) lt

theorem forced {a : Fin v → Bool} (ha : Satisfies F a) (ok : ∀ x, U x (a x))
    (n : ℕ) : ∀ x∈rounds F U n, a x=false := by
  induction n with
  | zero => simp [rounds]
  | succ n ih => exact preserves F U ha ok ih

noncomputable def choosePlan : Plan m := open scoped Classical in
  fun c => (List.finRange 3).find? (fun j => decide (F c j ∈ closed F U))

theorem remaining (c : Fin m) : choosePlan F U c=none ↔ ∀ j, F c j ∉ closed F U := by
  classical
  simp [choosePlan,List.find?_eq_none,List.mem_finRange]

theorem all_supported {c : Fin m} (h : choosePlan F U c=none) (j : Fin 3) :
    Supports F U (closed F U) c j := by
  by_contra no
  have mem := (mem_step F U (closed F U) (F c j)).mpr (.inr ⟨c,j,rfl,no⟩)
  rw [stable] at mem
  exact (remaining F U c).mp h j mem

theorem chart_excluded (T : Trace F) : Excluded F T (choosePlan F (unary F T)) := by
  classical
  intro a ha _ mask c j pick
  have mem := of_decide_eq_true (List.find?_some (p := fun i => decide (F c i∈closed F (unary F T))) pick)
  exact forced F _ ha mask v _ mem

theorem locally_open (T : Trace F) {c : Fin m} (h : choosePlan F (unary F T) c=none) :
    plan F T c=none := by
  apply (plan_open ..).mpr
  intro j
  obtain ⟨a,⟨_,dom,_⟩,win⟩ := all_supported F _ h j
  exact (dom (F c j)).2 c j rfl (by simpa using win j)

end D5.S3.Geometry.AngularReadouts.KleinOctantParityClosure
