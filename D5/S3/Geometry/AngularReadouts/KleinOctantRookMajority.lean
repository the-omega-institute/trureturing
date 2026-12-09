/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRookMajority
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRookMajority
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Selecting nonzero unary root weights on the conflict-edge formula leaves a majority-closed support on the original vertices, including after hiding markers. Three cyclic permutation matrices obstruct a cell-faithful cancellation-free restriction. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRookRoots

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRookMajority
open KleinOctantRookRoots DiagonalSlotRooks ExactOneRookBlocks
set_option autoImplicit false
variable {n : ℕ} {I : Type*}

def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)

private theorem inherits₂ (P : Bool → Bool → Prop) {a b c d e f : Bool}
    (p : P a b) (q : P c d) (r : P e f) : P (maj a c e) (maj b d f) := by
  have hit : ∀ u v w : Bool × Bool,
      let m := (maj u.1 v.1 w.1,maj u.2 v.2 w.2)
      m=u ∨ m=v ∨ m=w := by decide +kernel
  rcases hit (a,b) (c,d) (e,f) with h|h|h
  all_goals obtain ⟨h₁,h₂⟩ := Prod.mk.inj h; rwa [h₁,h₂]

/-- Keep may select any support separately on the two values of every
    root, including the auxiliary slack roots. -/
def Permitted (es : Edges n) (keep : Fin (n+len es) → Bool → Prop) (a : Fin n → Bool) :=
  ∃ p : {z // Satisfies (formula es) z}, p.val ∘ orig es=a ∧ ∀ i, keep i (p.val i)

private def binary (es : Edges n) (keep : Fin (n+len es) → Bool → Prop) (j : Fin (len es)) (a b : Bool) :=
  ¬(a=true ∧ b=true) ∧ keep (slack es j) (!(a || b))

theorem permitted_iff (es : Edges n) (keep : Fin (n+len es) → Bool → Prop) (a : Fin n → Bool) :
    Permitted es keep a ↔ (∀ x, keep (orig es x) (a x)) ∧
      ∀ j, binary es keep j (a (endpoints es j).1) (a (endpoints es j).2) := by
  constructor
  · rintro ⟨p,rfl,h⟩
    obtain ⟨z,rfl⟩ := (solutions es).surjective p
    refine ⟨fun i => h (orig es i),fun j => ?_⟩
    change binary es keep j (extend es z.val (orig es _)) (extend es z.val (orig es _))
    simp only [extend,orig,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl]
    exact ⟨z.property _ (member es j),by simpa [solutions,extend,slack] using h (slack es j)⟩
  · rintro ⟨unary,pair⟩
    have ind : independent es a := by
      intro e he
      obtain ⟨j,rfl⟩ := covers es e he
      exact (pair j).1
    refine ⟨solutions es ⟨a,ind⟩,?_,?_⟩
    · funext i; simp [solutions,extend,orig]
    · intro i
      obtain ⟨i|j,rfl⟩ := finSumFinEquiv.surjective i
      · simpa [solutions,extend,orig] using unary i
      · simpa [solutions,extend,slack] using (pair j).2

theorem closed (es : Edges n) (keep : Fin (n+len es) → Bool → Prop) {a b c : Fin n → Bool}
    (ha : Permitted es keep a) (hb : Permitted es keep b) (hc : Permitted es keep c) :
    Permitted es keep (fun i => maj (a i) (b i) (c i)) := by
  rw [permitted_iff] at *
  exact ⟨fun x => inherits₂ (fun t _ => keep (orig es x) t) (b:=false) (d:=false) (f:=false)
    (ha.1 x) (hb.1 x) (hc.1 x),fun j => inherits₂ _ (ha.2 j) (hb.2 j) (hc.2 j)⟩

def Visible (es : Edges n) (keep : Fin (n+len es) → Bool → Prop) (see : I → Fin n) (o : I → Bool) :=
  ∃ a, Permitted es keep a ∧ a ∘ see=o

theorem visible_closed (es : Edges n) (keep : Fin (n+len es) → Bool → Prop) (see : I → Fin n)
    {a b c : I → Bool} (ha : Visible es keep see a) (hb : Visible es keep see b) (hc : Visible es keep see c) :
    Visible es keep see (fun i => maj (a i) (b i) (c i)) := by
  obtain ⟨a',aok,rfl⟩ := ha
  obtain ⟨b',bok,rfl⟩ := hb
  obtain ⟨c',cok,rfl⟩ := hc
  exact ⟨_,closed es keep aok bok cok,rfl⟩

abbrev Board := Fin 3 × Fin 3
def perfect (p : Board → Bool) :=
  (∀ i, ∃! j, p (i,j)=true) ∧ ∀ j, ∃! i, p (i,j)=true
private def cyc (k : Fin 3) (ij : Board) := decide (ij.1=ij.2+k)

theorem no_permutation_support (es : Edges n) (keep : Fin (n+len es) → Bool → Prop) (see : Board → Fin n) :
    ¬∀ p, Visible es keep see p ↔ perfect p := by
  intro exactSupport
  have ok (k : Fin 3) : perfect (cyc k) := by unfold perfect ExistsUnique; revert k; decide +kernel
  have empty := visible_closed es keep see ((exactSupport _).mpr (ok 0))
    ((exactSupport _).mpr (ok 1)) ((exactSupport _).mpr (ok 2))
  have bad := (exactSupport _).mp empty
  exact (by unfold perfect ExistsUnique; decide +kernel :
    ¬perfect (fun i => maj (cyc 0 i) (cyc 1 i) (cyc 2 i))) bad

end D5.S3.Geometry.AngularReadouts.KleinOctantRookMajority
