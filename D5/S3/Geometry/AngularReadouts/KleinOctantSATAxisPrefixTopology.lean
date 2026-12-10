/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisPrefixTopology
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisPrefixTopology
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every vertex is covered and every triangle is reachable by shared vertices in the nine-triangle construction for the permutation prefix formula, including at order zero. Counting incident corners gives a quadratic sector cover of the same complex. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisNineTriangleClause
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPermanentRank

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPrefixTopology

open Equiv Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
  KleinOctantSATAxisSurfaceSupport KleinOctantSATAxisLinkExcess KleinOctantSATAxisNineTriangleClause
  ExactOneRookBlocks ExactOnePermutationFormula
set_option autoImplicit false
variable {V F : Type} {v m n : ℕ}

private abbrev Fiber (f : Faces V F) (x : V) := {p : F × Axis // f p.1 p.2=x}

open scoped Classical in
noncomputable def excess [Fintype F] (f : Faces V F) (x : V) := Fintype.card (Fiber f x)-1

private noncomputable def number [Fintype F] (f : Faces V F) (cover : ∀ x, ∃ s i, f s i=x)
    (x : V) : Fiber f x ≃ Fin (excess f x + 1) := by
  classical
  apply Fintype.equivFinOfCardEq
  obtain ⟨s,i,h⟩ := cover x
  have pos := Fintype.card_pos_iff.mpr (show Nonempty (Fiber f x) from ⟨⟨(s,i),h⟩⟩)
  unfold excess
  omega

noncomputable def sectors [Fintype F] (f : Faces V F) (cover : ∀ x, ∃ s i, f s i=x) : Sectors f (excess f) where
  rep x i := ((number f cover x).symm i).val.1
  incident x i := ⟨_,((number f cover x).symm i).property⟩
  covers x s hs := by
    obtain ⟨j,h⟩ := hs
    refine ⟨number f cover x ⟨(s,j),h⟩,?_⟩
    rw [symm_apply_apply]

theorem corner_count [Fintype V] [Fintype F] (f : Faces V F) (cover : ∀ x, ∃ s i, f s i=x) :
    (∑ x, excess f x) + Fintype.card V = 3*Fintype.card F := by
  classical
  have all := Fintype.card_congr (Equiv.sigmaFiberEquiv (fun p : F × Axis => f p.1 p.2))
  rw [Fintype.card_sigma,Fintype.card_prod] at all
  have localCount (x : V) : Fintype.card (Fiber f x)=excess f x+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (number f cover x)
  change (∑ x, Fintype.card (Fiber f x))=_ at all
  simpa [localCount,Finset.sum_add_distrib,Axis,Nat.mul_comm] using all

abbrev complex (f : Formula v m) := triangle (ends f)
private def wire (c : Fin m) (i : Axis) : Wire m := (c,⟨(none,i),by simp⟩)
private def anchor (n : ℕ) : Clause n := .inl 0
def seed (n : ℕ) : Wire (clauses n) := wire (clauseIndex n (anchor n)) 0

private theorem joined (f : Faces V F) {s t : F} {i j : Axis} (same : f s i = f t j) : Meet f s t :=
  ⟨_,⟨i,rfl⟩,⟨j,same.symm⟩⟩

private theorem within (f : Formula v m) (s t : Wire m) (eq : s.1=t.1) :
    Relation.ReflTransGen (Meet (complex f)) s t := by
  have a : Meet (complex f) s (wire s.1 s.2.val.2) := joined (complex f) (i:=0) (j:=0) rfl
  have b : Meet (complex f) (wire s.1 s.2.val.2) (wire t.1 t.2.val.2) :=
    joined (complex f) (i:=1) (j:=1) (by simp [complex,triangle,ends,wire,eq])
  have c : Meet (complex f) (wire t.1 t.2.val.2) t := joined (complex f) (i:=0) (j:=0) rfl
  exact ((Relation.ReflTransGen.single a).tail b).tail c

private theorem between (f : Formula v m) {s t : Wire m} {i j : Axis} (shared : f s.1 i = f t.1 j) :
    Relation.ReflTransGen (Meet (complex f)) s t := by
  have step : Meet (complex f) (wire s.1 i) (wire t.1 j) :=
    joined (complex f) (i:=0) (j:=0) (by simp [complex,triangle,ends,wire,shared])
  exact ((within f s (wire s.1 i) rfl).tail step).trans (within f (wire t.1 j) t rfl)

private theorem bridge {s t : Clause n} {i j : Axis} (share : gates s i = gates t j) :
    Relation.ReflTransGen (Meet (complex (formula n))) (wire (clauseIndex n s) 0) (wire (clauseIndex n t) 0) := by
  apply between (i:=i) (j:=j)
  simpa only [wire,formula,symm_apply_apply,EmbeddingLike.apply_eq_iff_eq] using congrArg (varIndex n) share

theorem connected (n : ℕ) (t : Wire (clauses n)) :
    Relation.ReflTransGen (Meet (complex (formula n))) (seed n) t := by
  have each (j : Clause n) : Relation.ReflTransGen (Meet (complex (formula n))) (seed n) (wire (clauseIndex n j) 0) := by
    cases j with
    | inl u => fin_cases u; exact .refl
    | inr q =>
      obtain ⟨line,j⟩ := q
      cases j with
      | inl j => exact bridge (s:=anchor n) (t:=.inr (line,.inl j)) (i:=1) (j:=2) rfl
      | inr j =>
        cases j with
        | inl j =>
          exact (bridge (s:=anchor n) (t:=.inr (line,.inl j.castSucc)) (i:=1) (j:=2) rfl).trans
            (bridge (i:=0) (j:=0) rfl)
        | inr b =>
          fin_cases b <;> exact bridge (s:=anchor n) (i:=1) (j:=2) rfl
  obtain ⟨j,hj⟩ := (clauseIndex n).surjective t.1
  exact (each j).trans (within _ _ _ hj)

private theorem used (n : ℕ) (x : Fin (varCount n)) : ∃ c i, formula n c i = x := by
  obtain ⟨y,rfl⟩ := (varIndex n).surjective x
  suffices ∃ c i, gates c i=y by
    obtain ⟨c,i,hi⟩ := this
    exact ⟨clauseIndex n c,i,by simp [formula,hi]⟩
  cases y with
  | inl b =>
    fin_cases b
    · exact ⟨anchor n,1,rfl⟩
    · exact ⟨anchor n,0,rfl⟩
  | inr y =>
    cases y with
    | inl cell =>
      obtain ⟨i,j⟩ := cell
      exact ⟨.inr (.inl i,.inr (.inl j)),1,rfl⟩
    | inr state =>
      obtain ⟨⟨l,j⟩,b⟩ := state
      fin_cases b
      · exact ⟨.inr (l,.inl j),0,rfl⟩
      · exact ⟨.inr (l,.inl j),1,rfl⟩

theorem covered (n : ℕ) : ∀ x, ∃ s i, complex (formula n) s i=x := by
  rintro ((v|⟨c,h⟩)|s)
  · obtain ⟨c,i,eq⟩ := used n v
    exact ⟨wire c i,0,congrArg (fun v => Sum.inl (Sum.inl v)) eq⟩
  · obtain ⟨i,ne⟩ : ∃ i : Axis, h≠some i := (by decide : ∀ h : Test, ∃ i : Axis, h≠some i) h
    exact ⟨(c,⟨(h,i),ne⟩),1,rfl⟩
  · exact ⟨s,2,rfl⟩

theorem quadratic_budget (n : ℕ) :
    (∑ x, excess (complex (formula n)) x) = 51*n^2+80*n+12 := by
  have budget := corner_count (complex (formula n)) (covered n)
  have arcs : Fintype.card Inc = 9 := by decide +kernel
  obtain ⟨vars,clausesEq,_⟩ := ExactOnePermanentProjection.resources n
  simp only [Site,Test,Axis,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,arcs] at budget
  nlinarith


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPrefixTopology
