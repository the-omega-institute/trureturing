/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantThirdsMatching
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantThirdsMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A set of occurrence links accepts every simultaneous choice of one internal row and winner per link precisely when those occurrences form a matching of the clause-variable incidence graph. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantThirdsMatching
open ExactOneRookBlocks KleinOctantOccurrenceCopy KleinOctantThirdsWitnesses KleinOctantThirdsSupport
open KleinOctantThirdsLink (copier rows vertexRow)
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (P : Set (Occ m))

abbrev inside (o : Occ m) (e : Fin 83) : Fin (m+(m*3)*83) := index (.inr (o,e))
def source (o : P) := F o.val.1 o.val.2
def clause (o : P) := o.val.1
def Universal := ∀ (row : P → Fin 83) (choice : P → Fin 3), ∃ z, good (expanded F) z ∧
  ∀ p : P, fixed (expanded F) z (inside p.val (row p)) (choice p)

theorem of_matching (hr : Function.Injective (source F P)) (hc : Function.Injective (clause P)) :
    Universal F P := by
  classical
  intro row choice
  choose u b localTab valid start tip pins using fun p : P => winner (row p) (choice p)
  have slot : ∀ (j : Fin 3) (e : Bool), ∃ t : Fin 3, decide (j=t)=e := by decide +kernel
  choose h hh using fun p : P => slot p.val.2 (b p)
  let roots := Function.extend (source F P) u (fun _ => false)
  let hits := Function.extend (clause P) h (fun _ => 0)
  have rootAt (p : P) : roots (F p.val.1 p.val.2)=u p := hr.extend_apply _ _ _
  have hitAt (p : P) : hits p.val.1=h p := hc.extend_apply _ _ _
  choose fill ext using fun o : Occ m => pair (roots (F o.1 o.2)) (decide (o.2=hits o.1))
  let tab (o : Occ m) := if sel : o∈P then localTab ⟨o,sel⟩ else fill o
  have ok (o : Occ m) : good rows (tab o) := by by_cases sel : o∈P <;> simp [tab,sel,valid,(ext _).1]
  have rootEq (o : Occ m) : tab o 0=mark (roots (F o.1 o.2)) := by
    by_cases sel : o∈P
    · simpa only [tab,dite_eq_left sel,rootAt ⟨o,sel⟩] using start ⟨o,sel⟩
    · simpa [tab,sel] using (ext o).2.1
  have tipEq (o : Occ m) : tab o 21=mark (decide (o.2=hits o.1)) := by
    by_cases sel : o∈P
    · simpa only [tab,dite_eq_left sel,hitAt ⟨o,sel⟩,hh ⟨o,sel⟩] using tip ⟨o,sel⟩
    · simpa [tab,sel] using (ext o).2.2
  refine ⟨_,(KleinOctantThirdsSupport.assemble F roots hits tab rootEq tipEq ok).1,?_⟩
  intro p t
  simp only [inside,expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr,
    at_port F (mark ∘ roots) tab rootEq,tab,dite_eq_left p.property]
  exact pins p t

private theorem rootAtPin {z} (o : Occ m) (k : Fin 3)
    (pin : fixed (expanded F) z (inside o (vertexRow 0)) k) :
    z (index (.inl (F o.1 o.2)))=mark (decide ((0 : Fin 3)=k)) := by
  have e := pin 0
  simp only [inside,expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr] at e
  exact e

private theorem differentTips {z : Fin (v+(m*3)*106) → Entry} (ok : good (expanded F) z) (c : Fin m)
    (s t : Fin 3) (neq : s≠t) (p : z (port F (c,s) (21 : Fin 107))=mark true)
    (q : z (port F (c,t) (21 : Fin 107))=mark true) : False := by
  let a (i : Fin 3) := (z (port F (c,i) (21 : Fin 107))).1
  have eq : a 0+a 1+a 2=3 := by
    have e := congrArg Prod.fst (ok.2 (index (.inl c)))
    simp only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inl] at e
    exact e
  have pos (i : Fin 3) : 0≤a i := (ok.1 _).1
  have ps : a s=3 := congrArg Prod.fst p
  have pt : a t=3 := congrArg Prod.fst q
  have nonneg := And.intro (pos 0) (And.intro (pos 1) (pos 2))
  fin_cases s <;> fin_cases t <;> dsimp at ps pt <;> first | exact (neq rfl).elim | omega

theorem matching_iff : Universal F P ↔ Function.Injective (source F P) ∧ Function.Injective (clause P) := by
  classical
  refine ⟨fun univ => ⟨?_,?_⟩,fun h => of_matching F P h.1 h.2⟩
  · intro p q eq
    by_contra neq
    obtain ⟨z,_,pins⟩ := univ (fun _ => vertexRow 0) (fun i => if i=p then 0 else 1)
    have a := rootAtPin F p.val _ (pins p)
    have b := rootAtPin F q.val _ (pins q)
    change F p.val.1 p.val.2=F q.val.1 q.val.2 at eq
    rw [eq] at a
    have ne : q≠p := fun h => neq h.symm
    simp [ne] at a b
    rw [b] at a
    exact (by decide : mark false ≠ mark true) a
  · rintro ⟨⟨c,s⟩,hs⟩ ⟨⟨d,t⟩,ht⟩ eq
    change c=d at eq
    subst d
    by_contra neq
    have ne : s≠t := by rintro rfl; exact neq rfl
    obtain ⟨z,ok,pins⟩ := univ (fun _ => vertexRow 7) (fun _ => 0)
    have extract (o : P) : z (port F o.val (21 : Fin 107))=mark true := by
      have h := pins o 0
      simp only [inside,expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr] at h
      exact h
    exact differentTips F ok c s t ne (extract ⟨(c,s),hs⟩) (extract ⟨(c,t),ht⟩)

end D5.S3.Geometry.AngularReadouts.KleinOctantThirdsMatching
