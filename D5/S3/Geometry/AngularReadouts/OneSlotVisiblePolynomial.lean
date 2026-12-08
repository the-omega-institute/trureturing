/- GID: D5/S3/Geometry/AngularReadouts/OneSlotVisiblePolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/OneSlotVisiblePolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prescribing one visible slot at every frame leaves exactly the product of the frame weights or zero according to feasibility of that prescribed word. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotOrbit
import D5.S3.Geometry.AngularReadouts.SlotCompletionProjection

namespace D5.S3.Geometry.AngularReadouts.OneSlotVisiblePolynomial
open IntervalTape IntervalSlotReader SlotCompletion FreeSlotPolynomial FreeSlotPrefixSum
open SlotWeightFilter UnrestrictedSlotWindows MvPolynomial
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

def word (s : Fin n → Name) := List.ofFn (fun i => readName (s i))

def labels (s : Fin n → Name) (w : Fin n → R) (p : Fin n × Name) :=
  if p.2=s p.1 then w p.1 else 0

/-- The allowed name can even depend on the frame; multiple hidden completions count once. -/
theorem value (s : Fin n → Name) (w : Fin n → R) (ws : List Window) :
    aeval (labels s w) (unrestricted n ws) =
      if (completions (word s) ws).Nonempty then ∏ i, w i else 0 := by
  classical
  let total := ∏ i, w i
  let v (i : Fin n) (t : Slot) := X (R:=ℚ) (i,name t)
  have per (ss : List Slot) (hs : ss ∈ histories n ws) :
      aeval (labels s w) (term (List.ofFn v) ss) = if ss=word s then total else 0 := by
    obtain ⟨len,gs,hg⟩ := (mem_histories _ _ _).mp hs
    have view := ((mem_completions _ _ _).mp hg).1
    have ng : gs.length=n := by simpa [← view] using len
    let g (i : Fin n) := gs.get (i.cast ng.symm)
    have repr : List.ofFn g=gs := by
      cases ng; exact List.ofFn_get gs
    let t := fun i => slot (g i)
    have eq : List.ofFn t=ss := by
      calc
        _ = (List.ofFn g).map slot := (List.map_ofFn ..).symm
        _ = ss := by rw [repr,view]
    have chosen : List.ofFn t=word s ↔ ∀ i, name (t i)=s i := by
      rw [word,List.ofFn_inj,_root_.funext_iff]
      have inv : ∀ z : Name, name (readName z)=z := by decide
      apply forall_congr'
      intro i
      exact ⟨fun h => (congrArg name h).trans (inv _),
        fun h => (native (g i)).symm.trans (congrArg readName h)⟩
    rw [← eq,term_fn,map_prod]
    simp only [chosen]
    simp only [v,aeval_X,labels]
    split_ifs with all
    · simp [all,total]
    · obtain ⟨i,h⟩ := not_forall.mp all
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right h)
  rw [unrestricted,map_sum]
  change (∑ ss ∈ histories n ws, aeval (labels s w) (term (List.ofFn v) ss))=_
  rw [Finset.sum_congr rfl per,Finset.sum_ite_eq']
  simp [mem_histories,word,total]; split <;> simp_all

noncomputable def polynomial (s : Fin n → Name) (ws : List Window) : MvPolynomial (Fin n) ℚ :=
  aeval (labels s X) (unrestricted n ws)

/-- Existence can still encode three-colorability, even though the output is a single term. -/
theorem graph {v : ℕ} (es : List (IntervalGraphCompiler.Edge v)) :
    polynomial (n:=IntervalGraphCompiler.length es) (fun _ => TwoSlotOrbit.third)
        ((IntervalGraphCompiler.compile es).map shift) ≠ 0 ↔
      ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es := by
  have record : word (n:=IntervalGraphCompiler.length es) (fun _ => TwoSlotOrbit.third)=
      List.replicate (IntervalGraphCompiler.length es) (2,5) := by simp [word,TwoSlotOrbit.third,readName]
  rw [polynomial,value,record,← SlotCompletionProjection.graph]
  split_ifs with h <;> simp [h,Finset.prod_ne_zero_iff]

abbrev Entry := ℚ ⊕ (Fin 2 × Fin 2)
def entry (A : Matrix (Fin 2) (Fin 2) ℚ) : Entry → ℚ := Sum.elim id (fun p => A p.1 p.2)

/-- No ordinary rational projection of any one-slot visible polynomial computes even the 2-by-2 permanent. -/
theorem no_permanent (s : Fin n → Name) (ws : List Window) :
    ¬∃ σ : Fin n → Entry, ∀ A : Matrix (Fin 2) (Fin 2) ℚ,
      aeval (fun i => entry A (σ i)) (polynomial s ws)=A.permanent := by
  rintro ⟨σ,proj⟩
  have specialize (A : Matrix (Fin 2) (Fin 2) ℚ) :
      (if (completions (word s) ws).Nonempty then ∏ i, entry A (σ i) else 0)=A.permanent := by
    have h := proj A
    rw [polynomial,value] at h
    split_ifs at h ⊢ <;> simpa using h
  have feasible : (completions (word s) ws).Nonempty := by
    by_contra bad
    simpa [bad] using specialize 1
  have allProd (A : Matrix (Fin 2) (Fin 2) ℚ) : (∏ i, entry A (σ i))=A.permanent := by
    simpa [feasible] using specialize A
  have avoid (i j : Fin 2) : ∃ A : Matrix (Fin 2) (Fin 2) ℚ, A i j=0 ∧ A.permanent=1 := by
    by_cases eq : i=j
    · subst j
      let swap := Equiv.swap (0 : Fin 2) 1
      refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ).submatrix swap id,?_,?_⟩
      · fin_cases i <;> decide
      · rw [Matrix.permanent_permute_cols,Matrix.permanent_one]
    · exact ⟨1,Matrix.one_apply_ne eq,Matrix.permanent_one⟩
  have fixed (i : Fin n) : entry 0 (σ i)=entry 1 (σ i) := by
    cases h : σ i with
    | inl q => rfl
    | inr p =>
      obtain ⟨A,zero,unit⟩ := avoid p.1 p.2
      have gone : (∏ j, entry A (σ j))=0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [h,entry] using zero)
      rw [allProd,unit] at gone
      exact False.elim (one_ne_zero gone)
  have eq := Finset.prod_congr (s₁:=Finset.univ) rfl (fun i _ => fixed i)
  apply (zero_ne_one : (0:ℚ)≠1)
  simpa only [allProd,Matrix.permanent_zero,Matrix.permanent_one] using eq

end D5.S3.Geometry.AngularReadouts.OneSlotVisiblePolynomial
