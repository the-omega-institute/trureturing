/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotReturnWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotReturnWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The directed two-slot return tape preserves an arbitrary pair of weights per signed ternary step, with unit weights at all companion positions. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotReturnTape

namespace D5.S3.Geometry.AngularReadouts.TwoSlotReturnWeights
open IntervalTape FreeSlotPolynomial FreeSlotPrefixSum TwoSlotGuardedPaths
open TwoSlotDifferenceClasses TwoSlotReturnBlock TwoSlotReturnTape DiagonalSlotWiring MvPolynomial
set_option autoImplicit false
variable {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

def spread (w : Fin m × Bool → R) (p : Fin (12*m) × Bool) :=
  if p.1.val%12=0 then w (⟨p.1.val/12,by omega⟩,p.2) else 1

def substitution (a b : Name) (r : Fin 3) (w : Fin m × Bool → R) :=
  TwoSlotOrbit.labels a b (mark a b r (spread w))

omit [Algebra ℚ R] in
private theorem product (a b : Name) (r : Fin 3) (h : kind a b=directed r)
    (w : Fin m × Bool → R) (p : Path m) (sg : signed p) :
    (∏ j : Fin (12*m), factor a b (mark a b r (spread w)) j ((expand r p) j.succ-(expand r p) j.castSucc)) =
      ∏ i, w (i,bit p i) := by
  let E : Fin m × Fin 12 ≃ Fin (12*m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm ..))
  have atIx (i : Fin m) (k : Fin 12) : E (i,k)=index i k := Fin.ext (by simp [E,index,finProdFinEquiv,Nat.add_comm])
  let val := fun (j : Fin (12*m)) => factor a b (mark a b r (spread w)) j ((expand r p) j.succ-(expand r p) j.castSucc)
  have atStep (i : Fin m) (k : Fin 12) : val (index i k)=if k=0 then w (i,bit p i) else 1 := by
    change factor _ _ _ _ (expand r p (point i k.succ)-expand r p (point i k.castSucc))=_
    simp only [segment r p sg,straight_diff,weighted_step r a b h]
    simp [spread,index,Nat.mul_add_div,Nat.mod_eq_of_lt k.isLt,Nat.div_eq_of_lt k.isLt]
  change ∏ j, val j=_
  rw [← E.prod_comp val,Fintype.prod_prod_type]
  simp only [atIx,atStep,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

theorem signed_sum (a b : Name) (r : Fin 3) (h : kind a b=directed r)
    (w : Fin m × Bool → R) (ws : List Window) :
    aeval (substitution a b r w) (unrestricted (3*(12*m)) (SlotVisibleFrame.compile (12*m) (windows m ws))) =
      ∑ p : Path m, if allowed p ws ∧ signed p then ∏ i, w (i,bit p i) else 0 := by
  classical
  rw [substitution,paths]
  let src := (Finset.univ : Finset (Path m)).filter (fun p => allowed p ws ∧ signed p)
  let W := mark a b r (spread w)
  let val (q : Path (12*m)) := if allowed q (windows m ws) then ∏ j, factor a b W j (q j.succ-q j.castSucc) else 0
  have off (q : Path (12*m)) (_ : q ∈ Finset.univ) (out : q ∉ src.image (expand r)) : val q=0 := by
    unfold val
    split
    · rename_i ok
      by_cases all : admissible a b q
      · obtain ⟨g,sg,eq⟩ := restrict_valid a b r h q ws ok all
        exact False.elim (out (Finset.mem_image.mpr ⟨restrict q,by simpa [src] using And.intro g sg,eq⟩))
      · obtain ⟨j,bad⟩ := not_forall.mp all
        exact Finset.prod_eq_zero (Finset.mem_univ j) (absent _ _ _ _ _ bad)
    · rfl
  have inj : Function.Injective (expand (m:=m) r) := Function.LeftInverse.injective (inverse r)
  change ∑ q, val q=_
  rw [← Finset.sum_subset (Finset.subset_univ _) off,Finset.sum_image inj.injOn]
  conv_rhs => rw [← Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p mem
  have g : allowed p ws ∧ signed p := (Finset.mem_filter.mp mem).2
  exact (ite_eq_left (expand_valid a b r h p ws g.1 g.2).1).trans (product a b r h w p g.2)

omit [Algebra ℚ R] in
theorem ordinary (a b : Name) (r : Fin 3) (w : Fin m × Bool → R)
    (h : a≠b) (p : Fin (3*(12*m)) × Name) :
    substitution a b r w p=0 ∨ substitution a b r w p=1 ∨ ∃ i, substitution a b r w p=w i := by
  obtain ⟨j,s⟩ := p
  have value (z : Bool) : mark a b r (spread w) (j,z)=1 ∨ ∃ i, mark a b r (spread w) (j,z)=w i := by
    unfold mark spread
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩
  by_cases x : s=a
  · subst s; simpa [substitution,TwoSlotOrbit.labels,h] using Or.inr (a:=mark a b r (spread w) (j,false)=0) (value false)
  · by_cases y : s=b
    · subst s; simpa [substitution,TwoSlotOrbit.labels,x] using Or.inr (a:=mark a b r (spread w) (j,true)=0) (value true)
    · exact Or.inl (by simp [substitution,TwoSlotOrbit.labels,x,y])

end D5.S3.Geometry.AngularReadouts.TwoSlotReturnWeights
