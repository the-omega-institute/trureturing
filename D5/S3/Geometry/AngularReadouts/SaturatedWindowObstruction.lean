/- GID: D5/S3/Geometry/AngularReadouts/SaturatedWindowObstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SaturatedWindowObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A window-only filter over all fixed-depth gate words preserves a change of first slot with the same residue, preventing a permanent projection even at exact table capacity. -/
import D5.S3.Geometry.AngularReadouts.SaturatedSlotMultiplicity
import D5.S3.Geometry.AngularReadouts.UnrestrictedSlotWindows

namespace D5.S3.Geometry.AngularReadouts.SaturatedWindowObstruction
open SharedSlotPermanentBarrier SlotPaletteProjection SaturatedSlotMultiplicity
open MvPolynomial IntervalSlotReader FreeSlotPolynomial RunCoefficientWitness IntervalTape
open SlotCompletion
set_option autoImplicit false
variable {n t v N : ℕ}

/-- Replacing one occurrence in a matching while leaving the residual
    histogram fixed can only reproduce a matching at the very same cell. -/
theorem same_cell (u v' : Cell n) (tail : Cell n →₀ ℕ) (π σ : Equiv.Perm (Fin n))
    (p : Finsupp.single u 1+tail=matching π) (q : Finsupp.single v' 1+tail=matching σ) : u=v' := by
  classical
  have col (a : Equiv.Perm (Fin n)) (j : Fin n) : (∑ i, matching a (i,j))=1 := by simp [entry]
  have row (a : Equiv.Perm (Fin n)) (i : Fin n) : (∑ j, matching a (i,j))=1 := by
    rw [← a.symm.sum_comp]
    simp [entry]
  obtain ⟨i,j⟩ := u
  obtain ⟨l,k⟩ := v'
  have x := congrArg (fun z : Cell n →₀ ℕ => ∑ b, z (i,b)) p
  have y := congrArg (fun z : Cell n →₀ ℕ => ∑ b, z (i,b)) q
  have x' := congrArg (fun z : Cell n →₀ ℕ => ∑ a, z (a,j)) p
  have y' := congrArg (fun z : Cell n →₀ ℕ => ∑ a, z (a,j)) q
  rw [row] at x y
  rw [col] at x' y'
  simp only [Finsupp.add_apply,Finset.sum_add_distrib,Finsupp.single_apply,Prod.mk.injEq] at x y x' y'
  apply Prod.ext
  · by_contra ne
    change i≠l at ne
    simp [Ne.symm ne] at x y
    simp [x] at y
  · by_contra ne
    change j≠k at ne
    simp [Ne.symm ne] at x' y'
    simp [x'] at y'

abbrev WordIndex (N : ℕ) := Gate × (Fin N → Gate)

open scoped Classical in
noncomputable def records (N : ℕ) (ws : List Window) : Finset (WordIndex N) :=
  Finset.univ.filter (fun a => tests (a.1::List.ofFn a.2) ws)

def schedule (first : Fin t) (tail : Fin N → Fin t) (a : WordIndex N) : Scheduled t :=
  (first,a.1,1)::List.ofFn (fun j => (tail j,a.2 j,1))

/-- Every gate is available at the first frame; windows only see its residue.
    The table used at each frame is fixed by the schedule. -/
theorem impossible (rows : Fin t → Slot → Entry v) (e : Fin v → Cell n →₀ ℕ) (q : Fin v → ℚ)
    (ws : List Window) (first : Fin t) (tail : Fin N → Fin t) (large : 4≤n) (sat : 36*t=n*n) :
    aeval (fun j => monomial (e j) (q j))
      (RayWitnessDegree.witnessSum (records N ws) (fun i => asRows (input rows (schedule first tail i))))≠Statement.perm ℚ n := by
  classical
  intro eq
  obtain ⟨f,normal,all⟩ := saturated rows e q (records N ws) (schedule first tail) large sat eq
  have one := normal (Equiv.refl _)
  have nonempty : (records N ws).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at one
    simp [count] at one
  obtain ⟨⟨g,gs⟩,hg⟩ := nonempty
  obtain ⟨alt,valid,_⟩ := UnrestrictedSlotWindows.six_representatives (modNine g) (slot g)
  have fresh := valid 0
  have keep : (alt 0,gs)∈records N ws := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    exact (UnrestrictedSlotWindows.same_tests (gs := g::List.ofFn gs) (hs := alt 0::List.ofFn gs)
      (by simp [fresh.1]) ws).mp (Finset.mem_filter.mp hg).2
  obtain ⟨π,p⟩ := all _ hg
  obtain ⟨σ,q'⟩ := all _ keep
  simp only [schedule,hist,one_smul] at p q'
  have same := f.injective (same_cell _ _ _ π σ p q')
  have namesEq := congrArg (fun z : Fin t × Name => readName z.2) same
  exact fresh.2 (by simpa only [native] using namesEq.symm)

end D5.S3.Geometry.AngularReadouts.SaturatedWindowObstruction
