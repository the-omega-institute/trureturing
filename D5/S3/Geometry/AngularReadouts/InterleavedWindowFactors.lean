/- GID: D5/S3/Geometry/AngularReadouts/InterleavedWindowFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/InterleavedWindowFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational compatibility rank bounds separated products for interleaved windows and is attained on sixteen frames. -/
import D5.S3.Geometry.AngularReadouts.InterleavedWindowStates
import D5.S3.Geometry.AngularReadouts.SlotCutFactors

namespace D5.S3.Geometry.AngularReadouts.InterleavedWindowFactors
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility LaminarSlotWindows
open NestedWindowStates NestedWindowRank MvPolynomial
open InterleavedWindowStates (Interleaved compatible overlap)
set_option autoImplicit false

def boundary (a b : Fin 3) : Matrix Pair Pair ℚ :=
  Matrix.of fun l r => if compatible (residue a) (residue b) l r then 1 else 0

private theorem columns {I J : Type} [Fintype I] [Fintype J] (m : Matrix I J ℚ) :
    ∃ (l : I → Fin m.rank → ℚ) (r : Fin m.rank → J → ℚ),
      ∀ i j, m i j=∑ k, l i k*r k j := by
  classical
  rw [m.rank_eq_finrank_span_cols]
  let S := Submodule.span ℚ (Set.range m.col)
  let basis := Module.finBasis ℚ S
  let column (j : J) : S := ⟨m.col j,Submodule.subset_span ⟨j,rfl⟩⟩
  refine ⟨fun i k => (basis k).val i,fun k j => basis.repr (column j) k,?_⟩
  intro i j
  have eq := congrArg (fun v : S => v.val i) (basis.sum_repr (column j))
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at eq
  trans (∑ k, basis.repr (column j) k * (basis k).val i)
  · exact eq.symm
  · apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]

abbrev Half := SlotCutFactors.Half
abbrev Separated := SlotCutFactors.Separated

theorem upper (c n : ℕ) (u v : Window) (h : Interleaved u v c) :
    Separated c n (boundary u.color v.color).rank [u,v] := by
  obtain ⟨la,rb,fac⟩ := columns (boundary u.color v.color)
  let ok (s : Fin (c+n) → Name) := InterleavedWindowStates.accepts u v
    (fun i => s (Fin.castAdd n i)) (fun i => s (Fin.natAdd c i))
  apply SlotCutFactors.lift _ ok _
    (fun l => la (classifyPair 0 u (overlap u v) l))
    (fun k r => rb k (classifyPair c v (overlap u v) r))
  · intro l r
    have eq := fac (classifyPair 0 u (overlap u v) l) (classifyPair c v (overlap u v) r)
    simp only [ok,Fin.append_left,Fin.append_right]
    change (if InterleavedWindowStates.accepts u v l r then (1:ℚ) else 0)=_ at eq ⊢
    exact eq
  · intro s
    exact (InterleavedWindowStates.feasible_split u v h ..).trans
      (by rw [Fin.append_castAdd_natAdd (f:=fun i => some (s i))])

theorem lower (a b : Fin 3) {d : ℕ} (h : Separated 8 8 d [⟨0,12,a⟩,⟨4,16,b⟩]) :
    (boundary a b).rank ≤ d := by
  apply SlotCutFactors.sample _ leftWord rightWord _ _ h
  intro s t
  have mask : (fun i => some (Fin.append (leftWord s) (rightWord t) i)) =
      Fin.append (fun i => some (leftWord s i)) (fun i => some (rightWord t i)) := by
    funext i; induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
  simp only [mask,←InterleavedWindowStates.sixteen,boundary,Matrix.of_apply]

end D5.S3.Geometry.AngularReadouts.InterleavedWindowFactors
