import NativeSlotPrimeCorner
namespace NativeSlotProjectedCorner
open Real Filter Set ArithmeticFunction NativeSlotFinitePrime NativeSlotPrimeCorner
open NativeSlotCycle NativeSlotHeightLaw
open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open scoped Topology
noncomputable section

def mass (t : ℝ) := if t = (⌊t⌋₊ : ℝ) then vonMangoldt ⌊t⌋₊ else 0

def Jump (f : ℝ → ℝ) (t j : ℝ) :=
  ∃ l : ℝ, HasDerivWithinAt f l (Iic t) t ∧ HasDerivWithinAt f (l+j) (Ici t) t

theorem raw (t : ℝ) (p : 0 < t) : Jump U t (mass t / t) := by
  unfold mass
  split
  next e =>
    generalize ⌊t⌋₊ = n at *
    subst t
    cases n with
    | zero => simp at p
    | succ n => rw [Nat.cast_succ]; exact slopes n
  next e =>
    have a := (Nat.floor_le p.le).lt_of_ne (Ne.symm e)
    have r : U =ᶠ[𝓝 t] branch ⌊t⌋₊ := by
      filter_upwards [lt_mem_nhds a,gt_mem_nhds (Nat.lt_floor_add_one t)] with u hu hv
      exact atFloor _ _ ((Nat.floor_eq_iff ((Nat.cast_nonneg _).trans (le_of_lt hu))).mpr ⟨le_of_lt hu,hv⟩)
    have d : DifferentiableAt ℝ (branch ⌊t⌋₊) t := by
      unfold branch
      fun_prop (disch := exact p.ne')
    have g := d.hasDerivAt.congr_of_eventuallyEq r
    rw [zero_div]
    exact ⟨_,g.hasDerivWithinAt,by rw [add_zero]; exact g.hasDerivWithinAt⟩

def atom (y : ℝ) := exp (-y/2)*mass (exp y)

theorem normalized (y : ℝ) (p : 0 < y) : Jump value y (atom y) := by
  obtain ⟨l,a,b⟩ := raw (exp y) (exp_pos _)
  have u := a.comp y (hasDerivAt_exp y).hasDerivWithinAt
    (show MapsTo exp (Iic y) (Iic (exp y)) from fun _ h => exp_le_exp.mpr h)
  have v := b.comp y (hasDerivAt_exp y).hasDerivWithinAt
    (show MapsTo exp (Ici y) (Ici (exp y)) from fun _ h => exp_le_exp.mpr h)
  have d : DifferentiableAt ℝ (fun s => correction (exp (-s))) y := by
    have q : exp (-y) < 1 := exp_lt_one_iff.mpr (by linarith)
    have r : 0 < 1-exp (-y)^2 := by nlinarith [exp_pos (-y)]
    unfold correction
    fun_prop (disch := first | positivity | exact r.ne' | exact (sub_pos.mpr q).ne')
  have w : DifferentiableAt ℝ (fun s => exp (-s/2)) y := by fun_prop
  have L := w.hasDerivAt.hasDerivWithinAt.mul ((u.sub_const (log (2*π))).add d.hasDerivAt.hasDerivWithinAt)
  have R := w.hasDerivAt.hasDerivWithinAt.mul ((v.sub_const (log (2*π))).add d.hasDerivAt.hasDerivWithinAt)
  refine ⟨_,L,?_⟩
  convert R using 1
  · rfl
  unfold atom
  field_simp
  ring

def projected (y h : ℝ) := (∑ i : Fin 18, atom (y+i.val*h)*alt i)/18

theorem spectral (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 ≤ h) :
    Jump (fun t => full t h) y (projected y h) := by
  let f (i : Fin 18) (t : ℝ) := value (t+i.val*h)*alt i
  have each (i : Fin 18) : Jump (f i) y (atom (y+i.val*h)*alt i) := by
    obtain ⟨l,a,b⟩ := normalized (y+i.val*h) (by positivity)
    have d := (hasDerivAt_id' y).add_const (i.val*h)
    have L := a.comp y d.hasDerivWithinAt
      (show MapsTo (fun t => t+i.val*h) (Iic y) (Iic (y+i.val*h)) from
        fun _ e => by simp only [mem_Iic] at *; gcongr)
    have R := b.comp y d.hasDerivWithinAt
      (show MapsTo (fun t => t+i.val*h) (Ici y) (Ici (y+i.val*h)) from
        fun _ e => by simp only [mem_Ici] at *; gcongr)
    refine ⟨l*alt i,?_,?_⟩
    · simpa only [f,Function.comp_apply,mul_one] using L.mul_const (alt i)
    · simpa only [f,Function.comp_apply,mul_one,add_mul] using R.mul_const (alt i)
  unfold Jump at each
  choose l hl hr using each
  have L := (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hl i)).div_const 18
  have R := (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hr i)).div_const 18
  rw [Finset.sum_add_distrib,add_div] at R
  have e : (fun t => full t h) =ᶠ[𝓝 y] (fun t => slots t h) := by
    filter_upwards [lt_mem_nhds p] with t ht using full_eq rh t h ht q
  exact ⟨_,L.congr_of_eventuallyEq (e.filter_mono nhdsWithin_le_nhds) e.eq_of_nhds,
    R.congr_of_eventuallyEq (e.filter_mono nhdsWithin_le_nhds) e.eq_of_nhds⟩

theorem criterion (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 ≤ h) :
    DifferentiableAt ℝ (fun t => full t h) y ↔ projected y h = 0 := by
  obtain ⟨l,a,b⟩ := spectral rh y h p q
  constructor
  · intro g
    have e := (a.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
      (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _))
    have f := (b.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (g.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _))
    linarith
  intro z
  rw [z,add_zero] at b
  have r := a.union b
  rw [Iic_union_Ici,hasDerivWithinAt_univ] at r
  exact r.differentiableAt

#print axioms normalized
#print axioms spectral
#print axioms criterion
end
end NativeSlotProjectedCorner
