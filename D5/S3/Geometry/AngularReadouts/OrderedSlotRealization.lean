/- GID: D5/S3/Geometry/AngularReadouts/OrderedSlotRealization
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/OrderedSlotRealization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For any visible rational coefficient tensor and frame permutation, bounded prefix ranks realize its polynomial by an ordered program of that width. -/
import D5.S3.Geometry.AngularReadouts.OrderedSlotCoordinates

namespace D5.S3.Geometry.AngularReadouts.OrderedSlotRealization
open OrderedSlotCoordinates FreeSlotPolynomial OrderedSlotProgram MvPolynomial
open scoped Matrix
set_option autoImplicit false

private theorem walk {n d : ℕ} (state : Fin (n+1) → Fin d → ℚ) (ms : Fin n → Sq d ℚ)
    (step : ∀ i, state i.castSucc ᵥ* ms i = state i.succ) :
    state 0 ᵥ* (List.ofFn ms).prod = state (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,←Matrix.vecMul_vecMul]
    have head : state 0 ᵥ* ms 0=state 1 := step 0
    rw [head]
    exact ih (fun i => state i.succ) (fun i => ms i.succ) (fun i => step i.succ)

variable {n d : ℕ} {coeff : Word n → ℚ} {e : Fin n ≃ Fin n} (f : Factors coeff e d)

private def blank : Word n := fun _ => ⟨(0,0),by decide⟩
private noncomputable def start : Sq d ℚ := Matrix.of fun _ j => row f 0 blank j
private noncomputable def finish : Sq d ℚ := Matrix.of fun j _ => f.basis (Fin.last n) j blank

private theorem coefficient (w : Word n) (a b : Fin d) :
    (start f*(List.ofFn fun i => transition f i (w (e i))).prod*finish f) a b = coeff w := by
  have initial : row f 0 blank = row f 0 w := by
    funext j
    simp [row,table,OrderedSlotCoordinates.cut,Matrix.mul_apply]
  have atEnd : (start f*(List.ofFn fun i => transition f i (w (e i))).prod) a =
      row f (Fin.last n) w := by
    change row f 0 blank ᵥ* _ = _
    rw [initial]
    exact walk (fun t => row f t w) _ (fun i => advance f i w)
  change (∑ j, (start f*(List.ofFn fun i => transition f i (w (e i))).prod) a j *
    f.basis (Fin.last n) j blank) = coeff w
  rw [atEnd]
  change (table coeff e (Fin.last n)*f.project (Fin.last n)*f.basis (Fin.last n)) w blank=_
  rw [f.recover]
  simp [table,OrderedSlotCoordinates.cut]

noncomputable def program := LinearSlotProgram.program e (start f) (finish f) (transition f)

theorem reads : order (program f) = List.ofFn e := LinearSlotProgram.reads ..

noncomputable def polynomial (coeff : Word n → ℚ) : Poly (Fin n) :=
  ∑ w : Word n, (∏ j, X (j,w j)) * C (coeff w)

theorem computes (a b : Fin d) : run (program f) a b = polynomial coeff := by
  classical
  unfold program
  rw [LinearSlotProgram.expansion]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,RingHom.mapMatrix_apply,Matrix.map_apply]
  let words : Word n ≃ Word n := Equiv.arrowCongr e.symm (Equiv.refl Name)
  rw [←words.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  change (∏ i, X (e i,w (e i))) *
    C ((start f*(List.ofFn fun i => transition f i (w (e i))).prod*finish f) a b) = _
  rw [coefficient,e.prod_comp (fun j => (X (j,w j) : Poly (Fin n)))]

end D5.S3.Geometry.AngularReadouts.OrderedSlotRealization
