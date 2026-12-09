/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFaceSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFaceSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A vector of face messages computes the local rational partition. With integer weights bounded by B the suffix messages grow by at most 64⁵B⁵ per layer; positive common layer denominators give exact signed threshold comparisons. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceLocalTransfer

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceSweep
set_option autoImplicit false

open KleinOctantSATFaceLocalTransfer KleinOctantSATTranslatingSlab Finset Matrix
abbrev W := 64^3
def indexFace : Face ≃ Fin W := finFunctionFinEquiv

/-- Materialize every suffix message once before computing the preceding layer. -/
def sweep {R : Type*} [CommSemiring R] (ending : Face → R) : List (Local R) → Vector R W
  | [] => Vector.ofFn (fun i => ending (indexFace.symm i))
  | F::tail =>
    let v := sweep ending tail
    Vector.ofFn (fun i => ∑ b : Face, (transfer F (indexFace.symm i) b)*v[(indexFace b).val])

private theorem one_step {R : Type*} [CommSemiring R] (t : Local R) (l : List (Local R)) (end' : Face → R) (a : Face) :
    direct (t::l) end' a=∑ b : Face,transfer t a b*direct l end' b := by
  simp only [direct,transfer,Matrix.of_apply,Finset.sum_mul]

theorem correct {R : Type*} [CommSemiring R] (layers : List (Local R)) (ending : Face → R) (a : Face) :
    (sweep ending layers)[(indexFace a).val]=direct layers ending a := by
  induction layers generalizing a with
  | nil => simp [sweep,direct]
  | cons F rest ih =>
    rw [one_step]
    simp only [sweep,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]
    refine sum_congr rfl fun b _ => ?_
    rw [ih]

private theorem sum_bound {I : Type*} [Fintype I] (f : I → ℤ) (M : ℤ) (bd : ∀ i, |f i|≤M) :
    |∑ i,f i|≤(Fintype.card I:ℤ)*M := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=univ) fun i _ => bd i

theorem transfer_bound (F : Local ℤ) (B : ℕ) (bd : ∀ c a, |F c a|≤B) (a b : Face) :
    |transfer F a b|≤(64^2:ℤ)*(B:ℤ)^5 := by
  unfold transfer
  rw [Matrix.of_apply]
  apply (sum_bound _ ((B:ℤ)^5) _).trans_eq
  · simp [Private,TwoSquareTransfer.Address]
  · intro t
    rw [Finset.abs_prod]
    have h := Finset.prod_le_prod₀ (s:=univ) (fun c _ => abs_nonneg (F c (glue a b t ∘ cell c)))
      (fun c _ => bd c (glue a b t ∘ cell c))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

theorem messages_bound (layers : List (Local ℤ)) (B : ℕ) (bd : ∀ F∈layers,∀ c a, |F c a|≤B)
    (ending : Face → ℤ) (M : ℕ) (last : ∀ a,|ending a|≤M) (a : Face) :
    |direct layers ending a|≤(64^5*(B:ℤ)^5)^layers.length*M := by
  induction layers generalizing a with
  | nil => simpa [direct] using last a
  | cons F tail ih =>
    let K : ℤ := (64^5*(B:ℤ)^5)^tail.length*M
    have rest b : |direct tail ending b|≤K := ih (fun F h => bd F (List.mem_cons_of_mem _ h)) b
    have eq : direct (F::tail) ending a=∑ b : Face, transfer F a b*direct tail ending b := by
      simp only [direct,transfer,Matrix.of_apply,Finset.sum_mul]
    rw [eq]
    apply (sum_bound _ ((64^2*(B:ℤ)^5)*K) (fun b => ?_)).trans_eq
    · rw [List.length_cons,pow_succ]
      simp only [Face,TwoSquareTransfer.Address,Fintype.card_fun,Fintype.card_fin]
      dsimp only [K]
      push_cast
      ring
    · rw [abs_mul]
      exact mul_le_mul (transfer_bound F B (bd F (by simp)) a b) (rest b) (abs_nonneg _) (by positivity)

structure Layer where
  num : Local ℤ
  den : ℕ
  positive : 0<den

def Layer.rational (F : Layer) : Local ℚ := fun c a => (F.num c a:ℚ)/F.den
def denominator (layers : List Layer) := (layers.map fun F => F.den^5).prod

theorem denominator_pos (layers : List Layer) : 0<denominator layers := by
  induction layers with
  | nil => decide
  | cons F tail ih => exact Nat.mul_pos (pow_pos F.positive 5) ih

private theorem scaled (F : Layer) (a b : Face) :
    (F.den:ℚ)^5*transfer F.rational a b=(transfer F.num a b:ℤ) := by
  have nz : (F.den:ℚ)≠0 := by exact_mod_cast F.positive.ne'
  simp only [transfer,Matrix.of_apply,Layer.rational,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Int.cast_sum,Int.cast_prod,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => mul_div_cancel₀ _ (pow_ne_zero 5 nz)

theorem exact_fraction (layers : List Layer) (ending : Face → ℤ) (a : Face) :
    (denominator layers:ℚ)*direct (layers.map Layer.rational) (fun b => (ending b:ℚ)) a=
    ((sweep ending (layers.map Layer.num))[(indexFace a).val]:ℤ) := by
  rw [correct]
  induction layers generalizing a with
  | nil => simp [direct,denominator]
  | cons F tail ih =>
    have den : denominator (F::tail)=F.den^5*denominator tail := rfl
    rw [List.map_cons,List.map_cons,one_step,one_step,den]
    simp only [Nat.cast_mul,Nat.cast_pow,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [←scaled F a b,←ih b]
    ring

theorem threshold (layers : List Layer) (ending : Face → ℤ) (a : Face) (p : ℤ) (d : ℕ) (hd : 0<d) :
    (p:ℚ)/d<direct (layers.map Layer.rational) (fun b => (ending b:ℚ)) a ↔
      p*(denominator layers:ℤ)<((sweep ending (layers.map Layer.num))[(indexFace a).val]:ℤ)*d := by
  have scaled' := exact_fraction layers ending a
  have pos : (0:ℚ)<denominator layers := by exact_mod_cast denominator_pos layers
  have dpos : (0:ℚ)<d := by exact_mod_cast hd
  have fraction := (eq_div_iff pos.ne').mpr ((mul_comm ..).trans scaled')
  rw [fraction,div_lt_div_iff₀ dpos pos]
  exact_mod_cast Iff.rfl


end D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceSweep
