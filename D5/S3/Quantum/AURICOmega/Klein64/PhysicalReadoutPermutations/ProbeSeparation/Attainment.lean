/- GID: D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation/Attainment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An invalid incident-edge swap attains the sharp independently optimized probe bound. -/

import D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.ProbeSeparation

namespace D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.ProbeSeparation.Attainment

open _root_.Matrix
open scoped ComplexOrder ComplexConjugate Matrix.Norms.Frobenius
open D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum (Density physicalReadout)
open D5.S3.TotalVariation.Pinsker (totalVariation)

noncomputable section

private theorem threshold_pos : 0 < threshold := by
  unfold threshold
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith [Real.sqrt_nonneg (3:ℝ)]

/-- The square-root form of the sharp threshold makes the three-label
positive witness have normalized square trace one. -/
private theorem threshold_sqrt :
    Real.sqrt threshold = (Real.sqrt 3-1)/2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have root : (1:ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg (3:ℝ)]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg threshold) (by linarith)).mp
  rw [Real.sq_sqrt threshold_pos.le]
  unfold threshold
  nlinarith

private theorem witness_energy : 1/2+threshold+Real.sqrt threshold = 1 := by
  rw [threshold_sqrt]
  unfold threshold
  ring

section EmbeddedReadout

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

private def address (e : J ↪ I) : Matrix J I ℂ :=
  fun j i => if e j = i then 1 else 0

private theorem addressStar (e : J ↪ I) (i : I) (j : J) :
    (address e)ᴴ i j = if e j = i then 1 else 0 := by
  simp only [conjTranspose_apply,address]
  split <;> simp

private theorem coisometry (e : J ↪ I) :
    address e * (address e)ᴴ = 1 := by
  ext j k
  simp only [mul_apply,addressStar,one_apply]
  simp [address,e.injective.eq_iff,Finset.sum_ite_eq',eq_comm]

private def lift (e : J ↪ I) (X : Matrix J J ℂ) : Matrix I I ℂ :=
  (address e)ᴴ * X * address e

private theorem lift_trace (e : J ↪ I) (X : Matrix J J ℂ) :
    (lift e X).trace = X.trace := by
  unfold lift
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc, coisometry, Matrix.one_mul]

private theorem lift_mul (e : J ↪ I) (X Y : Matrix J J ℂ) :
    lift e X * lift e Y = lift e (X * Y) := by
  unfold lift
  calc
    _ = (address e)ᴴ * X * (address e * (address e)ᴴ) * Y * address e := by
      simp only [Matrix.mul_assoc]
    _ = _ := by simp [coisometry,Matrix.mul_assoc]

private theorem lift_inside (e : J ↪ I) (X : Matrix J J ℂ) (j k : J) :
    lift e X (e j) (e k) = X j k := by
  simp [lift,Matrix.mul_apply,address,addressStar,e.injective.eq_iff,Finset.sum_ite_eq']

private theorem lift_left_outside (e : J ↪ I) (X : Matrix J J ℂ) (i k : I)
    (h : ∀ j, e j ≠ i) : lift e X i k = 0 := by
  simp [lift,Matrix.mul_apply,address,h]

private theorem lift_right_outside (e : J ↪ I) (X : Matrix J J ℂ) (i k : I)
    (h : ∀ j, e j ≠ k) : lift e X i k = 0 := by
  simp [lift,Matrix.mul_apply,address,h]

private theorem lift_density (e : J ↪ I) (X : Matrix J J ℂ) (hX : Density X) :
    Density (lift e X) := by
  refine ⟨?_, (lift_trace e X).trans hX.2⟩
  simpa [lift,Matrix.mul_assoc] using hX.1.conjTranspose_mul_mul_same (address e)

private theorem reading_inside (e : J ↪ I) (X : Matrix J J ℂ) (j k : J) :
    physicalReadout (lift e X) (e j) (e k) = physicalReadout X j k := by
  simp only [physicalReadout,lift_inside,lift_mul,lift_trace]

private theorem reading_outside (e : J ↪ I) (X : Matrix J J ℂ) (i k : I)
    (h : (∀ j, e j ≠ i) ∨ (∀ j, e j ≠ k)) :
    physicalReadout (lift e X) i k = 0 := by
  rcases h with h | h
  · simp [physicalReadout,lift_left_outside e X _ _ h]
  · simp [physicalReadout,lift_right_outside e X _ _ h]

/-- Place a density on an embedded set of labels and preserve its
ordered-cell law, with zero physical readout elsewhere. -/
private theorem embed_readout (e : J ↪ I) (X : Matrix J J ℂ) (hX : Density X) :
    ∃ Y : Matrix I I ℂ, Density Y ∧
      (∀ j k, physicalReadout Y (e j) (e k) = physicalReadout X j k) ∧
      (∀ i k, ((∀ j, e j ≠ i) ∨ (∀ j, e j ≠ k)) → physicalReadout Y i k = 0) :=
  ⟨lift e X, lift_density e X hX, reading_inside e X, reading_outside e X⟩

/-- The finite total variation between two laws supported on the same
embedded cell set is the total variation on the original label set. -/
private theorem totalVariation_embedded (e : J ↪ I) (p q : I × I → ℝ)
    (p0 q0 : J × J → ℝ)
    (insideP : ∀ j k, p (e j,e k) = p0 (j,k))
    (insideQ : ∀ j k, q (e j,e k) = q0 (j,k))
    (outsideP : ∀ i k, ((∀ j, e j ≠ i) ∨ (∀ j, e j ≠ k)) → p (i,k) = 0)
    (outsideQ : ∀ i k, ((∀ j, e j ≠ i) ∨ (∀ j, e j ≠ k)) → q (i,k) = 0) :
    totalVariation p q = totalVariation p0 q0 := by
  let E : (J × J) ↪ (I × I) := e.prodMap e
  let S : Finset (I × I) := Finset.univ.map E
  have supported (c : I × I) (out : c ∉ S) :
      (∀ j, e j ≠ c.1) ∨ (∀ j, e j ≠ c.2) := by
    by_contra both
    push Not at both
    obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := both
    exact out (Finset.mem_map.mpr ⟨(j,k),Finset.mem_univ _,Prod.ext hj hk⟩)
  unfold totalVariation
  have eq : ∑ c, |p c - q c| = ∑ c ∈ S, |p c - q c| := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro c _ h
    change |p (c.1,c.2)-q (c.1,c.2)| = 0
    simp only [outsideP _ _ (supported c h),outsideQ _ _ (supported c h),sub_self,abs_zero]
  rw [eq]
  simp only [S,Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  change |p (e c.1,e c.2)-q (e c.1,e c.2)| = |p0 c-q0 c|
  rw [insideP,insideQ]

end EmbeddedReadout

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem normalize (X : Matrix I I ℂ) (psd : X.PosSemidef)
    (success : 0 < X.trace.re) :
    let Z := (1/X.trace.re : ℝ) • X
    Density Z ∧ physicalReadout Z = physicalReadout X := by
  let factor : ℝ := 1/X.trace.re
  let Z := factor • X
  have pos : 0 < factor := one_div_pos.mpr success
  have hz : Z.PosSemidef := psd.smul pos.le
  have imag := (Complex.nonneg_iff.mp psd.trace_nonneg).2
  have cast : X.trace = (X.trace.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using imag.symm
  have trace : Z.trace = 1 := by
    dsimp [Z]
    rw [Matrix.trace_smul,cast,Complex.real_smul,← Complex.ofReal_mul]
    simp [factor,success.ne']
  refine ⟨⟨hz,trace⟩,?_⟩
  have den : (Z*Z).trace.re = factor^2 * (X*X).trace.re := by
    simp [Z, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, pow_two, mul_assoc]
  ext i j
  change ‖Z i j‖^2/(Z*Z).trace.re = ‖X i j‖^2/(X*X).trace.re
  rw [den]
  change ‖factor • X i j‖^2/(factor^2 * (X*X).trace.re) = _
  rw [norm_smul,Real.norm_of_nonneg pos.le,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ pos.ne')

private def a : ℝ := Real.sqrt (1/2)

private def b : ℝ := Real.sqrt (Real.sqrt threshold)

private def raw : Matrix (Fin 3) (Fin 3) ℂ :=
  let v : Fin 3 → ℂ := ![(a:ℂ),0,(b:ℂ)]
  vecMulVec v (star v) + Matrix.single 1 1 (1/2)

private theorem a_sq : a^2 = 1/2 := Real.sq_sqrt (by norm_num)

private theorem b_sq : b^2 = Real.sqrt threshold := Real.sq_sqrt (Real.sqrt_nonneg _)

private theorem ab_sq : (a*b)^2 = Real.sqrt threshold/2 := by
  rw [mul_pow,a_sq,b_sq]
  ring

private theorem raw_pos : raw.PosSemidef := by
  unfold raw
  apply PosSemidef.add (posSemidef_vecMulVec_self_star _)
  let w : Fin 3 → ℂ := Pi.single 1 1
  have same : star w = w := by
    ext i
    by_cases h : i=1 <;> simp [w,h]
  have h := (posSemidef_vecMulVec_self_star w).smul (by norm_num : (0:ℝ) ≤ 1/2)
  rw [same] at h
  rw [show vecMulVec w w = Matrix.single (1:Fin 3) 1 (1:ℂ) by
    exact (single_eq_single_vecMulVec_single _ _).symm] at h
  simpa [Matrix.smul_single,Complex.real_smul] using h

private theorem raw_entries :
    raw = !![((1/2:ℝ):ℂ),0,((a*b:ℝ):ℂ);
             0,1/2,0;
             ((a*b:ℝ):ℂ),0,(Real.sqrt threshold:ℂ)] := by
  ext i j
  unfold raw
  simp only [Matrix.add_apply,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.single_apply]
  have x10 : (1:Fin 3) ≠ 0 := fun h => by have e := congrArg Fin.val h; norm_num at e
  have x12 : (1:Fin 3) ≠ 2 := fun h => by have e := congrArg Fin.val h; norm_num at e
  have ac : (a:ℂ)^2 = ((1/2:ℝ):ℂ) := by rw [← Complex.ofReal_pow,a_sq]
  have bc : (b:ℂ)^2 = (Real.sqrt threshold:ℂ) := by exact_mod_cast b_sq
  fin_cases i <;> fin_cases j <;>
    simp [x10,x12,Complex.star_def, ← Complex.ofReal_mul, ← pow_two,ac,bc,mul_comm a b]

private theorem raw_trace : 0 < raw.trace.re := by
  rw [raw_entries]
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  linarith [Real.sqrt_nonneg threshold]

private theorem raw_energy : (raw*raw).trace.re = 1 := by
  rw [raw_entries]
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,Complex.mul_re]
  nlinarith [ab_sq,Real.sq_sqrt threshold_pos.le,witness_energy]

/-- The physical witness attains the endpoint on a triangle. Its five
nonzero probabilities are exactly the stated diagonal and edge masses. -/
private theorem witness_exists : ∃ X : Matrix (Fin 3) (Fin 3) ℂ, Density X ∧
    physicalReadout X =
      !![(1/4:ℝ),0,Real.sqrt threshold/2;
         0,1/4,0;
         Real.sqrt threshold/2,0,threshold] := by
  let X := (1/raw.trace.re : ℝ) • raw
  have h := normalize raw raw_pos raw_trace
  refine ⟨X,h.1,?_⟩
  rw [h.2]
  ext i j
  unfold physicalReadout
  rw [raw_energy,div_one]
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  fin_cases i <;> fin_cases j <;>
    norm_num [raw_entries,Complex.norm_real,abs_of_nonneg a0,abs_of_nonneg b0,sq_abs,ab_sq,
      Real.sq_sqrt threshold_pos.le]

/-- A balanced target with matched diagonal pair and one displaced edge. -/
def triangleTarget : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/4,0,1/4;0,1/4,0;1/4,0,0]

private theorem triangle_tv :
    totalVariation (fun c : Fin 3 × Fin 3 => triangleTarget c.1 c.2)
      (fun c : Fin 3 × Fin 3 =>
        (!![(1/4:ℝ),0,Real.sqrt threshold/2;
            0,1/4,0;
            Real.sqrt threshold/2,0,threshold] : Matrix (Fin 3) (Fin 3) ℝ) c.1 c.2) =
      threshold := by
  have rootBound : Real.sqrt threshold / 2 ≤ 1/4 := by
    rw [threshold_sqrt]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg (3:ℝ)]
  have root := abs_of_nonneg (sub_nonneg.mpr rootBound)
  simp [totalVariation,triangleTarget,Fintype.sum_prod_type,Fin.sum_univ_succ,
    root,abs_of_nonneg threshold_pos.le]
  linarith [witness_energy]

/-- A target supported on any embedded triangle with these four marked
slots has a physical witness exactly at the sharp threshold. -/
private theorem embedded_witness (e : Fin 3 ↪ I)
    (p : I × I → ℝ)
    (inside : ∀ j k, p (e j,e k) = triangleTarget j k)
    (outside : ∀ i k, ((∀ j, e j ≠ i) ∨ (∀ j, e j ≠ k)) → p (i,k) = 0) :
    ∃ Y : Matrix I I ℂ, Density Y ∧
      totalVariation p (fun c => physicalReadout Y c.1 c.2) = threshold := by
  obtain ⟨X,hX,readX⟩ := witness_exists
  obtain ⟨Y,hY,readY,zeroY⟩ := embed_readout e X hX
  refine ⟨Y,hY,?_⟩
  rw [totalVariation_embedded e p
    (fun c => physicalReadout Y c.1 c.2)
    (fun c => triangleTarget c.1 c.2) (fun c => physicalReadout X c.1 c.2)
    inside readY outside zeroY,readX]
  exact triangle_tv

private noncomputable def edgeSwap (x y z : I) : Equiv.Perm (I × I) :=
  (Equiv.swap (x,y) (x,z)).trans (Equiv.swap (y,x) (z,x))

private theorem swap_form {x y z : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (c : I × I) : edgeSwap x y z c =
      if c = (x,y) then (x,z) else if c = (x,z) then (x,y) else
      if c = (y,x) then (z,x) else if c = (z,x) then (y,x) else c := by
  unfold edgeSwap
  by_cases h₁ : c = (x,y)
  · subst c
    simp [Equiv.swap_apply_def,Prod.ext_iff,xy,xz,yz]
  by_cases h₂ : c = (x,z)
  · subst c
    simp [Equiv.swap_apply_def,Prod.ext_iff,xy,xz,yz,yz.symm]
  simp [Equiv.swap_apply_def,h₁,h₂]

private theorem swap_labels (x y z : I) :
    edgeSwap x y z = edgeSwap x z y := by
  unfold edgeSwap
  rw [Equiv.swap_comm (x,y) (x,z),Equiv.swap_comm (y,x) (z,x)]

private theorem fixed_diag {x y z : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (i : I) : edgeSwap x y z (i,i) = (i,i) := by
  have diff (a b : I) (ab : a ≠ b) : (i,i) ≠ (a,b) := by
    intro eq
    exact ab ((congrArg Prod.fst eq).symm.trans (congrArg Prod.snd eq))
  simp [swap_form xy xz yz,diff _ _ xy,diff _ _ xz,diff _ _ xy.symm,diff _ _ xz.symm]

private theorem swapped_invalid {x y z : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬ Realizable (edgeSwap x y z) := by
  intro physical
  obtain ⟨σ,hσ⟩ := (realizable_iff _).mp physical
  have own (i : I) : σ i = i := by
    rcases hσ i i with r | r <;> exact congrArg Prod.fst (r.symm.trans (fixed_diag xy xz yz i))
  have move := swap_form xy xz yz (x,y)
  simp only [ite_true] at move
  rcases hσ x y with h | h <;> rw [move,own x,own y] at h
  · exact yz (congrArg Prod.snd h).symm
  · exact xy (congrArg Prod.fst h)

private theorem target_unchanged {x y z : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (S : Finset I) (small : S.card ≤ 2) (notXY : S ≠ {x,y}) (notXZ : S ≠ {x,z}) :
    target (edgeSwap x y z) S = probeLaw S := by
  have noPair (u v : I) (uv : u ≠ v) (no : S ≠ {u,v}) : ¬ (u ∈ S ∧ v ∈ S) := by
    rintro ⟨hu,hv⟩
    exact no ((Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩)
      (by simpa [uv] using small)).symm)
  have noXY := noPair x y xy notXY
  have noXZ := noPair x z xz notXZ
  have noYX : ¬ (y ∈ S ∧ x ∈ S) := fun h => noXY h.symm
  have noZX : ¬ (z ∈ S ∧ x ∈ S) := fun h => noXZ h.symm
  ext c
  obtain ⟨k,rfl⟩ := (edgeSwap x y z).surjective c
  simp only [target,Equiv.symm_apply_apply]
  rw [swap_form xy xz yz]
  split
  · rename_i eq
    subst k
    simp [probeLaw,noXY,noXZ]
  split
  · rename_i eq
    subst k
    simp [probeLaw,noXY,noXZ]
  split
  · rename_i eq
    subst k
    simp [probeLaw,noYX,noZX]
  split
  · rename_i eq
    subst k
    simp [probeLaw,noYX,noZX]
  · rfl

private theorem changed_form {x y z : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (c : I × I) : target (edgeSwap x y z) {x,y} c =
      if c = (x,x) ∨ c = (y,y) ∨ c = (x,z) ∨ c = (z,x) then 1/4 else 0 := by
  rw [pair_placement _ _ _ xy,fixed_diag xy xz yz,fixed_diag xy xz yz,
    swap_form xy xz yz (x,y),swap_form xy xz yz (y,x)]
  simp [Prod.ext_iff,xy,xy.symm,yz,xz]

private theorem changed_probe {x y z : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ Y : Matrix I I ℂ, Density Y ∧
      totalVariation (target (edgeSwap x y z) {x,y})
        (fun c => physicalReadout Y c.1 c.2) = threshold := by
  let e : Fin 3 ↪ I :=
    ⟨![x,y,z],fun a b eq => by
      fin_cases a <;> fin_cases b <;> simp_all [xy.symm,xz.symm,yz.symm]⟩
  have e₀ : e 0 = x := rfl
  have e₁ : e 1 = y := rfl
  have e₂ : e 2 = z := rfl
  apply embedded_witness e
  · intro j k
    fin_cases j <;> fin_cases k <;>
      simp [changed_form xy xz yz,triangleTarget,e₀,e₁,e₂,Prod.ext_iff,xy,xy.symm,xz,xz.symm,yz,yz.symm]
  · intro i k outside
    rw [changed_form xy xz yz]
    apply ite_eq_right
    rcases outside with hi | hk
    · have hx := (hi 0).symm
      have hy := (hi 1).symm
      have hz := (hi 2).symm
      change i ≠ x at hx
      change i ≠ y at hy
      change i ≠ z at hz
      simp [Prod.ext_iff,hx,hy,hz]
    · have hx := (hk 0).symm
      have hy := (hk 1).symm
      have hz := (hk 2).symm
      change k ≠ x at hx
      change k ≠ y at hy
      change k ≠ z at hz
      simp [Prod.ext_iff,hx,hy,hz]

/-- An invalid whole-edge exchange attains the sharp worst-probe distance
when the output is optimized separately for each basis or balanced-pair probe. -/
private theorem attains_all_probes_of_labels {x y z : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ π : Equiv.Perm (I × I), ¬Realizable π ∧
      ∀ S : Finset I, S.card = 1 ∨ S.card = 2 →
        ∃ Y : Matrix I I ℂ, Density Y ∧
          totalVariation (target π S) (fun c => physicalReadout Y c.1 c.2) ≤ threshold := by
  refine ⟨edgeSwap x y z,swapped_invalid xy xz yz,fun S card => ?_⟩
  by_cases hxy : S = {x,y}
  · subst S
    obtain ⟨Y,hY,eq⟩ := changed_probe xy xz yz
    exact ⟨Y,hY,eq.le⟩
  by_cases hxz : S = {x,z}
  · subst S
    rw [swap_labels x y z]
    obtain ⟨Y,hY,eq⟩ := changed_probe xz xy yz.symm
    exact ⟨Y,hY,eq.le⟩
  have positive : 0 < S.card := by rcases card with h | h <;> omega
  have small : S.card ≤ 2 := by rcases card with h | h <;> omega
  rw [target_unchanged xy xz yz S small hxy hxz]
  obtain ⟨Y,hY,eq⟩ := probe_density S (Finset.card_pos.mp positive)
  have congruence : (fun c : I × I => physicalReadout Y c.1 c.2) = probeLaw S := funext eq
  refine ⟨Y,hY,?_⟩
  rw [congruence]
  simpa [totalVariation] using threshold_pos.le

/-- In every finite dimension at least three, the invalid swap of
two incident unordered edges meets the sharp bound on all basis and
balanced-pair probes with separate output densities. -/
theorem attains_all_probes (dimension : 3 ≤ Fintype.card I) :
    ∃ π : Equiv.Perm (I × I), ¬Realizable π ∧
      ∀ S : Finset I, S.card = 1 ∨ S.card = 2 →
        ∃ Y : Matrix I I ℂ, Density Y ∧
          totalVariation (target π S) (fun c => physicalReadout Y c.1 c.2) ≤ threshold := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using dimension : Fintype.card (Fin 3) ≤ Fintype.card I)
  have xy : e 0 ≠ e 1 := fun eq => by
    have h := congrArg Fin.val (e.injective eq)
    norm_num at h
  have xz : e 0 ≠ e 2 := fun eq => by
    have h := congrArg Fin.val (e.injective eq)
    norm_num at h
  have yz : e 1 ≠ e 2 := fun eq => by
    have h := congrArg Fin.val (e.injective eq)
    norm_num at h
  exact attains_all_probes_of_labels xy xz yz

end
end D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.ProbeSeparation.Attainment
