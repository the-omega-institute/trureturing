/- GID: D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/ProbeSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp lower bound on ordered-cell probe discrepancies for invalid permutations. -/

import D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import D5.S3.TotalVariation.Metric

namespace D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.ProbeSeparation

open _root_.Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius ComplexConjugate
open D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
  (Density physicalReadout frobenius_sq norm_diagonal_sum tracePair)
open D5.S3.TotalVariation.Pinsker (totalVariation)
open D5.S3.TotalVariation.Metric (total_variation_eq_sup_event_gap)

noncomputable def threshold : ℝ := 1 - Real.sqrt 3 / 2

private theorem threshold_le_quarter : threshold ≤ 1/4 := by
  unfold threshold
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith [Real.sqrt_nonneg (3:ℝ)]

/-- When one endpoint of the target edge is absent from the marked
diagonal pair, the three event bounds and PSD inequality give the exact gap. -/
private theorem threshold_of_incident_edge (e t x r : ℝ)
    (t0 : 0 ≤ t) (outside : t ≤ e) (diag : x ≤ 1/4+e-t)
    (edge : 1/4-e/2 ≤ r) (positive : r^2 ≤ t*x) : threshold ≤ e := by
  by_cases large : 1/4 ≤ e
  · exact threshold_le_quarter.trans large
  have eSmall : e ≤ 1/4 := le_of_lt (lt_of_not_ge large)
  have h : 0 ≤ 1/4-e/2 := by linarith
  have lower := (sq_le_sq₀ h (h.trans edge)).mpr edge
  have upper := mul_le_mul_of_nonneg_left diag t0
  have step : t*(1/4+e-t) ≤ e/4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr outside) (sub_nonneg.mpr (outside.trans eSmall))]
  have bound := lower.trans (positive.trans (upper.trans step))
  have norm : ((1-e)*2)^2 ≤ (Real.sqrt 3)^2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith only [bound]
  have root := (sq_le_sq₀ (by linarith : (0:ℝ) ≤ (1-e)*2) (Real.sqrt_nonneg 3)).mp norm
  unfold threshold
  linarith

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem purity_pos (X : Matrix I I ℂ) (h : Density X) :
    0 < (X*X).trace.re := by
  have nonzero : X ≠ 0 := by intro eq; simpa [eq] using h.2
  change 0 < tracePair X X
  rw [norm_diagonal_sum X h.1.isHermitian]
  exact sq_pos_of_pos (norm_pos_iff.mpr nonzero)

private theorem reading_sum (X : Matrix I I ℂ) (h : Density X) :
    ∑ x : I × I, physicalReadout X x.1 x.2 = 1 := by
  simp only [physicalReadout, Fintype.sum_prod_type, ← Finset.sum_div]
  rw [← frobenius_sq X]
  change ‖X‖^2/tracePair X X = 1
  rw [norm_diagonal_sum X h.1.isHermitian]
  apply div_self
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (by intro eq; simpa [eq] using h.2))

private theorem reading_nonneg (X : Matrix I I ℂ) (h : Density X) (i j : I) :
    0 ≤ physicalReadout X i j :=
  div_nonneg (sq_nonneg _) (purity_pos X h).le

omit [DecidableEq I] in
private theorem reading_symm (X : Matrix I I ℂ) (h : Density X) (i j : I) :
    physicalReadout X i j = physicalReadout X j i := by
  unfold physicalReadout
  have sym := h.1.isHermitian.apply i j
  change star (X j i) = X i j at sym
  rw [← sym]
  simp

omit [Fintype I] [DecidableEq I] in
private theorem raw_bound (X : Matrix I I ℂ) (h : X.PosSemidef) (i j : I) :
    ‖X i j‖^2 ≤ ‖X i i‖ * ‖X j j‖ := by
  letI : DecidableEq (Fin 2) := instDecidableEqFin 2
  let idx : Fin 2 → I := ![i,j]
  have computed : (X.submatrix idx idx).det = X i i * X j j - X i j * X j i :=
    Matrix.det_fin_two (X.submatrix idx idx)
  have det : 0 ≤ (X i i * X j j - X i j * X j i).re := by
    have nonneg := (Complex.nonneg_iff.mp (h.submatrix idx).det_nonneg).1
    have eq := congrArg Complex.re computed
    exact eq ▸ nonneg
  have conjIJ : X j i = conj (X i j) := (h.isHermitian.apply j i).symm
  have diag (k : I) : X k k = ((X k k).re:ℂ) := by
    apply Complex.ext
    · simp
    · exact (Complex.nonneg_iff.mp (h.diag_nonneg (i:=k))).2.symm
  have norm (k : I) : ‖X k k‖ = (X k k).re := by
    conv_lhs => rw [diag k]
    rw [Complex.norm_real,Real.norm_of_nonneg (Complex.nonneg_iff.mp (h.diag_nonneg (i:=k))).1]
  rw [conjIJ,Complex.mul_conj,Complex.normSq_eq_norm_sq] at det
  have re : (X i i * X j j).re = (X i i).re*(X j j).re := by
    simp only [Complex.mul_re,(Complex.nonneg_iff.mp (h.diag_nonneg (i:=i))).2.symm,
      zero_mul,sub_zero]
  rw [Complex.sub_re,re,Complex.ofReal_re] at det
  rw [norm,norm]
  linarith

/-- Every physical ordered-cell law obeys the squared PSD endpoint
constraint in its own normalization. -/
private theorem reading_endpoint (X : Matrix I I ℂ) (h : Density X) (i j : I) :
    (physicalReadout X i j)^2 ≤ physicalReadout X i i * physicalReadout X j j := by
  unfold physicalReadout
  rw [div_pow,div_mul_div_comm, ← mul_pow, ← pow_two (X*X).trace.re]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_pow]
  simpa only [mul_pow] using
    (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (raw_bound X h.1 i j)

/-- For a normalized physical law, every event-discrepancy lower bound
can be transferred directly to the canonical finite total variation. -/
private theorem event_gap (X : Matrix I I ℂ) (h : Density X) (p : I × I → ℝ)
    (hp : ∑ c, p c = 1) (event : Finset (I × I)) :
    |(∑ c ∈ event, p c) - ∑ c ∈ event, physicalReadout X c.1 c.2| ≤
      totalVariation p (fun c => physicalReadout X c.1 c.2) := by
  exact (total_variation_eq_sup_event_gap _ _ (hp.trans (reading_sum X h).symm)).2 ⟨event,rfl⟩

private theorem event_bounds (X : Matrix I I ℂ) (hX : Density X)
    (p : I × I → ℝ) (hp : ∑ c, p c = 1) (S : Finset (I × I)) :
    let q (c : I × I) := physicalReadout X c.1 c.2
    let e := totalVariation p q
    (∑ c ∈ S, q c) - e ≤ ∑ c ∈ S, p c ∧
    (∑ c ∈ S, p c) - e ≤ ∑ c ∈ S, q c := by
  have ⟨lower,upper⟩ := abs_le.mp (event_gap X hX p hp S)
  exact ⟨by linarith,by linarith⟩

private theorem edge_diagonals (X : Matrix I I ℂ) (hX : Density X) (a b : I) :
    2 * physicalReadout X a b ≤ physicalReadout X a a + physicalReadout X b b := by
  have qa := reading_nonneg X hX a a
  have qb := reading_nonneg X hX b b
  have qab := reading_nonneg X hX a b
  apply (sq_le_sq₀ (by positivity) (add_nonneg qa qb)).mp
  nlinarith [reading_endpoint X hX a b,sq_nonneg (physicalReadout X a a - physicalReadout X b b)]

private theorem off_diagonal_basis_lower (X : Matrix I I ℂ) (hX : Density X)
    (p : I × I → ℝ) (hp : ∑ c, p c = 1) (a b : I) (ab : a ≠ b)
    (target : p (a,b) = 1) :
    threshold ≤ totalVariation p (fun c => physicalReadout X c.1 c.2) := by
  let q (c : I × I) := physicalReadout X c.1 c.2
  let e := totalVariation p q
  let S : Finset (I × I) := {(a,a),(b,b),(a,b),(b,a)}
  have actual : ∑ c ∈ S, q c = q (a,a)+q (b,b)+2*q (a,b) := by
    have ba := ab.symm
    simp [S,ab,ba,q,reading_symm X hX b a]
    ring
  have bound : ∑ c ∈ S, q c ≤ 1 := by
    rw [← reading_sum X hX]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun c _ _ => reading_nonneg X hX c.1 c.2)
  have diag : 2*q (a,b) ≤ q (a,a)+q (b,b) := edge_diagonals X hX a b
  have probe := (event_bounds X hX p hp {(a,b)}).2
  simp only [Finset.sum_singleton] at probe
  change p (a,b) - e ≤ q (a,b) at probe
  rw [target] at probe
  change threshold ≤ e
  linarith [threshold_le_quarter]

/-- An event supported on two split directed edges and its reverse have
equal physical mass, so their target difference costs at least one quarter. -/
private theorem split_edge_lower (X : Matrix I I ℂ) (hX : Density X)
    (p : I × I → ℝ) (hp : ∑ c, p c = 1) (c d : I × I) (cd : c ≠ d)
    (target : p c + p d = 1/2) (reverseTarget : p c.swap + p d.swap = 0) :
    threshold ≤ totalVariation p (fun c => physicalReadout X c.1 c.2) := by
  let q (c : I × I) := physicalReadout X c.1 c.2
  let e := totalVariation p q
  have reverseNe : c.swap ≠ d.swap := fun eq => cd (by simpa using congrArg Prod.swap eq)
  have upper := (event_bounds X hX p hp {c.swap,d.swap}).1
  have lower := (event_bounds X hX p hp {c,d}).2
  change ∑ k ∈ {c.swap,d.swap}, q k - e ≤ ∑ k ∈ {c.swap,d.swap}, p k at upper
  change ∑ k ∈ {c,d}, p k - e ≤ ∑ k ∈ {c,d}, q k at lower
  simp only [Finset.sum_pair cd] at lower
  simp only [Finset.sum_pair reverseNe] at upper
  rw [target] at lower
  rw [reverseTarget] at upper
  have sym (k : I × I) : q k.swap = q k := reading_symm X hX k.2 k.1
  rw [sym c,sym d] at upper
  change threshold ≤ e
  linarith [threshold_le_quarter]

/-- If both endpoints of the displaced edge are outside the target
diagonal pair, the event on those diagonal cells bounds its physical mass. -/
private theorem disjoint_edge_lower (X : Matrix I I ℂ) (hX : Density X)
    (p : I × I → ℝ) (hp : ∑ c, p c = 1) (x z : I) (xz : x ≠ z)
    (diagTarget : p (x,x) + p (z,z) = 0) (edgeTarget : p (x,z) + p (z,x) = 1/2) :
    threshold ≤ totalVariation p (fun c => physicalReadout X c.1 c.2) := by
  let q (c : I × I) := physicalReadout X c.1 c.2
  let e := totalVariation p q
  have diagNe : (x,x) ≠ (z,z) := fun eq => xz (congrArg Prod.fst eq)
  have edgeNe : (x,z) ≠ (z,x) := fun eq => xz (congrArg Prod.fst eq)
  have upper := (event_bounds X hX p hp {(x,x),(z,z)}).1
  have lower := (event_bounds X hX p hp {(x,z),(z,x)}).2
  change ∑ k ∈ {(x,x),(z,z)}, q k - e ≤ ∑ k ∈ {(x,x),(z,z)}, p k at upper
  change ∑ k ∈ {(x,z),(z,x)}, p k - e ≤ ∑ k ∈ {(x,z),(z,x)}, q k at lower
  simp only [Finset.sum_pair diagNe] at upper
  simp only [Finset.sum_pair edgeNe] at lower
  rw [diagTarget] at upper
  rw [edgeTarget] at lower
  have sym : q (z,x) = q (x,z) := reading_symm X hX z x
  rw [sym] at lower
  have endpts : 2*q (x,z) ≤ q (x,x) + q (z,z) := edge_diagonals X hX x z
  change threshold ≤ e
  linarith [threshold_le_quarter]

/-- One diagonal endpoint in the displaced edge gives the sharp case
through three event bounds and positivity of its two-by-two minor. -/
private theorem incident_edge_lower (X : Matrix I I ℂ) (hX : Density X)
    (p : I × I → ℝ) (hp : ∑ c, p c = 1) (x z : I) (xz : x ≠ z)
    (inside : p (x,x) = 1/4) (outside : p (z,z) = 0)
    (edgeTarget : p (x,z) + p (z,x) = 1/2) :
    threshold ≤ totalVariation p (fun c => physicalReadout X c.1 c.2) := by
  let q (c : I × I) := physicalReadout X c.1 c.2
  let e := totalVariation p q
  have diagNe : (x,x) ≠ (z,z) := fun eq => xz (congrArg Prod.fst eq)
  have edgeNe : (x,z) ≠ (z,x) := fun eq => xz (congrArg Prod.fst eq)
  have singleton := (event_bounds X hX p hp {(z,z)}).1
  have diagonal := (event_bounds X hX p hp {(x,x),(z,z)}).1
  have edge := (event_bounds X hX p hp {(x,z),(z,x)}).2
  change ∑ k ∈ {(z,z)}, q k - e ≤ ∑ k ∈ {(z,z)}, p k at singleton
  change ∑ k ∈ {(x,x),(z,z)}, q k - e ≤ ∑ k ∈ {(x,x),(z,z)}, p k at diagonal
  change ∑ k ∈ {(x,z),(z,x)}, p k - e ≤ ∑ k ∈ {(x,z),(z,x)}, q k at edge
  simp only [Finset.sum_singleton,outside] at singleton
  simp only [Finset.sum_pair diagNe,inside,outside,add_zero] at diagonal
  simp only [Finset.sum_pair edgeNe,edgeTarget] at edge
  have sym : q (z,x) = q (x,z) := reading_symm X hX z x
  rw [sym] at edge
  exact threshold_of_incident_edge e (q (z,z)) (q (x,x)) (q (x,z))
    (reading_nonneg X hX z z) (by linarith) (by linarith) (by linarith)
    (by simpa [q,mul_comm] using reading_endpoint X hX x z)

/-- A balanced probe whose two edge slots violate the endpoint labels
has a target at least the sharp threshold from every physical output. -/
private theorem displaced_probe_lower (X : Matrix I I ℂ) (hX : Density X)
    (p : I × I → ℝ) (hp : ∑ k, p k = 1)
    (a b : I) (c d : I × I) (cd : c ≠ d)
    (cOff : c.1 ≠ c.2) (dOff : d.1 ≠ d.2)
    (diag : ∀ i, p (i,i) = if i = a ∨ i = b then 1/4 else 0)
    (off : ∀ k : I × I, k.1 ≠ k.2 → p k = if k = c ∨ k = d then 1/4 else 0)
    (invalid : c ≠ (a,b) ∧ c ≠ (b,a)) :
    threshold ≤ totalVariation p (fun k => physicalReadout X k.1 k.2) := by
  have cTarget : p c = 1/4 := by simp [off c cOff]
  have dTarget : p d = 1/4 := by simp [off d dOff]
  have mass : p c + p d = 1/2 := by rw [cTarget,dTarget]; norm_num
  by_cases reversed : c.swap = d
  · obtain ⟨x,z⟩ := c
    have xz : x ≠ z := cOff
    change (z,x) = d at reversed
    subst d
    have noBoth (hx : x = a ∨ x = b) (hz : z = a ∨ z = b) : False := by
      rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
      · exact xz rfl
      · exact invalid.1 rfl
      · exact invalid.2 rfl
      · exact xz rfl
    by_cases hx : x = a ∨ x = b
    · have hz : ¬(z = a ∨ z = b) := fun h => noBoth hx h
      exact incident_edge_lower X hX p hp x z xz (by simp [diag,hx])
        (by simp [diag,hz]) mass
    · by_cases hz : z = a ∨ z = b
      · exact incident_edge_lower X hX p hp z x xz.symm (by simp [diag,hz])
          (by simp [diag,hx]) (by simpa [add_comm] using mass)
      · exact disjoint_edge_lower X hX p hp x z xz (by simp [diag,hx,hz]) mass
  · have cOwn : c.swap ≠ c := fun eq => cOff (congrArg Prod.snd eq)
    have dOwn : d.swap ≠ d := fun eq => dOff (congrArg Prod.snd eq)
    have dOther : d.swap ≠ c := fun eq => reversed (by simpa using (congrArg Prod.swap eq).symm)
    apply split_edge_lower X hX p hp c d cd mass
    rw [off c.swap cOff.symm,off d.swap dOff.symm]
    simp [cOwn,dOwn,reversed,dOther]

noncomputable def probeLaw (S : Finset I) (c : I × I) : ℝ :=
  if c.1 ∈ S ∧ c.2 ∈ S then ((S.card:ℝ)^2)⁻¹ else 0

noncomputable def target (π : Equiv.Perm (I × I)) (S : Finset I) (c : I × I) : ℝ :=
  probeLaw S (π.symm c)

private theorem probe_sum (S : Finset I) (nonempty : S.Nonempty) :
    ∑ c, probeLaw S c = 1 := by
  have nz : (S.card : ℝ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
  unfold probeLaw
  rw [← Finset.sum_filter]
  have square : ({c : I × I | c.1 ∈ S ∧ c.2 ∈ S} : Finset (I × I)) = S ×ˢ S := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product]
  rw [square]
  simp [Finset.card_product,← pow_two,pow_ne_zero _ nz]

private theorem target_sum (π : Equiv.Perm (I × I)) (S : Finset I) (nonempty : S.Nonempty) :
    ∑ c, target π S c = 1 :=
  (π.symm.sum_comp (probeLaw S)).trans (probe_sum S nonempty)

omit [Fintype I] in
private theorem target_at (π : Equiv.Perm (I × I)) (S : Finset I) (c : I × I) :
    target π S (π c) = probeLaw S c := by simp [target]

omit [Fintype I] in
/-- After a cell permutation a balanced probe is one quarter at each
of the four images of the two diagonal and two directed cells. -/
theorem pair_placement (π : Equiv.Perm (I × I)) (i j : I) (ij : i ≠ j)
    (c : I × I) :
    target π {i,j} c =
      if c = π (i,i) ∨ c = π (j,j) ∨ c = π (i,j) ∨ c = π (j,i) then 1/4 else 0 := by
  have mem : (π.symm c).1 ∈ ({i,j}:Finset I) ∧ (π.symm c).2 ∈ ({i,j}:Finset I) ↔
      c = π (i,i) ∨ c = π (j,j) ∨ c = π (i,j) ∨ c = π (j,i) := by
    have pre (x y : I) : c = π (x,y) ↔ π.symm c = (x,y) := by
      constructor
      · intro h
        simp [h]
      · intro h
        simpa using congrArg π h
    simp only [Finset.mem_insert,Finset.mem_singleton,pre,Prod.ext_iff]
    tauto
  unfold target probeLaw
  simp only [mem]
  norm_num [ij]

/-- Every incompatible permutation has a singleton or balanced-pair
probe whose target is at least the sharp threshold from all densities. -/
theorem invalid_has_failing_probe (π : Equiv.Perm (I × I)) (invalid : ¬Realizable π) :
    ∃ S : Finset I, (S.card = 1 ∨ S.card = 2) ∧
      ∀ X : Matrix I I ℂ, Density X →
        threshold ≤ totalVariation (target π S) (fun c => physicalReadout X c.1 c.2) := by
  classical
  by_cases diag : ∀ i : I, ∃ j : I, π (i,i) = (j,j)
  · choose f chosen using diag
    have injective : Function.Injective f := by
      intro i j same
      exact congrArg Prod.fst (π.injective ((chosen i).trans (same ▸ (chosen j).symm)))
    let σ : Equiv.Perm I := Equiv.ofBijective f (Finite.injective_iff_bijective.mp injective)
    have label (i : I) : π (i,i) = (σ i,σ i) := chosen i
    have incompatible : ¬Compatible π σ := fun h => invalid ((realizable_iff π).mpr ⟨σ,h⟩)
    unfold Compatible at incompatible
    push Not at incompatible
    obtain ⟨i,j,displaced⟩ := incompatible
    have ij : i ≠ j := by
      intro same
      subst j
      exact displaced.1 (label i)
    let c := π (i,j)
    let d := π (j,i)
    have offDiag (a b : I) (ab : a ≠ b) : (π (a,b)).1 ≠ (π (a,b)).2 := by
      intro h
      let k := (π (a,b)).1
      have same : π (a,b) = π (σ.symm k,σ.symm k) := by
        rw [label,Equiv.apply_symm_apply]
        exact Prod.ext rfl h.symm
      have eq := π.injective same
      exact ab ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)
    have hC := offDiag i j ij
    have hD := offDiag j i ij.symm
    refine ⟨{i,j},Or.inr (by simp [ij]),fun X hX => ?_⟩
    apply displaced_probe_lower X hX _ (target_sum π {i,j} (by simp)) (σ i) (σ j) c d
    · exact fun h => ij (congrArg Prod.fst (π.injective h))
    · exact hC
    · exact hD
    · intro k
      have neqC : (k,k) ≠ c := fun h => hC ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
      have neqD : (k,k) ≠ d := fun h => hD ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
      simp [pair_placement π i j ij,label,← show c = π (i,j) from rfl,
        ← show d = π (j,i) from rfl,neqC,neqD]
    · intro k hk
      have ni : k ≠ (σ i,σ i) := fun h => hk (by rw [h])
      have nj : k ≠ (σ j,σ j) := fun h => hk (by rw [h])
      simp [pair_placement π i j ij,label,ni,nj,c,d]
    · exact displaced
  · push Not at diag
    obtain ⟨i,offDiag⟩ := diag
    let a := (π (i,i)).1
    let b := (π (i,i)).2
    have ab : a ≠ b := fun h => offDiag a (Prod.ext rfl h.symm)
    refine ⟨{i},Or.inl (by simp),fun X hX => ?_⟩
    apply off_diagonal_basis_lower X hX (target π {i}) (target_sum π {i} (by simp)) a b ab
    have eq : (a,b) = π (i,i) := Prod.mk.eta
    rw [eq,target_at]
    norm_num [probeLaw]

private theorem equal_probe (S : Finset I) (nonempty : S.Nonempty) :
    ∃ Y : Matrix I I ℂ, Density Y ∧
      ∀ i j, Y i j = if i ∈ S ∧ j ∈ S then ((1/(S.card:ℝ):ℝ):ℂ) else 0 := by
  let v (i : I) : ℂ := if i ∈ S then 1 else 0
  let Y := (1/(S.card:ℝ)) • vecMulVec v (star v)
  have hY : Y.PosSemidef := (posSemidef_vecMulVec_self_star v).smul (by positivity)
  have params (i j : I) :
      Y i j = if i ∈ S ∧ j ∈ S then ((1/(S.card:ℝ):ℝ):ℂ) else 0 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [Y,v,vecMulVec_apply,hi,hj]
  have trace : Y.trace = 1 := by
    unfold Matrix.trace
    simp only [diag_apply,params,and_self]
    rw [← Finset.sum_filter]
    have nonzeroCard : (S.card : ℂ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
    simp [mul_inv_cancel₀ nonzeroCard]
  exact ⟨Y,⟨hY,trace⟩,params⟩

/-- Each uniform square-support law is realized by the normalized rank-one
matrix of the superposition on its labels. -/
theorem probe_density (S : Finset I) (hn : S.Nonempty) :
    ∃ X : Matrix I I ℂ, Density X ∧
      ∀ c : I × I, physicalReadout X c.1 c.2 = probeLaw S c := by
  obtain ⟨X,hX,entries⟩ := equal_probe S hn
  refine ⟨X,hX,?_⟩
  let w : ℝ := ‖(((1/(S.card:ℝ):ℝ):ℂ))‖^2 / (X*X).trace.re
  have outcome (c : I × I) : physicalReadout X c.1 c.2 =
      if c.1 ∈ S ∧ c.2 ∈ S then w else 0 := by
    unfold physicalReadout
    rw [entries]
    split <;> simp [w]
  have normalized := reading_sum X hX
  simp only [outcome] at normalized
  rw [← Finset.sum_filter] at normalized
  have square : ({c : I × I | c.1 ∈ S ∧ c.2 ∈ S} : Finset (I × I)) = S ×ˢ S := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product]
  rw [square] at normalized
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_product,← pow_two,Nat.cast_pow] at normalized
  have nz : (S.card : ℝ) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  have mass : w = ((S.card:ℝ)^2)⁻¹ := by
    apply (mul_left_cancel₀ (pow_ne_zero _ nz))
    rwa [mul_inv_cancel₀ (pow_ne_zero _ nz)]
  intro c
  simp [outcome,probeLaw,mass]

end D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations.ProbeSeparation
