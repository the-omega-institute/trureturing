/- GID: D5/S3/Combinatorics/Probability/Topology/HigmanNormalOrder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/HigmanNormalOrder
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: A normal complex matrix lift of a projective squaring-conjugation has finite projective order; on the literal Higman flag relation witnesses this removes the order premise for actual unitary curves and excludes their nontrivial commutator phase. -/
import D5.S3.Combinatorics.Probability.Topology.FlagHigman
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.GroupTheory.OrderOfElement

open scoped Matrix Matrix.Norms.L2Operator BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace D5.S3.Combinatorics.Probability.Topology.HigmanNormalOrder
variable {r : Type*} [Fintype r] [DecidableEq r]

private theorem finite_spectral_orbit {k : Type*} [Field k] (B : (Matrix r r k)ˣ) (A : (Matrix r r k)ˣ)
    (h : A * B * A⁻¹ = B ^ 2) (l : k) (hl : l ∈ spectrum k (B : Matrix r r k)) :
    ∃ n : ℕ, 0 < n ∧ l ^ n = 1 := by
  classical
  have hsq : spectrum k ((B : Matrix r r k) ^ 2) = spectrum k (B : Matrix r r k) := by
    have he := congrArg (fun g : (Matrix r r k)ˣ => (g : Matrix r r k)) h
    change (A : Matrix r r k) * (B : Matrix r r k) * (↑A⁻¹ : Matrix r r k) = ↑(B^2) at he
    rw [Units.val_pow_eq_pow_val] at he
    rw [← he, spectrum.units_conjugate]
  have hp : ∀ n : ℕ, l ^ (2 ^ n) ∈ spectrum k (B : Matrix r r k) := by
    intro n
    induction n with
    | zero => simpa using hl
    | succ n ih =>
      rw [pow_succ, pow_mul, ← hsq]
      exact spectrum.pow_mem_pow _ _ ih
  let : Finite (spectrum k (B : Matrix r r k)) := Set.finite_coe_iff.mpr (Matrix.finite_spectrum _)
  let f (n : ℕ) : spectrum k (B : Matrix r r k) := ⟨l ^ (2 ^ n), hp n⟩
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp (not_injective_infinite_finite f)
  have hh : l ^ (2 ^ i) = l ^ (2 ^ j) := congrArg Subtype.val hij
  have hn : l ≠ 0 := fun he => spectrum.zero_notMem k B.isUnit (he ▸ hl)
  have helper (i j : ℕ) (hij : i < j) (he : l ^ (2 ^ i) = l ^ (2 ^ j)) :
      ∃ n : ℕ, 0 < n ∧ l^n = 1 := by
    have hl : 2^i < 2^j := Nat.pow_lt_pow_right (by decide) hij
    refine ⟨2^j - 2^i, Nat.sub_pos_of_lt hl, ?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (2^i) hn)
    rw [← pow_add, Nat.add_sub_of_le hl.le, mul_one]
    exact he.symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact helper i j hlt hh
  · exact helper j i hlt hh.symm

private theorem nilpotent_of_zero_spectrum {k : Type*} [Field k] [IsAlgClosed k]
    (X : Matrix r r k) (hzero : ∀ l ∈ spectrum k X, l = 0) : ∃ n : ℕ, X^n = 0 := by
  classical
  have hroots : ∀ l ∈ X.charpoly.roots, l = 0 := by
    intro l hl
    exact hzero l (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ((Polynomial.mem_roots X.charpoly_monic.ne_zero).mp hl))
  have hr := Multiset.eq_replicate_card.mpr hroots
  have hpoly : X.charpoly = Polynomial.X ^ X.charpoly.roots.card := by
    rw [(IsAlgClosed.splits X.charpoly).eq_prod_roots_of_monic X.charpoly_monic, hr, Multiset.map_replicate, Multiset.prod_replicate]
    simp
  have hp := Matrix.aeval_self_charpoly X
  rw [hpoly] at hp
  simp only [map_pow, Polynomial.aeval_X] at hp
  exact ⟨_,hp⟩

private theorem normal_nilpotent_zero (X : Matrix r r ℂ) (hn : IsStarNormal X)
    {n : ℕ} (hp : X^n = 0) : X = 0 := by
  have hJ : (star X * X)^n = 0 := by
    rw [hn.star_comm_self.mul_pow, hp, mul_zero]
  have hpow : (star X * X)^(2^n) = 0 := pow_eq_zero_of_le Nat.lt_two_pow_self.le hJ
  have hnorm := (IsSelfAdjoint.star_mul_self X).norm_pow_two_pow n
  rw [hpow, norm_zero] at hnorm
  have hn0 : ‖star X * X‖ = 0 := eq_zero_of_pow_eq_zero hnorm.symm
  rw [CStarRing.norm_star_mul_self, mul_eq_zero] at hn0
  exact norm_eq_zero.mp (hn0.elim id id)

private theorem squaring_nilpotent_difference {k : Type*} [Field k] [IsAlgClosed k]
    (B A : (Matrix r r k)ˣ) (h : A * B * A⁻¹ = B ^ 2) :
    ∃ N m : ℕ, 0 < N ∧ (1 - (B : Matrix r r k)^N)^m = 0 := by
  classical
  let S := (Matrix.finite_spectrum (B : Matrix r r k)).toFinset
  have hS : ∀ l ∈ S, ∃ n : ℕ, 0 < n ∧ l^n = 1 := by
    intro l hl
    exact finite_spectral_orbit B A h l ((Matrix.finite_spectrum _).mem_toFinset.mp hl)
  have hS' : ∀ l ∈ S, 0 < orderOf l := by
    intro l hl
    exact (isOfFinOrder_iff_pow_eq_one.mpr (hS l hl)).orderOf_pos
  let N := ∏ l ∈ S, orderOf l
  have hN : 0 < N := Finset.prod_pos hS'
  have hp : ∀ l ∈ spectrum k (B : Matrix r r k), l ^ N = 1 := by
    intro l hl
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact Finset.dvd_prod_of_mem _ ((Matrix.finite_spectrum _).mem_toFinset.mpr hl)
  let X := 1 - (B : Matrix r r k)^N
  have hxZero : ∀ l ∈ spectrum k X, l = 0 := by
    intro l hl
    let p : Polynomial k := 1 - Polynomial.X ^ N
    have hdeg : 0 < p.degree := by
      dsimp [p]
      rw [Polynomial.degree_sub_eq_right_of_degree_lt (by simpa [Polynomial.degree_X_pow] using hN), Polynomial.degree_X_pow]
      exact_mod_cast hN
    have heval : Polynomial.aeval (B : Matrix r r k) p = X := by simp [p,X]
    rw [← heval, spectrum.map_polynomial_aeval_of_degree_pos _ _ hdeg] at hl
    obtain ⟨l',hl',rfl⟩ := hl
    simp [p,hp l' hl']
  obtain ⟨m,hm⟩ := nilpotent_of_zero_spectrum X hxZero
  exact ⟨N,m,hN,hm⟩

/-- An invertible normal complex matrix conjugate to its square has finite order.
Pass through an algebraic closure, use Cayley–Hamilton, then normal nilpotence and the C-star norm. -/
theorem normal_squaring_finite_order (B A : (Matrix r r ℂ)ˣ)
    (hn : IsStarNormal (B : Matrix r r ℂ)) (h : A * B * A⁻¹ = B ^ 2) : IsOfFinOrder B := by
  let k := AlgebraicClosure ℂ
  let f : Matrix r r ℂ →+* Matrix r r k := (algebraMap ℂ k).mapMatrix
  let U := Units.map f.toMonoidHom
  have h' : U A * U B * (U A)⁻¹ = (U B)^2 := by rw [← map_mul, ← map_inv, ← map_mul, h, map_pow]
  obtain ⟨N,m,hN,hm⟩ := squaring_nilpotent_difference (U B) (U A) h'
  have hf : Function.Injective f := Matrix.map_injective (algebraMap ℂ k).injective
  have hp : (1 - (B : Matrix r r ℂ)^N)^m = 0 := by
    apply hf
    rw [map_pow, map_sub, map_one, map_pow, map_zero]
    exact hm
  have hpowNormal : IsStarNormal ((B : Matrix r r ℂ)^N) := ⟨by
    rw [star_pow]
    exact hn.star_comm_self.pow_pow N N⟩
  have hxNormal : IsStarNormal (1 - (B : Matrix r r ℂ)^N) := IsStarNormal.one_sub
  have hx := normal_nilpotent_zero _ hxNormal hp
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N,hN,?_⟩
  apply Units.ext
  change (B : Matrix r r ℂ)^N = 1
  exact (sub_eq_zero.mp hx).symm

open CurvedFlagHolonomy ProjectiveFlagPaths FlagHigman Quiver
open scoped ProjectiveFlagPaths

private theorem scalar_comm (c : ℂˣ) (g : Gain (F := ℂ) (r := r)) : scalarGain c * g = g * scalarGain c := by
  apply Units.ext
  exact Algebra.commutes (c : ℂ) (g : Matrix r r ℂ)

private theorem scalar_matrix (c : ℂˣ) (g : Gain (F := ℂ) (r := r)) :
    ((scalarGain c * g : Gain (F := ℂ) (r := r)) : Matrix r r ℂ) = (c : ℂ) • (g : Matrix r r ℂ) := by
  change (algebraMap ℂ (Matrix r r ℂ)) (c : ℂ) * (g : Matrix r r ℂ) = _
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]

private theorem normal_scalar (c : ℂˣ) (g : Gain (F := ℂ) (r := r))
    (hn : IsStarNormal (g : Matrix r r ℂ)) : IsStarNormal (((scalarGain c * g : Gain (F := ℂ) (r := r))) : Matrix r r ℂ) := by
  rw [scalar_matrix]
  constructor
  unfold Commute SemiconjBy
  rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star (c : ℂ))]
  exact congrArg (fun X : Matrix r r ℂ => ((c : ℂ) * star (c : ℂ)) • X) hn.star_comm_self.eq

/-- A normal lift of a projective element conjugate to its square has finite projective order.
Scaling the lift by the scalar discrepancy reduces to the exact matrix relation. -/
theorem normal_projective_squaring_finite_order (B A : Gain (F := ℂ) (r := r))
    (hn : IsStarNormal (B : Matrix r r ℂ))
    (h : (QuotientGroup.mk' scalarSubgroup A) * (QuotientGroup.mk' scalarSubgroup B) *
      (QuotientGroup.mk' scalarSubgroup A)⁻¹ = (QuotientGroup.mk' scalarSubgroup B)^2) :
    IsOfFinOrder (QuotientGroup.mk' scalarSubgroup B) := by
  have he : QuotientGroup.mk' scalarSubgroup (A * B * A⁻¹ * (B^2)⁻¹) = 1 := by
    simp only [map_mul,map_inv,map_pow,h,mul_inv_cancel]
  obtain ⟨c,hc⟩ := (QuotientGroup.eq_one_iff _).mp he
  change scalarGain c = A * B * A⁻¹ * (B^2)⁻¹ at hc
  have hrel : A * B * A⁻¹ = scalarGain c * B^2 := by rw [hc]; group
  let C := scalarGain c * B
  have hC : A * C * A⁻¹ = C^2 := by
    dsimp [C]
    rw [← mul_assoc A, ← scalar_comm c A]
    rw [show scalarGain (r := r) c * A * B * A⁻¹ = scalarGain c * (A * B * A⁻¹) by group, hrel]
    rw [(show Commute (scalarGain c) B from scalar_comm c B).mul_pow]
    simp only [pow_two, mul_assoc]
  have hfin := normal_squaring_finite_order C A (normal_scalar c B hn) hC
  obtain ⟨n,hnp,hnC⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hnp,?_⟩
  have hcproj : QuotientGroup.mk' (scalarSubgroup (F := ℂ) (r := r)) (scalarGain c) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨c,rfl⟩
  have hp := congrArg (QuotientGroup.mk' (scalarSubgroup (F := ℂ) (r := r))) hnC
  rw [map_pow, map_one] at hp
  dsimp only [C] at hp
  rw [map_mul, hcproj, one_mul] at hp
  exact hp


variable {A : Type*} [Fintype A] [DecidableEq A] (K : Finset (Finset A))

omit [Fintype A] [DecidableEq A] in
private theorem project_raw (H : Edge K → Gain (F := ℂ) (r := r))
    {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) :
    QuotientGroup.mk' scalarSubgroup (rawPathGain K H p) = projectivePathGain K H p := by
  induction p with
  | nil => simp [rawPathGain, projectivePathGain]
  | @cons b c p e ih =>
    simp only [rawPathGain, projectivePathGain, Path.weight_cons] at *
    rw [map_mul, ih]
    cases e <;> simp [D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.signedGain] <;> rfl

omit [Fintype A] [DecidableEq A] in
private theorem project_comp (H : Edge K → Gain (F := ℂ) (r := r))
    {u v w : Symmetrify (Vertex K)} (p : FlagPath K u v) (q : FlagPath K v w) :
    projectivePathGain K H (p.comp q) = projectivePathGain K H p * projectivePathGain K H q := by
  apply Path.weight_comp

omit [Fintype A] [DecidableEq A] in
private theorem project_reverse (H : Edge K → Gain (F := ℂ) (r := r))
    {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) :
    projectivePathGain K H p.reverse = (projectivePathGain K H p)⁻¹ := by
  induction p with
  | nil => simp [projectivePathGain]
  | @cons b c p e ih =>
    rw [show (p.cons e).reverse = (Path.nil.cons (Quiver.reverse e)).comp p.reverse from rfl, project_comp, ih]
    cases e <;> simp [projectivePathGain, Path.weight_cons, Path.weight_nil,
      D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion.signedGain, symmetrify_reverse]

omit [Fintype A] [DecidableEq A] in
/-- Actual normal raw loop lifts have finite projective order whenever the four literal
Higman relation witnesses hold. This discharges the order premise in FlagHigman. -/
theorem normal_higman_finite_order (H : Edge K → Gain (F := ℂ) (r := r)) (phase : Triangle K → ℂˣ)
    (h : Curved K H phase) (u : Symmetrify (Vertex K)) (W : HigmanWitness K u)
    (hn : ∀ i, IsStarNormal (rawPathGain K H (W.loops i) : Matrix r r ℂ)) :
    ∀ i, IsOfFinOrder (projectivePathGain K H (W.loops i)) := by
  intro i
  rw [← project_raw K H (W.loops i)]
  apply normal_projective_squaring_finite_order _ (rawPathGain K H (W.loops (i-1))) (hn i)
  rw [project_raw, project_raw]
  have hh := weight_move K H phase h (W.moves i)
  simpa only [project_comp, project_reverse, pow_two] using hh

omit [Fintype A] [DecidableEq A] in
/-- Actual unitary edges have unitary raw gains along every signed path. -/
theorem raw_path_unitary (H : Edge K → Gain (F := ℂ) (r := r))
    (hu : ∀ e, (H e : Matrix r r ℂ) ∈ unitary (Matrix r r ℂ))
    {u v : Symmetrify (Vertex K)} (p : FlagPath K u v) :
    (rawPathGain K H p : Matrix r r ℂ) ∈ unitary (Matrix r r ℂ) := by
  induction p with
  | nil => simp [rawPathGain]
  | @cons b c p e ih =>
    rw [rawPathGain, Path.weight_cons, Units.val_mul]
    apply (unitary _).mul_mem ih
    cases e with
    | inl e => exact hu ⟨(b,c),e.down⟩
    | inr e =>
      change (↑((H ⟨(c,b),e.down⟩)⁻¹) : Matrix r r ℂ) ∈ unitary _
      have hm : H ⟨(c,b),e.down⟩ ∈ unitarySubgroup (Gain (F := ℂ) (r := r)) := by
        rw [mem_unitarySubgroup_iff, Units.unitary_eq]
        exact hu _
      have hi := (unitarySubgroup (Gain (F := ℂ) (r := r))).inv_mem hm
      rw [mem_unitarySubgroup_iff, Units.unitary_eq] at hi
      exact hi

/-- The actual unitary curved flag gain equations with the two marked Higman relation
witnesses cannot realize a nontrivial commutator contraction phase over the complex numbers. -/
theorem complex_unitary_higman_torus_obstruction [Nonempty r]
    (phase : Triangle K → ℂˣ) (u : Symmetrify (Vertex K)) (W V : HigmanWitness K u)
    (i j : Fin 4) (z : Triangle K → ℤ)
    (disk : IntegralMove K (commutatorPath K (W.loops i) (V.loops j)) Path.nil z)
    (hne : evaluate K phase z ≠ 1) :
    ¬ ∃ H : Edge K → Gain (F := ℂ) (r := r), Curved K H phase ∧
      ∀ e, (H e : Matrix r r ℂ) ∈ unitary (Matrix r r ℂ) := by
  rintro ⟨H,h,hu⟩
  apply hne
  have hn (p : FlagPath K u u) := isStarNormal_of_mem_unitary (raw_path_unitary K H hu p)
  exact higman_torus_phase K H phase h u W V (normal_higman_finite_order K H phase h u W (fun i => hn _))
    (normal_higman_finite_order K H phase h u V (fun i => hn _)) i j z disk

end D5.S3.Combinatorics.Probability.Topology.HigmanNormalOrder
