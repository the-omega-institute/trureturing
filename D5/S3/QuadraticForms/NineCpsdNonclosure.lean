/- GID: D5/S3/QuadraticForms/NineCpsdNonclosure
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/NineCpsdNonclosure
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Complete native nonclosedness of the actual real order-nine CPSD cone, from the finite alternating construction, singular-support Gram obstruction, and compact parameter projection. -/
import D5.S3.QuadraticForms.NineCpsdAssembly
import D5.S3.QuadraticForms.NineCpsdRecovery
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped BigOperators Matrix MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace D5.S3.QuadraticForms.NineCpsdNonclosure
open NineCpsdAssembly NineCpsdRecovery
abbrev Gram9 := Matrix (Fin 9) (Fin 9) ℝ

/-- Real symmetric PSD factors of arbitrary finite size. -/
def RealCpsd9 : Set Gram9 := {G | ∃ d : ℕ, ∃ A : Fin 9→Matrix (Fin d) (Fin d) ℝ,
  (∀ i,(A i).PosSemidef) ∧ traceGram A=G}

theorem gramMembershipRational (G : Gram9) (t : ℝ) (hG : G∈RealCpsd9)
    (h : NineGramConditions G t) : ¬ Irrational t := by
  obtain ⟨d,A,hA,rfl⟩ := hG
  exact gramForcesRational A t hA h

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem tracePsdProductNonneg (A B : Matrix n n ℝ) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0≤(A*B).trace := by
  obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  have hX' : A=Xᴴ*X := hX
  have h := (hb.mul_mul_conjTranspose_same X).trace_nonneg
  rw [Matrix.trace_mul_cycle] at h
  rw [hX']
  exact h

theorem projectionProductBound (A B : Matrix n n ℝ) (ha : IsProj A) (hb : IsProj B) :
    0≤(A*B).trace ∧ (A*B).trace≤(Fintype.card n:ℝ) := by
  have hA := projectionPSD A ha.1 ha.2
  have hB := projectionPSD B hb.1 hb.2
  have hAc := projectionPSD (1-A) (projCompl A ha).1 (projCompl A ha).2
  have hBc := projectionPSD (1-B) (projCompl B hb).1 (projCompl B hb).2
  have h1 := tracePsdProductNonneg A B hA hB
  have h2 := tracePsdProductNonneg A (1-B) hA hBc
  rw [mul_sub,mul_one,Matrix.trace_sub] at h2
  have h3 := hAc.trace_nonneg
  rw [Matrix.trace_sub,Matrix.trace_one] at h3
  exact ⟨h1,by linarith⟩

theorem normalizedProjectionGram (p q : ℕ) (hp : 0<p) (hpq : p<q) (hc : q.Coprime p) :
    ∃ G : Gram9, G∈RealCpsd9 ∧ NineGramConditions G ((p:ℝ)/q) ∧ ∀ i j,0≤G i j ∧ G i j≤1 := by
  obtain ⟨F,hF,h0,h1,h2,h3,horth,hw,htr⟩ := fullNineOutcomes p q hp hpq hc
  let s : ℝ := (Real.sqrt (2*(q:ℝ)))⁻¹
  let A := fun i => s • F i
  let G := traceGram A
  have hq : (0:ℝ)<q := by exact_mod_cast (hp.trans hpq)
  have hs : 0≤s := by dsimp [s]; positivity
  have hs2 : s*s*(2*(q:ℝ))=1 := by
    have hr : (0:ℝ)<2*q := by positivity
    have hr' := Real.sq_sqrt hr.le
    have hn := ne_of_gt (Real.sqrt_pos.2 hr)
    dsimp [s]
    field_simp [hn]
    nlinarith
  have hcard : (Fintype.card (Vert q):ℝ)=2*(q:ℝ) := by rw [vertCard]; push_cast; ring
  have hAP (i : Fin 9) : (A i).PosSemidef := (hF i).2.smul hs
  have hGmem : G∈RealCpsd9 := by
    let e := Fintype.equivFin (Vert q)
    let B : Fin 9→Matrix (Fin (Fintype.card (Vert q))) (Fin (Fintype.card (Vert q))) ℝ :=
      fun i => (A i).submatrix e.symm e.symm
    refine ⟨_,B,fun i => (hAP i).submatrix e.symm,?_⟩
    ext i j
    change ((A i).submatrix e.symm e.symm*(A j).submatrix e.symm e.symm).trace=(A i*A j).trace
    rw [Matrix.submatrix_mul_equiv]
    simp only [Matrix.trace,Matrix.diag,Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun k => (A i*A j) k k)
  have hA0 : A 0+A 1=s • (1:Matrix (Vert q) (Vert q) ℝ) := by simpa [A,← smul_add] using congrArg (fun M => s • M) h0
  have hA1 : A 2+A 3=s • (1:Matrix (Vert q) (Vert q) ℝ) := by simpa [A,← smul_add] using congrArg (fun M => s • M) h1
  have hA2 : A 4+A 5=s • (1:Matrix (Vert q) (Vert q) ℝ) := by simpa [A,← smul_add] using congrArg (fun M => s • M) h2
  have hA3 : A 6+A 7+A 8=s • (1:Matrix (Vert q) (Vert q) ℝ) := by simpa [A,← smul_add] using congrArg (fun M => s • M) h3
  have hweighted : (4:ℝ) • (A 0+A 2+A 4+A 7)+(5:ℝ) • A 8=(8+(p:ℝ)/q/2) • (s • (1:Matrix (Vert q) (Vert q) ℝ)) := by
    ext i j
    have hh := congrFun (congrFun hw i) j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,NineCpsdRotation.drift] at hh
    simp only [A,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination (4*s)*hh
  refine ⟨G,hGmem,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [← comb_trace_square,part0_comb,hA0,Matrix.smul_mul,Matrix.mul_smul,one_mul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,hcard,smul_eq_mul,smul_eq_mul]
      nlinarith [hs2]
    · rw [← comb_trace_square,part1_comb,hA0,hA1,sub_self,mul_zero,Matrix.trace_zero]
    · rw [← comb_trace_square,part2_comb,hA0,hA2,sub_self,mul_zero,Matrix.trace_zero]
    · rw [← comb_trace_square,part3_comb,hA0,hA3,sub_self,mul_zero,Matrix.trace_zero]
    · rw [← comb_trace_square,weighted_comb,hA0,hweighted,sub_self,mul_zero,Matrix.trace_zero]
    · intro i j hij hq'
      change (A i*A j).trace=0
      dsimp only [A]
      rw [Matrix.smul_mul,Matrix.mul_smul,horth i j hij hq',smul_zero,smul_zero,Matrix.trace_zero]
  · intro i j
    have h := projectionProductBound (F i) (F j) (hF i).1 (hF j).1
    rw [hcard] at h
    change 0≤(A i*A j).trace ∧ (A i*A j).trace≤1
    dsimp only [A]
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
    constructor
    · exact mul_nonneg hs (mul_nonneg hs h.1)
    · have hh := mul_le_mul_of_nonneg_left h.2 (mul_nonneg hs hs)
      rw [hs2] at hh
      nlinarith



theorem gramQuadContinuous (c : ℝ×Gram9→Fin 9→ℝ)
    (hc : ∀ i, Continuous (fun x => c x i)) :
    Continuous (fun x : ℝ×Gram9 => gramQuad x.2 (c x)) := by
  unfold gramQuad
  fun_prop

theorem weightedContinuous (i : Fin 9) : Continuous (fun x : ℝ×Gram9 => weighted x.1 i) := by
  fin_cases i <;> simp [weighted] <;> fun_prop

theorem closedGramConditions : IsClosed {x : ℝ×Gram9 | NineGramConditions x.2 x.1} := by
  have h0 : IsClosed {x : ℝ×Gram9 | gramQuad x.2 part0=1} :=
    isClosed_eq (gramQuadContinuous (fun _ => part0) (fun _ => continuous_const)) continuous_const
  have h1 : IsClosed {x : ℝ×Gram9 | gramQuad x.2 part1=0} :=
    isClosed_eq (gramQuadContinuous (fun _ => part1) (fun _ => continuous_const)) continuous_const
  have h2 : IsClosed {x : ℝ×Gram9 | gramQuad x.2 part2=0} :=
    isClosed_eq (gramQuadContinuous (fun _ => part2) (fun _ => continuous_const)) continuous_const
  have h3 : IsClosed {x : ℝ×Gram9 | gramQuad x.2 part3=0} :=
    isClosed_eq (gramQuadContinuous (fun _ => part3) (fun _ => continuous_const)) continuous_const
  have hw : IsClosed {x : ℝ×Gram9 | gramQuad x.2 (weighted x.1)=0} :=
    isClosed_eq (gramQuadContinuous (fun x => weighted x.1) weightedContinuous) continuous_const
  have ho : IsClosed {x : ℝ×Gram9 | ∀ i j, i≠j→question i=question j→x.2 i j=0} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro j
    by_cases h : i≠j ∧ question i=question j
    · have he : {x : ℝ×Gram9 | i≠j→question i=question j→x.2 i j=0}={x : ℝ×Gram9 | x.2 i j=0} := by
        ext x
        exact ⟨fun H => H h.1 h.2,fun H _ _ => H⟩
      rw [he]
      exact isClosed_eq (show Continuous (fun x : ℝ×Gram9 => x.2 i j) by fun_prop) continuous_const
    · have hh : ∀ x : ℝ×Gram9, i≠j→question i=question j→x.2 i j=0 := by
        intro x hi hj
        exact (h ⟨hi,hj⟩).elim
      have he : {x : ℝ×Gram9 | i≠j→question i=question j→x.2 i j=0}=Set.univ := by
        ext x; exact ⟨fun _ => Set.mem_univ x,fun _ => hh x⟩
      rw [he]
      exact isClosed_univ
  simpa only [NineGramConditions,Set.ofPred_and] using h0.inter (h1.inter (h2.inter (h3.inter (hw.inter ho))))

def gramBox : Set Gram9 := {G | ∀ i j, G i j∈Set.Icc (0:ℝ) 1}

theorem gramBoxCompact : IsCompact gramBox := by
  have h : gramBox=Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1)) := by
    ext G
    constructor
    · intro h
      exact Set.mem_pi.mpr (fun i _ => Set.mem_pi.mpr (fun j _ => h i j))
    · intro h i j
      exact Set.mem_pi.mp (Set.mem_pi.mp h i (Set.mem_univ i)) j (Set.mem_univ j)
  rw [h]
  exact isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))

/-- Compact projection of the bounded slice, under the hypothesis of closedness. -/
def witnessSlice : Set (ℝ×Gram9) := {x | x.1∈Set.Icc (0:ℝ) 1 ∧
    x.2∈gramBox ∧ x.2∈RealCpsd9 ∧ NineGramConditions x.2 x.1}

theorem witnessSliceCompact (hclosed : IsClosed RealCpsd9) : IsCompact witnessSlice := by
  have hK : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ gramBox) :=
    isCompact_Icc.prod gramBoxCompact
  have hKc : IsClosed (Set.Icc (0:ℝ) 1 ×ˢ gramBox) := hK.isClosed
  have hC : IsClosed {x : ℝ×Gram9 | x.2∈RealCpsd9} := hclosed.preimage continuous_snd
  have hW : IsClosed witnessSlice := by
    have he : witnessSlice=(Set.Icc (0:ℝ) 1 ×ˢ gramBox) ∩ {x : ℝ×Gram9 | x.2∈RealCpsd9} ∩ {x : ℝ×Gram9 | NineGramConditions x.2 x.1} := by
      ext x; simp [witnessSlice,and_assoc]
    rw [he]
    exact (hKc.inter hC).inter closedGramConditions
  exact hK.of_isClosed_subset hW (fun x hx => ⟨hx.1,hx.2.1⟩)



theorem rationalSliceWitness (r : ℚ) (hr0 : (0:ℝ)<r) (hr1 : (r:ℝ)<1) :
    (r:ℝ)∈Prod.fst '' witnessSlice := by
  let p := r.num.natAbs
  let q := r.den
  have hpint : 0<r.num := Rat.num_pos.mpr (Rat.cast_pos.mp hr0)
  have hp : 0<p := by dsimp [p]; omega
  have hq : 0<q := r.den_pos
  have hpcast : (p:ℝ)=(r.num:ℝ) := by
    dsimp [p]
    calc (r.num.natAbs:ℝ)=((r.num.natAbs:ℤ):ℝ) := (Int.cast_natCast _).symm
         _=(r.num:ℝ) := congrArg (fun x : ℤ => (x:ℝ)) (Int.natAbs_of_nonneg hpint.le)
  have hratio : (r:ℝ)=(p:ℝ)/q := by rw [Rat.cast_def,hpcast]
  have hpq : p<q := by
    rw [hratio] at hr1
    have hh : (p:ℝ)<q := by
      have := (div_lt_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mp hr1
      simpa using this
    exact_mod_cast hh
  have hc : q.Coprime p := r.reduced.symm
  obtain ⟨G,hG,hcG,hbound⟩ := normalizedProjectionGram p q hp hpq hc
  refine ⟨((r:ℝ),G),⟨⟨hr0.le,hr1.le⟩,hbound,hG,?_⟩,rfl⟩
  rw [hratio]
  exact hcG

/-- The actual real order-nine CPSD cone is not closed in its finite matrix topology. -/
theorem realCpsd9NotClosed : ¬ IsClosed RealCpsd9 := by
  intro hclosed
  let T : Set ℝ := Prod.fst '' witnessSlice
  have hT : IsClosed T := ((witnessSliceCompact hclosed).image continuous_fst).isClosed
  let t : ℝ := Real.sqrt 2 / 2
  have ht0 : 0<t := by dsimp [t]; positivity
  have ht1 : t<1 := by
    dsimp [t]
    have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hti : Irrational t := by
    simpa [t] using irrational_sqrt_two.div_ratCast (q:=2) (by norm_num)
  have htcl : t∈closure T := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hm : max 0 (t-ε)<t := max_lt ht0 (by linarith)
    obtain ⟨r,hr,hrt⟩ := exists_rat_btwn hm
    have hr0 : (0:ℝ)<r := lt_of_le_of_lt (le_max_left _ _) hr
    have hr1 : (r:ℝ)<1 := hrt.trans ht1
    refine ⟨r,rationalSliceWitness r hr0 hr1,?_⟩
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hrt.le)]
    have := lt_of_le_of_lt (le_max_right 0 (t-ε)) hr
    linarith
  rw [hT.closure_eq] at htcl
  obtain ⟨⟨u,G⟩,hu,hut⟩ := htcl
  change u=t at hut
  exact gramMembershipRational G u hu.2.2.1 hu.2.2.2 (hut.symm ▸ hti)

end D5.S3.QuadraticForms.NineCpsdNonclosure
