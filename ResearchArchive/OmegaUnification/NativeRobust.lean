import NativeMinimum

namespace NativeWords.Hex
open Filter
open scoped Topology
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem pure_triple (a b c : Fin 64) :
    ∃ q : Quaternion ℚ, q.re = 0 ∧ (Quaternion.normSq q = 1 ∨ Quaternion.normSq q = 3) ∧
      testQ q a ∧ testQ q b ∧ testQ q c ∧ ∃ g, testQ q g = false := by
  have ha := split_gate a
  have hb := split_gate b
  have hc := split_gate c
  have ax : ∀ i, Quaternion.normSq (basis i) = 1 ∧ ∃ g, testQ (basis i) g = false := by
    decide +kernel
  have dg : ∀ i, Quaternion.normSq (diagQ i) = 3 ∧ ∃ g, testQ (diagQ i) g = false := by
    decide +kernel
  suffices (∃ i, testQ (basis i) a ∧ testQ (basis i) b ∧ testQ (basis i) c) ∨
      (∃ i, testQ (diagQ i) a ∧ testQ (diagQ i) b ∧ testQ (diagQ i) c) by
    rcases this with ⟨i,x,y,z⟩|⟨i,x,y,z⟩
    · exact ⟨basis i,(show ∀ k, (basis k).re = 0 by decide +kernel) i,Or.inl (ax i).1,x,y,z,(ax i).2⟩
    · exact ⟨diagQ i,rfl,Or.inr (dg i).1,x,y,z,(dg i).2⟩
  obtain ⟨sa,⟨i,ia⟩,⟨j,ja⟩⟩ := ha
  obtain ⟨sb,⟨k,kb⟩,⟨l,lb⟩⟩ := hb
  obtain ⟨sc,⟨m,mc⟩,⟨n,nc⟩⟩ := hc
  rcases sa with u|⟨u,_⟩ <;> rcases sb with v|⟨v,_⟩ <;> rcases sc with w|⟨w,_⟩
  · exact .inl ⟨i,ia,v i,w i⟩
  · exact .inl ⟨m,u m,v m,mc⟩
  · exact .inl ⟨k,u k,kb,w k⟩
  · exact .inr ⟨j,ja,v j,w j⟩
  · exact .inl ⟨i,ia,v i,w i⟩
  · exact .inr ⟨l,u l,lb,w l⟩
  · exact .inr ⟨n,u n,v n,nc⟩
  · exact .inr ⟨j,ja,v j,w j⟩


def arcQ (q : Quaternion ℚ) (t : ℚ) : Quaternion ℚ :=
  let N := Quaternion.normSq q
  let s := 2*t/(1+N*t^2)
  ⟨(1-N*t^2)/(1+N*t^2),s*q.imI,s*q.imJ,s*q.imK⟩

theorem arc_unit (q : Quaternion ℚ) (hq : q.re = 0) (t : ℚ) :
    Quaternion.normSq (arcQ q t) = 1 := by
  have hd : 0 < 1 + Quaternion.normSq q*t^2 := by
    rw [Quaternion.normSq_def']
    positivity
  rw [Quaternion.normSq_def']
  simp only [arcQ]
  field_simp
  rw [Quaternion.normSq_def',hq]
  ring

noncomputable section

def gap (q : Quaternion ℚ) (g : Fin 64) : ℝ :=
  |((step g q).re : ℝ)^2 - ((step (reverseGate g) q).re : ℝ)^2|

def coord (q : Quaternion ℚ) (g : Fin 64) (r : ℝ) :=
  let n := ((Quaternion.normSq q : ℚ) : ℝ)
  (1-n*r^2)/(1+n*r^2)*((step g 1).re : ℝ) +
    (2*r/(1+n*r^2))*((step g q).re : ℝ)

def err (q : Quaternion ℚ) (g : Fin 64) (r : ℝ) :=
  |coord q g r ^ 2 - coord q (reverseGate g) r ^ 2|

theorem arc_coord (q : Quaternion ℚ) (hq : q.re = 0) (g : Fin 64) (t : ℚ) :
    coord q g t = ((step g (arcQ q t)).re : ℝ) := by
  simp [coord,arcQ,step,hq]
  ring

theorem gap_zero (q : Quaternion ℚ) (g : Fin 64) : gap q g = 0 ↔ testQ q g = true := by
  rw [gap,abs_eq_zero,sub_eq_zero,test_eq,criterion]
  norm_cast

theorem err_zero (q : Quaternion ℚ) (g : Fin 64) (r : ℝ)
    (hr : ((Quaternion.normSq q : ℚ) : ℝ) * r^2 = 1) :
    err q g r = 0 ↔ testQ q g = true := by
  have h : r ≠ 0 := by intro e; simp [e] at hr
  have hc (j : Fin 64) : coord q j r = r*((step j q).re : ℝ) := by
    unfold coord
    dsimp only
    rw [hr]
    ring
  rw [err,hc,hc,abs_eq_zero,sub_eq_zero,mul_pow,mul_pow,
    mul_right_inj' (pow_ne_zero 2 h),test_eq,criterion]
  norm_cast

theorem unstable_three (a b c : Fin 64) :
    ∃ (g : Fin 64) (δ : ℝ), 0 < δ ∧ ∀ ε : ℝ, 0 < ε →
      ∃ q : Quaternion ℚ, Quaternion.normSq q = 1 ∧ gap q a < ε ∧ gap q b < ε ∧
        gap q c < ε ∧ δ < gap q g := by
  obtain ⟨q,hq,hn,ha,hb,hc,g,hg⟩ := pure_triple a b c
  let N : ℝ := ((Quaternion.normSq q : ℚ) : ℝ)
  have hp : 0 < N := by unfold N; rcases hn with h|h <;> rw [h] <;> norm_num
  let r := (Real.sqrt N)⁻¹
  have hr : N*r^2 = 1 := by
    unfold r
    rw [inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne']
  have hpos : 0 < err q g r := by
    apply lt_of_le_of_ne (abs_nonneg _)
    exact fun h => Bool.false_ne_true (hg.symm.trans ((err_zero q g r hr).mp h.symm))
  have cont (j : Fin 64) : ContinuousAt (err q j) r := by
    have hden : 1+N*r^2 ≠ 0 := by rw [hr]; norm_num
    unfold err coord
    fun_prop (disch := exact hden)
  refine ⟨g,err q g r / 2,half_pos hpos,?_⟩
  intro ε he
  have small (j : Fin 64) (hj : testQ q j) : ∀ᶠ t in 𝓝 r, err q j t < ε :=
    (cont j).eventually (gt_mem_nhds (by rw [(err_zero q j r hr).mpr hj]; exact he))
  have large : ∀ᶠ t in 𝓝 r, err q g r / 2 < err q g t :=
    (cont g).eventually (lt_mem_nhds (half_lt_self hpos))
  have hall := (small a ha).and ((small b hb).and ((small c hc).and large))
  obtain ⟨_,ht,t,rfl⟩ := (mem_closure_iff_nhds.mp (Rat.denseRange_cast r)) _ hall
  refine ⟨arcQ q t,arc_unit q hq t,?_⟩
  simp only [Set.mem_ofPred_eq,err,arc_coord q hq] at ht
  exact ht

theorem trace_gap (q : Quaternion ℚ) (g : Fin 64) :
    |(sumRay (step g q) : ℝ) - (sumRay (step g (step g q)) : ℝ)| = 4 * gap q g := by
  rw [twice,trace_scalar,trace_scalar,step_norm,step_norm]
  push_cast
  unfold gap
  have h (x : ℝ) : 4 * |x| = |4*x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [h]
  congr 1
  ring

#print axioms trace_gap
#print axioms unstable_three
end
end NativeWords.Hex
