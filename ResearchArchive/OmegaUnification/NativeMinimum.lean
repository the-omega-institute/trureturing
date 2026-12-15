import NativeShortClass

namespace NativeWords.Hex

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def diagQ (i : Fin 3) : Quaternion ℚ :=
  ⟨0,1,if i = 1 then -1 else 1,if i = 2 then -1 else 1⟩

def testQ (q : Quaternion ℚ) (g : Fin 64) : Bool :=
  decide ((step g q).re^2 = (step (reverseGate g) q).re^2)

theorem test_eq (q : Quaternion ℚ) (g : Fin 64) :
    testQ q g = true ↔ agrees q g := by simp [testQ,criterion]

theorem split_gate : ∀ g : Fin 64,
    ((∀ i, testQ (basis i) g = true) ∨
      ((∀ i, testQ (diagQ i) g = true) ∧ testQ (spin 0) g = true)) ∧
    (∃ i, testQ (basis i) g = true) ∧ (∃ i, testQ (diagQ i) g = true) := by
  decide +kernel

theorem pair (a b : Fin 64) :
    ∃ q : Quaternion ℚ, Quaternion.normSq q = 1 ∧ agrees q a ∧ agrees q b ∧
      ¬ ∀ g, agrees q g := by
  have bad : ∀ i, Quaternion.normSq (basis i) = 1 ∧ ∃ g, testQ (basis i) g = false := by
    decide +kernel
  have pick (i : Fin 3) (ha : testQ (basis i) a) (hb : testQ (basis i) b) :
      ∃ q : Quaternion ℚ, Quaternion.normSq q = 1 ∧ agrees q a ∧ agrees q b ∧
        ¬ ∀ g, agrees q g := by
    obtain ⟨hn,g,hg⟩ := bad i
    exact ⟨basis i,hn,(test_eq _ _).mp ha,(test_eq _ _).mp hb,
      fun h => Bool.false_ne_true (hg.symm.trans ((test_eq _ _).mpr (h g)))⟩
  rcases (split_gate a).1 with ha|ha
  · obtain ⟨i,h⟩ := (split_gate b).2.1
    exact pick i (ha i) h
  rcases (split_gate b).1 with hb|hb
  · obtain ⟨i,h⟩ := (split_gate a).2.1
    exact pick i h (hb i)
  exact ⟨spin 0,by decide +kernel,(test_eq _ _).mp ha.2,(test_eq _ _).mp hb.2,
    fun h => (show testQ (spin 0) 7 ≠ true by decide +kernel) ((test_eq _ _).mpr (h 7))⟩

theorem triple (a b c : Fin 64) :
    ∃ q : Quaternion ℚ, (Quaternion.normSq q = 1 ∨ Quaternion.normSq q = 3) ∧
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
    · exact ⟨_,Or.inl (ax i).1,x,y,z,(ax i).2⟩
    · exact ⟨_,Or.inr (dg i).1,x,y,z,(dg i).2⟩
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

noncomputable section

def liftQ (q : Quaternion ℚ) (t : ℝ) : Quaternion ℝ :=
  ⟨t*q.re,t*q.imI,t*q.imJ,t*q.imK⟩

theorem transfer (q : Quaternion ℚ) (t : ℝ) (ht : t ≠ 0) (g : Fin 64) :
    scalarTest (liftQ q t) g ↔ testQ q g = true := by
  have rev : ∀ g : Fin 64,
      (spin ((reverseGate g).val / 8)).re = 1/2 ∧
      (spin ((reverseGate g).val / 8)).imI = -(spin (g.val / 8)).imI ∧
      (spin ((reverseGate g).val / 8)).imJ = -(spin (g.val / 8)).imJ ∧
      (spin ((reverseGate g).val / 8)).imK = -(spin (g.val / 8)).imK := by decide +kernel
  have ra : spin ((reverseGate g).val / 8) = star (spin (g.val / 8)) :=
    by
      apply Quaternion.ext <;> simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
      · rfl
      · exact (rev g).2.1
      · exact (rev g).2.2.1
      · exact (rev g).2.2.2
  have rb : spin ((reverseGate g).val % 8) = star (spin (g.val % 8)) := by
    have h : ∀ j : Fin 64, (spin ((reverseGate j).val % 8)).imI = -(spin (j.val % 8)).imI ∧
      (spin ((reverseGate j).val % 8)).imJ = -(spin (j.val % 8)).imJ ∧
      (spin ((reverseGate j).val % 8)).imK = -(spin (j.val % 8)).imK := by decide +kernel
    apply Quaternion.ext <;> simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]
    · rfl
    · exact (h g).1
    · exact (h g).2.1
    · exact (h g).2.2
  have L : (realSpin (g.val / 8) * liftQ q t * star (realSpin (g.val % 8))).re =
      t * ((step g q).re : ℝ) := by
    simp [step,realSpin,spin,liftQ]
    ring
  have R : (star (realSpin (g.val / 8)) * liftQ q t * realSpin (g.val % 8)).re =
      t * ((step (reverseGate g) q).re : ℝ) := by
    rw [step,ra,rb,star_star]
    simp [realSpin,spin,liftQ]
    ring
  unfold scalarTest
  dsimp only
  rw [L,R,mul_pow,mul_pow,mul_right_inj' (pow_ne_zero 2 ht),test_eq,criterion]
  norm_cast

theorem real_lower (a b c : Fin 64) :
    ∃ q : Quaternion ℝ, Quaternion.normSq q = 1 ∧ scalarTest q a ∧ scalarTest q b ∧
      scalarTest q c ∧ ¬ ∀ g, scalarTest q g := by
  obtain ⟨q,hn,ha,hb,hc,g,hg⟩ := triple a b c
  let t := (Real.sqrt ((Quaternion.normSq q : ℚ) : ℝ))⁻¹
  have hp : 0 < ((Quaternion.normSq q : ℚ) : ℝ) := by rcases hn with h|h <;> rw [h] <;> norm_num
  have ht : t ≠ 0 := by unfold t; positivity
  refine ⟨liftQ q t,?_,(transfer _ _ ht _).mpr ha,(transfer _ _ ht _).mpr hb,
    (transfer _ _ ht _).mpr hc,fun h => Bool.false_ne_true (hg.symm.trans
      ((transfer _ _ ht g).mp (h g)))⟩
  calc
    _ = t^2 * ((Quaternion.normSq q : ℚ) : ℝ) := by
      simp [Quaternion.normSq_def',liftQ]
      ring
    _ = 1 := by
      unfold t
      rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

#print axioms three_class
#print axioms real_four
#print axioms real_lower
end
#print axioms triple
#print axioms pair
end NativeWords.Hex
