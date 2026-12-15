import NativeSlotAxisGrid
namespace NativeSlotPairGrid
open Real NativeSlotAxisGrid NativeSlotOneAxis NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotIsolatedHit NativeSlotCycle NativeSlotHeightLaw
noncomputable section

abbrev Pair (N : ℕ) := Fin 18 × Fin 18 × Fin (N+1) × Fin (N+1)

def candidate {N : ℕ} (r : Pair N) : ℝ :=
  let i := r.1
  let j := r.2.1
  let a := log r.2.2.1.val
  let b := log r.2.2.2.val
  let h := (a-b)/((i.val:ℝ)-j.val)
  let y := a-i.val*h
  if i = j then i.val else scan y h 0 / projected y h

theorem encodePair (N : ℕ) (y h : ℝ) (q : 0 ≤ h) (cap : exp (y+17*h) ≤ N)
    (nz : projected y h ≠ 0) :
    ∃ m : Pair N, candidate m = scan y h 0 / projected y h := by
  have get (i : Fin 18) (a : Hit y h i) : ∃ m : Fin (N+1), log m.val = y+i.val*h := by
    obtain ⟨m,e,_⟩ := a
    have hi : (i.val:ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    have b : (m:ℝ) ≤ N := e ▸ (le_trans (exp_le_exp.mpr (by gcongr)) cap :
      exp (y+i.val*h) ≤ N)
    refine ⟨⟨m,Nat.lt_succ_of_le (by exact_mod_cast b)⟩,?_⟩
    dsimp
    rw [← e,log_exp]
  have ex : ∃ i, Hit y h i := by
    by_contra! no
    have z (i : Fin 18) := not_ne_iff.mp (mt (support y h i).mp (no i))
    exact nz (by simp [projected,z])
  obtain ⟨i,hi⟩ := ex
  obtain ⟨m,hm⟩ := get i hi
  by_cases more : ∃ j, Hit y h j ∧ i ≠ j
  · obtain ⟨j,hj,ne⟩ := more
    obtain ⟨n,hn⟩ := get j hj
    have r : (i.val:ℝ)-j.val ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show i.val ≠ j.val from fun e => ne (Fin.ext e)))
    refine ⟨(i,j,m,n),?_⟩
    simp only [candidate,hm,hn,ite_eq_right ne]
    rw [show (y+i.val*h-(y+j.val*h))/((i.val:ℝ)-j.val) = h by
          rw [div_eq_iff r]; ring,add_sub_cancel_right]
  refine ⟨(i,i,m,m),?_⟩
  simp only [candidate,ite_true]
  symm
  rw [div_eq_iff nz]
  unfold scan projected
  have z (j : Fin 18) (ne : j ≠ i) : atom (y+j.val*h) = 0 :=
    not_ne_iff.mp (mt (support y h j).mp (fun a => more ⟨j,a,Ne.symm ne⟩))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by rw [z j ne]; ring),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by rw [z j ne]; ring),
      sub_zero,abs_of_nonneg (Nat.cast_nonneg _)]
  ring

theorem count (N : ℕ) : Fintype.card (Pair N) = 324*(N+1)^2 := by
  simp [Pair]
  ring


theorem bounded (rh : RiemannHypothesis) (N : ℕ) :
    ∃ j : Fin (Fintype.card (Pair N) + 1), ∀ y h : ℝ, 0 < y → 0 < h →
      exp (y+17*h) ≤ N →
      |projected y h| ≤ 2*|scan y h (NativeSlotAxisGrid.slope j)| ∧
      (scan y h (NativeSlotAxisGrid.slope j) = 0 ↔ ∀ i, ¬ Hit y h i) := by
  obtain ⟨j,hj⟩ := grid (@candidate N)
  refine ⟨j,?_⟩
  intro y h p q cap
  have hc : NativeSlotAxisGrid.slope j ≤ 0 := by unfold NativeSlotAxisGrid.slope; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have margin : |projected y h| ≤ 2*|scan y h (NativeSlotAxisGrid.slope j)| := by
    by_cases a : projected y h = 0
    · rw [a,abs_zero]; positivity
    obtain ⟨m,hm⟩ := encodePair N y h q.le cap a
    have u := mul_le_mul_of_nonneg_right (hj m) (abs_nonneg (projected y h))
    rw [hm,← abs_mul,sub_mul,div_mul_cancel₀ _ a,← affine y h _ hc] at u
    linarith
  refine ⟨margin,?_⟩
  have test (d : ℝ) :
      DifferentiableAt ℝ (fun t => full (y-d*t) (h+t)) 0 ↔ scan y h d = 0 := by
    obtain ⟨l,a,b⟩ := measure rh y h d p q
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
    rw [Set.Iic_union_Ici,hasDerivWithinAt_univ] at r
    exact r.differentiableAt
  have zero := test 0
  simp only [zero_mul,sub_zero] at zero

  rw [← NativeSlotTwoAxes.axes rh y h p q,criterion rh y h p q.le,zero]
  constructor
  · intro e
    rw [e,abs_zero,mul_zero] at margin
    have z := abs_nonpos_iff.mp margin
    rw [affine y h _ hc,z,mul_zero,sub_zero] at e
    exact ⟨z,e⟩
  rintro ⟨a,b⟩
  rw [affine y h _ hc,a,b,mul_zero,sub_zero]

#print axioms count
#print axioms encodePair
#print axioms bounded
end
end NativeSlotPairGrid
