import NativeSlotPairGrid
namespace NativeSlotAbsoluteGrid
open Real NativeSlotPairGrid NativeSlotProjectedCorner NativeSlotDirectional
open NativeSlotIsolatedHit NativeSlotCycle
noncomputable section

def amplitude (c : ℝ) {N : ℕ} (r : Pair N) : ℝ :=
  let i := r.1
  let j := r.2.1
  let a := log r.2.2.1.val
  let b := log r.2.2.2.val
  let h := (a-b)/((i.val:ℝ)-j.val)
  let y := a-i.val*h
  if i = j then atom a * |(i.val:ℝ)-c| * alt i / 18 else scan y h c

theorem encodeAmplitude (c : ℝ) (N : ℕ) (y h : ℝ) (q : 0 ≤ h) (cap : exp (y+17*h) ≤ N)
    (ex : ∃ i, Hit y h i) :
    ∃ m : Pair N, amplitude c m = scan y h c := by
  have get (i : Fin 18) (a : Hit y h i) : ∃ m : Fin (N+1), log m.val = y+i.val*h := by
    obtain ⟨m,e,_⟩ := a
    have hi : (i.val:ℝ) ≤ 17 := by exact_mod_cast (show i.val ≤ 17 by omega)
    have b : (m:ℝ) ≤ N := e ▸ (le_trans (exp_le_exp.mpr (by gcongr)) cap :
      exp (y+i.val*h) ≤ N)
    refine ⟨⟨m,Nat.lt_succ_of_le (by exact_mod_cast b)⟩,?_⟩
    dsimp
    rw [← e,log_exp]
  obtain ⟨i,hi⟩ := ex
  obtain ⟨m,hm⟩ := get i hi
  by_cases more : ∃ j, Hit y h j ∧ i ≠ j
  · obtain ⟨j,hj,ne⟩ := more
    obtain ⟨n,hn⟩ := get j hj
    have r : (i.val:ℝ)-j.val ≠ 0 := sub_ne_zero.mpr (by
      exact_mod_cast (show i.val ≠ j.val from fun e => ne (Fin.ext e)))
    refine ⟨(i,j,m,n),?_⟩
    simp only [amplitude,hm,hn,ite_eq_right ne]
    rw [show (y+i.val*h-(y+j.val*h))/((i.val:ℝ)-j.val) = h by
          rw [div_eq_iff r]; ring,add_sub_cancel_right]
  refine ⟨(i,i,m,m),?_⟩
  simp only [amplitude,ite_true,hm]
  unfold scan
  have z (j : Fin 18) (ne : j ≠ i) : atom (y+j.val*h) = 0 :=
    not_ne_iff.mp (mt (support y h j).mp (fun a => more ⟨j,a,Ne.symm ne⟩))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => by rw [z j ne]; ring)]

def weight (x : ℝ) := if x = 0 then 1 else |x|

theorem margin (N : ℕ) (c : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ m : Pair N, amplitude c m ≠ 0 → d ≤ |amplitude c m| := by
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Pair N))
    (fun m => weight (amplitude c m)) Finset.univ_nonempty
  refine ⟨weight (amplitude c k),?_,?_⟩
  · unfold weight
    split
    · norm_num
    next e => exact abs_pos.mpr e
  intro m hm
  simpa only [weight,ite_eq_right hm] using hk m (Finset.mem_univ m)

theorem robust (rh : RiemannHypothesis) (N : ℕ) :
    ∃ j : Fin (Fintype.card (Pair N) + 1), ∃ ε : ℝ, 0 < ε ∧
      ∀ y h v : ℝ, 0 < y → 0 < h → exp (y+17*h) ≤ N →
        |v - scan y h (NativeSlotAxisGrid.slope j)| < ε →
        ((∃ i, Hit y h i) ↔ ε < |v|) := by
  obtain ⟨j,hj⟩ := NativeSlotPairGrid.bounded rh N
  obtain ⟨d,hd,low⟩ := margin N (NativeSlotAxisGrid.slope j)
  refine ⟨j,d/2,by positivity,?_⟩
  intro y h v p q cap err
  have eq := (hj y h p q cap).2
  constructor
  · intro ex
    obtain ⟨m,hm⟩ := encodeAmplitude (NativeSlotAxisGrid.slope j) N y h q.le cap ex
    have nz : amplitude (NativeSlotAxisGrid.slope j) m ≠ 0 := by
      rw [hm]
      exact fun e => ex.elim (fun i a => eq.mp e i a)
    have r := low m nz
    rw [hm] at r
    have t := abs_sub_abs_le_abs_sub (scan y h (NativeSlotAxisGrid.slope j)) v
    rw [abs_sub_comm (scan y h (NativeSlotAxisGrid.slope j))] at t
    linarith
  intro large
  by_contra! no
  rw [eq.mpr no,sub_zero] at err
  exact large.not_ge err.le

#print axioms robust
end
end NativeSlotAbsoluteGrid
