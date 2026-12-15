import NativeNodeReplay

namespace NativeDrive
open NativeWords Filter Finset
noncomputable section

def correctZ (p i : ℕ) (x : ℤ) :=
  if i = 0 then 0 else x - (if 0 ≤ x then 1 else -1)*2^p

def feed (S : Finset ℕ) (up : Bool) (p j : ℕ) : ℤ :=
  if j = 0 then 0 else
    inputZ S up p j + quotient up
      (64*correctZ p (j-1) (feed S up p (j-1)) -
       20*correctZ p (j-4) (feed S (!up) p (j-4)) +
       correctZ p (j-16) (feed S up p (j-16)))
termination_by j
decreasing_by all_goals omega

theorem feedback_step (S : Finset ℕ) (up : Bool) (p j : ℕ) (hj : 0 < j) :
    feed S up p j = inputZ S up p j +
      quotient up (num (feed S up) (feed S (!up)) p j) := by
  rw [feed,ite_eq_right (Nat.ne_of_gt hj)]
  rfl

theorem feedback_limit (S : Finset ℕ) (n : ℕ) :
    ∀ᶠ p in atTop, ∀ j, 0 < j → j ≤ n →
      resolved (signal S j) (scaled (feed S false) p j) (scaled (feed S true) p j) :=
  node_prefix_resolved S _ _ (feedback_step S false) (feedback_step S true) n

def cellR (S : Finset ℕ) (j : ℕ) (w : ℕ → ℕ) :=
  ∑ k ∈ Ioc (j^2) ((j+1)^2), primeMass S k*w k/(2*(j:ℝ)+1)/128

theorem cell_box (S : Finset ℕ) (j : ℕ) (w : ℕ → ℕ) (p : ℕ) :
    normalized p (cellZ S false j w p) ≤ cellR S j w ∧
    cellR S j w ≤ normalized p (cellZ S true j w p) := by
  classical
  have h (k : ℕ) (hk : k ∈ Ioc (j^2) ((j+1)^2)) :
      normalized p (contribution S false p j k (w k)) ≤ primeMass S k*w k/(2*(j:ℝ)+1)/128 ∧
      primeMass S k*w k/(2*(j:ℝ)+1)/128 ≤ normalized p (contribution S true p j k (w k)) := by
    have hp : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hk).1
    unfold contribution primeMass
    rw [ArithmeticFunction.vonMangoldt_apply]
    by_cases hs : k ∈ S
    · simp [hs,normalized]
    by_cases ht : IsPrimePow k
    · simp only [hs,ht,↓reduceIte]
      rw [show Real.log k.minFac / (k:ℝ)*w k/(2*(j:ℝ)+1)/128 =
          Real.log k.minFac*((w k:ℝ)/↑(128*k*(2*j+1):ℕ)) by
            push_cast
            simp only [div_eq_mul_inv,mul_inv_rev]
            ring]
      exact (weight_bounds _ _ _ p (Nat.minFac_pos _) (by positivity)).1
    · simp [hs,ht,normalized]
  unfold cellR cellZ
  have hs (f : ℕ → ℤ) : normalized p (∑ k ∈ Ioc (j^2) ((j+1)^2), f k) =
      ∑ k ∈ Ioc (j^2) ((j+1)^2), normalized p (f k) := by
    simp only [normalized,Int.cast_sum,div_eq_mul_inv,sum_mul]
  rw [hs,hs]
  exact ⟨sum_le_sum fun k hk => (h k hk).1,sum_le_sum fun k hk => (h k hk).2⟩

theorem input_box (S : Finset ℕ) (p j : ℕ) (hj : 0 < j) :
    scaled (inputZ S false) p j ≤ primeInput S j ∧
    primeInput S j ≤ scaled (inputZ S true) p j := by
  let a := fun k : ℕ => k-(j-1)^2
  let b := fun k : ℕ => (j+1)^2-k
  have t := (cell_limit S false (j-1) a).add (cell_limit S false j b)
  have eq : primeInput S j = cellR S (j-1) a + cellR S j b := by
    apply tendsto_nhds_unique (input_limit S false j hj)
    simpa only [scaled,inputZ,normalized,Int.cast_add,add_div,cellR,a,b] using t
  rw [eq]
  have ha := cell_box S (j-1) a p
  have hb := cell_box S j b p
  simpa only [scaled,inputZ,normalized,Int.cast_add,add_div,a,b] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

def accepted (S : Finset ℕ) (p n : ℕ) : Prop :=
  ∀ j, 0 < j → j ≤ n → 0 ≤ feed S false p j ∨ feed S true p j < 0

theorem scale_sign (u : ZStream) (p j : ℕ) :
    0 ≤ scaled u p j ↔ 0 ≤ u p j := by
  unfold scaled normalized
  rw [le_div_iff₀ (by positivity),zero_mul]
  norm_cast

theorem feedback_sound (S : Finset ℕ) (p n : ℕ) (h : accepted S p n) (j : ℕ) (hn : j ≤ n) :
    let l := scaled (feed S false) p
    let u := scaled (feed S true) p
    (state l j ≤ bitState (primeInput S) j ∧ bitState (primeInput S) j ≤ state u j) ∧
    (0 < j → resolved (signal S j) (l j) (u j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hz : j = 0
    · subst j
      rw [bitState]
      simp [state]
    have hj : 0 < j := by omega
    obtain ⟨a,A⟩ := (ih (j-1) (by omega) (by omega)).1
    obtain ⟨b,B⟩ := (ih (j-4) (by omega) (by omega)).1
    obtain ⟨c,C⟩ := (ih (j-16) (by omega) (by omega)).1
    obtain ⟨x,y⟩ := input_box S p j hj
    have hl := step_cast false (inputZ S false) (feed S false) (feed S true) p j
      (feedback_step S false p j hj)
    have hu := step_cast true (inputZ S true) (feed S true) (feed S false) p j
      (feedback_step S true p j hj)
    unfold mix effective at hl hu
    have lo : scaled (feed S false) p j ≤ signal S j := by
      unfold signal drive
      linarith only [hl,x,a,B,c,(sided p (num (feed S false) (feed S true) p j)).2.1]
    have hi : signal S j ≤ scaled (feed S true) p j := by
      unfold signal drive
      linarith only [hu,y,A,b,C,(sided p (num (feed S true) (feed S false) p j)).2.2.1]
    have hs : bitState (primeInput S) j = signal S j - bitSign (signal S j) := by
      rw [bitState,ite_eq_right hz]
      rfl
    dsimp only
    rw [hs]
    rcases h j hj hn with hp|hp
    · have l := (scale_sign _ _ _).mpr hp
      have v := l.trans lo
      have u := v.trans hi
      refine ⟨?_,fun _ => Or.inl ⟨v,l,u⟩⟩
      simp only [state,hz,bitSign,l,v,u,↓reduceIte]
      exact ⟨sub_le_sub lo le_rfl,sub_le_sub hi le_rfl⟩
    · have u := lt_of_not_ge (mt (scale_sign _ _ _).mp (not_le.mpr hp))
      have v := hi.trans_lt u
      have l := lo.trans_lt v
      refine ⟨?_,fun _ => Or.inr ⟨v,l,u⟩⟩
      simp only [state,hz,bitSign,not_le.mpr l,not_le.mpr v,not_le.mpr u,↓reduceIte]
      exact ⟨sub_le_sub lo le_rfl,sub_le_sub hi le_rfl⟩

#print axioms feedback_sound
theorem eventual_accept (S : Finset ℕ) (n : ℕ) : ∀ᶠ p in atTop, accepted S p n := by
  filter_upwards [feedback_limit S n] with p hp
  intro j hj hn
  rcases hp j hj hn with h|h
  · exact Or.inl ((scale_sign _ _ _).mp h.2.1)
  · exact Or.inr (lt_of_not_ge (mt (scale_sign _ _ _).mpr (not_le.mpr h.2.2)))

def totalZ (S : Finset ℕ) (p m : ℕ) : ℤ :=
  128 * ∑ i ∈ range m, if 0 ≤ feed S false p (i+1) then (1:ℤ) else -1

theorem total_exact (S : Finset ℕ) (p n : ℕ) (h : accepted S p n) (m : ℕ) (hm : m ≤ n) :
    (totalZ S p m : ℝ) = primeReading S m := by
  unfold totalZ primeReading
  rw [Int.cast_mul,Int.cast_sum]
  norm_num only [Int.cast_ofNat]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hj : i+1 ≤ n := (mem_range.mp hi).trans_le hm
  change _ = bitSign (signal S (i+1))
  rcases (feedback_sound S p n h (i+1) hj).2 (by omega) with a|a
  · simp [bitSign,a.1,(scale_sign _ _ _).mp a.2.1]
  · simp [bitSign,not_le.mpr a.1,mt (scale_sign _ _ _).mpr (not_le.mpr a.2.1)]

#print axioms total_exact
#print axioms eventual_accept
#print axioms feedback_limit
end
end NativeDrive
