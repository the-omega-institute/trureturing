import NativeDyadic
namespace NativeHopfPersistence
open NativeWords Finset
noncomputable section

def err (S : Finset ℕ) := bitPrefix (primeInput S) (bitState (primeInput S))
def symbol (S : Finset ℕ) (i : ℕ) :=
  bitSign (drive (primeInput S) (bitState (primeInput S)) (i+1))

theorem control (S : Finset ℕ) (n h : ℕ) (hn : h ≤ n) :
    |symmetricMean (err S) n h| ≤ 4*(480/45)/(h:ℝ)^2 := by
  have hb : ∀ j, 0 < j → |primeInput S j| ≤ 9/128 := by
    intro j hj
    obtain ⟨a,b⟩ := node_bound S j hj
    unfold primeInput
    rw [abs_of_nonneg (by positivity)]
    linarith
  have he := drive_state_bound (primeInput S) (bitState (primeInput S))
    (by rw [bitState, ite_eq_left rfl]) hb (bitState_step _)
  rw [err,prefix_diff _ _ (bitState_step _)]
  apply feedback_bound _ _ _ _ _ hn
  intro j
  rw [shiftedQ,abs_neg]
  exact filterQ_bound _ he _

theorem constant_gap (S T : Finset ℕ) (n h : ℕ) (hh : 0 < h) (hn : h ≤ n)
    (d : ℝ) (hd : ∀ m, n-h ≤ m → m ≤ n+h → err S m - err T m = d) :
    |d| ≤ 8*(480/45)/(h:ℝ)^2 := by
  have e : symmetricMean (err S) n h - symmetricMean (err T) n h = d := by
    rw [symmetricMean,symmetricMean,← sub_div,← sum_sub_distrib]
    have row (i : ℕ) (hi : i ∈ range h) :
        (∑ j ∈ range h, err S (n+i-j)) - (∑ j ∈ range h, err T (n+i-j)) = (h:ℝ)*d := by
      rw [← sum_sub_distrib]
      have a (j : ℕ) (hj : j ∈ range h) : err S (n+i-j)-err T (n+i-j) = d := by
        simp only [mem_range] at hi hj
        apply hd <;> omega
      rw [sum_congr rfl a,sum_const,card_range,nsmul_eq_mul]
    rw [sum_congr rfl row,sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [← e]
  apply (abs_sub _ _).trans
  apply (add_le_add (control S n h hn) (control T n h hn)).trans
  exact le_of_eq (by ring)

theorem offset (S : Finset ℕ) (p m : ℕ) (hp : 0 < p) (hm : p ≤ m) :
    ∃ z : ℤ, err S m - err (insert p S) m = (z:ℝ) - primeMass S p/128 := by
  have sq : p ≤ m^2 := by nlinarith
  have point (k : ℕ) : primeMass S k - primeMass (insert p S) k =
      if p = k then primeMass S p else 0 := by
    by_cases e : p = k
    · subst k; simp [primeMass]
    · simp [primeMass,e,Ne.symm e]
  have a : squareMass S m - squareMass (insert p S) m = primeMass S p := by
    rw [squareMass,squareMass,← sum_sub_distrib]
    simp only [point,sum_ite_eq,mem_Ioc, hp,sq,and_self,ite_true]
  have b : leftTail S m = leftTail (insert p S) m := by
    unfold leftTail
    apply sum_congr rfl
    intro k hk
    have t : k ≠ p := ne_of_gt (lt_of_le_of_lt sq (mem_Ioc.mp hk).1)
    simp [primeMass,t]
  have int (R : Finset ℕ) : ∃ z : ℤ, primeReading R m = 128*(z:ℝ) := by
    refine ⟨∑ i ∈ range m, (if 0 ≤ drive (primeInput R) (bitState (primeInput R)) (i+1)
      then (1:ℤ) else -1),?_⟩
    simp [primeReading,bitSign]
  obtain ⟨u,hu⟩ := int S
  obtain ⟨v,hv⟩ := int (insert p S)
  refine ⟨u-v,?_⟩
  rw [Int.cast_sub]
  unfold err
  linarith [reading_split S m,reading_split (insert p S) m]

theorem persistent (S : Finset ℕ) (p N h : ℕ) (hp : 0 < p) (hn : p ≤ N)
    (hh : 0 < h) (hu : primeMass S p ≤ 64)
    (large : 8*(480/45)/(h:ℝ)^2 < primeMass S p/128) :
    ∃ i, N ≤ i ∧ i < N+2*h ∧ symbol S i ≠ symbol (insert p S) i := by
  by_contra! eq
  let T := insert p S
  have same (i : ℕ) (hi : N ≤ i) : primeInput S (i+1) = primeInput T (i+1) := by
    have hq : p ≤ i^2 := by nlinarith
    have tail (m : ℕ) (hm : p ≤ m^2) : leftTail S m = leftTail T m := by
      unfold leftTail
      apply sum_congr rfl
      intro k hk
      have t : k ≠ p := ne_of_gt (lt_of_le_of_lt hm (mem_Ioc.mp hk).1)
      simp [primeMass,T,t]
    unfold primeInput nodeMass
    rw [Nat.add_sub_cancel,tail i hq,tail (i+1) (by nlinarith)]
    have e : (∑ k ∈ Ioc (i^2) ((i+1)^2), primeMass S k) =
        ∑ k ∈ Ioc (i^2) ((i+1)^2), primeMass T k := by
      apply sum_congr rfl
      intro k hk
      have t : k ≠ p := ne_of_gt (lt_of_le_of_lt hq (mem_Ioc.mp hk).1)
      simp [primeMass,T,t]
    rw [e]
  have step (R : Finset ℕ) (m : ℕ) :
      err R (m+1) = err R m + (symbol R m - primeInput R (m+1)) := by
    unfold err bitPrefix
    rw [sum_range_succ]
    rfl
  have flat (m : ℕ) (hm : N ≤ m) (hb : m ≤ N+2*h) :
      err S m - err T m = err S N - err T N := by
    induction m,hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [step,step T,eq m hm (by omega),same m hm]
      change err S m + (symbol T m - _) - _ = _
      rw [add_sub_add_right_eq_sub]
      exact ih (by omega)
  have b := constant_gap S T (N+h) h hh (by omega) (err S N - err T N)
    (fun m l u => flat m (by omega) (by omega))
  obtain ⟨z,hz⟩ := offset S p N hp hn
  unfold T at b
  rw [hz] at b
  rcases le_or_gt z 0 with t|t
  · have tz : (z:ℝ) ≤ 0 := by exact_mod_cast t
    linarith [abs_le.mp b]
  · have tz : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith [abs_le.mp b]

theorem prime_gap (S : Finset ℕ) (p N h : ℕ) (hp : p.Prime) (hs : p ∉ S)
    (hn : p ≤ N) (hh : 0 < h)
    (large : 32768*(p:ℝ) < 3*(h:ℝ)^2*Real.log p) :
    ∃ i, N ≤ i ∧ i < N+2*h ∧ symbol S i ≠ symbol (insert p S) i := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have eq : primeMass S p = Real.log p / p := by
    simp [primeMass,hs,ArithmeticFunction.vonMangoldt_apply_prime hp]
  apply persistent S p N h hp.pos hn hh
  · rw [eq, div_le_iff₀ pp]
    linarith [Real.log_le_sub_one_of_pos pp]
  · rw [eq]
    field_simp
    linarith

#print axioms prime_gap
#print axioms persistent
end
end NativeHopfPersistence
