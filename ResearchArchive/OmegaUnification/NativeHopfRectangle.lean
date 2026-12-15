import NativeHopfOptimal
namespace NativeHopfRectangle
open NativeHopfMinimax NativeHopfOptimal Finset
noncomputable section

theorem positive (s : Finset ℕ) (p : ℕ → ℝ) (h : 0 < ∑ i ∈ s, p i) :
    ∃ i ∈ s, 0 < p i := by
  by_contra! h'
  exact h.not_ge (sum_nonpos h')

theorem pair (s : Finset ℕ) (p : ℕ → ℝ)
    (hz : ∀ i, ∃ z : ℤ, p i = z) (hp : ∀ i, 0 ≤ p i)
    (h : ∑ i ∈ s, p i = 2) (a : ℕ) (ha : a ∈ s) (hu : 1 ≤ p a) :
    ∃ b ∈ s, ∀ e : ℕ → ℝ, ∑ i ∈ s, p i*e i = e a + e b := by
  let q := fun i => p i - atom a i
  have hq (i : ℕ) : 0 ≤ q i := by
    by_cases hi : a = i
    · subst i; simpa [q,atom] using hu
    · simpa [q,atom,hi] using hp i
  have u : ∑ i ∈ s, q i = 1 := by
    simp [q,atom,sum_sub_distrib,h,ha]
    norm_num
  obtain ⟨b,hb,hpos⟩ := positive s q (by rw [u]; norm_num)
  have hb1 : 1 ≤ q b := by
    obtain ⟨z,hz'⟩ := hz b
    have hi : ∃ k : ℤ, q b = k := by
      by_cases e : a = b
      · exact ⟨z-1,by simp [q,atom,e,hz']⟩
      · exact ⟨z,by simp [q,atom,e,hz']⟩
    obtain ⟨k,hk⟩ := hi
    rw [hk] at hpos ⊢
    have t : (0:ℤ) < k := by exact_mod_cast hpos
    exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have v (i : ℕ) : 0 ≤ q i - atom b i := by
    by_cases hi : b = i
    · subst i; simpa [atom] using hb1
    · simpa [atom,hi] using hq i
  have z : ∑ i ∈ s, (q i - atom b i) = 0 := by simp [sum_sub_distrib,u,atom,hb]
  have eq := (sum_eq_zero_iff_of_nonneg (fun i _ => v i)).mp z
  refine ⟨b,hb,fun e => ?_⟩
  calc
    _ = ∑ i ∈ s, (atom a i + atom b i)*e i := by
      refine sum_congr rfl fun i hi => ?_
      have w := eq i hi
      unfold q at w
      rw [show p i = atom a i + atom b i by linarith]
    _ = _ := by simp [add_mul,sum_add_distrib,atom,ite_mul,ha,hb]

theorem classification (N : ℕ) (w : ℕ → ℝ) (hn : 0 < N) (hw : w 0 = 1)
    (hr : respects N w) :
    (∀ e : ℕ → ℝ, (∀ j, |e j| ≤ 1) → |readout N w (diff e)| ≤ 4) ↔
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b ≤ N+1 ∧
      ∀ e, readout N w (diff e) = e 0 - e a - e b + e (a+b) := by
  constructor
  · intro h
    obtain ⟨_,hp,hq,hm⟩ := structure_bound N w hn hw hr h
    let s := range (N+2)
    let p := fun i => max (coeff N w i) 0
    let q := fun i => max (-coeff N w i) 0
    have c : coeff N w 0 = 1 := by
      have d (j : ℕ) : diff (atom 0) j = atom 0 j := by simp [diff,atom]
      simp [coeff,readout,d,atom,mul_ite,hn,hw]
    have ip (i : ℕ) : ∃ z : ℤ, p i = z := by
      obtain ⟨z,u⟩ := integer N w hr i
      exact ⟨max z 0,by simp [p,u]⟩
    have iq (i : ℕ) : ∃ z : ℤ, q i = z := by
      obtain ⟨z,u⟩ := integer N w hr i
      exact ⟨max (-z) 0,by simp [q,u]⟩
    obtain ⟨k,hk,H⟩ := pair s p ip (fun _ => le_max_right _ _) hp 0
      (by simp [s]) (by simp [p,c])
    obtain ⟨a,ha,hu⟩ := positive s q (by change 0 < ∑ i ∈ range (N+2), max (-coeff N w i) 0
                                         rw [hq]; norm_num)
    have ha1 : 1 ≤ q a := by
      obtain ⟨z,u⟩ := iq a
      rw [u] at hu ⊢
      have t : (0:ℤ) < z := by exact_mod_cast hu
      exact_mod_cast (show (1:ℤ) ≤ z by omega)
    obtain ⟨b,hb,G⟩ := pair s q iq (fun _ => le_max_right _ _) hq a ha ha1
    have eq (e : ℕ → ℝ) : readout N w (diff e) = e 0 + e k - (e a + e b) := by
      rw [expand,← H,← G,← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold p q
      rcases le_total 0 (coeff N w i) with u|u
      · rw [max_eq_left u,max_eq_right (neg_nonpos.mpr u)]; ring
      · rw [max_eq_right u,max_eq_left (neg_nonneg.mpr u)]; ring
    have t := eq (fun i => (i:ℝ))
    rw [expand,hm,Nat.cast_zero,zero_add] at t
    have ek : k = a+b := by exact_mod_cast (sub_eq_zero.mp t.symm)
    have ha' : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp [q,c] at hu)
    have hb' : 0 < b := by
      by_contra! v
      have u := G (atom 0)
      simp [atom,mul_ite,s,Nat.eq_zero_of_le_zero v,ha'.ne,q,c] at u
    refine ⟨a,b,ha',hb',?_,fun e => ?_⟩
    · have := mem_range.mp hk
      omega
    · rw [eq,ek]; ring
  · rintro ⟨a,b,_,_,_,h⟩ e he
    rw [h,abs_le]
    constructor <;> linarith [abs_le.mp (he 0),abs_le.mp (he a),abs_le.mp (he b),
      abs_le.mp (he (a+b))]

theorem rectangle (a b : ℕ) (e : ℕ → ℝ) :
    (∑ i ∈ range a, ∑ j ∈ range b, diff e (i+j)) =
      e 0 - e a - e b + e (a+b) := by
  have row (i : ℕ) : (∑ j ∈ range b, diff e (i+j)) =
      (e i-e (i+1)) - (e (i+b)-e (i+b+1)) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ,ih,diff,Nat.add_succ]
      abel
  simp only [row]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih,Nat.succ_add]
    abel

#print axioms rectangle
#print axioms classification
end
end NativeHopfRectangle
