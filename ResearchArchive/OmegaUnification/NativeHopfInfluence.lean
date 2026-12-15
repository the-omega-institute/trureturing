import NativeHopfBridge
namespace NativeHopfInfluence
open NativeWords NativeHopfQuadrature NativeHopfFinitePhase NativeHopfLogPhase
open NativeHopfBridge NativeHopfTwoSides Quaternion Real
noncomputable section

def weight (d i k : ℕ) : ℝ :=
  if i ≤ k then (-1:ℝ)^(k-i)*d.choose (k-i) else 0

def coeff (d j k : ℕ) := weight d 0 k - weight d j k

theorem pascal (d i k : ℕ) :
    weight (d+1) i k = weight d i k - weight d (i+1) k := by
  by_cases h : k < i
  · simp [weight,show ¬ i ≤ k by omega,show ¬ i+1 ≤ k by omega]
  by_cases e : k = i
  · subst k; simp [weight]
  simp only [weight,ite_eq_left (show i ≤ k by omega),ite_eq_left (show i+1 ≤ k by omega)]
  rw [show k-i = (k-(i+1))+1 by omega,Nat.choose_succ_succ,pow_succ,Nat.cast_add]
  ring

def raw (f : ℕ → ℝ) := view f (fun _ => 0) (fun _ => 0) (fun _ => 1)

def fold (x : ℝ) := 128*arcsin (sin (π*x/128))/π

theorem formula (d n : ℕ) (a : ℕ → ℕ) (f : ℕ → ℝ) :
    bridge d a (raw f) n = fold (change a (delta2^[d] f) n) := by
  have e (r : ℕ) : turn^[r] (raw f) = raw (delta2^[r] f) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      unfold raw
      rw [step _ _ _ _ (fun _ => map_one _),
        show delta2 (fun _ => 0) = fun _ => 0 by funext m; simp [delta2]]
  simp only [bridge,e]
  simp only [raw,view,coordinates _ _ (map_one _),add_zero,← sin_sub,fold,change]
  rw [mul_sub,sub_div]

theorem sensitivity (d n k : ℕ) (hn : 0 < n) (a : ℕ → ℕ)
    (f g : ℕ → ℝ) (h : ∀ m, m ≠ 2^k*n → f m = g m) :
    change a (delta2^[d] f) n - change a (delta2^[d] g) n =
    coeff d (a n) k * (f (2^k*n)-g (2^k*n)) := by
  have t (r i : ℕ) :
      delta2^[r] f (2^i*n) - delta2^[r] g (2^i*n) =
      weight r i k * (f (2^k*n)-g (2^k*n)) := by
    induction r generalizing i with
    | zero =>
      by_cases e : i = k
      · subst i; simp [weight]
      have ne : 2^i*n ≠ 2^k*n := fun q => e
        ((pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective (Nat.eq_of_mul_eq_mul_right hn q))
      have z : weight 0 i k = 0 := by
        unfold weight
        split
        · rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k-i)]
          simp
        · rfl
      simp [z,h _ ne]
    | succ r ih =>
      have v := ih (i+1)
      rw [pow_succ',mul_assoc] at v
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',delta2,delta2,pascal]
      linarith [ih i]
  have u := t d 0
  rw [pow_zero,one_mul] at u
  unfold change jump coeff
  linarith [t d (a n)]

theorem linear (x : ℝ) (hx : |x| ≤ 64) : fold x = x := by
  have l := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 pi_pos.le
  have u := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 pi_pos.le
  rw [fold,arcsin_sin (by linarith) (by linarith)]
  field_simp

theorem essential (d n k : ℕ) (hn : 0 < n) (a : ℕ → ℕ) (ε : ℝ) (he : 0 < ε) :
    coeff d (a n) k ≠ 0 ↔
      ∃ f g : ℕ → ℝ, (∀ m, |f m| ≤ ε ∧ |g m| ≤ ε) ∧
        (∀ m, m ≠ 2^k*n → f m = g m) ∧
        bridge d a (raw f) n ≠ bridge d a (raw g) n := by
  constructor
  · intro hc
    let c := coeff d (a n) k
    have cp : 0 < |c| := abs_pos.mpr hc
    let t := min ε (64/|c|)
    have tp : 0 < t := by unfold t; positivity
    have b : |c*t| ≤ 64 := by
      rw [abs_mul,abs_of_pos tp,mul_comm]
      exact (le_div_iff₀ cp).mp (min_le_right _ _)
    let f := fun m : ℕ => if m = 2^k*n then t else 0
    let g := fun _ : ℕ => (0:ℝ)
    have h (m : ℕ) (hm : m ≠ 2^k*n) : f m = g m := by simp [f,g,hm]
    refine ⟨f,g,?_,h,?_⟩
    · intro m
      refine ⟨?_,by simpa [g] using he.le⟩
      unfold f
      split
      · rw [abs_of_pos tp]; exact min_le_left _ _
      · simpa using he.le
    have z (r : ℕ) : delta2^[r] g = g := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [Function.iterate_succ_apply',ih]
        funext m
        simp [delta2,g]
    have e := sensitivity d n k hn a f g h
    rw [z,show change a g n = 0 by simp [change,g],sub_zero,
      show f (2^k*n) = t by simp [f],show g (2^k*n) = 0 by rfl,sub_zero] at e
    rw [formula,formula,z,e,show change a g n = 0 by simp [change,g],
      linear _ b,linear 0 (by norm_num)]
    exact mul_ne_zero hc tp.ne'
  · rintro ⟨f,g,_,h,v⟩ eq
    have t := sensitivity d n k hn a f g h
    rw [eq,zero_mul] at t
    apply v
    rw [formula,formula,sub_eq_zero.mp t]

theorem separated (d j k : ℕ) (hj : d < j) :
    coeff d j k ≠ 0 ↔ k ≤ d ∨ (j ≤ k ∧ k ≤ j+d) := by
  by_cases h : j ≤ k
  · have e := Nat.choose_eq_zero_of_lt (show d < k by omega)
    simp [coeff,weight,h,e,Nat.choose_eq_zero_iff]
    omega
  · simp [coeff,weight,h,Nat.choose_eq_zero_iff]

theorem mirror (d j k : ℕ) (hj : Even j) (hk : j ≤ k) (hm : 2*k = d+j) :
    coeff d j k = 0 := by
  have e : (-1:ℝ)^k = (-1:ℝ)^(k-j) := by
    calc
      _ = (-1:ℝ)^((k-j)+j) := by rw [Nat.sub_add_cancel hk]
      _ = _ := by rw [pow_add,hj.neg_one_pow,mul_one]
  have t : d.choose (k-j) = d.choose k := by
    rw [show k-j = d-k by omega,Nat.choose_symm (by omega : k ≤ d)]
  simp [coeff,weight,hk,t,e]

#print axioms mirror
#print axioms essential
#print axioms separated
#print axioms sensitivity
end
end NativeHopfInfluence
