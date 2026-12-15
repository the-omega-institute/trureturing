import NativeLogLoop

namespace NativeDrive
open Real Filter Finset
open scoped Topology

def ratioI (a b p : ℕ) : ℤ × ℤ :=
  let x := a-b
  let y := a+b
  let n := stop x y p
  (bottom x y p n, topL x y p n)

def logI (q p : ℕ) : ℤ × ℤ :=
  let e := Nat.log 2 q
  let t := ratioI 2 1 p
  let r := ratioI q (2^e) p
  (r.1 + e*t.1, r.2 + e*t.2)

noncomputable def scaledInt (p : ℕ) (i : ℤ) : ℝ := (i:ℝ)/2^p

theorem logI_bounds (q p : ℕ) (hq : 0 < q) :
    let l := scaledInt p (logI q p).1
    let u := scaledInt p (logI q p).2
    (l ≤ log q ∧ log q ≤ u) ∧
    u-l ≤ (1+(Nat.log 2 q:ℝ))*((p+2:ℝ)/2^p) := by
  let e := Nat.log 2 q
  have hl : 2^e ≤ q := Nat.pow_log_le_self 2 hq.ne'
  have hu : q ≤ 2*2^e := by
    simpa only [pow_succ',e] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hx : log (q:ℝ) = log ((q:ℝ)/↑(2^e:ℕ)) + e*log 2 := by
    rw [log_div (by positivity) (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow]
    ring
  obtain ⟨⟨a,b⟩,c⟩ := loop_bounds q (2^e) p (by positivity) hl hu
  obtain ⟨⟨d,f⟩,g⟩ := loop_bounds 2 1 p (by decide) (by decide) (by decide)
  simp only [Nat.cast_one,div_one,Nat.cast_ofNat] at d f
  have he : 0 ≤ (e:ℝ) := by positivity
  simp only [scaledInt,logI,ratioI,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    add_div,mul_div_assoc,hx]
  exact ⟨⟨add_le_add a (mul_le_mul_of_nonneg_left d he),
    add_le_add b (mul_le_mul_of_nonneg_left f he)⟩,by
      unfold e at *
      rw [add_div] at c g
      linarith only [c,mul_le_mul_of_nonneg_left g he]⟩

def weightI (q w d p : ℕ) : ℤ × ℤ :=
  let t := logI q p
  (t.1*w/(d:ℤ), - ((-(t.2*w))/(d:ℤ)))

theorem weight_bounds (q w d p : ℕ) (hq : 0 < q) (hd : 0 < d) :
    let l := scaledInt p (weightI q w d p).1
    let u := scaledInt p (weightI q w d p).2
    let r := (w:ℝ)/d
    (l ≤ log q*r ∧ log q*r ≤ u) ∧
    u-l ≤ (1+(Nat.log 2 q:ℝ))*((p+2:ℝ)/2^p)*r + 2/2^p := by
  have aux (i : ℤ) :
      scaledInt p (i*w/(d:ℤ)) ≤ scaledInt p i*((w:ℝ)/d) ∧
      scaledInt p i*((w:ℝ)/d) ≤ scaledInt p (i*w/(d:ℤ)) + 1/2^p := by
    have eq : i*w/(d:ℤ) = ⌊(i:ℝ)*w/d⌋ := by
      rw [Int.floor_div_natCast,show (i:ℝ)*w = ↑(i*(w:ℤ)) by simp,Int.floor_intCast]
    unfold scaledInt
    rw [eq,show (i:ℝ)/2^p*(w/d:ℝ) = (i*w/d:ℝ)/2^p by ring,← add_div]
    exact ⟨div_le_div_of_nonneg_right (Int.floor_le _) (by positivity),
      div_le_div_of_nonneg_right (Int.lt_floor_add_one _).le (by positivity)⟩
  obtain ⟨⟨a,b⟩,c⟩ := logI_bounds q p hq
  have hr : 0 ≤ (w:ℝ)/d := by positivity
  obtain ⟨l,ll⟩ := aux (logI q p).1
  obtain ⟨u,uu⟩ := aux (-(logI q p).2)
  have neg (i : ℤ) : scaledInt p (-i) = -scaledInt p i := by simp [scaledInt,neg_div]
  simp only [neg_mul,neg] at u uu
  simp only [weightI,neg]
  refine ⟨⟨l.trans (mul_le_mul_of_nonneg_right a hr),?_⟩,?_⟩
  · linarith only [u,mul_le_mul_of_nonneg_right b hr]
  · rw [show (2:ℝ)/2^p = 1/2^p + 1/2^p by ring]
    linarith only [ll,uu,mul_le_mul_of_nonneg_right c hr]

theorem node_bounds {ι : Type} (s : Finset ι) (q w d : ι → ℕ) (p : ℕ)
    (hq : ∀ i ∈ s, 0 < q i) (hd : ∀ i ∈ s, 0 < d i) :
    let l := scaledInt p (∑ i ∈ s, (weightI (q i) (w i) (d i) p).1)
    let u := scaledInt p (∑ i ∈ s, (weightI (q i) (w i) (d i) p).2)
    let v := ∑ i ∈ s, log (q i) * ((w i:ℝ)/d i)
    (l ≤ v ∧ v ≤ u) ∧
      u-l ≤ ∑ i ∈ s, ((1+(Nat.log 2 (q i):ℝ))*((p+2:ℝ)/2^p)*((w i:ℝ)/d i) + 2/2^p) := by
  have hs (f : ι → ℤ) : scaledInt p (∑ i ∈ s, f i) = ∑ i ∈ s, scaledInt p (f i) := by
    simp only [scaledInt,Int.cast_sum,div_eq_mul_inv,sum_mul]
  have h (i : ι) (hi : i ∈ s) := weight_bounds (q i) (w i) (d i) p (hq i hi) (hd i hi)
  dsimp only
  rw [hs,hs,← sum_sub_distrib]
  exact ⟨⟨sum_le_sum fun i hi => (h i hi).1.1,sum_le_sum fun i hi => (h i hi).1.2⟩,
    sum_le_sum fun i hi => (h i hi).2⟩

#print axioms node_bounds
#print axioms weight_bounds
#print axioms logI_bounds
end NativeDrive
