import NativeHopfGain
namespace NativeHopfEndpoint
open NativeWords NativeHopfScalar NativeHopfNormal NativeHopfCanonical NativeHopfWeights
open NativeHopfGap NativeHopfUnique NativeHopfTransfer NativeHopfGain Filter Real
open scoped Topology
noncomputable section

theorem lower (f y : ℕ → ℝ) (hf : controlled f) (hy : controlled y)
    (D : ℝ) (h : ∀ᶠ n in atTop, D*windowRate n ≤ y n - f n) :
    ∀ᶠ n in atTop, D * second n ≤ tail (tail y) n - tail (tail f) n := by
  obtain ⟨a,b⟩ := invert f hf
  obtain ⟨c,d⟩ := invert y hy
  obtain ⟨p,q⟩ := invert _ a
  obtain ⟨r,t⟩ := invert _ c
  have pos (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0))
      (e : ∀ᶠ n in atTop, 0 ≤ delta2 u n) : ∀ᶠ n in atTop, 0 ≤ u n := by
    simpa using compareDelta (fun _ => 0) u tendsto_const_nhds hu (by simpa [delta2] using e)
  have z : ∀ᶠ n in atTop, 0 ≤ tail y n - tail f n - D*first n := by
    apply pos (fun n => tail y n - tail f n - D*first n)
    · simpa using ((vanishes _ c).sub (vanishes _ a)).sub ((vanishes _ bounded.1).const_mul D)
    filter_upwards [b,d,h,steps] with n i j u v
    rw [← i,← j,← v.1] at u
    unfold delta2 at *
    linarith
  have w := pos (fun n => tail (tail y) n - tail (tail f) n - D*second n)
    (by simpa using ((vanishes _ r).sub (vanishes _ p)).sub ((vanishes _ bounded.2).const_mul D))
  simp only [sub_nonneg] at w ⊢
  apply w
  filter_upwards [q,t,z,steps] with n i j u v
  rw [← i,← j,← v.2] at u
  unfold delta2 at *
  linarith

def outward (z t : ℝ) := if 0 ≤ z then z+t else z-t

theorem shift (z t : ℝ) (ht : 0 ≤ t) :
    |outward z t - z| = t ∧ |outward z t| = |z| + t := by
  unfold outward
  split
  · rename_i h
    rw [add_sub_cancel_left,abs_of_nonneg ht,abs_of_nonneg (add_nonneg h ht),abs_of_nonneg h]
    exact ⟨rfl,rfl⟩
  · rename_i h
    rw [show z-t-z = -t by ring,abs_neg,abs_of_nonneg ht,abs_of_neg (by linarith : z-t < 0),
      abs_of_neg (by linarith : z < 0)]
    exact ⟨rfl,by ring⟩

theorem expand (z y t : ℝ) (ht : 0 ≤ t) (hz : |gap z| < 1/4)
    (hy : |gap y| < 1/4) (eq : |y| = |z|+t) (big : 2*|gap z| ≤ t) :
    128/π*t ≤ readScalar true y - readScalar true z := by
  unfold gap at *
  have sq (a : ℝ) (ha : abs (|a|-1) < 1/4) : a^2-1 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [(abs_lt.mp ha).2,abs_nonneg a]
  have w := abs_sin_sub_sin_le (arcsin (y^2-1)) (arcsin (z^2-1))
  rw [sin_arcsin (by nlinarith [sq_nonneg y]) (sq y hy),
      sin_arcsin (by nlinarith [sq_nonneg z]) (sq z hz)] at w
  have e : 2*t ≤ y^2-1-(z^2-1) := by
    rw [← sq_abs y,← sq_abs z,eq]
    nlinarith [mul_nonneg ht (show 0 ≤ 2*(|z|-1)+t by linarith [neg_le_abs (|z|-1)])]
  have r := arcsin_le_arcsin (show z^2-1 ≤ y^2-1 by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr r)] at w
  simp only [readScalar,NativeHopfBit.sign,ite_true,one_mul]
  field_simp
  linarith [le_abs_self (y^2-1-(z^2-1))]

theorem endpoint (S : Finset ℕ) (k : ℕ → ℤ) (rh : RiemannHypothesis) :
    ∃ (C : ℝ) (y : ℕ → ℝ), 0 < C ∧
      (∀ n, |y n - sensor S (fun _ => 1) k n| = C*windowRate n) ∧
      ∀ᶠ n in atTop, 512/π*C*windowRate n <
        tail (tail (decoded (fun _ => 1) y)) n - remainder S n := by
  let g : ℕ → Fin 64 := fun _ => 1
  let z := sensor S g k
  obtain ⟨B,hB,h⟩ := (exactGap S g k).mpr rh
  let C := 2*B+1
  have cp : 0 < C := by unfold C; linarith
  have hc := cp.le
  let y := fun n => outward (z n) (C*windowRate n)
  have wp (n : ℕ) : 0 ≤ C*windowRate n := by unfold windowRate; positivity
  have eq (n : ℕ) : |y n - z n| = C*windowRate n := (shift _ _ (wp n)).1
  refine ⟨C,y,cp,eq,?_⟩
  have err : bound (fun n => y n - sensor S g k n) C :=
    Eventually.of_forall fun n => (eq n).le
  let K : NNReal := 3
  have hk : 2 < K := by norm_num [K]
  obtain ⟨s,hs,l⟩ := near K hk
  have a := vanishes _ ((exactGap S g k).mpr rh)
  have b := vanishes _ ((noisy S g k y ⟨C,hc,err⟩).mpr rh)
  have hf : controlled (oneArc S g k) := by
    have h := (readout_iff_rh S (fun _ => 0)).mpr rh
    have t : controlled (signedArc S) := by simpa [controlled,signedArc,nearest] using h
    obtain ⟨D,hd,d⟩ := t
    refine ⟨D,hd,?_⟩
    filter_upwards [oneEventual S g k,d] with n e hn
    rwa [e]
  have he : bound (fun n => decoded g y n - oneArc S g k n) (64/π*(K:ℝ)*C) := by
    unfold bound at *
    filter_upwards [a hs,b hs,err] with n hz hy hn
    have t := l.dist_le_mul _ hy _ hz
    simp only [Real.dist_eq] at t
    rw [decoded,oneArc,NativeHopfTransfer.diff]
    have u := (stable _ _).trans hn
    calc
      _ ≤ 64/π*((K:ℝ)*(C*windowRate n)) := mul_le_mul_of_nonneg_left
        (t.trans (mul_le_mul_of_nonneg_left u K.coe_nonneg)) (by positivity)
      _ = _ := by ring
  have hy : controlled (decoded g y) := by
    obtain ⟨D,hd,d⟩ := hf
    refine ⟨64/π*(K:ℝ)*C+D,by positivity,?_⟩
    unfold bound at he
    filter_upwards [d,he] with n i j
    rw [add_mul]
    have t := abs_add_le (decoded g y n - oneArc S g k n) (oneArc S g k n)
    rw [sub_add_cancel] at t
    exact t.trans (add_le_add j i)

  have lo : ∀ᶠ n in atTop, 128/π*C*windowRate n ≤ decoded g y n - oneArc S g k n := by
    have small : |(0:ℝ)| < 1/4 := by norm_num
    filter_upwards [a.abs.eventually (gt_mem_nhds small), b.abs.eventually (gt_mem_nhds small),h]
      with n i j u
    have bit : NativeHopfBit.bit (g n) = true := by
      norm_num [g,NativeHopfBit.bit,NativeHopfBit.left,NativeHopfBit.right]
    rw [decoded,oneArc,bit,mul_assoc]
    apply expand _ _ _ (wp n) i j (shift _ _ (wp n)).2
    have hn : 0 ≤ windowRate n := by unfold windowRate; positivity
    unfold C
    linarith
  filter_upwards [lower _ _ hf hy _ lo,recover_prime_one S g k rh,eventually_ge_atTop 2]
    with n hn e hn2
  rw [← e]
  apply lt_of_lt_of_le _ hn
  have hp : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have np : 0 < (n:ℝ) := by linarith
  have l1 := log_pos hp
  have l2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have strict : 4*windowRate n < second n := by
    unfold windowRate second
    field_simp
    nlinarith [mul_pos l1 l2]
  convert mul_lt_mul_of_pos_left strict (by positivity : 0 < 128/π*C) using 1
  ring

#print axioms endpoint
#print axioms lower
#print axioms expand
end
end NativeHopfEndpoint
