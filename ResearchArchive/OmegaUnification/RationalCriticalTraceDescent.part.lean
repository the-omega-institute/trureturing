private def SquareArea (x y z t : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x*y = 2*t^2

private theorem positive_sq_of_coprime {a b c : ℤ} (ha : 0<a)
    (hab : IsCoprime a b) (h : a*b=c^2) : ∃ k : ℤ, 0<k ∧ a=k^2 := by
  obtain ⟨w, hw | hw⟩ := Int.sq_of_isCoprime hab h
  · refine ⟨|w|, abs_pos.mpr ?_, ?_⟩
    · intro hzero
      simp [hzero] at hw
      omega
    · simpa [sq_abs] using hw
  · nlinarith [sq_nonneg w]

private theorem primitive_descent {x y z t : ℤ} (h : SquareArea x y z t)
    (hc : Int.gcd x y = 1) (hxo : x % 2 = 1) :
    ∃ l r h' s : ℤ, SquareArea l r h' s ∧ h' < z := by
  rcases h with ⟨hx, hy, hz, ht, hpy, ha⟩
  have hpt : PythagoreanTriple x y z := by
    unfold PythagoreanTriple
    nlinarith
  obtain ⟨m,n,hmx,hny,hmz,hmn,hpar,hm0⟩ := hpt.coprime_classification' hc hxo hz
  have hm : 0<m := by
    by_contra! hh
    have hmz' : m=0 := by omega
    simp [hmz'] at hny
    omega
  have hn : 0<n := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos hm.le hh
    nlinarith
  have hmnlt : n<m := by
    by_contra! hh
    have := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hm.le hn.le)
    nlinarith
  have hp : 0<m+n := by positivity
  have hq : 0<m-n := by omega
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hmp : IsCoprime m (m+n) := by
    simpa [add_comm] using hcop.add_mul_left_right 1
  have hmq : IsCoprime m (m-n) := by
    simpa [sub_eq_add_neg, add_comm] using hcop.neg_right.add_mul_left_right 1
  have hnp : IsCoprime n (m+n) := by
    simpa using hcop.symm.add_mul_left_right 1
  have hnq : IsCoprime n (m-n) := by
    simpa [sub_eq_add_neg] using hcop.symm.add_mul_left_right (-1)
  have hpo : (m+n)%2=1 := by rcases hpar with h | h <;> omega
  have hqo : (m-n)%2=1 := by rcases hpar with h | h <;> omega
  have hp2 : IsCoprime (m+n) (2:ℤ) := by
    apply Int.isCoprime_two_right.mpr
    exact ⟨(m+n)/2, by omega⟩
  have hpq : IsCoprime (m+n) (m-n) := by
    have hh := (hp2.mul_right hnp.symm).neg_right.add_mul_left_right (1:ℤ)
    convert hh using 1 <;> ring
  have harea : m*n*(m+n)*(m-n)=t^2 := by
    rw [hmx,hny] at ha
    nlinarith only [ha]
  obtain ⟨r0, hr0, hr⟩ := positive_sq_of_coprime hm
    (hcop.mul_right (hmp.mul_right hmq)) (by linear_combination harea)
  obtain ⟨s0, hs0, hs⟩ := positive_sq_of_coprime hn
    (hcop.symm.mul_right (hnp.mul_right hnq)) (by linear_combination harea)
  obtain ⟨t0, ht0, ht'⟩ := positive_sq_of_coprime hp
    (hmp.symm.mul_right (hnp.symm.mul_right hpq)) (by linear_combination harea)
  obtain ⟨u0, hu0, hu⟩ := positive_sq_of_coprime hq
    (hmq.symm.mul_right (hnq.symm.mul_right hpq.symm)) (by linear_combination harea)
  have hto : t0%2=1 := by
    rcases Int.emod_two_eq_zero_or_one t0 with hh | hh
    · rw [ht',sq,Int.mul_emod,hh] at hpo
      norm_num at hpo
    · exact hh
  have huo : u0%2=1 := by
    rcases Int.emod_two_eq_zero_or_one u0 with hh | hh
    · rw [hu,sq,Int.mul_emod,hh] at hqo
      norm_num at hqo
    · exact hh
  have hut : u0<t0 := by
    by_contra! hh
    have := mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hu0.le ht0.le)
    nlinarith only [this,ht',hu,hn]
  let l := (t0+u0)/2
  let r := (t0-u0)/2
  have hl : 2*l = t0+u0 := by dsimp [l]; omega
  have hr' : 2*r = t0-u0 := by dsimp [r]; omega
  have hlp : 0<l := by omega
  have hrp : 0<r := by omega
  have hpy' : l^2+r^2=r0^2 := by
    have h1 : 4*l^2 = (t0+u0)^2 := by rw [← hl]; ring
    have h2 : 4*r^2 = (t0-u0)^2 := by rw [← hr']; ring
    nlinarith only [h1,h2,ht',hu,hr]
  have harea' : s0^2 = 2*(l*r) := by
    have he : (2*l)*(2*r) = (t0+u0)*(t0-u0) := by rw [hl,hr']
    nlinarith only [he,ht',hu,hs]
  have hsd : 2 ∣ s0 := by
    apply @Int.Prime.dvd_pow' _ 2 _ Nat.prime_two
    rw [harea']
    exact dvd_mul_right _ _
  obtain ⟨s, hss⟩ := hsd
  have hsp : 0<s := by omega
  have hra : l*r=2*s^2 := by rw [hss] at harea'; nlinarith only [harea']
  refine ⟨l,r,r0,s,⟨hlp,hrp,hr0,hsp,hpy',hra⟩,?_⟩
  have r0_le_m : r0 ≤ m := by
    rw [hr]
    nlinarith only [show 1 ≤ r0 by omega]
  have m_lt_z : m < z := by
    nlinarith only [hmz, show 1 ≤ m by omega, sq_pos_of_pos hn]
  exact lt_of_le_of_lt r0_le_m m_lt_z

private theorem descend {x y z t : ℤ} (h : SquareArea x y z t) :
    ∃ l r h' s : ℤ, SquareArea l r h' s ∧ h' < z := by
  rcases h with ⟨hx, hy, hz, ht, hpy, ha⟩
  have hpt : PythagoreanTriple x y z := by unfold PythagoreanTriple; nlinarith
  have hg : 0 < Int.gcd x y := Nat.pos_of_ne_zero (by
    intro hh
    exact hx.ne' (Int.gcd_eq_zero_iff.mp hh).1)
  obtain ⟨x0,y0,hcp,hx0,hy0⟩ := Int.exists_gcd_one hg
  obtain ⟨z0,hz0⟩ := hpt.gcd_dvd
  let k : ℤ := Int.gcd x y
  change x=x0*k at hx0
  change y=y0*k at hy0
  change z=k*z0 at hz0
  have hk : 0<k := by exact_mod_cast hg
  have hx0p : 0<x0 := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hk.le]
  have hy0p : 0<y0 := by by_contra! hh; nlinarith [mul_nonpos_of_nonpos_of_nonneg hh hk.le]
  have hz0p : 0<z0 := by by_contra! hh; nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hh]
  have hpy0 : x0^2+y0^2=z0^2 := by
    apply (mul_right_inj' (pow_ne_zero 2 hk.ne')).mp
    rw [hx0,hy0,hz0] at hpy
    linear_combination hpy
  have hpt0 : PythagoreanTriple x0 y0 z0 := by unfold PythagoreanTriple; nlinarith
  have hpar := hpt0.even_odd_of_coprime hcp
  have hev : (2:ℤ) ∣ x0*y0 := by
    rcases hpar with h | h
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h.1) _
    · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h.2) _
  obtain ⟨w,hw⟩ := hev
  have hts : t^2=k^2*w := by
    rw [hx0,hy0] at ha
    linear_combination -1/2 * ha + k^2/2 * hw
  have hkd : k ∣ t := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    exact ⟨w,hts⟩
  obtain ⟨t0,ht0⟩ := hkd
  have ht0p : 0<t0 := by by_contra! hh; rw [ht0] at ht; nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le hh]
  have hw' : w=t0^2 := by
    apply (mul_left_inj' (pow_ne_zero 2 hk.ne')).mp
    rw [ht0] at hts
    linear_combination -hts
  have ha0 : x0*y0=2*t0^2 := by simpa [hw'] using hw
  have hzz : z0≤z := by
    have hk1 : 1≤k := by omega
    rw [hz0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hz0p.le]
  rcases hpar with hh | hh
  · obtain ⟨l,r,z',s,hs,hlt⟩ := primitive_descent
      ⟨hy0p,hx0p,hz0p,ht0p,by linarith,by simpa [mul_comm] using ha0⟩
      (by simpa [Int.gcd_comm] using hcp) hh.2
    exact ⟨l,r,z',s,hs,lt_of_lt_of_le hlt hzz⟩
  · obtain ⟨l,r,z',s,hs,hlt⟩ := primitive_descent
      ⟨hx0p,hy0p,hz0p,ht0p,hpy0,ha0⟩ hcp hh.1
    exact ⟨l,r,z',s,hs,lt_of_lt_of_le hlt hzz⟩

private theorem no_int_square_area {x y z t : ℤ} (h : SquareArea x y z t) : False := by
  classical
  let S : ℕ → Prop := fun n => ∃ x y z t : ℤ, SquareArea x y z t ∧ z.natAbs=n
  have hex : ∃ n, S n := ⟨z.natAbs,x,y,z,t,h,rfl⟩
  obtain ⟨x0,y0,z0,t0,h0,heq⟩ := Nat.find_spec hex
  obtain ⟨l,r,z',s,hs,hlt⟩ := descend h0
  have hmin := Nat.find_min' hex (show S z'.natAbs from ⟨l,r,z',s,hs,rfl⟩)
  rw [← heq] at hmin
  have hnat : z'.natAbs < z0.natAbs := by
    apply Int.ofNat_lt.mp
    rw [← Int.eq_natAbs_of_nonneg hs.2.2.1.le, ← Int.eq_natAbs_of_nonneg h0.2.2.1.le]
    exact hlt
  omega

private theorem no_area_one_triangle : ¬ AreaOneTriangle := by
  rintro ⟨l,r,h,hl,hr,hh,hpy,ha⟩
  let D : ℤ := (l.den : ℤ) * (r.den : ℤ) * h.den
  let L : ℤ := l.num * (r.den : ℤ) * h.den
  let R : ℤ := r.num * (l.den : ℤ) * h.den
  let H : ℤ := h.num * (l.den : ℤ) * r.den
  have hD : 0<D := by dsimp [D]; positivity
  have hL : (L:ℚ)=l*(D:ℚ) := by
    dsimp [L,D]
    push_cast
    rw [← l.num_div_den]
    field_simp
  have hR : (R:ℚ)=r*(D:ℚ) := by
    dsimp [R,D]
    push_cast
    rw [← r.num_div_den]
    field_simp
  have hH : (H:ℚ)=h*(D:ℚ) := by
    dsimp [H,D]
    push_cast
    rw [← h.num_div_den]
    field_simp
  have hDq : (0:ℚ)<(D:ℚ) := by exact_mod_cast hD
  have hL' : 0<L := by exact_mod_cast (hL ▸ mul_pos hl hDq : 0 < (L:ℚ))
  have hR' : 0<R := by exact_mod_cast (hR ▸ mul_pos hr hDq : 0 < (R:ℚ))
  have hH' : 0<H := by exact_mod_cast (hH ▸ mul_pos hh hDq : 0 < (H:ℚ))
  have hp : (L:ℚ)^2+(R:ℚ)^2=(H:ℚ)^2 := by
    rw [hL,hR,hH]
    linear_combination (D:ℚ)^2*hpy
  have harea : (L:ℚ)*(R:ℚ)=2*(D:ℚ)^2 := by
    rw [hL,hR]
    linear_combination 2*(D:ℚ)^2*ha
  exact no_int_square_area ⟨hL',hR',hH',hD,by exact_mod_cast hp,by exact_mod_cast harea⟩
