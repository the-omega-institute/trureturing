/- GID: D5/S3/Arith/Primes/WSS/ComplementaryIntervals
   generality: G
   mirror-B: D5/B/S3/Arith/Primes/WSS/ComplementaryIntervals
   mirror-E: none(waiver:algebraically-proved)
   anchors: [D5/S3/Arith/Primes/WSS/ComplementaryFieldRank]
   utility: none
   digest: Exact shifted interval telescoping and affine boundary transport for the split and inert complementary harmonic determinant. -/
import D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Arith.Primes.WSS.ComplementaryIntervals
open D5.S3.Arith.Primes.WSS.ComplementaryDeterminant D5.S3.Arith.Primes.WSS.ComplementaryFieldRank
variable (p : ℕ) [Fact p.Prime]

def band (B : ℤ) (l r : ℚ) (s : ℤ) : Finset ℤ :=
  (Finset.Icc (-B) B).filter fun k =>
    l<(k:ℚ) ∧ (k:ℚ)<r ∧ k%2=s%2

theorem mem_band {B : ℤ} {l r : ℚ} {s k : ℤ} :
    k∈band B l r s ↔ -B≤k ∧ k≤B ∧ l<(k:ℚ) ∧ (k:ℚ)<r ∧ k%2=s%2 := by
  simp [band,and_assoc]

theorem band_shift_sum {K : Type*} [AddCommMonoid K]
    (B : ℤ) (l r : ℚ) (u s : ℤ) (f : ℤ → K)
    (hl : -(B:ℚ)≤l) (hr : r≤(B:ℚ))
    (hl' : -(B:ℚ)≤l+(u:ℚ)) (hr' : r+(u:ℚ)≤(B:ℚ)) :
    ∑ k∈band B l r s, f (k+u) =
      ∑ k∈band B (l+u) (r+u) (s+u), f k := by
  apply Finset.sum_bij (fun k _ => k+u)
  · intro k hk
    rw [mem_band] at hk ⊢
    rcases hk with ⟨_,_,hk1,hk2,hk3⟩
    have h1 : -(B:ℚ)≤((k+u:ℤ):ℚ) := by push_cast; linarith
    have h2 : ((k+u:ℤ):ℚ)≤(B:ℚ) := by push_cast; linarith
    refine ⟨by exact_mod_cast h1,by exact_mod_cast h2,?_,?_,?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · rw [Int.add_emod k u,Int.add_emod s u,hk3]
  · intro a ha b hb hab
    omega
  · intro k hk
    rw [mem_band] at hk
    rcases hk with ⟨_,_,hk1,hk2,hk3⟩
    refine ⟨k-u,?_,by omega⟩
    rw [mem_band]
    have h1 : -(B:ℚ)≤((k-u:ℤ):ℚ) := by push_cast; linarith
    have h2 : ((k-u:ℤ):ℚ)≤(B:ℚ) := by push_cast; linarith
    refine ⟨by exact_mod_cast h1,by exact_mod_cast h2,?_,?_,?_⟩
    · push_cast; linarith
    · push_cast; linarith
    · omega
  · intros; rfl

def powInv (ell : ℕ) (k : ℤ) : ZMod p := ((k:ZMod p)^ell)⁻¹

def intPower (B : ℤ) (l r : ℚ) (u : ℕ) (ell : ℕ) : ZMod p :=
  ∑ k∈band B l r (u:ℤ), powInv p ell k

def boundary (B : ℤ) (c : ℚ) (u ell : ℕ) : ZMod p :=
  intPower p B c (c+u) u ell + (-1:ZMod p)^ell*intPower p B (c-u) c u ell

theorem boundary_telescopes (B : ℤ) (l r : ℚ) (u ell : ℕ)
    (hLR : l<r) (hl : -(B:ℚ)≤l-u) (hr : r+u≤(B:ℚ))
    (hln : ∀ k:ℤ, (k:ℚ)≠l) (hrn : ∀ k:ℤ, (k:ℚ)≠r) :
    ∑ m∈band B l r 0,O p u ell m =
      (1-(-1:ZMod p)^ell)*intPower p B l r u ell +
      boundary p B r u ell - boundary p B l u ell := by
  have hu : (0:ℚ)≤u := by positivity
  have hs₁ := band_shift_sum B l r (u:ℤ) 0 (powInv p ell)
    (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  have hs₂ := band_shift_sum B l r (-(u:ℤ)) 0 (powInv p ell)
    (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  unfold O
  simp only [← Int.cast_natCast (R:=ZMod p) u,← Int.cast_add,← Int.cast_sub,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  change (∑ k∈band B l r 0, powInv p ell (k+u)) -
    (-1:ZMod p)^ell*(∑ k∈band B l r 0, powInv p ell (k-u)) = _
  rw [show (∑ k∈band B l r 0, powInv p ell (k-u)) =
      ∑ k∈band B l r 0,powInv p ell (k+(-(u:ℤ))) by simp [sub_eq_add_neg]]
  rw [hs₁,hs₂]
  have hneg : band B (l+((-(u:ℤ):ℤ):ℚ)) (r+((-(u:ℤ):ℤ):ℚ)) (0+(-(u:ℤ))) =
      band B (l-u) (r-u) (u:ℤ) := by
    ext k
    simp [band,sub_eq_add_neg]
  rw [hneg]
  simp [band,intPower,boundary,Finset.sum_filter]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hL0 : (k:ℚ)≠l := hln k
  have hR0 : (k:ℚ)≠r := hrn k
  have hLplus : (k:ℚ)≠l+u := by
    intro h; exact (hln (k-u)) (by push_cast; linarith)
  have hLminus : (k:ℚ)≠l-u := by
    intro h; exact (hln (k+u)) (by push_cast; linarith)
  have hRplus : (k:ℚ)≠r+u := by
    intro h; exact (hrn (k-u)) (by push_cast; linarith)
  have hRminus : (k:ℚ)≠r-u := by
    intro h; exact (hrn (k+u)) (by push_cast; linarith)
  split_ifs <;> first | (exfalso; grind) | ring

theorem J_interval_iff (u : ℕ) (d c j opp : ℤ) (hd : 0<d)
    (hc : 0<c ∧ c<d) :
    j∈J u opp ↔ (c:ℚ)/(d:ℚ)-u < (j:ℚ) ∧
      (j:ℚ)<(c:ℚ)/(d:ℚ)+u ∧ j%2=((u:ℤ)+opp)%2 := by
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have hcq : (0:ℚ)<c := by exact_mod_cast hc.1
  have hcd : (c:ℚ)<d := by exact_mod_cast hc.2
  have heta : (0:ℚ)<(c:ℚ)/d := by positivity
  have heta1 : (c:ℚ)/d<1 := (div_lt_one hdq).mpr hcd
  simp only [J,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hl,hr⟩,hp⟩
    have hL : -(u:ℚ)+1≤j := by exact_mod_cast hl
    have hR : (j:ℚ)≤u := by exact_mod_cast hr
    exact ⟨by linarith,by linarith,hp⟩
  · rintro ⟨hl,hr,hp⟩
    have hL : -(u:ℤ)<j := by exact_mod_cast (show -(u:ℚ)<j by linarith)
    have hR : j<(u:ℤ)+1 := by exact_mod_cast (show (j:ℚ)<(u:ℚ)+1 by linarith)
    exact ⟨⟨by omega,by omega⟩,hp⟩

theorem boundary_as_band (B : ℤ) (c : ℚ) (u ell : ℕ)
    (hn : ∀ k:ℤ, (k:ℚ)≠c) :
    boundary p B c u ell =
    ∑ k∈band B (c-u) (c+u) (u:ℤ),
      (if c<(k:ℚ) then powInv p ell k else (-1:ZMod p)^ell*powInv p ell k) := by
  simp [boundary,intPower,band,Finset.sum_filter]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hu : (0:ℚ)≤u := by positivity
  have hn0 := hn k
  split_ifs <;> first | (exfalso; grind) | ring

theorem affine_boundary_sum (B : ℤ) (u ell : ℕ)
    (d c t e opp : ℤ) (hd : 0<d) (hc : 0<c ∧ c<d)
    (he : e=1 ∨ e=-1) (ht : t%2=opp%2)
    (hc0 : ((d*t+e*c:ℤ):ZMod p)=0)
    (hd0 : (d:ZMod p)≠0)
    (_hunits : ∀ j∈J u opp, (mag d c j:ZMod p)≠0)
    (hlo : -(B:ℚ)≤(t:ℚ)+(e:ℚ)*((c:ℚ)/d)-u)
    (hhi : (t:ℚ)+(e:ℚ)*((c:ℚ)/d)+u≤(B:ℚ)) :
    boundary p B ((t:ℚ)+(e:ℚ)*((c:ℚ)/d)) u ell = fieldS p u d c opp ell := by
  let eta : ℚ := (t:ℚ)+(e:ℚ)*((c:ℚ)/d)
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have hcq : (0:ℚ)<c := by exact_mod_cast hc.1
  have hcd : (c:ℚ)<d := by exact_mod_cast hc.2
  have hfrac : (0:ℚ)<(c:ℚ)/d := by positivity
  have hfrac1 : (c:ℚ)/d<1 := (div_lt_one hdq).mpr hcd
  have hn : ∀ k:ℤ, (k:ℚ)≠eta := by
    intro k hk
    rcases he with rfl|rfl
    · have hL : t<k := by exact_mod_cast (show (t:ℚ)<k by dsimp [eta] at hk; norm_num at hk; linarith)
      have hR : k<t+1 := by exact_mod_cast (show (k:ℚ)<(t:ℚ)+1 by dsimp [eta] at hk; norm_num at hk; linarith)
      omega
    · have hL : t-1<k := by exact_mod_cast (show (t:ℚ)-1<k by dsimp [eta] at hk; norm_num at hk; linarith)
      have hR : k<t := by exact_mod_cast (show (k:ℚ)<t by dsimp [eta] at hk; norm_num at hk; linarith)
      omega
  change boundary p B eta u ell = _
  rw [boundary_as_band p B eta u ell hn]
  unfold fieldS
  symm
  apply Finset.sum_bij (fun j _ => t+e*j)
  · intro j hj
    have hJ := (J_interval_iff u d c j opp hd hc).mp hj
    rw [mem_band]
    have hL : eta-(u:ℚ)<((t+e*j:ℤ):ℚ) := by
      dsimp [eta]; push_cast
      rcases he with rfl|rfl <;> norm_num <;> linarith [hJ.1,hJ.2.1]
    have hR : ((t+e*j:ℤ):ℚ)<eta+(u:ℚ) := by
      dsimp [eta]; push_cast
      rcases he with rfl|rfl <;> norm_num <;> linarith [hJ.1,hJ.2.1]
    have H1 : -(B:ℚ)≤((t+e*j:ℤ):ℚ) := by change -(B:ℚ)≤eta-u at hlo; linarith
    have H2 : ((t+e*j:ℤ):ℚ)≤(B:ℚ) := by change eta+u≤(B:ℚ) at hhi; linarith
    refine ⟨by exact_mod_cast H1,by exact_mod_cast H2,hL,hR,?_⟩
    rcases he with rfl|rfl <;> simp only [one_mul,neg_one_mul] <;> omega
  · intro a ha b hb hab
    rcases he with rfl|rfl <;> simp at hab <;> omega
  · intro k hk
    rw [mem_band] at hk
    refine ⟨e*(k-t),?_,?_⟩
    · apply (J_interval_iff u d c _ opp hd hc).mpr
      rcases he with rfl|rfl
      · simp only [one_mul]
        refine ⟨?_,?_,by omega⟩
        · push_cast
          have H := hk.2.2.1
          dsimp [eta] at H
          norm_num at H
          linarith
        · push_cast
          have H := hk.2.2.2.1
          dsimp [eta] at H
          norm_num at H
          linarith
      · simp only [neg_one_mul]
        refine ⟨?_,?_,by omega⟩
        · push_cast
          have H := hk.2.2.2.1
          dsimp [eta] at H
          norm_num at H
          linarith
        · push_cast
          have H := hk.2.2.1
          dsimp [eta] at H
          norm_num at H
          linarith
    · rcases he with rfl|rfl <;> simp
  · intro j hj
    let k : ℤ := t+e*j
    let sg : ℤ := if eta<(k:ℚ) then 1 else -1
    have hQR : (d:ℚ)*((k:ℚ)-eta) = ((e*(d*j-c):ℤ):ℚ) := by
      dsimp [eta,k]
      push_cast
      field_simp [ne_of_gt hdq]
      ring
    have hsign : eta<(k:ℚ) ↔ 0<e*(d*j-c) := by
      rw [← Int.cast_pos (R:=ℚ), ← hQR, mul_pos_iff_of_pos_left hdq, sub_pos]
    have hAbs : |e*(d*j-c)|=mag d c j := by
      rw [abs_mul]
      rcases he with rfl|rfl <;> simp [mag]
    have hsg : sg*(e*(d*j-c))=mag d c j := by
      rw [← hAbs]
      by_cases hs : eta<(k:ℚ)
      · rw [show sg=1 by simp [sg,hs],one_mul,abs_of_pos (hsign.mp hs)]
      · rw [show sg=-1 by simp [sg,hs],neg_one_mul,abs_of_nonpos (le_of_not_gt (fun h => hs (hsign.mpr h)))]
    have hK : (d:ZMod p)*(k:ZMod p) = (e:ZMod p)*((d:ZMod p)*(j:ZMod p)-(c:ZMod p)) := by
      have H := hc0
      push_cast at H
      dsimp [k]
      push_cast
      linear_combination H
    have hk0 : (sg:ZMod p)*(k:ZMod p) = (mag d c j:ZMod p)/(d:ZMod p) := by
      apply (eq_div_iff hd0).2
      rw [mul_assoc, mul_comm (k:ZMod p),hK]
      simpa only [Int.cast_mul,Int.cast_sub] using (congrArg (fun z : ℤ => (z:ZMod p)) hsg)
    have hterm : (((sg:ZMod p)*(k:ZMod p))^ell)⁻¹ =
      ((d:ZMod p)*(mag d c j:ZMod p)⁻¹)^ell := by
      rw [hk0,← inv_pow,inv_div,div_eq_mul_inv]
    change _ = if eta<(k:ℚ) then powInv p ell k else _
    rw [← hterm]
    by_cases hs : eta<(k:ℚ)
    · simp [sg,hs,powInv]
    · simp only [sg,ite_eq_right hs,Int.cast_neg,Int.cast_one,neg_one_mul,powInv,← inv_pow,inv_neg]
      rw [neg_eq_neg_one_mul,mul_pow]
theorem prime_mod3 (hp : 7≤p) : p%3=1 ∨ p%3=2 := by
  have hn : ¬3∣p := by
    intro h
    have he := ((Fact.out : p.Prime).dvd_iff_eq (show 3≠1 by decide)).mp h
    omega
  have hh : p%3≠0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  omega

theorem beta_decomp (hp : 7≤p) :
    ∃ t e : ℤ, (e=1 ∨ e=-1) ∧ t%2=0 ∧ 3*t+e=(p:ℤ) := by
  have hodd := prime_odd p hp
  rcases prime_mod3 p hp with h|h
  · let t : ℤ := ((p:ℤ)-1)/3
    have h1 : 3*t+1=(p:ℤ) := by dsimp [t]; omega
    exact ⟨t,1,Or.inl rfl,by omega,h1⟩
  · let t : ℤ := ((p:ℤ)+1)/3
    have h1 : 3*t-1=(p:ℤ) := by dsimp [t]; omega
    exact ⟨t,-1,Or.inr rfl,by omega,by omega⟩

theorem alpha_split_decomp (hp : 7≤p) (hres : p%5=1 ∨ p%5=4) :
    ∃ t e : ℤ, (e=1 ∨ e=-1) ∧ t%2=1 ∧ 5*t+e*2=3*(p:ℤ) := by
  have hodd := prime_odd p hp
  rcases hres with h|h
  · let Q : ℤ := ((p:ℤ)-1)/5
    have h1 : 5*Q+1=(p:ℤ) := by dsimp [Q]; omega
    refine ⟨3*Q+1,-1,Or.inr rfl,?_,by omega⟩
    omega
  · let Q : ℤ := ((p:ℤ)+1)/5
    have h1 : 5*Q-1=(p:ℤ) := by dsimp [Q]; omega
    refine ⟨3*Q-1,1,Or.inl rfl,?_,by omega⟩
    omega

theorem alpha_inert_decomp (hp : 7≤p) (hres : p%5=2 ∨ p%5=3) :
    ∃ t e : ℤ, (e=1 ∨ e=-1) ∧ t%2=1 ∧ 5*t+e*2=(p:ℤ) := by
  have hodd := prime_odd p hp
  rcases hres with h|h
  · let Q : ℤ := ((p:ℤ)-2)/5
    have h1 : 5*Q+2=(p:ℤ) := by dsimp [Q]; omega
    exact ⟨Q,1,Or.inl rfl,by omega,by omega⟩
  · let Q : ℤ := ((p:ℤ)+2)/5
    have h1 : 5*Q-2=(p:ℤ) := by dsimp [Q]; omega
    exact ⟨Q,-1,Or.inr rfl,by omega,by omega⟩

def Bwide (p : ℕ) : ℤ := 2*(p:ℤ)
def beta (p : ℕ) : ℚ := (p:ℚ)/3
def alphaSplit (p : ℕ) : ℚ := 3*(p:ℚ)/5
def alphaInert (p : ℕ) : ℚ := (p:ℚ)/5

theorem beta_noninteger (hp : 7≤p) : ∀ k:ℤ, (k:ℚ)≠beta p := by
  intro k h
  have H : 3*(k:ℚ)=p := by unfold beta at h; linarith
  have HH : 3*k=(p:ℤ) := by exact_mod_cast H
  have hh := prime_mod3 p hp
  omega

omit [Fact p.Prime] in
theorem split_noninteger (hres : p%5=1 ∨ p%5=4) :
    ∀ k:ℤ, (k:ℚ)≠alphaSplit p := by
  intro k h
  have H : 5*(k:ℚ)=3*(p:ℚ) := by unfold alphaSplit at h; linarith
  have HH : 5*k=3*(p:ℤ) := by exact_mod_cast H
  omega

omit [Fact p.Prime] in
theorem inert_noninteger (hres : p%5=2 ∨ p%5=3) :
    ∀ k:ℤ, (k:ℚ)≠alphaInert p := by
  intro k h
  have H : 5*(k:ℚ)=p := by unfold alphaInert at h; linarith
  have HH : 5*k=(p:ℤ) := by exact_mod_cast H
  omega

theorem endpoint_transport (u ell : ℕ) (hp : 7≤p) (hu : u<p)
    (d c t e opp C : ℤ) (hd : 0<d) (hc : 0<c ∧ c<d)
    (hC : 0≤C ∧ C≤d) (hdp : d<(p:ℤ))
    (he : e=1 ∨ e=-1) (ht : t%2=opp%2)
    (hc0 : d*t+e*c=C*(p:ℤ))
    (hunits : ∀ j∈J u opp, (mag d c j:ZMod p)≠0) :
    boundary p (Bwide p) ((C:ℚ)*(p:ℚ)/d) u ell = fieldS p u d c opp ell := by
  have hdq : (0:ℚ)<d := by exact_mod_cast hd
  have hpq : (0:ℚ)≤p := by positivity
  have hCu : (C:ℚ)≤d := by exact_mod_cast hC.2
  have hCl : (0:ℚ)≤C := by exact_mod_cast hC.1
  have huq : (u:ℚ)<p := by exact_mod_cast hu
  have h0 : (0:ℚ)≤(C:ℚ)*(p:ℚ)/d := by positivity
  have h1 : (C:ℚ)*(p:ℚ)/d≤(p:ℚ) := (div_le_iff₀ hdq).mpr (by nlinarith [mul_le_mul_of_nonneg_right hCu hpq])
  have heq : (C:ℚ)*(p:ℚ)/d = (t:ℚ)+(e:ℚ)*((c:ℚ)/d) := by
    have H : (d:ℚ)*t+(e:ℚ)*c=(C:ℚ)*p := by exact_mod_cast hc0
    field_simp [ne_of_gt hdq]
    nlinarith
  rw [heq]
  apply affine_boundary_sum p (Bwide p) u ell d c t e opp hd hc he ht
  · rw [hc0,Int.cast_mul,Int.cast_natCast]
    simp
  · exact int_unit_small p d (by omega) (by omega) hdp (by omega)
  · exact hunits
  · rw [← heq]
    simp [Bwide]
    linarith
  · rw [← heq]
    simp [Bwide]
    linarith

theorem actual_beta_boundary (u ell : ℕ) (hp : 7≤p) (hu : u<p)
    (h : admissibleUnits p u) :
    boundary p (Bwide p) (beta p) u ell = fieldS p u 3 1 0 ell := by
  obtain ⟨t,e,he,ht,hc0⟩ := beta_decomp p hp
  unfold beta
  simpa using endpoint_transport p u ell hp hu 3 1 t e 0 1
    (by decide) (by decide) (by decide) (by omega) he (by simpa using ht)
    (by omega) h.1

theorem actual_split_boundary (u ell : ℕ) (hp : 7≤p) (hu : u<p)
    (hres : p%5=1 ∨ p%5=4) (h : admissibleUnits p u) :
    boundary p (Bwide p) (alphaSplit p) u ell = fieldS p u 5 2 1 ell := by
  obtain ⟨t,e,he,ht,hc0⟩ := alpha_split_decomp p hp hres
  unfold alphaSplit
  exact endpoint_transport p u ell hp hu 5 2 t e 1 3
    (by decide) (by decide) (by decide) (by omega) he (by simpa using ht) hc0 h.2

theorem actual_inert_boundary (u ell : ℕ) (hp : 7≤p) (hu : u<p)
    (hres : p%5=2 ∨ p%5=3) (h : admissibleUnits p u) :
    boundary p (Bwide p) (alphaInert p) u ell = fieldS p u 5 2 1 ell := by
  obtain ⟨t,e,he,ht,hc0⟩ := alpha_inert_decomp p hp hres
  unfold alphaInert
  simpa using endpoint_transport p u ell hp hu 5 2 t e 1 1
    (by decide) (by decide) (by decide) (by omega) he (by simpa using ht)
    (by omega) h.2

omit [Fact p.Prime] in
theorem split_band (_hp : 7≤p) :
    band (Bwide p) (beta p) (alphaSplit p) 0 = Tsplit p := by
  ext k
  rw [mem_band]
  simp only [Tsplit,Finset.mem_filter,Finset.mem_Icc,Int.zero_emod]
  have hL : beta p < (k:ℚ) ↔ (p:ℤ)<3*k := by
    unfold beta
    rw [div_lt_iff₀ (by norm_num : (0:ℚ)<3)]
    norm_cast
    rw [mul_comm]
  have hR : (k:ℚ)<alphaSplit p ↔ 5*k<3*(p:ℤ) := by
    unfold alphaSplit
    rw [lt_div_iff₀ (by norm_num : (0:ℚ)<5)]
    norm_cast
    rw [mul_comm k 5]
  rw [hL,hR]
  unfold Bwide
  omega

omit [Fact p.Prime] in
theorem inert_band (_hp : 7≤p) :
    band (Bwide p) (alphaInert p) (beta p) 0 = Tinert p := by
  ext k
  rw [mem_band]
  simp only [Tinert,Finset.mem_filter,Finset.mem_Icc,Int.zero_emod]
  have hL : alphaInert p < (k:ℚ) ↔ (p:ℤ)<5*k := by
    unfold alphaInert
    rw [div_lt_iff₀ (by norm_num : (0:ℚ)<5)]
    norm_cast
    rw [mul_comm k 5]
  have hR : (k:ℚ)<beta p ↔ 3*k<(p:ℤ) := by
    unfold beta
    rw [lt_div_iff₀ (by norm_num : (0:ℚ)<3)]
    norm_cast
    rw [mul_comm k 3]
  rw [hL,hR]
  unfold Bwide
  omega

theorem split_boundary_identity (u ell : ℕ) (hp : 7≤p)
    (hres : p%5=1 ∨ p%5=4) (hu : splitOK p u) :
    ∑ m∈Tsplit p,O p u ell m =
    -fieldD p u ell+(1-(-1:ZMod p)^ell)*intPower p (Bwide p) (beta p) (alphaSplit p) u ell := by
  have H := hu.2
  have hu0 : u<p := by by_cases h : u%2=0 <;> simp [h] at H <;> omega
  have had := split_units p u hp hres hu
  have huq : (u:ℚ)<p := by exact_mod_cast hu0
  have hpq : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  rw [← split_band p hp,boundary_telescopes p (Bwide p) (beta p) (alphaSplit p) u ell
    (by unfold beta alphaSplit; linarith)
    (by simp [Bwide,beta]; linarith)
    (by simp [Bwide,alphaSplit]; linarith)
    (beta_noninteger p hp) (split_noninteger p hres)]
  rw [actual_beta_boundary p u ell hp hu0 had,actual_split_boundary p u ell hp hu0 hres had]
  unfold fieldD
  ring

theorem inert_boundary_identity (u ell : ℕ) (hp : 7≤p)
    (hres : p%5=2 ∨ p%5=3) (hu : inertOK p u) :
    ∑ m∈Tinert p,O p u ell m =
    fieldD p u ell+(1-(-1:ZMod p)^ell)*intPower p (Bwide p) (alphaInert p) (beta p) u ell := by
  have H := hu.2
  have hu0 : u<p := by by_cases h : u%2=0 <;> simp [h] at H <;> omega
  have had := inert_units p u hp hres hu
  have huq : (u:ℚ)<p := by exact_mod_cast hu0
  have hpq : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  rw [← inert_band p hp,boundary_telescopes p (Bwide p) (alphaInert p) (beta p) u ell
    (by unfold beta alphaInert; linarith)
    (by simp [Bwide,alphaInert]; linarith)
    (by simp [Bwide,beta]; linarith)
    (inert_noninteger p hres) (beta_noninteger p hp)]
  rw [actual_beta_boundary p u ell hp hu0 had,actual_inert_boundary p u ell hp hu0 hres had]
  unfold fieldD
  ring

def alternatingNull (l r : ℚ) : Prop :=
    intPower p (Bwide p) l r 0 1 = intPower p (Bwide p) l r 1 1

theorem common_harmonic (l r : ℚ) (u : ℕ) (h : alternatingNull p l r) :
    intPower p (Bwide p) l r u 1 = intPower p (Bwide p) l r 0 1 := by
  unfold alternatingNull at h
  unfold intPower at *
  by_cases he : u%2=0
  · congr 1
    ext k
    simp [band]
    omega
  · rw [h]
    congr 1
    ext k
    simp [band]
    omega

/-- Actual split matrix reduction, assuming only the cited alternating harmonic null. -/
theorem split_rank_alternating (I : Finset ℕ) (hp : 7≤p)
    (hres : p%5=1 ∨ p%5=4) (hI : ∀ u∈I, splitOK p u)
    (h : alternatingNull p (beta p) (alphaSplit p)) :
    (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))).rank ≤ (Tsplit p).card := by
  apply split_rank p I hp hres hI (2*intPower p (Bwide p) (beta p) (alphaSplit p) 0 1)
  · intro u hu
    rw [split_boundary_identity p u 1 hp hres (hI u hu), common_harmonic p _ _ u h]
    ring
  · intro u hu
    rw [split_boundary_identity p u 2 hp hres (hI u hu)]
    ring

/-- Actual inert matrix reduction, assuming only the cited alternating harmonic null. -/
theorem inert_rank_alternating (I : Finset ℕ) (hp : 7≤p)
    (hres : p%5=2 ∨ p%5=3) (hI : ∀ u∈I, inertOK p u)
    (h : alternatingNull p (alphaInert p) (beta p)) :
    (companionMatrix I |>.map (fun x:ℚ => (x:ZMod p))).rank ≤ (Tinert p).card := by
  apply inert_rank p I hp hres hI (2*intPower p (Bwide p) (alphaInert p) (beta p) 0 1)
  · intro u hu
    rw [inert_boundary_identity p u 1 hp hres (hI u hu), common_harmonic p _ _ u h]
    ring
  · intro u hu
    rw [inert_boundary_identity p u 2 hp hres (hI u hu)]
    ring
theorem good_companion (I : Finset ℕ) (a b : I)
    (ha : admissibleUnits p a) (hb : admissibleUnits p b)
    (hgap : a≠b → (gap a b:ZMod p)≠0) :
    good p (companionMatrix I a b) := by
  unfold companionMatrix
  by_cases hab : a=b
  · rw [ite_eq_left hab]
    exact good_D p a 2 ha
  · rw [ite_eq_right hab]
    have hr : ((b.val:ℚ)^2-(a.val:ℚ)^2) = ((gap a b : ℤ):ℚ) := by simp [gap]
    rw [hr,div_eq_mul_inv]
    exact good_mul p
      (good_mul p (good_mul p (good_nat p 2) (good_nat p _))
         (good_sub p (good_D p a 1 ha) (good_D p b 1 hb)))
      (good_inv_int p (gap a b) (hgap hab))

theorem scale_cast (I : Finset ℕ) (L : I → ℤ) (A : Matrix I I ℤ)
    (hA : ∀ a b, (A a b : ℚ)=(L a:ℚ)*companionMatrix I a b*(L b:ℚ))
    (hadm : ∀ a∈I, admissibleUnits p a)
    (hgap : ∀ a b : I, a≠b → (gap a b:ZMod p)≠0) :
    A.map (fun z : ℤ => (z:ZMod p)) =
      Matrix.diagonal (fun a => (L a:ZMod p)) * fieldCompanion p I *
      Matrix.diagonal (fun a => (L a:ZMod p)) := by
  ext a b
  have hg := good_companion p I a b (hadm a a.property) (hadm b b.property) (hgap a b)
  have he := congrArg (fun x:ℚ => (x:ZMod p)) (hA a b)
  rw [Rat.cast_mul_of_ne_zero (good_mul p (good_int p (L a)) hg) (good_int p (L b)),
      Rat.cast_mul_of_ne_zero (good_int p (L a)) hg,
      cast_companion p I a b (hadm a a.property) (hadm b b.property) (hgap a b)] at he
  simpa [Matrix.mul_diagonal,Matrix.diagonal_mul] using he

theorem scaled_rank_bound (I : Finset ℕ) (L : I → ℤ) (A : Matrix I I ℤ)
    (hA : ∀ a b, (A a b : ℚ)=(L a:ℚ)*companionMatrix I a b*(L b:ℚ))
    (hadm : ∀ a∈I, admissibleUnits p a)
    (hgap : ∀ a b : I, a≠b → (gap a b:ZMod p)≠0) :
    (A.map (fun z : ℤ => (z:ZMod p))).rank ≤ (fieldCompanion p I).rank := by
  rw [scale_cast p I L A hA hadm hgap]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end D5.S3.Arith.Primes.WSS.ComplementaryIntervals
