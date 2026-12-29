/- GID: D5/S3/Quantum/Recovery/Projection/CanonicalReversibleRoot
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/CanonicalReversibleRoot
   mirror-E: none(waiver:exact-reversible-root-certificate)
   anchors: []
   utility: none
   digest: Exact three-cap incidence optimum with canonical reversible signed Laplacian and strict partition-mixture obstruction. -/
import D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot
import Mathlib.Tactic
open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot
noncomputable section
set_option autoImplicit false
open IncidenceRecoveryCone
def triangle (a b c : ℝ) (z : Fin 3 → ℝ) :=
 a*(z 0-z 1)^2+b*(z 0-z 2)^2+c*(z 1-z 2)^2

theorem triangle_nonnegative (a b c : ℝ) (ha : 0<a+b)
    (hd : 0≤a*b+a*c+b*c) (z : Fin 3 → ℝ) :
    0≤triangle a b c z := by
  have e : (a+b)*triangle a b c z =
    ((a+b)*(z 0-z 2)-a*(z 1-z 2))^2+(a*b+a*c+b*c)*(z 1-z 2)^2 := by
    unfold triangle
    ring
  have hn : 0≤(a+b)*triangle a b c z := by
    rw [e]
    positivity
  exact nonneg_of_mul_nonneg_right hn ha

theorem certified_triangle (a b c : ℝ)
    (ha : (2980/1000000:ℝ)≤a) (ha' : a≤2981/1000000)
    (hb : (-1288/1000000:ℝ)≤b) (hb' : b≤ -1287/1000000)
    (hc : (2314/1000000:ℝ)≤c) (hc' : c≤2315/1000000)
    (z : Fin 3 → ℝ) : 0≤triangle a b c z := by
  have hac : (2980/1000000:ℝ)*(2314/1000000)≤a*c := mul_le_mul ha hc (by norm_num) (by linarith)
  have habc : (-1288/1000000:ℝ)*(5296/1000000)≤b*(a+c) := by
    have h1 := mul_le_mul_of_nonpos_left (show a+c≤(5296/1000000:ℝ) by linarith) (show b≤0 by linarith)
    have h2 := mul_le_mul_of_nonneg_right hb (show (0:ℝ)≤5296/1000000 by norm_num)
    exact h2.trans h1
  have hd : 0≤a*b+a*c+b*c := by
    nlinarith only [hac,habc]
  exact triangle_nonnegative a b c (by linarith) hd z

theorem no_partition_mixture (r0 r1 r2 l02 l12 g p02 p12 : ℝ)
    (hr0 : 0<r0) (hr1 : 0<r1) (hr2 : 0<r2)
    (hr : r0+r1+r2=1) (_hp02 : 0≤p02) (hp12 : 0≤p12)
    (hmix : g+p02+p12≤1)
    (hf02 : l02≤g+p02/(r0+r2))
    (hf12 : l12≤g+p12/(r1+r2))
    (hsep : 1<(r0+r2)*l02+r1*l12) : False := by
  have hh02 := mul_le_mul_of_nonneg_left hf02 (show 0≤r0+r2 by positivity)
  have hh12 := mul_le_mul_of_nonneg_left hf12 hr1.le
  have eq02 : (r0+r2)*(g+p02/(r0+r2))=(r0+r2)*g+p02 := by
    field_simp [show r0+r2≠0 by positivity]
  have frac_le : r1/(r1+r2)≤1 := (div_le_one (by positivity)).2 (by linarith)
  have hprod : r1/(r1+r2)*p12≤p12 := by
    simpa using mul_le_mul_of_nonneg_right frac_le hp12
  have eq12 : r1*(g+p12/(r1+r2))=r1*g+r1/(r1+r2)*p12 := by ring
  rw [eq02] at hh02
  rw [eq12] at hh12
  have eg : (r0+r2)*g+r1*g=g := by
    calc
      _ = (r0+r1+r2)*g := by ring
      _ = g := by rw [hr,one_mul]
  linarith only [hh02,hh12,hprod,eg,hmix,hsep]

def L (t : ℝ) (i j : Fin 3) : ℝ :=
  if i=j then 0 else if (i=0∧j=1)∨(i=1∧j=0) then t*(7*t+1)/(11*t-3)
  else if (i=0∧j=2)∨(i=2∧j=0) then t*(7*t+1)/(17*t-9)
  else t*(11*t-3)/(17*t-9)
def rr (t : ℝ) (i : Fin 3) : ℝ :=
  if i=0 then 1/(7*t+1) else if i=1 then 4/(11*t-3) else 2/(17*t-9)
def NN (t : ℝ) (i j : Fin 3) : ℝ :=
  if i=j then (1-∑ k,rr t k*L t i k)/rr t i else L t i j
def MM (r : Fin 3 → ℝ) (N : Fin 3 → Fin 3 → ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  (∑ i,∑ j,r i*r j*N i j*(x j)^2*(y i)^2)-(∑ i,r i*x i*y i)^2

theorem weighted_gate (r : Fin 3 → ℝ) (N : Fin 3 → Fin 3 → ℝ)
    (hr : ∀ i,0≤r i) (hN : ∀ i j,0≤N i j)
    (hs : ∀ i j,N i j=N j i)
    (hQ : ∀ z : Fin 3 → ℝ,
      triangle (r 0*r 1*(1-N 0 1)) (r 0*r 2*(1-N 0 2))
        (r 1*r 2*(1-N 1 2)) z≥0)
    (hdiag : ∀ i, (r i)^2*(N i i-1)=
      ∑ j ∈ Finset.univ.erase i,r i*r j*(1-N i j))
    (x y : Fin 3 → ℝ) : 0≤MM r N x y := by
  have hd0 := hdiag 0; have hd1 := hdiag 1; have hd2 := hdiag 2
  norm_num [Fin.sum_univ_three,Finset.sum_erase_add _ _ (Finset.mem_univ _)] at hd0 hd1 hd2
  have htri := hQ fun i=>x i*y i
  have h01 : 0≤r 0*r 1*N 0 1*(x 1*y 0-x 0*y 1)^2 := by positivity [hr 0,hr 1,hN 0 1]
  have h02 : 0≤r 0*r 2*N 0 2*(x 2*y 0-x 0*y 2)^2 := by positivity [hr 0,hr 2,hN 0 2]
  have h12 : 0≤r 1*r 2*N 1 2*(x 2*y 1-x 1*y 2)^2 := by positivity [hr 1,hr 2,hN 1 2]
  unfold MM
  simp only [Fin.sum_univ_three,←hs 0 1,←hs 0 2,←hs 1 2]
  unfold triangle at htri
  have h0 := congrArg (fun a : ℝ => a*(x 0*y 0)^2) hd0
  have h1 := congrArg (fun a : ℝ => a*(x 1*y 1)^2) hd1
  have h2 := congrArg (fun a : ℝ => a*(x 2*y 2)^2) hd2
  simp only [←hs 0 1,←hs 0 2,←hs 1 2] at h0 h1 h2
  nlinarith only [htri,h01,h02,h12,h0,h1,h2]

def lo : ℝ := 918537881714/1000000000000
def hi : ℝ := 918537881716/1000000000000

theorem root_exists : ∃ t : ℝ, lo≤t ∧ t≤hi ∧ (∑ i, rr t i)=1 := by
  let I := Set.Icc lo hi
  let f : ℝ → ℝ := fun t => 1/(7*t+1)+4/(11*t-3)+2/(17*t-9)
  have hc1 : ContinuousOn (fun t : ℝ => 1/(7*t+1)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hl := hx.1
    norm_num [lo] at hl
    linarith
  have hc2 : ContinuousOn (fun t : ℝ => 4/(11*t-3)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hl := hx.1
    norm_num [lo] at hl
    linarith
  have hc3 : ContinuousOn (fun t : ℝ => 2/(17*t-9)) I := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hl := hx.1
    norm_num [lo] at hl
    linarith
  have hf : ContinuousOn f I := (hc1.add hc2).add hc3
  have hb : (1:ℝ) ∈ Set.Icc (f hi) (f lo) := by norm_num [Set.mem_Icc,f,lo,hi]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num [lo,hi] : lo≤hi) hf hb
  exact ⟨t,ht.1,ht.2,by simpa [rr,Fin.sum_univ_three,f] using he⟩

theorem rr_interval (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
  (13459375/100000000:ℝ) ≤ rr t 0 ∧ rr t 0 ≤ 13459376/100000000 ∧
  (56306966/100000000:ℝ) ≤ rr t 1 ∧ rr t 1 ≤ 56306967/100000000 ∧
  (30233657/100000000:ℝ) ≤ rr t 2 ∧ rr t 2 ≤ 30233658/100000000 := by
  norm_num [lo,hi] at htl htu
  norm_num [rr]
  have h0 : 0<7*t+1 := by linarith
  have h1 : 0<11*t-3 := by linarith
  have h2 : 0<17*t-9 := by linarith
  repeat' constructor
  all_goals try rw [←one_div]
  all_goals first | (apply (le_div_iff₀ h0).2; linarith) | (apply (div_le_iff₀ h0).2; linarith) |
    (apply (le_div_iff₀ h1).2; linarith) | (apply (div_le_iff₀ h1).2; linarith) |
    (apply (le_div_iff₀ h2).2; linarith) | (apply (div_le_iff₀ h2).2; linarith)

theorem L_interval (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
  (96067015/100000000:ℝ) ≤ L t 0 1 ∧ L t 0 1 ≤ 96067016/100000000 ∧
  (103165112/100000000:ℝ) ≤ L t 0 2 ∧ L t 0 2 ≤ 103165113/100000000 ∧
  (98640582/100000000:ℝ) ≤ L t 1 2 ∧ L t 1 2 ≤ 98640583/100000000 := by
  have hp : 0<t := by unfold lo at htl; linarith
  have hlo : 0<lo := by norm_num [lo]
  have h1 : 0<11*t-3 := by unfold lo at htl; linarith
  have h2 : 0<17*t-9 := by unfold lo at htl; linarith
  have hnum0lo : lo*(7*lo+1)≤t*(7*t+1) :=
    mul_le_mul htl (by linarith) (by positivity [hlo]) hp.le
  have hnum0hi : t*(7*t+1)≤hi*(7*hi+1) :=
    mul_le_mul htu (by linarith) (by positivity [hp]) (by norm_num [hi])
  have hnum1lo : lo*(11*lo-3)≤t*(11*t-3) :=
    mul_le_mul htl (by linarith) (by norm_num [lo]) hp.le
  have hnum1hi : t*(11*t-3)≤hi*(11*hi-3) :=
    mul_le_mul htu (by linarith) h1.le (by norm_num [hi])
  norm_num [L]
  norm_num [lo,hi] at htl htu hnum0lo hnum0hi hnum1lo hnum1hi
  repeat' constructor
  all_goals first | (apply (le_div_iff₀ h1).2; linarith) | (apply (div_le_iff₀ h1).2; linarith) |
     (apply (le_div_iff₀ h2).2; linarith) | (apply (div_le_iff₀ h2).2; linarith)

theorem literal_partition_excess (t : ℝ) (hl : lo≤t) (hh : t≤hi)
    (_hr : (∑ i,rr t i)=1) :
    1 < (rr t 0+rr t 2)*L t 0 2+rr t 1*L t 1 2 := by
  obtain ⟨r0,r0',r1,r1',r2,r2'⟩ := rr_interval t hl hh
  obtain ⟨l01,l01',l02,l02',l12,l12'⟩ := L_interval t hl hh
  have h0 : (13459375/100000000+30233657/100000000:ℝ)*(103165112/100000000)≤
      (rr t 0+rr t 2)*L t 0 2 := mul_le_mul (by linarith) l02 (by norm_num) (by linarith)
  have h1 : (56306966/100000000:ℝ)*(98640582/100000000)≤rr t 1*L t 1 2 :=
     mul_le_mul r1 l12 (by norm_num) (by linarith)
  linarith only [h0,h1]

theorem literal_triangle (t : ℝ) (hl : lo≤t) (hh : t≤hi) (z : Fin 3→ℝ) :
    0≤triangle (rr t 0*rr t 1*(1-L t 0 1)) (rr t 0*rr t 2*(1-L t 0 2))
      (rr t 1*rr t 2*(1-L t 1 2)) z := by
  obtain ⟨r0,r0',r1,r1',r2,r2'⟩ := rr_interval t hl hh
  obtain ⟨l01,l01',l02,l02',l12,l12'⟩ := L_interval t hl hh
  have rp01Lo : (13459375/100000000:ℝ)*(56306966/100000000)≤rr t 0*rr t 1 :=
    mul_le_mul r0 r1 (by norm_num) (by linarith)
  have rp01Hi : rr t 0*rr t 1≤ (13459376/100000000:ℝ)*(56306967/100000000) :=
    mul_le_mul r0' r1' (by linarith) (by norm_num)
  have rp02Lo : (13459375/100000000:ℝ)*(30233657/100000000)≤rr t 0*rr t 2 :=
    mul_le_mul r0 r2 (by norm_num) (by linarith)
  have rp02Hi : rr t 0*rr t 2≤ (13459376/100000000:ℝ)*(30233658/100000000) :=
    mul_le_mul r0' r2' (by linarith) (by norm_num)
  have rp12Lo : (56306966/100000000:ℝ)*(30233657/100000000)≤rr t 1*rr t 2 :=
    mul_le_mul r1 r2 (by norm_num) (by linarith)
  have rp12Hi : rr t 1*rr t 2≤ (56306967/100000000:ℝ)*(30233658/100000000) :=
    mul_le_mul r1' r2' (by linarith) (by norm_num)
  have aLo : (13459375/100000000:ℝ)*(56306966/100000000)*(1-96067016/100000000)≤
      rr t 0*rr t 1*(1-L t 0 1) := mul_le_mul rp01Lo (by linarith) (by norm_num) (by linarith)
  have aHi : rr t 0*rr t 1*(1-L t 0 1)≤
      (13459376/100000000:ℝ)*(56306967/100000000)*(1-96067015/100000000) :=
     mul_le_mul rp01Hi (by linarith) (by linarith) (by norm_num)
  have bLo : (13459375/100000000:ℝ)*(30233657/100000000)*(103165112/100000000-1)≤
      rr t 0*rr t 2*(L t 0 2-1) := mul_le_mul rp02Lo (by linarith) (by norm_num) (by linarith)
  have bHi : rr t 0*rr t 2*(L t 0 2-1)≤
      (13459376/100000000:ℝ)*(30233658/100000000)*(103165113/100000000-1) :=
     mul_le_mul rp02Hi (by linarith) (by linarith) (by norm_num)
  have cLo : (56306966/100000000:ℝ)*(30233657/100000000)*(1-98640583/100000000)≤
      rr t 1*rr t 2*(1-L t 1 2) := mul_le_mul rp12Lo (by linarith) (by norm_num) (by linarith)
  have cHi : rr t 1*rr t 2*(1-L t 1 2)≤
      (56306967/100000000:ℝ)*(30233658/100000000)*(1-98640582/100000000) :=
     mul_le_mul rp12Hi (by linarith) (by linarith) (by norm_num)
  apply certified_triangle
  · linarith only [aLo]
  · linarith only [aHi]
  · nlinarith only [bHi]
  · nlinarith only [bLo]
  · linarith only [cLo]
  · linarith only [cHi]

theorem rr_pos (t : ℝ) (hl : lo≤t) (hh : t≤hi) (i : Fin 3) : 0<rr t i := by
  obtain ⟨h0,_,h1,_,h2,_⟩ := rr_interval t hl hh
  fin_cases i
  · change 0<rr t 0; linarith
  · change 0<rr t 1; linarith
  · change 0<rr t 2; linarith

theorem NN_symm (t : ℝ) (i j : Fin 3) : NN t i j=NN t j i := by
  fin_cases i <;> fin_cases j <;> norm_num [NN,L]

theorem NN_offdiag (t : ℝ) (i j : Fin 3) (hij : i≠j) : NN t i j=L t i j := by
  simp [NN,hij]

theorem NN_row (t : ℝ) (hl : lo≤t) (hh : t≤hi) (i : Fin 3) :
    (∑ j,rr t j*NN t i j)=1 := by
  have h0 := (rr_pos t hl hh 0).ne'
  have h1 := (rr_pos t hl hh 1).ne'
  have h2 := (rr_pos t hl hh 2).ne'
  have d0 : L t 0 0=0 := by norm_num [L]
  have d1 : L t 1 1=0 := by norm_num [L]
  have d2 : L t 2 2=0 := by norm_num [L]
  fin_cases i <;> norm_num [Fin.sum_univ_three,NN,d0,d1,d2] <;> field_simp [h0,h1,h2] <;> ring

theorem NN_diagonal_balance (t : ℝ) (hl : lo≤t) (hh : t≤hi)
    (hr : (∑ i,rr t i)=1) (i : Fin 3) :
      (rr t i)^2*(NN t i i-1)=
      ∑ j ∈ Finset.univ.erase i,rr t i*rr t j*(1-NN t i j) := by
  have he := NN_row t hl hh i
  have h := congrArg (fun a : ℝ => rr t i*a) he
  rw [Fin.sum_univ_three] at hr
  fin_cases i <;> norm_num [Fin.sum_univ_three,Finset.sum_erase_add _ _ (Finset.mem_univ _)] at h ⊢ <;> 
    nlinarith only [h,congrArg (fun a : ℝ => rr t 0*a) hr,
      congrArg (fun a : ℝ => rr t 1*a) hr,congrArg (fun a : ℝ => rr t 2*a) hr]

theorem NN_diag_floor (t : ℝ) (hl : lo≤t) (hh : t≤hi)
    (hr : (∑ i,rr t i)=1) (i : Fin 3) : 1≤NN t i i := by
  have hp : 0<(rr t i)^2 := by positivity [rr_pos t hl hh i]
  have hbal := NN_diagonal_balance t hl hh hr i
  have hz := literal_triangle t hl hh (fun j => if j=i then 1 else 0)
  have hsym01 := NN_symm t 0 1
  have hsym02 := NN_symm t 0 2
  have hsym12 := NN_symm t 1 2
  have h01 := NN_offdiag t 0 1 (by decide)
  have h02 := NN_offdiag t 0 2 (by decide)
  have h12 := NN_offdiag t 1 2 (by decide)
  have hn : 0≤(rr t i)^2*(NN t i i-1) := by
    rw [hbal]
    fin_cases i <;> norm_num [Fin.sum_univ_three,Finset.sum_erase_add _ _ (Finset.mem_univ _),triangle] at hz ⊢ <;>
      simp only [←hsym01,←hsym02,←hsym12,h01,h02,h12] at * <;> nlinarith only [hz]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn hp)

theorem NN_pos (t : ℝ) (hl : lo≤t) (hh : t≤hi)
    (hr : (∑ i,rr t i)=1) (i j : Fin 3) : 0≤NN t i j := by
  by_cases hij : i=j
  · subst j; exact zero_le_one.trans (NN_diag_floor t hl hh hr i)
  rw [NN_offdiag t i j hij]
  obtain ⟨h01,_,h02,_,h12,_⟩ := L_interval t hl hh
  fin_cases i <;> fin_cases j <;> norm_num [L] at * <;> linarith

theorem NN_full_weighted_gate (t : ℝ) (hl : lo≤t) (hh : t≤hi)
    (hr : (∑ i,rr t i)=1) (x y : Fin 3→ℝ) : 0≤MM (rr t) (NN t) x y := by
  apply weighted_gate (rr t) (NN t)
  · exact fun i=>(rr_pos t hl hh i).le
  · exact NN_pos t hl hh hr
  · exact NN_symm t
  · intro z
    rw [NN_offdiag t 0 1 (by decide),NN_offdiag t 0 2 (by decide),NN_offdiag t 1 2 (by decide)]
    exact literal_triangle t hl hh z
  · exact NN_diagonal_balance t hl hh hr

def H (t : ℝ) (i : Fin 3) : ℝ := if i=0 then (7*t+1)/7 else if i=1 then (11*t-3)/7 else (17*t-9)/7
def W (i : Fin 3) : ℝ := if i=0 then 1 else if i=1 then 4 else 2
def cap (t : ℝ) (i : Fin 3) : ℝ := if i=0 then 1 else if i=1 then 4*t-3 else 10*t-9
def M (t : ℝ) (i j : Fin 3) : ℝ := H t j/H t i*NN t i j
def B (t : ℝ) (i j : Fin 3) : ℝ := M t i j-t
theorem H_pos (t : ℝ) (ht : (9/10:ℝ)≤t) (i : Fin 3) : 0<H t i := by
  fin_cases i <;> norm_num [H] <;> linarith
theorem H_cap (t : ℝ) (i : Fin 3) : H t i=t+cap t i/7 := by
  fin_cases i <;> norm_num [H,cap] <;> ring
theorem W_eq (t : ℝ) (ht : (9/10:ℝ)≤t) (i : Fin 3) : W i=7*rr t i*H t i := by
  have h0 : 7*t+1≠0 := by linarith
  have h1 : 11*t-3≠0 := by linarith
  have h2 : 17*t-9≠0 := by linarith
  fin_cases i <;> norm_num [W,rr,H] <;> field_simp [h0,h1,h2]
theorem M_caps (t : ℝ) (hl : lo≤t) (hh : t≤hi) (_hr : (∑ i,rr t i)=1)
    (j : Fin 3) : (∑ i,W i*B t i j)=cap t j := by
  have ht : (9/10:ℝ)≤t := by unfold lo at hl; linarith
  have hp (i : Fin 3) : H t i≠0 := (H_pos t ht i).ne'
  have he (i : Fin 3) : W i*M t i j=7*H t j*(rr t i*NN t j i) := by
    rw [W_eq t ht i,M,NN_symm t i j]
    field_simp [hp i]
  have hw : (∑ i,W i)=7 := by norm_num [W,Fin.sum_univ_three]
  unfold B
  simp_rw [mul_sub,Finset.sum_sub_distrib,he,←Finset.mul_sum,←Finset.sum_mul]
  rw [NN_row t hl hh j,hw,H_cap]
  ring

theorem M_quartic (t : ℝ) (hl : lo≤t) (hh : t≤hi) (hr : (∑ i,rr t i)=1)
    (x y : Fin 3→ℝ) : 0≤rowQuartic t (B t) x y := by
  have ht : (9/10:ℝ)≤t := by unfold lo at hl; linarith
  have hH (i : Fin 3) := H_pos t ht i
  have hR (i : Fin 3) := rr_pos t hl hh i
  let u : Fin 3→ℝ := fun i=>x i*Real.sqrt (H t i)/Real.sqrt (rr t i)
  let v : Fin 3→ℝ := fun i=>y i/(Real.sqrt (H t i)*Real.sqrt (rr t i))
  have hu (i : Fin 3) : (u i)^2=(x i)^2*(H t i/rr t i) := by
    simp [u,div_pow,mul_pow,Real.sq_sqrt (hH i).le,Real.sq_sqrt (hR i).le]; ring
  have hv (i : Fin 3) : (v i)^2=(y i)^2/(H t i*rr t i) := by
    simp [v,div_pow,mul_pow,Real.sq_sqrt (hH i).le,Real.sq_sqrt (hR i).le]
  have huv (i : Fin 3) : rr t i*u i*v i=x i*y i := by
    dsimp [u,v]
    field_simp [(Real.sqrt_pos.2 (hH i)).ne',(Real.sqrt_pos.2 (hR i)).ne']
    rw [Real.sq_sqrt (hR i).le]
    ring
  have he (i j : Fin 3) : rr t i*rr t j*NN t i j*(u j)^2*(v i)^2=M t i j*(x j)^2*(y i)^2 := by
    rw [hu,hv,M]
    field_simp [(hH i).ne',(hR i).ne',(hR j).ne']
  have hn := NN_full_weighted_gate t hl hh hr u v
  unfold MM at hn
  simp_rw [he,huv] at hn
  unfold rowQuartic B
  simp only [Fin.sum_univ_three] at hn ⊢
  nlinarith only [hn]

theorem L_floor (t : ℝ) (hl : lo≤t) (hh : t≤hi)
    (i j : Fin 3) (hij : i≠j) : t*(H t i/H t j)≤L t i j := by
  have ht : (9/10:ℝ)≤t := by unfold lo at hl; linarith
  have ht0 : 0≤t := by linarith
  have ht1 : t≤1 := by unfold hi at hh; linarith
  have h0 : 0<7*t+1 := by linarith
  have h1 : 0<11*t-3 := by linarith
  have h2 : 0<17*t-9 := by linarith
  have o01 : 11*t-3≤7*t+1 := by linarith
  have o12 : 17*t-9≤11*t-3 := by linarith
  have o02 := o12.trans o01
  have q01 : (11*t-3)/(7*t+1)≤(7*t+1)/(11*t-3) :=
    div_le_div₀ h0.le o01 h1 o01
  have q02 : (17*t-9)/(7*t+1)≤(7*t+1)/(17*t-9) :=
    div_le_div₀ h0.le o02 h2 o02
  have q12 : (17*t-9)/(11*t-3)≤(11*t-3)/(17*t-9) :=
    div_le_div₀ h1.le o12 h2 o12
  have e (a b : ℝ) : t*(a/7/(b/7))=t*a/b := by ring
  fin_cases i <;> fin_cases j <;> try (norm_num [H,L] at hij ⊢)
  all_goals try exact (hij rfl).elim
  all_goals try rw [e]
  all_goals first | (rw [mul_div_assoc,mul_div_assoc]; exact mul_le_mul_of_nonneg_left q01 ht0) |
    (rw [mul_div_assoc,mul_div_assoc]; exact mul_le_mul_of_nonneg_left q02 ht0) |
    (rw [mul_div_assoc,mul_div_assoc]; exact mul_le_mul_of_nonneg_left q12 ht0)

theorem M_floor (t : ℝ) (hl : lo≤t) (hh : t≤hi) (hr : (∑ i,rr t i)=1)
    (i j : Fin 3) : t≤M t i j := by
  have ht : (9/10:ℝ)≤t := by unfold lo at hl; linarith
  have ht1 : t≤1 := by unfold hi at hh; linarith
  have hp (i : Fin 3) : 0<H t i := H_pos t ht i
  by_cases hij : i=j
  · subst j; simp [M,(hp i).ne']; exact ht1.trans (NN_diag_floor t hl hh hr i)
  rw [M,NN_offdiag t i j hij]
  have he := mul_le_mul_of_nonneg_left (L_floor t hl hh i j hij)
    (div_nonneg (hp j).le (hp i).le)
  have eq : H t j/H t i*(t*(H t i/H t j))=t := by field_simp [(hp i).ne',(hp j).ne']
  rwa [eq] at he

theorem actual_attainment (t : ℝ) (hl : lo≤t) (hh : t≤hi) (hr : (∑ i,rr t i)=1) :
    (∀ i j,0≤B t i j) ∧
    (∀ j,(∑ i,W i*B t i j)=cap t j) ∧
    (∀ p q : Fin 3→ℝ,prob p → prob q → rowProbability t (B t) p q) := by
  exact ⟨fun i j=>sub_nonneg.mpr (M_floor t hl hh hr i j), M_caps t hl hh hr,
    (quartic_all_iff_probability t (B t)).1 (M_quartic t hl hh hr)⟩

theorem actual_minimal (t u : ℝ) (hl : lo≤t) (_hh : t≤hi) (hr : ∑ i,rr t i=1)
    (V : Fin 3→Fin 3→ℝ) (hV : ∀ i j,0≤V i j)
    (hc : ∀ j,(∑ i,W i*V i j)≤cap u j)
    (hg : ∀ p q : Fin 3→ℝ,prob p → prob q → rowProbability u V p q) : t≤u := by
  have hwpos (i : Fin 3) : 0<W i := by fin_cases i <;> norm_num [W]
  have hnon : 0≤∑ i,W i*V i 2 := Finset.sum_nonneg fun i _=>mul_nonneg (hwpos i).le (hV i 2)
  have hu : (9/10:ℝ)≤u := by
    have he := hnon.trans (hc 2)
    norm_num [cap] at he
    linarith
  have ht : (9/10:ℝ)≤t := by unfold lo at hl; linarith
  let q : Fin 3→ℝ := fun i=>W i/7
  have hqs : ∑ i,q i=1 := by norm_num [q,W,Fin.sum_univ_three]
  have hq (i : Fin 3) : 0<q i := div_pos (hwpos i) (by norm_num)
  have hcol (j : Fin 3) : (∑ i,q i*(u+V i j))≤H u j := by
    have e : (∑ i,q i*(u+V i j))=u+(∑ i,W i*V i j)/7 := by
      simp [Fin.sum_univ_three,q,W]
      ring
    rw [e,H_cap]
    linarith only [hc j]
  have hpU (i : Fin 3) := H_pos u hu i
  have hpT (i : Fin 3) := H_pos t ht i
  have hb := D5.S3.Quantum.Recovery.Projection.ReversibleMarkovIncidenceRoot.finite_root_lower u V q (H u) (fun i=>(hq i).le) hpU hcol hg
  have hrq (i : Fin 3) : rr t i=q i/H t i := by
    have he := W_eq t ht i
    dsimp [q]
    field_simp [(hpT i).ne']
    linarith
  by_contra! hbad
  have hmon (i : Fin 3) : H u i<H t i := by
    fin_cases i <;> norm_num [H] <;> linarith
  have hlt (i : Fin 3) : q i/H t i<q i/H u i :=
    div_lt_div_of_pos_left (hq i) (hpU i) (hmon i)
  have ht1 : (∑ i,q i/H t i)=1 := by simp_rw [←hrq]; exact hr
  rw [Fin.sum_univ_three] at hb ht1
  linarith only [hb,ht1,hlt 0,hlt 1,hlt 2]

theorem exact_incidence_partition_separation :
    ∃ t : ℝ,lo≤t ∧ t≤hi ∧ (∑ i,rr t i)=1 ∧
      (∀ i j,0≤B t i j) ∧
      (∀ j,(∑ i,W i*B t i j)=cap t j) ∧
      (∀ p q : Fin 3→ℝ,prob p → prob q → rowProbability t (B t) p q) ∧
      (∀ u : ℝ,∀ V : Fin 3→Fin 3→ℝ, (∀ i j,0≤V i j) →
          (∀ j,(∑ i,W i*V i j)≤cap u j) →
          (∀ p q : Fin 3→ℝ,prob p → prob q → rowProbability u V p q) → t≤u) ∧
      (∀ g p02 p12 : ℝ,0≤p02 → 0≤p12 → g+p02+p12≤1 →
        L t 0 2≤g+p02/(rr t 0+rr t 2) →
        L t 1 2≤g+p12/(rr t 1+rr t 2) → False) := by
  obtain ⟨t,hl,hh,hr⟩ := root_exists
  obtain ⟨hn,hc,hg⟩ := actual_attainment t hl hh hr
  refine ⟨t,hl,hh,hr,hn,hc,hg,fun u V hv hc hg=>actual_minimal t u hl hh hr V hv hc hg,?_⟩
  intro g p02 p12 hp02 hp12 hm hf02 hf12
  exact no_partition_mixture (rr t 0) (rr t 1) (rr t 2) (L t 0 2) (L t 1 2) g p02 p12
    (rr_pos t hl hh 0) (rr_pos t hl hh 1) (rr_pos t hl hh 2)
    (by simpa [Fin.sum_univ_three] using hr) hp02 hp12 hm hf02 hf12
    (literal_partition_excess t hl hh hr)

end
end D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.triangle_nonnegative
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.certified_triangle
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.no_partition_mixture
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.weighted_gate
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.root_exists
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.rr_interval
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.L_interval
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.literal_partition_excess
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.literal_triangle
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.rr_pos
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.NN_symm
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.NN_offdiag
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.NN_row
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.NN_diagonal_balance
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.NN_diag_floor
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.NN_pos
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.NN_full_weighted_gate
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.H_pos
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.H_cap
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.W_eq
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.M_caps
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.M_quartic
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.L_floor
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.M_floor
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.actual_attainment
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.actual_minimal
#print axioms D5.S3.Quantum.Recovery.Projection.CanonicalReversibleRoot.exact_incidence_partition_separation
