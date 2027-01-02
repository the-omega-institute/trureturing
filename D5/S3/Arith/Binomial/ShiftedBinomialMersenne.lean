/- GID: D5/S3/Arith/Binomial/ShiftedBinomialMersenne
   generality: G
   mirror-B: D5/B/S3/Arith/Binomial/ShiftedBinomialMersenne
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Literal binary Hamming-weight transition and exact Mersenne half-slope interior reachability classification. -/
import D5.S3.Arith.Binomial.ShiftedBinomialCore
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Binomial.ShiftedBinomialMersenne
open D5.S3.Arith.Binomial.ShiftedBinomialCore

def weight : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,z => z%2 + weight m (z/2)

theorem weight_le (m z:ℕ) : weight m z≤m := by
  induction m generalizing z with
  | zero => simp [weight]
  | succ m ih =>
    rw [weight]
    have := ih (z/2)
    omega

theorem weight_low {m z:ℕ} (hz:z<2^m) :
    weight (m+1) z=weight m z := by
  induction m generalizing z with
  | zero =>
    have hz':z=0:=by simpa using hz
    simp [hz',weight]
  | succ m ih =>
    have hpow:2^(m+1)=2*(2^m):=by rw [pow_succ];ring
    have hq:z/2<2^m:=by omega
    change z%2+weight (m+1) (z/2)=z%2+weight m (z/2)
    rw [ih hq]

theorem weight_top {m z:ℕ} (hz:z<2^m) :
    weight (m+1) (2^m+z)=1+weight m z := by
  induction m generalizing z with
  | zero =>
    have hz':z=0:=by simpa using hz
    simp [hz',weight]
  | succ m ih =>
    have hpow:2^(m+1)=2*(2^m):=by rw [pow_succ];ring
    have hq:z/2<2^m:=by omega
    have hm:(2^(m+1)+z)%2=z%2:=by omega
    have hd:(2^(m+1)+z)/2=2^m+z/2:=by omega
    change (2^(m+1)+z)%2+weight (m+1) ((2^(m+1)+z)/2)=1+(z%2+weight m (z/2))
    rw [hm,hd,ih hq]
    omega

theorem weight_all_ones (m:ℕ) :
    weight m (2^m-1)=m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    have hpos:0<2^m:=by positivity
    have hpow:2^(m+1)=2*(2^m):=by rw [pow_succ];ring
    have hm:(2^(m+1)-1)%2=1:=by omega
    have hd:(2^(m+1)-1)/2=2^m-1:=by omega
    simp [weight,hm,hd,ih,Nat.add_comm]

theorem weight_max_eq {m z:ℕ} (hz:z<2^m) (hw:weight m z=m) :
    z=2^m-1 := by
  induction m generalizing z with
  | zero => omega
  | succ m ih =>
    have hpos:0<2^m:=by positivity
    have hpow:2^(m+1)=2*(2^m):=by rw [pow_succ];ring
    have hq:z/2<2^m:=by omega
    have hle:=weight_le m (z/2)
    rw [weight] at hw
    have hodd:z%2=1:=by omega
    have hmax:weight m (z/2)=m:=by omega
    have hv:=ih hq hmax
    omega

theorem weight_single_zero {m z:ℕ} (hm:0<m) (hz:z<2^m) (hw:weight m z=m-1) :
    ∃ j:ℕ, j<m ∧ z=2^m-1-2^j := by
  induction m generalizing z with
  | zero => omega
  | succ m ih =>
    have hpos:0<2^m:=by positivity
    have hpow:2^(m+1)=2*(2^m):=by rw [pow_succ];ring
    have hq:z/2<2^m:=by omega
    rw [weight] at hw
    by_cases he:z%2=0
    · have hmax:weight m (z/2)=m:=by omega
      have hqmax:=weight_max_eq hq hmax
      exact ⟨0,by omega,by omega⟩
    · have ho:z%2=1:=by omega
      have hm0:0<m:=by omega
      have hmax:weight m (z/2)=m-1:=by omega
      obtain ⟨j,hjm,hj⟩ := ih hm0 hq hmax
      refine ⟨j+1,by omega,?_⟩
      have hpowj:2^(j+1)=2*(2^j):=by rw [pow_succ];ring
      have hjpow:2^j<2^m:=Nat.pow_lt_pow_right (by decide) hjm
      omega

theorem binary_weight_step {r z w:ℕ} (hz:z<2^(r+2))
    (he:(z%2=0∧w=z/2)∨(z%2=1∧w=z/2+2^(r+1))∨(z%2=1∧w=z/2+2^r)) :
    weight (r+2) w≤weight (r+2) z := by
  have hp:0<2^r:=by positivity
  have hp1:2^(r+1)=2*2^r:=by rw [pow_succ];ring
  have hp2:2^(r+2)=2*2^(r+1):=by rw [pow_succ];ring
  have hq:z/2<2^(r+1):=by omega
  change weight (r+2) w≤z%2+weight (r+1) (z/2)
  rcases he with ⟨hmod,rfl⟩|⟨hmod,rfl⟩|⟨hmod,rfl⟩
  · rw [weight_low hq,hmod,zero_add]
  · rw [add_comm (z/2),weight_top hq,hmod]
  · by_cases hsmall:z/2<2^r
    · have hq2:z/2+2^r<2^(r+1):=by omega
      rw [weight_low hq2,add_comm (z/2),weight_top hsmall,weight_low hsmall,hmod]
    · let t:=z/2-2^r
      have ht:t<2^r:=by dsimp [t];omega
      have hqeq:z/2=2^r+t:=by dsimp [t];omega
      have hq':z/2+2^r=2^(r+1)+t:=by omega
      rw [hq',weight_top (by omega : t<2^(r+1)),weight_low ht,hqeq,weight_top ht,hmod]
      omega


def upper (r:ℕ) : ℤ := ((2^(r+2):ℕ):ℤ)-1
def lower (r:ℕ) : ℤ := ((2^(r+1):ℕ):ℤ)-1

theorem slopes_pos (r:ℕ) : 0<lower r ∧ lower r<upper r := by
  have hp : 0<2^r:=by positivity
  have hp1:2^(r+1)=2*2^r:=by rw [pow_succ];ring
  have hp2:2^(r+2)=2*2^(r+1):=by rw [pow_succ];ring
  unfold upper lower
  omega

theorem actual_binary_step {r z w:ℕ} (h:Step (upper r) (lower r) 2 (z:ℤ) (w:ℤ)) :
    (z%2=0∧w=z/2)∨(z%2=1∧w=z/2+2^(r+1))∨(z%2=1∧w=z/2+2^r) := by
  obtain ⟨s,t,hs,ht,hst,h⟩:=h
  have hp1:2^(r+1)=2*2^r:=by rw [pow_succ];ring
  have hp2:2^(r+2)=2*2^(r+1):=by rw [pow_succ];ring
  rcases (show s=0∧t=0 ∨ s=1∧t=0 ∨ s=0∧t=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [upper,lower] at h
    exact Or.inl ⟨by omega,by omega⟩
  · have hh : (2:ℤ)*(w:ℤ)+1=(z:ℤ)+((2^(r+2):ℕ):ℤ) := by
      unfold upper lower at h
      norm_num at h
      push_cast
      linarith
    have hN : 2*w+1=z+2^(r+2) := by exact_mod_cast hh
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · have hh : (2:ℤ)*(w:ℤ)+1=(z:ℤ)+((2^(r+1):ℕ):ℤ) := by
      unfold upper lower at h
      norm_num at h
      push_cast
      linarith
    have hN : 2*w+1=z+2^(r+1) := by exact_mod_cast hh
    exact Or.inr (Or.inr ⟨by omega,by omega⟩)

theorem reach_weight_lower {r:ℕ} {z:ℤ} (h:Reach (upper r) (lower r) 2 z)
    (hz:Interior (upper r) z) : r+1≤weight (r+2) z.toNat := by
  induction h with
  | target =>
    have hp:0<2^(r+1):=by positivity
    have htn:(lower r).toNat=2^(r+1)-1:=by unfold lower; omega
    rw [htn,weight_low (by omega : 2^(r+1)-1<2^(r+1)),weight_all_ones]
  | @prepend z w he hw ih =>
    obtain ⟨hb,hba⟩:=slopes_pos r
    have hwI:=step_interior (by omega : (1:ℤ)<2) hb hba hz he
    have hzw:Step (upper r) (lower r) 2 (z.toNat:ℤ) (w.toNat:ℤ):=by
      rw [Int.toNat_of_nonneg (le_of_lt hz.1),Int.toNat_of_nonneg (le_of_lt hwI.1)]
      exact he
    have hzbound:z.toNat<2^(r+2):=by
      have hzi:=hz.2
      unfold upper at hzi
      have hnat:(z.toNat:ℤ)<((2^(r+2):ℕ):ℤ):=by
        rw [Int.toNat_of_nonneg (le_of_lt hz.1)]
        omega
      exact_mod_cast hnat
    exact le_trans (ih hwI) (binary_weight_step hzbound (actual_binary_step hzw))

theorem missing_bit_reach (r j:ℕ) :
    Reach (upper r) (lower r) 2 (upper r-((2^j:ℕ):ℤ)) := by
  induction j with
  | zero =>
    apply Reach.prepend _ (Reach.target : Reach (upper r) (lower r) 2 (lower r))
    refine ⟨0,0,by omega,by omega,by omega,?_⟩
    have hp2:2^(r+2)=2*2^(r+1):=by rw [pow_succ];ring
    unfold upper lower
    omega
  | succ j ih =>
    apply Reach.prepend _ ih
    refine ⟨1,0,by omega,by omega,by omega,?_⟩
    have hpj:2^(j+1)=2*2^j:=by rw [pow_succ];ring
    simp [hpj]
    ring

theorem mersenne_interior_iff_weight {r z:ℕ}
    (hz0:0<z) (hz:z<2^(r+2)-1) :
    Reach (upper r) (lower r) 2 (z:ℤ) ↔ weight (r+2) z=r+1 := by
  constructor
  · intro h
    have hI:Interior (upper r) (z:ℤ):=by
      unfold Interior upper
      constructor <;> omega
    have hlow:=reach_weight_lower h hI
    have hle:=weight_le (r+2) z
    have hne:weight (r+2) z≠r+2:=by
      intro he
      have hz' : z<2^(r+2):=by omega
      have hzmax:=weight_max_eq hz' he
      omega
    simp at hlow
    omega
  · intro h
    obtain ⟨j,hj,hzj⟩:=weight_single_zero (m:=r+2) (z:=z) (by omega) (by omega) (by omega)
    have hjp:2^j<2^(r+2):=Nat.pow_lt_pow_right (by decide) hj
    have he:(z:ℤ)=upper r-((2^j:ℕ):ℤ):=by
      unfold upper
      omega
    rw [he]
    exact missing_bit_reach r j

end D5.S3.Arith.Binomial.ShiftedBinomialMersenne
