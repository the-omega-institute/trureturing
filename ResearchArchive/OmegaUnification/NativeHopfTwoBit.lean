import NativeHopfThresholdBit
namespace NativeHopfTwoBit
open NativeHopfOriented NativeHopfRaw NativeHopfHex NativeHopfRigidity
open NativeHopfFrame NativeHopfTime Real Quaternion
noncomputable section

abbrev Tag := Bool × Bool
def project (t : Tag) (q : Quaternion ℝ) :=
  (if t.1 then (1:ℝ) else -1) * (if t.2 then q.imI else q.imJ+q.imK)

set_option maxHeartbeats 4000000 in
theorem left (i : ℕ) (hi : i < 8) (b : Bool) :
    ∃ t : Tag, ∀ q : Quaternion ℝ, q.imI = 0 →
      project t (H (spin i) q) = if b then q.imJ else q.imK := by
  interval_cases i <;> cases b <;>
    first
    | (refine ⟨(true,true),?_⟩; intro q h; norm_num [project,H,spin,NativeHopfHex.sgn,h]; ring1)
    | (refine ⟨(true,false),?_⟩; intro q h; norm_num [project,H,spin,NativeHopfHex.sgn,h]; ring1)
    | (refine ⟨(false,true),?_⟩; intro q h; norm_num [project,H,spin,NativeHopfHex.sgn,h]; ring1)
    | (refine ⟨(false,false),?_⟩; intro q h; norm_num [project,H,spin,NativeHopfHex.sgn,h]; ring1)

def mid (i : ℕ) (x : ℝ) := H (rot x) (H (star (spin i)) axisI)
set_option maxHeartbeats 4000000 in
theorem right (i : ℕ) (hi : i < 8) :
    ∃ b : Bool, ∃ s : Bool, ∀ x : ℝ, (if s then (1:ℝ) else -1) *
      (if b then (mid i x).imJ else (mid i x).imK) = sin (π*x/128) := by
  interval_cases i <;>
    first
    | (refine ⟨true,true,?_⟩; intro x; rw [show π*x/128 = 2*(π*x/256) by ring,sin_two_mul]; norm_num [mid,H,spin,rot,NativeHopfHex.sgn,axisI]; ring1)
    | (refine ⟨true,false,?_⟩; intro x; rw [show π*x/128 = 2*(π*x/256) by ring,sin_two_mul]; norm_num [mid,H,spin,rot,NativeHopfHex.sgn,axisI]; ring1)
    | (refine ⟨false,true,?_⟩; intro x; rw [show π*x/128 = 2*(π*x/256) by ring,sin_two_mul]; norm_num [mid,H,spin,rot,NativeHopfHex.sgn,axisI]; ring1)
    | (refine ⟨false,false,?_⟩; intro x; rw [show π*x/128 = 2*(π*x/256) by ring,sin_two_mul]; norm_num [mid,H,spin,rot,NativeHopfHex.sgn,axisI]; ring1)

theorem projectable (g : Fin 64) :
    ∃ t : Tag, ∀ x : ℝ, project t (output g x) = sin (π*x/128) := by
  obtain ⟨b,s,h⟩ := right (g.val%8) (by omega)
  obtain ⟨⟨u,v⟩,e⟩ := left (g.val/8) (by omega) b
  refine ⟨(s == u,v),?_⟩
  intro x
  have comp (p q r : Quaternion ℝ) : H (p*q) r = H p (H q r) := by
    simp [H,star_mul,mul_assoc]
  have hi : (mid (g.val%8) x).imI = 0 :=
    (NativeHopfBit.rightLaw (g.val%8) (by omega) x).1
  rw [output,comp,comp,← h x,← e _ hi]
  unfold mid
  cases s <;> cases u <;> simp [project]

def tag (g : Fin 64) : Tag := Classical.choose (projectable g)
def read (t : Tag) (q : Quaternion ℝ) := 128*arcsin (project t q)/π

theorem exactTwo (g : Fin 64) (x : ℝ) (k : ℤ) (hx : |x| ≤ 64) :
    read (tag g) (output g (x+256*k)) = x := by
  have e : ∀ y : ℝ, project (tag g) (output g y) = sin (π*y/128) :=
    Classical.choose_spec (projectable g)
  have a := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 pi_pos.le
  have b := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 pi_pos.le
  rw [read,e,show π*(x+256*k)/128 = π*x/128 + k*(2*π) by ring,
    sin_add_int_mul_two_pi,arcsin_sin (by linarith) (by linarith)]
  field_simp

open NativeHopfThresholdBit

theorem extra (x : ℝ) : output 0 x = output 1 (64+x) := by
  have t (y : ℝ) :
      output 1 y = (⟨0,sin (π*y/128),0,cos (π*y/128)⟩ : Quaternion ℝ) := by
    rw [show π*y/128 = 2*(π*y/256) by ring,cos_two_mul',sin_two_mul]
    ext <;> norm_num [output,H,rot,spin,NativeHopfHex.sgn,axisI] <;> ring
  rw [base,t,show π*(64+x)/128 = π/2 + π*x/128 by ring,
    sin_add,cos_add,Real.sin_pi_div_two,Real.cos_pi_div_two]
  simp [point]

theorem flipExtra (y : ℝ) : output 1 y = output 25 (-y) := by
  have e : π * -y / 256 = -(π*y/256) := by ring
  simp only [output,rot,e,Real.sin_neg,Real.cos_neg]
  ext <;> norm_num [H,spin,NativeHopfHex.sgn,axisI] <;> ring

set_option maxHeartbeats 2000000 in
theorem sixTags {T : Type} [Fintype T] (tag : Fin 64 → T) (D : T → Quaternion ℝ → ℝ)
    (r : ℝ) (hr : 64 < r)
    (ok : ∀ (g : Fin 64) (x : ℝ), |x| ≤ r → D (tag g) (output g x) = x) :
    6 ≤ Fintype.card T := by
  let x := min (r-64) 32 / 2
  have lo : 0 < x := by unfold x; exact half_pos (lt_min (by linarith) (by norm_num))
  have hi : x < 32 := by unfold x; linarith [min_le_right (r-64) (32:ℝ)]
  have xr : 64+x < r := by unfold x; linarith [min_le_left (r-64) (32:ℝ)]
  have h0 := ok 0 x (by rw [abs_le]; constructor <;> linarith)
  have h1 := ok 27 (-x) (by rw [abs_le]; constructor <;> linarith)
  have h2 := ok 26 (64-x) (by rw [abs_le]; constructor <;> linarith)
  have h3 := ok 2 (-(64-x)) (by rw [abs_le]; constructor <;> linarith)
  have h4 := ok 1 (64+x) (by rw [abs_le]; constructor <;> linarith)
  have h5 := ok 25 (-(64+x)) (by rw [abs_le]; constructor <;> linarith)
  rw [← NativeHopfSign.mirror] at h1
  rw [← collision] at h2
  rw [← opposite,← collision] at h3
  rw [← extra] at h4
  rw [← flipExtra,← extra] at h5
  let f : Fin 6 → T := ![tag 0,tag 27,tag 26,tag 2,tag 1,tag 25]
  have inj : Function.Injective f := by
    intro i j e
    have t := congrArg (fun k => D k (output 0 x)) e
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals norm_num [f,h0,h1,h2,h3,h4,h5] at t
    all_goals linarith
  simpa using Fintype.card_le_of_injective f inj

theorem twoThreshold (r : ℝ) :
    (∃ (label : Fin 64 → Tag) (D : Tag → Quaternion ℝ → ℝ),
      ∀ (g : Fin 64) (x : ℝ) (k : ℤ), |x| ≤ r →
        D (label g) (output g (x+256*k)) = x) ↔ r ≤ 64 := by
  constructor
  · rintro ⟨label,D,ok⟩
    by_contra! h
    have t := sixTags label D r h (fun g x hx => by simpa using ok g x 0 hx)
    norm_num [Tag,Fintype.card_prod] at t
  · intro h
    exact ⟨tag,read,fun g x k hx => exactTwo g x k (hx.trans h)⟩

#print axioms twoThreshold
#print axioms sixTags
#print axioms exactTwo
#print axioms left
#print axioms right
end
end NativeHopfTwoBit
