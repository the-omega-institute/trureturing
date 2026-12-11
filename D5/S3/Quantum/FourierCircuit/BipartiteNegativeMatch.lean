/- GID: D5/S3/Quantum/FourierCircuit/BipartiteNegativeMatch
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BipartiteNegativeMatch
   mirror-E: none(waiver:common-c3-strict-two-plus-two-chart)
   anchors: []
   utility: none
   digest: A single negative-sector equality of within-pair profiles contradicts physical phase transport. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

open scoped Matrix
open Matrix



namespace D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch

def cyclicTransport (x y z : ℂ) := x*z*(star y)^2

private theorem rhs_star (x y z : ℂ) :
    cyclicTransport (star x) (star y) (star z) = star (cyclicTransport x y z) := by
  simp [cyclicTransport]

/-- Opposite triangles have equal transport readout by the oriented cross cancellation,
but their physical sector triples are conjugates. Their common internal factor is real. -/
theorem internal_im_zero {x y z d f : ℂ} (hf : f ≠ 0)
    (h₀ : (f * star f) * d = cyclicTransport x y z)
    (h₁ : (f * star f) * d = cyclicTransport (star x) (star y) (star z)) : d.im = 0 := by
  rw [rhs_star, ← h₀] at h₁
  simp only [star_mul', star_star] at h₁
  have hs : star f ≠ 0 := by
    intro hn
    apply hf
    simpa using congrArg (star : ℂ → ℂ) hn
  have hh₁ : (f * star f) * d = (f * star f) * star d := by
    calc
      (f * star f) * d = (star f * f) * star d := h₁
      _ = (f * star f) * star d := by rw [mul_comm (star f) f]
  have hc : d = star d := mul_left_cancel₀ (mul_ne_zero hf hs) hh₁
  have hh := congrArg Complex.im hc
  simp at hh
  linarith

theorem cyclic_real_forces_cube {x y z : ℂ}
    (hy : y.re = 0) (hyi : y.im ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
    (h₁ : (cyclicTransport x y z).im = 0) (h₂ : (cyclicTransport y x z).im = 0) : (x^3).re = 0 := by
  have hxy : (x*z).im = 0 := by
    simp only [cyclicTransport, pow_two, Complex.mul_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, hy] at h₁
    ring_nf at h₁ ⊢
    have hn : y.im^2 ≠ 0 := pow_ne_zero _ hyi
    have hh : (x.re * z.im + x.im * z.re) * y.im^2 = 0 := by
      linear_combination -h₁
    exact (mul_eq_zero.mp hh).resolve_right hn
  have hxzr : (x*z).re ≠ 0 := by
    intro hr
    apply mul_ne_zero hx hz
    apply Complex.ext <;> simp [hr, hxy]
  have hn : (x*star x).im = 0 := by simp [Complex.mul_im, Complex.star_def]; ring
  have h := congrArg Complex.im (show cyclicTransport y x z * (x*star x) = (x*z) * y * (star x)^3 by
    unfold cyclicTransport; ring)
  simp only [Complex.mul_im, Complex.mul_re, h₂, hn, hxy, hy, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at h
  have hh : (x*z).re * y.im * ((star x)^3).re = 0 := by simpa only [Complex.mul_re] using h.symm
  have hc := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hxzr hyi)
  rw [← star_pow] at hc
  change (star (x^3)).re = 0 at hc
  exact (Complex.conj_re (x^3)) ▸ hc

/-- The four-point physical Gram yields these AAB triangle invariants.
The imaginary signs are not assumed and may be different across sectors. -/
structure Sector (a b c : ℝ) (z : ℂ) : Prop where
  ha : 0 < a
  hA : a < 1
  hb : 0 < b
  hB : b < 1
  rank : c^2 = a*b
  re : z.re = (a+c)/2
  norm : Complex.normSq z = a*((1+c)/2)^2

private theorem sector_window {a b c : ℝ} {z : ℂ} (h : Sector a b c z) :
    -1<c ∧ c<1 := by
  have hab : a*b < 1 := (show a*b < b by simpa only [one_mul] using mul_lt_mul_of_pos_right h.hA h.hb).trans h.hB
  constructor
  · by_contra! hn
    have hh := mul_nonneg (show 0≤-1-c by linarith) (show 0≤1-c by linarith)
    nlinarith only [hh,h.rank,hab]
  · by_contra! hn
    have hh := mul_nonneg (show 0≤c-1 by linarith) (show 0≤1+c by linarith)
    nlinarith only [hh,h.rank,hab]

private theorem sector_nonzero {a b c : ℝ} {z : ℂ} (h : Sector a b c z) : z ≠ 0 := by
  have hw : 0<(1+c)/2 := by linarith [(sector_window h).1]
  have hp : 0<a*((1+c)/2)^2 := mul_pos h.ha (pow_pos hw _)
  intro hn
  have he := h.norm
  rw [hn, Complex.normSq_zero] at he
  exact hp.ne' he.symm

private theorem phase_ratio {z : ℂ} (hn : (z^3).re=0) :
    z.re=0 ∨ 4*z.re^2=3*Complex.normSq z := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im] at hn
  have hh : z.re * (z.re^2 - 3*z.im^2) = 0 := by linear_combination hn
  rcases mul_eq_zero.mp hh with h|h
  · exact Or.inl h
  · right
    rw [Complex.normSq_apply]
    linarith only [h]

private theorem phase_to_sum {a b c : ℝ} {z : ℂ} (h : Sector a b c z)
    (hr : 4*z.re^2=3*Complex.normSq z) :
    4*(a+b)=3-2*c+3*c^2 := by
  rw [h.re,h.norm] at hr
  have e : a*(4*(a+b)-(3-2*c+3*c^2))=0 := by
    linear_combination 4*hr - 4*h.rank
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h.ha.ne')

private theorem phase_zero_sum {a b c : ℝ} {z : ℂ} (h : Sector a b c z) (hz : z.re=0) :
    a+b = -2*c := by
  have hc : c = -a := by linarith [h.re]
  have hz' : a*(a-b)=0 := by rw [hc] at h; nlinarith only [h.rank]
  have hab := sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left h.ha.ne')
  linarith

private theorem positive_sum_bound {a b c : ℝ} {z : ℂ} (h : Sector a b c z)
    (hc : 0<c) (hz : (z^3).re=0) : c≤1/3 ∧ a+b≤3/4 := by
  have hq : 4*(a+b)=3-2*c+3*c^2 := by
    rcases phase_ratio hz with hz|hr
    · exfalso
      linarith [h.re,h.ha]
    · exact phase_to_sum h hr
  have hg : 2*c≤a+b := by
    have hh : 0≤a*(a+b-2*c) := by nlinarith only [sq_nonneg (a-c),h.rank]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh h.ha)
  have hc' : c≤1/3 := by
    by_contra! hn
    have hh := mul_pos (show 0<3*c-1 by linarith) (show 0<3-c by linarith [(sector_window h).2])
    nlinarith only [hh,hq,hg]
  have hh := mul_nonneg hc.le (show 0≤1-3*c by linarith)
  exact ⟨hc',by nlinarith only [hh,hq,hc]⟩

private theorem negative_sum_bound {a b c : ℝ} {z : ℂ} (h : Sector a b c z)
    (hc : c≤0) (hl : -(1/3:ℝ)≤c) (hz : (z^3).re=0) : a+b≤1 := by
  rcases phase_ratio hz with hz|hr
  · linarith [phase_zero_sum h hz]
  · have hh := mul_nonneg (show 0≤c+1/3 by linarith) (show 0≤1/3-c by linarith)
    nlinarith only [phase_to_sum h hr,hh,hl]

/-- A single negative-shift sector with identical within-block probabilities is
already excluded. Reflecting the two opposite physical triangles gives the
reality hypotheses, not reality of the individual sector Bargmann products. -/
theorem negative_match_impossible {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ} {x y z : ℂ}
    (hx : Sector a₁ b₁ c₁ x) (hy : Sector a₂ b₂ c₂ y) (hz : Sector a₃ b₃ c₃ z)
    (hneg : c₂ < 0) (hmatch : a₂=b₂)
    (ha : a₁+a₂+a₃=3/2) (hb : b₁+b₂+b₃=3/2) (hc : c₁+c₂+c₃=0)
    (ht₁ : (cyclicTransport x y z).im=0)
    (ht₂ : (cyclicTransport y x z).im=0)
    (ht₃ : (cyclicTransport y z x).im=0) : False := by
  have hsc : c₂ = -a₂ := by
    have hh : (c₂-a₂)*(c₂+a₂)=0 := by nlinarith only [hy.rank,congrArg (fun q => a₂*q) hmatch]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).resolve_left (by linarith [hy.ha]))
  have hyr : y.re=0 := by linarith [hy.re]
  have hyi : y.im≠0 := by
    intro h0
    apply sector_nonzero hy
    apply Complex.ext <;> simp [hyr,h0]
  have xcube := cyclic_real_forces_cube hyr hyi (sector_nonzero hx) (sector_nonzero hz) ht₁ ht₂
  have ht₁' : (cyclicTransport z y x).im=0 := by simpa only [cyclicTransport,mul_comm z x] using ht₁
  have zcube := cyclic_real_forces_cube hyr hyi (sector_nonzero hz) (sector_nonzero hx) ht₁' ht₃
  have hsum : a₂+b₂ = -2*c₂ := by linarith
  by_cases hp : 0<c₁
  · obtain ⟨hi,hs⟩ := positive_sum_bound hx hp xcube
    by_cases hp' : 0<c₃
    · obtain ⟨hi',hs'⟩ := positive_sum_bound hz hp' zcube
      linarith
    · have hlo : -(1/3:ℝ)≤c₃ := by linarith
      have hl2 : -(1/3:ℝ)≤c₂ := by linarith
      have hs3 := negative_sum_bound hz (by linarith) hlo zcube
      linarith
  · have hp' : 0<c₃ := by linarith
    obtain ⟨hi,hs⟩ := positive_sum_bound hz hp' zcube
    have hlo : -(1/3:ℝ)≤c₁ := by linarith
    have hl2 : -(1/3:ℝ)≤c₂ := by linarith
    have hs1 := negative_sum_bound hx (by linarith) hlo xcube
    linarith

abbrev V := Fin 3 → ℝ
def dot (v w : V) := v 0*w 0+v 1*w 1+v 2*w 2
def add (v w : V) : V := fun i => v i+w i
def sm (a : ℝ) (v : V) : V := fun i => a*v i
def tr (u v w : V) :=
    u 0*(v 1*w 2-v 2*w 1)-u 1*(v 0*w 2-v 2*w 0)+u 2*(v 0*w 1-v 1*w 0)

private theorem dot_comm (v w : V) : dot v w = dot w v := by unfold dot; ring
private theorem dot_add (u v w : V) : dot u (add v w)=dot u v+dot u w := by
  simp only [dot,add]; ring
private theorem dot_add_l (u v w : V) : dot (add u v) w=dot u w+dot v w := by
  simp only [dot,add]; ring
private theorem dot_sm (u v : V) (c : ℝ) : dot u (sm c v)=c*dot u v := by
  simp only [dot,sm]; ring
private theorem dot_sm_l (u v : V) (c : ℝ) : dot (sm c u) v=c*dot u v := by
  simp only [dot,sm]; ring

/-- Actual four physical Bloch columns and their exact block Born data. -/
structure BlochBlock (a b c : ℝ) (A A' B B' : V) : Prop where
  normA : dot A A=1
  normA' : dot A' A'=1
  normB : dot B B=1
  normB' : dot B' B'=1
  withinA : dot A A'=2*a-1
  withinB : dot B B'=2*b-1
  cross00 : dot A B=c
  cross01 : dot A B'=c
  cross10 : dot A' B=c
  cross11 : dot A' B'=c

noncomputable def trip (a c : ℝ) (A A' B : V) : ℂ := ⟨(a+c)/2,tr A A' B/4⟩

private theorem triple_sq (u v w : V) :
    tr u v w ^ 2 = dot u u*dot v v*dot w w+2*dot u v*dot u w*dot v w
      -dot u u*dot v w^2-dot v v*dot u w^2-dot w w*dot u v^2 := by
  unfold tr dot
  ring

theorem trip_sector {a b c : ℝ} {A A' B B' : V} (h : BlochBlock a b c A A' B B')
    (ha : 0<a) (hA : a<1) (hb : 0<b) (hB : b<1) (hr : c^2=a*b) :
    Sector a b c (trip a c A A' B) := by
  have ht := triple_sq A A' B
  rw [h.normA,h.normA',h.normB,h.withinA,h.cross00,h.cross10] at ht
  refine ⟨ha,hA,hb,hB,hr,rfl,?_⟩
  rw [Complex.normSq_apply]
  change ((a+c)/2)*((a+c)/2)+(tr A A' B/4)*(tr A A' B/4)=a*((1+c)/2)^2
  linear_combination ht / 16

private theorem dot_self_zero (u : V) (h : dot u u=0) : ∀ i, u i=0 := by
  unfold dot at h
  have e : u 0*u 0=0 ∧ u 1*u 1=0 ∧ u 2*u 2=0 := by
    refine ⟨?_,?_,?_⟩ <;> nlinarith only [h, mul_self_nonneg (u 0),mul_self_nonneg (u 1),mul_self_nonneg (u 2)]
  intro i
  fin_cases i
  · exact mul_self_eq_zero.mp e.1
  · exact mul_self_eq_zero.mp e.2.1
  · exact mul_self_eq_zero.mp e.2.2

/-- The physical opposed triangles are conjugates, with no assumption that
their individual sector Bargmann values are real. -/
theorem opposed_trip_conjugate {a b c : ℝ} {A A' B B' : V}
    (h : BlochBlock a b c A A' B B') (ha : 0<a) (hr : c^2=a*b) :
    trip a c A A' B'=star (trip a c A A' B) := by
  let S := add A A'
  let T := add B B'
  have hs : dot S S=4*a := by
    dsimp [S]
    rw [dot_add_l,dot_add,dot_add,h.normA,h.withinA,dot_comm A' A,h.withinA,h.normA']
    ring
  have ht : dot T T=4*b := by
    dsimp [T]
    rw [dot_add_l,dot_add,dot_add,h.normB,h.withinB,dot_comm B' B,h.withinB,h.normB']
    ring
  have hst : dot S T=4*c := by
    dsimp [S,T]
    rw [dot_add_l,dot_add,dot_add,h.cross00,h.cross01,h.cross10,h.cross11]
    ring
  let W := add T (sm (-c/a) S)
  have hw : dot W W=0 := by
    calc
      _ = dot T T + (-c/a)*dot T S + (-c/a)*dot S T + (-c/a)^2*dot S S := by
        unfold W
        rw [dot_add_l T (sm (-c/a) S),dot_add T T (sm (-c/a) S),
          dot_add (sm (-c/a) S) T (sm (-c/a) S),dot_sm T S,
          dot_sm_l S T,dot_sm_l S (sm (-c/a) S),dot_sm S S]
        ring
      _ = 0 := by
        rw [ht,dot_comm T S,hst,hs]
        field_simp [ha.ne']
        linear_combination -4*hr
  have hre : T=sm (c/a) S := by
    ext i
    have hi := dot_self_zero W hw i
    dsimp [W,add,sm] at hi ⊢
    rw [neg_div, neg_mul] at hi
    linarith
  have htr : tr A A' B'+tr A A' B=0 := by
    calc
      _ = tr A A' T := by simp only [T,tr,add]; ring
      _ = 0 := by rw [hre]; simp only [tr,sm,S,add]; ring
  apply Complex.ext
  · simp [trip,Complex.star_def]
  · simp only [trip,Complex.star_def,Complex.conj_im]
    linarith

/-- The Pauli embedding of a real Bloch vector in the literal qubit matrix. -/
noncomputable def pauliDensity (x : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1+(x 2 : ℂ))/2, ((x 0 : ℂ)-Complex.I*(x 1 : ℂ))/2;
     ((x 0 : ℂ)+Complex.I*(x 1 : ℂ))/2,(1-(x 2 : ℂ))/2]

theorem pauli_triple_trace (x y z : V) :
    Matrix.trace (pauliDensity x * pauliDensity y * pauliDensity z) =
      (⟨(1+dot x y+dot x z+dot y z)/4,tr x y z/4⟩ : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_succ,pauliDensity,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,dot,tr] <;> ring

/-- The opposed triangle model is the exact trace of the three Pauli projectors. -/
theorem trip_is_pauli_trace {a b c : ℝ} {A A' B B' : V} (h : BlochBlock a b c A A' B B') :
    Matrix.trace (pauliDensity A * pauliDensity A' * pauliDensity B) = trip a c A A' B := by
  rw [pauli_triple_trace, h.withinA, h.cross00, h.cross10]
  apply Complex.ext <;> simp [trip]
  ring

#print axioms trip_is_pauli_trace
#print axioms opposed_trip_conjugate
#print axioms trip_sector
private def columnMatrix (A A' B B' : V) : Matrix (Fin 3) (Fin 4) ℝ :=
  fun i j => (![A i,A' i,B i,B' i] : Fin 4 → ℝ) j

private def gram4 (a b c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,2*a-1,c,c; 2*a-1,1,c,c; c,c,1,2*b-1; c,c,2*b-1,1]

private theorem gram4_det (a b c : ℝ) :
    (gram4 a b c).det = 16*(1-a)*(1-b)*(a*b-c^2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,gram4,Fin.succAbove]
  ring

private theorem det_3_by_4 (w : Matrix (Fin 3) (Fin 4) ℝ) : (w.transpose*w).det=0 := by
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hi
  have hcols : LinearIndependent ℝ ((w.transpose.mulVecLin : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) ∘ w.transpose) := by
    convert hi using 1
    ext i j
    change (w.transpose *ᵥ w.transpose i) j = (w.transpose*w) j i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hw := LinearIndependent.of_comp _ hcols
  have hh := LinearIndependent.fintype_card_le_finrank hw
  rw [Module.finrank_fin_fun] at hh
  norm_num at hh

/-- Replays the genuine physical rank-three supplier on our concrete columns. -/
theorem rank_of_block {a b c : ℝ} {A A' B B' : V}
    (h : BlochBlock a b c A A' B B') (hA : a<1) (hB : b<1) : c^2=a*b := by
  let w := columnMatrix A A' B B'
  have hg : w.transpose*w = gram4 a b c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [w, columnMatrix, gram4, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      first
      | simpa only [dot,add_assoc] using h.normA
      | simpa only [dot,add_assoc] using h.normA'
      | simpa only [dot,add_assoc] using h.normB
      | simpa only [dot,add_assoc] using h.normB'
      | simpa only [dot,add_assoc] using h.withinA
      | simpa only [dot,add_assoc] using h.withinB
      | simpa only [dot,add_assoc] using h.cross00
      | simpa only [dot,add_assoc] using h.cross01
      | simpa only [dot,add_assoc] using h.cross10
      | simpa only [dot,add_assoc] using h.cross11
      | simpa only [dot,add_assoc] using (dot_comm A' A).trans h.withinA
      | simpa only [dot,add_assoc] using (dot_comm B' B).trans h.withinB
      | simpa only [dot,add_assoc] using (dot_comm B A).trans h.cross00
      | simpa only [dot,add_assoc] using (dot_comm B' A).trans h.cross01
      | simpa only [dot,add_assoc] using (dot_comm B A').trans h.cross10
      | simpa only [dot,add_assoc] using (dot_comm B' A').trans h.cross11
  have hd := det_3_by_4 w
  rw [hg,gram4_det] at hd
  have hp : 0 < 16*(1-a)*(1-b) := mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hz := (mul_eq_zero.mp hd).resolve_left hp.ne'
  linarith

#print axioms rank_of_block
/-- Both oriented triangles share the exact left transport. The common value
can be an explicit within-edge factor times a cross factor and its conjugate. -/
def PairTransport (u v w u' v' w' : ℂ) := cyclicTransport u v w = cyclicTransport u' v' w'

theorem pair_forces_real {u v w u' v' w' : ℂ}
    (hu : u'=star u) (hv : v'=star v) (hw : w'=star w)
    (ht : PairTransport u v w u' v' w') : (cyclicTransport u v w).im=0 := by
  unfold PairTransport at ht
  rw [hu,hv,hw,rhs_star] at ht
  have hm := congrArg Complex.im ht
  simp at hm
  linarith

noncomputable def tripFamily (a c : Fin 3 → ℝ) (A A' B : Fin 3 → V) (s : Fin 3) :=
  trip (a s) (c s) (A s) (A' s) (B s)

/-- Exact scoped physical exclusion. The reflected triangles and the reality
of their transports are consequences rather than assumptions. The matching
left transports are the signed-plus common-cross-factor condition. -/
theorem physical_negative_match_impossible {a b c : Fin 3 → ℝ}
    {A A' B B' : Fin 3 → V}
    (h : ∀ s, BlochBlock (a s) (b s) (c s) (A s) (A' s) (B s) (B' s))
    (ha : ∀ s, 0<a s) (hA : ∀ s, a s<1)
    (hb : ∀ s, 0<b s) (hB : ∀ s, b s<1)
    (hneg : c 1<0) (hmatch : a 1=b 1)
    (hsa : a 0+a 1+a 2=3/2) (hsb : b 0+b 1+b 2=3/2) (hsc : c 0+c 1+c 2=0)
    (h₁ : PairTransport (tripFamily a c A A' B 0) (tripFamily a c A A' B 1) (tripFamily a c A A' B 2) (tripFamily a c A A' B' 0) (tripFamily a c A A' B' 1) (tripFamily a c A A' B' 2))
    (h₀ : PairTransport (tripFamily a c A A' B 1) (tripFamily a c A A' B 0) (tripFamily a c A A' B 2) (tripFamily a c A A' B' 1) (tripFamily a c A A' B' 0) (tripFamily a c A A' B' 2))
    (h₂ : PairTransport (tripFamily a c A A' B 1) (tripFamily a c A A' B 2) (tripFamily a c A A' B 0) (tripFamily a c A A' B' 1) (tripFamily a c A A' B' 2) (tripFamily a c A A' B' 0)) : False := by
  have hr (s : Fin 3) : (c s)^2=a s*b s := rank_of_block (h s) (hA s) (hB s)
  have hk (s : Fin 3) : tripFamily a c A A' B' s=star (tripFamily a c A A' B s) :=
    opposed_trip_conjugate (h s) (ha s) (hr s)
  have hs (s : Fin 3) : Sector (a s) (b s) (c s) (tripFamily a c A A' B s) :=
    trip_sector (h s) (ha s) (hA s) (hb s) (hB s) (hr s)
  exact negative_match_impossible (hs 0) (hs 1) (hs 2)
    hneg hmatch hsa hsb hsc (pair_forces_real (hk 0) (hk 1) (hk 2) h₁)
    (pair_forces_real (hk 1) (hk 0) (hk 2) h₀) (pair_forces_real (hk 1) (hk 2) (hk 0) h₂)


noncomputable def pauliFamily (A A' B : Fin 3 → V) (s : Fin 3) :=
  Matrix.trace (pauliDensity (A s) * pauliDensity (A' s) * pauliDensity (B s))

/-- Literal trace variant: pair equality is phrased in the Pauli projectors, so
the exact physical traces are consumed by the final contradiction. -/
theorem pauli_negative_match_impossible {a b c : Fin 3 → ℝ}
    {A A' B B' : Fin 3 → V}
    (h : ∀ s, BlochBlock (a s) (b s) (c s) (A s) (A' s) (B s) (B' s))
    (ha : ∀ s, 0<a s) (hA : ∀ s, a s<1)
    (hb : ∀ s, 0<b s) (hB : ∀ s, b s<1)
    (hneg : c 1<0) (hmatch : a 1=b 1)
    (hsa : a 0+a 1+a 2=3/2) (hsb : b 0+b 1+b 2=3/2) (hsc : c 0+c 1+c 2=0)
    (h₁ : PairTransport (pauliFamily A A' B 0) (pauliFamily A A' B 1) (pauliFamily A A' B 2)
      (pauliFamily A A' B' 0) (pauliFamily A A' B' 1) (pauliFamily A A' B' 2))
    (h₀ : PairTransport (pauliFamily A A' B 1) (pauliFamily A A' B 0) (pauliFamily A A' B 2)
      (pauliFamily A A' B' 1) (pauliFamily A A' B' 0) (pauliFamily A A' B' 2))
    (h₂ : PairTransport (pauliFamily A A' B 1) (pauliFamily A A' B 2) (pauliFamily A A' B 0)
      (pauliFamily A A' B' 1) (pauliFamily A A' B' 2) (pauliFamily A A' B' 0)) : False := by
  have hp (s : Fin 3) : pauliFamily A A' B s = tripFamily a c A A' B s := trip_is_pauli_trace (h s)
  have hp' (s : Fin 3) : pauliFamily A A' B' s = tripFamily a c A A' B' s := by
    change Matrix.trace (pauliDensity (A s) * pauliDensity (A' s) * pauliDensity (B' s)) = _
    rw [pauli_triple_trace,(h s).withinA,(h s).cross01,(h s).cross11]
    apply Complex.ext <;> simp [tripFamily,trip]
    ring
  simp_rw [hp,hp'] at h₁ h₀ h₂
  exact physical_negative_match_impossible h ha hA hb hB hneg hmatch hsa hsb hsc h₁ h₀ h₂

#print axioms pauli_negative_match_impossible
#print axioms physical_negative_match_impossible
#print axioms negative_match_impossible
end D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch

namespace D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ActualBipartiteClosure

noncomputable def H (x y z : ℝ) : ℝ := (x*z-x*y-y*z)/2

def edge (h k : ℝ) : ℂ := ⟨h,k⟩

def recordedFlip (h k k' : ℝ) (d t : ℂ) : Prop :=
  d * (edge h k' * star (edge h k)) = t ∧
  d * (star (edge h k') * edge h k) = t

private theorem orientation_agreement {h k k' : ℝ} {d t : ℂ}
    (hd : d ≠ 0) (hh : h ≠ 0) (f : recordedFlip h k k' d t) : k'=k := by
  have hIm := congrArg Complex.im (mul_left_cancel₀ hd (f.1.trans f.2.symm))
  simp only [edge, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at hIm
  have hh' : h*(k'-k)=0 := by linarith only [hIm]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left hh)

/-- Positive Born data cannot hide a sign mismatch in all cyclic real slots. -/
theorem orientation_agreement_from_born {x y z k k' : ℝ} {d₀ d₁ t₀ t₁ : ℂ}
    (hy : 0<y) (hz : 0<z) (hd₀ : d₀≠0) (hd₁ : d₁≠0)
    (f₀ : recordedFlip (H x y z) k k' d₀ t₀)
    (f₁ : recordedFlip (H y z x) k k' d₁ t₁) : k'=k := by
  by_cases hh : H x y z = 0
  · have hn : H y z x ≠ 0 := by
      intro hw
      have he : H x y z + H y z x = -(y*z) := by unfold H; ring
      linarith [mul_pos hy hz]
    exact orientation_agreement hd₁ hn f₁
  · exact orientation_agreement hd₀ hh f₀

private theorem cross_product (h k : ℝ) :
    edge h k * star (edge h k) = ((h*h+k*k : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [edge, Complex.mul_re, Complex.mul_im, Complex.star_def]
  ring

/-- The two actual oriented loops with aligned cross factors have the same
left factor; opposite physical Bargmann loops are conjugates. -/
theorem internal_real_from_full_opposite {h k q : ℝ} {d t : ℂ}
    (hk : k ≠ 0) (he : k*k = q*q)
    (f : d*(edge h k*star (edge h k))=t)
    (g : d*(edge h q*star (edge h q))=star t) : d.im=0 := by
  have hp : 0<h*h+k*k := add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr hk)
  rw [cross_product] at f g
  rw [← he, ← f] at g
  have hh := congrArg Complex.im g
  simp only [Complex.star_def, Complex.conj_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add] at hh
  have hh' : d.im*(h*h+k*k)=0 := by linarith only [hh]
  exact (mul_eq_zero.mp hh').resolve_right hp.ne'

/-- Strict active bipartite 2+2: the genuine fixed RHS, with both active
cross factors Galois-toggled and the inactive internal edge untoggled,
forces the actual internal Heron imaginary part to vanish. -/
theorem actual_oriented_loops_force_internal_degeneracy
    {x y z k k' q q' : ℝ} {d₀ d₁ t₀ t₁ s₁ : ℂ}
    (hy : 0<y) (hz : 0<z) (hk : k≠0) (he : k*k=q*q)
    (hd₀ : d₀≠0) (hd₁ : d₁≠0)
    (f₀ : recordedFlip (H x y z) k k' d₀ t₀)
    (f₁ : recordedFlip (H y z x) k k' d₁ t₁)
    (g₀ : recordedFlip (H x y z) q q' d₀ (star t₀))
    (g₁ : recordedFlip (H y z x) q q' d₁ s₁) : d₀.im=0 := by
  have hf := orientation_agreement_from_born hy hz hd₀ hd₁ f₀ f₁
  have hg := orientation_agreement_from_born hy hz hd₀ hd₁ g₀ g₁
  exact internal_real_from_full_opposite hk he (hf ▸ f₀.1) (hg ▸ g₀.1)

theorem actual_oriented_heron_nondegenerate_impossible
    {x y z k k' q q' : ℝ} {d₀ d₁ t₀ t₁ s₁ : ℂ}
    (hy : 0<y) (hz : 0<z) (hk : k≠0)
    (hnk : (H x y z)^2+k^2=x*y^2*z) (hnq : (H x y z)^2+q^2=x*y^2*z)
    (hd₀ : d₀≠0) (hd₁ : d₁≠0) (hInternal : d₀.im≠0)
    (f₀ : recordedFlip (H x y z) k k' d₀ t₀)
    (f₁ : recordedFlip (H y z x) k k' d₁ t₁)
    (g₀ : recordedFlip (H x y z) q q' d₀ (star t₀))
    (g₁ : recordedFlip (H y z x) q q' d₁ s₁) : False := by
  have he : k*k=q*q := by nlinarith only [hnk,hnq]
  exact hInternal (actual_oriented_loops_force_internal_degeneracy hy hz hk he hd₀ hd₁ f₀ f₁ g₀ g₁)

#print axioms actual_oriented_heron_nondegenerate_impossible

#print axioms orientation_agreement_from_born
#print axioms internal_real_from_full_opposite
#print axioms actual_oriented_loops_force_internal_degeneracy


def crossC (u v : ℂ) := u * star v
def crossD (u v w : ℂ) := crossC u v * star (crossC v w)

theorem crossD_reverse (u v w : ℂ) :
    crossD (star u) (star v) (star w) = star (crossD u v w) := by
  simp [crossD,crossC]
abbrev Closed (u v w : ℂ) := crossC u v + crossC v w + crossC w u = 0

private theorem crossC_norm (u v : ℂ) :
    Complex.normSq (crossC u v) = Complex.normSq u * Complex.normSq v := by
  simp [crossC, Complex.star_def, Complex.normSq_mul]

theorem crossD_real {u v w : ℂ} (f : Closed u v w) :
    (crossD u v w).re = H (Complex.normSq u) (Complex.normSq v) (Complex.normSq w) := by
  have fu : crossC w u = -(crossC u v + crossC v w) := by linear_combination f
  have hn := congrArg Complex.normSq fu
  rw [Complex.normSq_neg,Complex.normSq_add,crossC_norm,crossC_norm,crossC_norm] at hn
  unfold crossD H
  rw [Complex.star_def]
  linarith only [hn]

theorem crossD_im_cyclic {u v w : ℂ} (f : Closed u v w) :
    (crossD v w u).im = (crossD u v w).im := by
  have fu : crossC w u = -(crossC u v + crossC v w) := by linear_combination f
  unfold crossD
  rw [fu]
  simp [Complex.star_def, Complex.mul_im]
  ring

theorem crossD_norm (u v w : ℂ) :
    Complex.normSq (crossD u v w) =
      Complex.normSq u * (Complex.normSq v)^2 * Complex.normSq w := by
  simp [crossD,Complex.star_def,Complex.normSq_mul,crossC_norm]
  ring

structure BornCross (x y z : ℝ) where
  u : ℂ
  v : ℂ
  w : ℂ
  nx : Complex.normSq u=x
  ny : Complex.normSq v=y
  nz : Complex.normSq w=z
  closure : Closed u v w

def BornCross.f₀ {x y z : ℝ} (B : BornCross x y z) := crossD B.u B.v B.w
def BornCross.f₁ {x y z : ℝ} (B : BornCross x y z) := crossD B.v B.w B.u

theorem BornCross.f₀_eq {x y z : ℝ} (B : BornCross x y z) :
    B.f₀ = edge (H x y z) B.f₀.im := by
  apply Complex.ext
  · simpa only [BornCross.f₀,edge,B.nx,B.ny,B.nz] using crossD_real B.closure
  · rfl

theorem BornCross.f₁_eq {x y z : ℝ} (B : BornCross x y z) :
    B.f₁ = edge (H y z x) B.f₀.im := by
  apply Complex.ext
  · have hc : Closed B.v B.w B.u := by linear_combination B.closure
    simpa only [BornCross.f₁,edge,B.nx,B.ny,B.nz] using crossD_real hc
  · exact crossD_im_cyclic B.closure

theorem BornCross.f₀_norm {x y z : ℝ} (B : BornCross x y z) :
    (H x y z)^2+B.f₀.im^2=x*y^2*z := by
  have h := crossD_norm B.u B.v B.w
  rw [B.nx,B.ny,B.nz] at h
  change Complex.normSq B.f₀ = _ at h
  conv at h => lhs; rw [B.f₀_eq]
  simpa [Complex.normSq_apply,edge,pow_two] using h

/-- Both equations are for the same observed triangle: the second is the
image under a sector-fixed flip of both active-edge factors. -/
def phaseFlip (a b d t : ℂ) : Prop :=
  d*(b*star a)=t ∧ d*(star b*a)=t

/-- Direct actual-overlap endpoint for the strict active 2+2 chart.
The d terms are actual internal overlap transports; star t0 is the
opposed literal-Pauli Bargmann readout. -/
theorem literal_cross_overlaps_force_internal_degeneracy
    {x y z : ℝ} (P R Q S : BornCross x y z) {d₀ d₁ t₀ t₁ s₁ : ℂ}
    (hy : 0<y) (hz : 0<z) (hk : P.f₀.im≠0)
    (hd₀ : d₀≠0) (hd₁ : d₁≠0)
    (f₀ : phaseFlip P.f₀ R.f₀ d₀ t₀)
    (f₁ : phaseFlip P.f₁ R.f₁ d₁ t₁)
    (g₀ : phaseFlip Q.f₀ S.f₀ d₀ (star t₀))
    (g₁ : phaseFlip Q.f₁ S.f₁ d₁ s₁) : d₀.im=0 := by
  have he : P.f₀.im*P.f₀.im = Q.f₀.im*Q.f₀.im := by
    nlinarith only [P.f₀_norm,Q.f₀_norm]
  have ff₀ : recordedFlip (H x y z) P.f₀.im R.f₀.im d₀ t₀ := by
    unfold phaseFlip at f₀
    rw [P.f₀_eq,R.f₀_eq] at f₀
    exact f₀
  have ff₁ : recordedFlip (H y z x) P.f₀.im R.f₀.im d₁ t₁ := by
    unfold phaseFlip at f₁
    rw [P.f₁_eq,R.f₁_eq] at f₁
    exact f₁
  have gg₀ : recordedFlip (H x y z) Q.f₀.im S.f₀.im d₀ (star t₀) := by
    unfold phaseFlip at g₀
    rw [Q.f₀_eq,S.f₀_eq] at g₀
    exact g₀
  have gg₁ : recordedFlip (H y z x) Q.f₀.im S.f₀.im d₁ s₁ := by
    unfold phaseFlip at g₁
    rw [Q.f₁_eq,S.f₁_eq] at g₁
    exact g₁
  exact actual_oriented_loops_force_internal_degeneracy hy hz hk he hd₀ hd₁ ff₀ ff₁ gg₀ gg₁

#print axioms crossD_real
#print axioms crossD_im_cyclic
#print axioms crossD_norm
#print axioms literal_cross_overlaps_force_internal_degeneracy

end D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ActualBipartiteClosure

namespace D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ResidualProfileRotation

theorem profile_equations_of_unit_real_cube_rotation
    {u v : ℂ} (hu : Complex.normSq u=1) (hv : Complex.normSq v=1)
    (hc : (u^3).im=0) :
    ((u*v).re)^2=v.re^2 ∨
      (((u*v).re)^2+v.re^2-3/4)^2=((u*v).re)^2*v.re^2 := by
  rw [Complex.normSq_apply] at hu hv
  simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im] at hc
  have hm : u.im*(3*u.re^2-u.im^2)=0 := by linear_combination hc
  rcases mul_eq_zero.mp hm with hi|hq
  · left
    have hr : u.re^2=1 := by nlinarith only [hu,hi]
    rw [Complex.mul_re,hi,zero_mul,sub_zero,mul_pow,hr,one_mul]
  · right
    have hr : u.re^2=1/4 := by nlinarith only [hu,hq]
    have hi : u.im^2=3/4 := by nlinarith only [hu,hq]
    have hA : ((u*v).re-u.re*v.re)^2=(3/4)*(1-v.re^2) := by
      rw [Complex.mul_re]
      calc
        _ = u.im^2*v.im^2 := by ring
        _ = _ := by rw [hi]; nlinarith only [hv]
    have hB : (u.re*v.re)^2=(1/4)*v.re^2 := by rw [mul_pow,hr]
    have hC : ((u*v).re)^2+v.re^2-3/4=2*u.re*v.re*(u*v).re := by
      nlinarith only [hA,hB]
    rw [hC]
    calc
      _ = 4*u.re^2*v.re^2*((u*v).re)^2 := by ring
      _ = _ := by rw [hr]; ring

#print axioms profile_equations_of_unit_real_cube_rotation
end D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ResidualProfileRotation

namespace D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ResidualElimination

def profileBranch (a b : ℝ) : Prop := a=b ∨ (a+b-3/4)^2=a*b

def K (x : ℝ) := x^2+x+1
def D₀ (m x : ℝ) := (2*K x^2+3*m*x*(x+1))^2
def D₁ (m x : ℝ) := (2*K x^2+3*m*x^2*(x+1))^2
def D₂ (m x : ℝ) := (2*K x^2-3*m*x*(x+1)^2)^2
def N₀ (m x : ℝ) := 6*K x^2*(x+m*(x+1))^2
def N₁ (m x : ℝ) := 6*K x^2*(x*(x+1)+m*x)^2
def N₂ (m x : ℝ) := 6*K x^2*((x+1)*(1-m*x))^2

def cleared (n₀ d₀ n d : ℝ) (second : Bool) : ℝ :=
  if second then (4*(n₀*d+n*d₀)-3*d₀*d)^2-16*(n₀*d)*(n*d₀)
  else n₀*d-n*d₀

theorem clearProfile {n₀ d₀ n d : ℝ} (h₀ : d₀ ≠ 0) (hd : d ≠ 0)
    (h : profileBranch (n₀/d₀) (n/d)) :
    ∃ b : Bool, cleared n₀ d₀ n d b = 0 := by
  rcases h with q|q
  · refine ⟨false, ?_⟩
    unfold cleared
    simp
    field_simp [h₀,hd] at q
    linarith only [q]
  · refine ⟨true, ?_⟩
    unfold cleared
    simp
    field_simp [h₀,hd] at q
    nlinarith only [q]

set_option maxHeartbeats 0 in
private theorem pos_00 (x : ℝ) (hx : 0<x)
    (h₁ : cleared (N₀ (1) x) (D₀ (1) x) (N₁ (1) x) (D₁ (1) x) false=0)
    (h₂ : cleared (N₀ (1) x) (D₀ (1) x) (N₂ (1) x) (D₂ (1) x) false=0) : False := by
  have e₁ : cleared (N₀ (1) x) (D₀ (1) x) (N₁ (1) x) (D₁ (1) x) false
      = 6 * ((-4)*x^12 + (-32)*x^11 + (-116)*x^10 + (-244)*x^9 + (-297)*x^8 + (-186)*x^7 + (186)*x^5 + (297)*x^4 + (244)*x^3 + (116)*x^2 + (32)*x^1 + (4)) * K x^2 := by
    simp [cleared, N₀, D₀, N₁, D₁, K]
    ring
  have e₂ : cleared (N₀ (1) x) (D₀ (1) x) (N₂ (1) x) (D₂ (1) x) false
      = 6 * ((-4)*x^12 + (-16)*x^11 + (-28)*x^10 + (-36)*x^9 + (-21)*x^8 + (66)*x^7 + (210)*x^6 + (216)*x^5 + (51)*x^4 + (-62)*x^3 + (-44)*x^2 + (-8)*x^1) * K x^2 := by
    simp [cleared, N₀, D₀, N₂, D₂, K]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have kn : K x^2 ≠ 0 := by
    unfold K
    positivity
  have p₁ := (mul_eq_zero.mp h₁).resolve_right kn
  have p₂ := (mul_eq_zero.mp h₂).resolve_right kn
  have z₁ : ((-4)*x^12 + (-32)*x^11 + (-116)*x^10 + (-244)*x^9 + (-297)*x^8 + (-186)*x^7 + (186)*x^5 + (297)*x^4 + (244)*x^3 + (116)*x^2 + (32)*x^1 + (4))=0 := (mul_eq_zero.mp p₁).resolve_left (by norm_num)
  have z₂ : ((-4)*x^12 + (-16)*x^11 + (-28)*x^10 + (-36)*x^9 + (-21)*x^8 + (66)*x^7 + (210)*x^6 + (216)*x^5 + (51)*x^4 + (-62)*x^3 + (-44)*x^2 + (-8)*x^1)=0 := (mul_eq_zero.mp p₂).resolve_left (by norm_num)
  have ident : ((-2307112)*x^11 + (-8074892)*x^10 + (-12140364)*x^9 + (-14777904)*x^8 + (-4828830)*x^7 + (40354953)*x^6 + (100950705)*x^5 + (74596599)*x^4 + (-6900195)*x^3 + (-31894928)*x^2 + (-9722332)*x^1 + (4374)) * ((-4)*x^12 + (-32)*x^11 + (-116)*x^10 + (-244)*x^9 + (-297)*x^8 + (-186)*x^7 + (186)*x^5 + (297)*x^4 + (244)*x^3 + (116)*x^2 + (32)*x^1 + (4)) + ((2307112)*x^11 + (17303340)*x^10 + (58282604)*x^9 + (111788712)*x^8 + (116018622)*x^7 + (50324451)*x^6 + (-24279357)*x^5 + (-94971357)*x^4 + (-124197957)*x^3 + (-79599262)*x^2 + (-28133184)*x^1 + (-4843670)) * ((-4)*x^12 + (-16)*x^11 + (-28)*x^10 + (-36)*x^9 + (-21)*x^8 + (66)*x^7 + (210)*x^6 + (216)*x^5 + (51)*x^4 + (-62)*x^3 + (-44)*x^2 + (-8)*x^1) = 17496 := by ring
  rw [z₁, z₂] at ident
  norm_num at ident

set_option maxHeartbeats 0 in
private theorem pos_01 (x : ℝ) (hx : 0<x)
    (h₁ : cleared (N₀ (1) x) (D₀ (1) x) (N₁ (1) x) (D₁ (1) x) false=0)
    (h₂ : cleared (N₀ (1) x) (D₀ (1) x) (N₂ (1) x) (D₂ (1) x) true=0) : False := by
  have e₁ : cleared (N₀ (1) x) (D₀ (1) x) (N₁ (1) x) (D₁ (1) x) false
      = 6 * ((-4)*x^16 + (-40)*x^15 + (-192)*x^14 + (-580)*x^13 + (-1201)*x^12 + (-1776)*x^11 + (-1867)*x^10 + (-1210)*x^9 + (1210)*x^7 + (1867)*x^6 + (1776)*x^5 + (1201)*x^4 + (580)*x^3 + (192)*x^2 + (40)*x^1 + (4)) := by
    simp [cleared, N₀, D₀, N₁, D₁, K]
    ring
  have e₂ : cleared (N₀ (1) x) (D₀ (1) x) (N₂ (1) x) (D₂ (1) x) true
      = 9 * ((256)*x^32 + (3584)*x^31 + (26240)*x^30 + (133760)*x^29 + (524944)*x^28 + (1610752)*x^27 + (3796512)*x^26 + (6531936)*x^25 + (6805320)*x^24 + (-1212720)*x^23 + (-22754520)*x^22 + (-54936864)*x^21 + (-80659287)*x^20 + (-73514580)*x^19 + (-17256174)*x^18 + (72698172)*x^17 + (148669287)*x^16 + (160883448)*x^15 + (97454196)*x^14 + (-2989608)*x^13 + (-80894841)*x^12 + (-100947876)*x^11 + (-71669790)*x^10 + (-27199188)*x^9 + (4074801)*x^8 + (14761968)*x^7 + (12430608)*x^6 + (6749120)*x^5 + (2653600)*x^4 + (766720)*x^3 + (156928)*x^2 + (20480)*x^1 + (1280)) := by
    simp [cleared, N₀, D₀, N₂, D₂, K]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have p₁ := h₁
  have p₂ := h₂
  have z₁ : ((-4)*x^16 + (-40)*x^15 + (-192)*x^14 + (-580)*x^13 + (-1201)*x^12 + (-1776)*x^11 + (-1867)*x^10 + (-1210)*x^9 + (1210)*x^7 + (1867)*x^6 + (1776)*x^5 + (1201)*x^4 + (580)*x^3 + (192)*x^2 + (40)*x^1 + (4))=0 := (mul_eq_zero.mp p₁).resolve_left (by norm_num)
  have z₂ : ((256)*x^32 + (3584)*x^31 + (26240)*x^30 + (133760)*x^29 + (524944)*x^28 + (1610752)*x^27 + (3796512)*x^26 + (6531936)*x^25 + (6805320)*x^24 + (-1212720)*x^23 + (-22754520)*x^22 + (-54936864)*x^21 + (-80659287)*x^20 + (-73514580)*x^19 + (-17256174)*x^18 + (72698172)*x^17 + (148669287)*x^16 + (160883448)*x^15 + (97454196)*x^14 + (-2989608)*x^13 + (-80894841)*x^12 + (-100947876)*x^11 + (-71669790)*x^10 + (-27199188)*x^9 + (4074801)*x^8 + (14761968)*x^7 + (12430608)*x^6 + (6749120)*x^5 + (2653600)*x^4 + (766720)*x^3 + (156928)*x^2 + (20480)*x^1 + (1280))=0 := (mul_eq_zero.mp p₂).resolve_left (by norm_num)
  have ident : ((641565760418165656320)*x^31 + (5785776171619490246400)*x^30 + (24141986554559777155200)*x^29 + (48986830440807423456000)*x^28 + (-65916232347954109337296)*x^27 + (-1107678391453506445334320)*x^26 + (-5284266246149869250215536)*x^25 + (-15518541601325096409989360)*x^24 + (-30341467539426541695037816)*x^23 + (-35303433923430827230623384)*x^22 + (-1016719396418616300886832)*x^21 + (97678574720998105512288272)*x^20 + (241762962096637108892194803)*x^19 + (341249160180031600001077969)*x^18 + (272694657698849704866534053)*x^17 + (-13699331659386649205740569)*x^16 + (-402279816780668525620454978)*x^15 + (-651958748640869376312276598)*x^14 + (-576825786551276069662099470)*x^13 + (-214544685771388186883165594)*x^12 + (193321441900708483263497783)*x^11 + (403504493613525303455560317)*x^10 + (356218284814390953301685065)*x^9 + (173262423260761537406604179)*x^8 + (11380486311810032302829184)*x^7 + (-58817568249838634415766832)*x^6 + (-57405777915459505284914080)*x^5 + (-32284447316591137005549600)*x^4 + (-12483487089915049094868224)*x^3 + (-3365779590570896883943936)*x^2 + (-586178287750887013144320)*x^1 + (-50227985218697115064576)) * ((-4)*x^16 + (-40)*x^15 + (-192)*x^14 + (-580)*x^13 + (-1201)*x^12 + (-1776)*x^11 + (-1867)*x^10 + (-1210)*x^9 + (1210)*x^7 + (1867)*x^6 + (1776)*x^5 + (1201)*x^4 + (580)*x^3 + (192)*x^2 + (40)*x^1 + (4)) + ((10024465006533838380)*x^15 + (50304892655419181580)*x^14 + (30644226698579135220)*x^13 + (-492569457424899136680)*x^12 + (-2236173471176437399069)*x^11 + (-5019856831335251349939)*x^10 + (-7182225326062922312900)*x^9 + (-6801759174259536657510)*x^8 + (-3171875013939765751986)*x^7 + (1949370020102607780396)*x^6 + (6101162208326900867379)*x^5 + (7271085491896849432005)*x^4 + (5558435844078721578408)*x^3 + (2886465422415725700556)*x^2 + (890002371113327636532)*x^1 + (156964332262029945332)) * ((256)*x^32 + (3584)*x^31 + (26240)*x^30 + (133760)*x^29 + (524944)*x^28 + (1610752)*x^27 + (3796512)*x^26 + (6531936)*x^25 + (6805320)*x^24 + (-1212720)*x^23 + (-22754520)*x^22 + (-54936864)*x^21 + (-80659287)*x^20 + (-73514580)*x^19 + (-17256174)*x^18 + (72698172)*x^17 + (148669287)*x^16 + (160883448)*x^15 + (97454196)*x^14 + (-2989608)*x^13 + (-80894841)*x^12 + (-100947876)*x^11 + (-71669790)*x^10 + (-27199188)*x^9 + (4074801)*x^8 + (14761968)*x^7 + (12430608)*x^6 + (6749120)*x^5 + (2653600)*x^4 + (766720)*x^3 + (156928)*x^2 + (20480)*x^1 + (1280)) = 2404420609869766656 := by ring
  rw [z₁, z₂] at ident
  norm_num at ident

set_option maxHeartbeats 0 in
private theorem pos_10 (x : ℝ) (hx : 0<x)
    (h₁ : cleared (N₀ (1) x) (D₀ (1) x) (N₁ (1) x) (D₁ (1) x) true=0)
    (h₂ : cleared (N₀ (1) x) (D₀ (1) x) (N₂ (1) x) (D₂ (1) x) false=0) : False := by
  have e₁ : cleared (N₀ (1) x) (D₀ (1) x) (N₁ (1) x) (D₁ (1) x) true
      = 9 * ((256)*x^32 + (4608)*x^31 + (42112)*x^30 + (256640)*x^29 + (1155984)*x^28 + (4097216)*x^27 + (12107328)*x^26 + (31771680)*x^25 + (78427320)*x^24 + (186708720)*x^23 + (421445400)*x^22 + (871094784)*x^21 + (1603463697)*x^20 + (2590155960)*x^19 + (3651107076)*x^18 + (4485562296)*x^17 + (4803806742)*x^16 + (4485562296)*x^15 + (3651107076)*x^14 + (2590155960)*x^13 + (1603463697)*x^12 + (871094784)*x^11 + (421445400)*x^10 + (186708720)*x^9 + (78427320)*x^8 + (31771680)*x^7 + (12107328)*x^6 + (4097216)*x^5 + (1155984)*x^4 + (256640)*x^3 + (42112)*x^2 + (4608)*x^1 + (256)) := by
    simp [cleared, N₀, D₀, N₁, D₁, K]
    ring
  have e₂ : cleared (N₀ (1) x) (D₀ (1) x) (N₂ (1) x) (D₂ (1) x) false
      = 6 * ((-4)*x^16 + (-24)*x^15 + (-72)*x^14 + (-148)*x^13 + (-213)*x^12 + (-156)*x^11 + (179)*x^10 + (756)*x^9 + (1224)*x^8 + (1174)*x^7 + (627)*x^6 + (36)*x^5 + (-221)*x^4 + (-174)*x^3 + (-60)*x^2 + (-8)*x^1) := by
    simp [cleared, N₀, D₀, N₂, D₂, K]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have p₁ := h₁
  have p₂ := h₂
  have z₁ : ((256)*x^32 + (4608)*x^31 + (42112)*x^30 + (256640)*x^29 + (1155984)*x^28 + (4097216)*x^27 + (12107328)*x^26 + (31771680)*x^25 + (78427320)*x^24 + (186708720)*x^23 + (421445400)*x^22 + (871094784)*x^21 + (1603463697)*x^20 + (2590155960)*x^19 + (3651107076)*x^18 + (4485562296)*x^17 + (4803806742)*x^16 + (4485562296)*x^15 + (3651107076)*x^14 + (2590155960)*x^13 + (1603463697)*x^12 + (871094784)*x^11 + (421445400)*x^10 + (186708720)*x^9 + (78427320)*x^8 + (31771680)*x^7 + (12107328)*x^6 + (4097216)*x^5 + (1155984)*x^4 + (256640)*x^3 + (42112)*x^2 + (4608)*x^1 + (256))=0 := (mul_eq_zero.mp p₁).resolve_left (by norm_num)
  have z₂ : ((-4)*x^16 + (-24)*x^15 + (-72)*x^14 + (-148)*x^13 + (-213)*x^12 + (-156)*x^11 + (179)*x^10 + (756)*x^9 + (1224)*x^8 + (1174)*x^7 + (627)*x^6 + (36)*x^5 + (-221)*x^4 + (-174)*x^3 + (-60)*x^2 + (-8)*x^1)=0 := (mul_eq_zero.mp p₂).resolve_left (by norm_num)
  have ident : ((-10024465006533838380)*x^15 + (-100062082442588394120)*x^14 + (-378944555208763623000)*x^13 + (-874330750836178833660)*x^12 + (-1437323507757632081831)*x^11 + (-1444052540777931547540)*x^10 + (235242942899914441665)*x^9 + (4210493235114756882420)*x^8 + (8310795067194324375576)*x^7 + (9125848341964053663306)*x^6 + (5427329357385344986113)*x^5 + (565309332622223759820)*x^4 + (-1868153575854702390303)*x^3 + (-1491844750393653637282)*x^2 + (-444515418395292618452)*x^1 + (9392268007303776)) * ((256)*x^32 + (4608)*x^31 + (42112)*x^30 + (256640)*x^29 + (1155984)*x^28 + (4097216)*x^27 + (12107328)*x^26 + (31771680)*x^25 + (78427320)*x^24 + (186708720)*x^23 + (421445400)*x^22 + (871094784)*x^21 + (1603463697)*x^20 + (2590155960)*x^19 + (3651107076)*x^18 + (4485562296)*x^17 + (4803806742)*x^16 + (4485562296)*x^15 + (3651107076)*x^14 + (2590155960)*x^13 + (1603463697)*x^12 + (871094784)*x^11 + (421445400)*x^10 + (186708720)*x^9 + (78427320)*x^8 + (31771680)*x^7 + (12107328)*x^6 + (4097216)*x^5 + (1155984)*x^4 + (256640)*x^3 + (42112)*x^2 + (4608)*x^1 + (256)) + ((-641565760418165656320)*x^31 + (-14102762401343645099520)*x^30 + (-148896780000422099952000)*x^29 + (-1018156238066602482019200)*x^28 + (-5060714451243159534630704)*x^27 + (-19475621016973779780355648)*x^26 + (-61159101044413904469852608)*x^25 + (-166174681211651665542344160)*x^24 + (-415911077716204526619029224)*x^23 + (-1000460433659500131758582096)*x^22 + (-2309451454942567078298611848)*x^21 + (-4948515915081828639818137024)*x^20 + (-9510539181114053219857355963)*x^19 + (-16055129490277658599714936584)*x^18 + (-23588286114026139398969179708)*x^17 + (-30072998326868082049119858032)*x^16 + (-33249800183735679599059242114)*x^15 + (-31869799805421211152485074312)*x^14 + (-26458634608494330488091696140)*x^13 + (-19003920966326554511653236120)*x^12 + (-11808344904610133006845992091)*x^11 + (-6376733422429308520899877376)*x^10 + (-3039985892488343303177836440)*x^9 + (-1323251798472748927674673240)*x^8 + (-550290222370504776594730232)*x^7 + (-223251095429246708688272736)*x^6 + (-85035116546713652796407488)*x^5 + (-28121698672203236264007296)*x^4 + (-7455598920346668935134896)*x^3 + (-1471291187066590288511872)*x^2 + (-197087346292416341428352)*x^1 + (-14219083442277156815488)) * ((-4)*x^16 + (-24)*x^15 + (-72)*x^14 + (-148)*x^13 + (-213)*x^12 + (-156)*x^11 + (179)*x^10 + (756)*x^9 + (1224)*x^8 + (1174)*x^7 + (627)*x^6 + (36)*x^5 + (-221)*x^4 + (-174)*x^3 + (-60)*x^2 + (-8)*x^1) = 2404420609869766656 := by ring
  rw [z₁, z₂] at ident
  norm_num at ident

set_option maxHeartbeats 0 in
private theorem pos_11 (x : ℝ) (hx : 0<x)
    (h₁ : cleared (N₀ (1) x) (D₀ (1) x) (N₁ (1) x) (D₁ (1) x) true=0)
    (h₂ : cleared (N₀ (1) x) (D₀ (1) x) (N₂ (1) x) (D₂ (1) x) true=0) : False := by
  have e₁ : cleared (N₀ (1) x) (D₀ (1) x) (N₁ (1) x) (D₁ (1) x) true
      = 9 * ((256)*x^32 + (4608)*x^31 + (42112)*x^30 + (256640)*x^29 + (1155984)*x^28 + (4097216)*x^27 + (12107328)*x^26 + (31771680)*x^25 + (78427320)*x^24 + (186708720)*x^23 + (421445400)*x^22 + (871094784)*x^21 + (1603463697)*x^20 + (2590155960)*x^19 + (3651107076)*x^18 + (4485562296)*x^17 + (4803806742)*x^16 + (4485562296)*x^15 + (3651107076)*x^14 + (2590155960)*x^13 + (1603463697)*x^12 + (871094784)*x^11 + (421445400)*x^10 + (186708720)*x^9 + (78427320)*x^8 + (31771680)*x^7 + (12107328)*x^6 + (4097216)*x^5 + (1155984)*x^4 + (256640)*x^3 + (42112)*x^2 + (4608)*x^1 + (256)) := by
    simp [cleared, N₀, D₀, N₁, D₁, K]
    ring
  have e₂ : cleared (N₀ (1) x) (D₀ (1) x) (N₂ (1) x) (D₂ (1) x) true
      = 9 * ((256)*x^32 + (3584)*x^31 + (26240)*x^30 + (133760)*x^29 + (524944)*x^28 + (1610752)*x^27 + (3796512)*x^26 + (6531936)*x^25 + (6805320)*x^24 + (-1212720)*x^23 + (-22754520)*x^22 + (-54936864)*x^21 + (-80659287)*x^20 + (-73514580)*x^19 + (-17256174)*x^18 + (72698172)*x^17 + (148669287)*x^16 + (160883448)*x^15 + (97454196)*x^14 + (-2989608)*x^13 + (-80894841)*x^12 + (-100947876)*x^11 + (-71669790)*x^10 + (-27199188)*x^9 + (4074801)*x^8 + (14761968)*x^7 + (12430608)*x^6 + (6749120)*x^5 + (2653600)*x^4 + (766720)*x^3 + (156928)*x^2 + (20480)*x^1 + (1280)) := by
    simp [cleared, N₀, D₀, N₂, D₂, K]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have p₁ := h₁
  have p₂ := h₂
  have z₁ : ((256)*x^32 + (4608)*x^31 + (42112)*x^30 + (256640)*x^29 + (1155984)*x^28 + (4097216)*x^27 + (12107328)*x^26 + (31771680)*x^25 + (78427320)*x^24 + (186708720)*x^23 + (421445400)*x^22 + (871094784)*x^21 + (1603463697)*x^20 + (2590155960)*x^19 + (3651107076)*x^18 + (4485562296)*x^17 + (4803806742)*x^16 + (4485562296)*x^15 + (3651107076)*x^14 + (2590155960)*x^13 + (1603463697)*x^12 + (871094784)*x^11 + (421445400)*x^10 + (186708720)*x^9 + (78427320)*x^8 + (31771680)*x^7 + (12107328)*x^6 + (4097216)*x^5 + (1155984)*x^4 + (256640)*x^3 + (42112)*x^2 + (4608)*x^1 + (256))=0 := (mul_eq_zero.mp p₁).resolve_left (by norm_num)
  have z₂ : ((256)*x^32 + (3584)*x^31 + (26240)*x^30 + (133760)*x^29 + (524944)*x^28 + (1610752)*x^27 + (3796512)*x^26 + (6531936)*x^25 + (6805320)*x^24 + (-1212720)*x^23 + (-22754520)*x^22 + (-54936864)*x^21 + (-80659287)*x^20 + (-73514580)*x^19 + (-17256174)*x^18 + (72698172)*x^17 + (148669287)*x^16 + (160883448)*x^15 + (97454196)*x^14 + (-2989608)*x^13 + (-80894841)*x^12 + (-100947876)*x^11 + (-71669790)*x^10 + (-27199188)*x^9 + (4074801)*x^8 + (14761968)*x^7 + (12430608)*x^6 + (6749120)*x^5 + (2653600)*x^4 + (766720)*x^3 + (156928)*x^2 + (20480)*x^1 + (1280))=0 := (mul_eq_zero.mp p₂).resolve_left (by norm_num)
  have ident : ((24691307131889822909349432311453696)*x^31 + (333332646280512609276217336204624896)*x^30 + (2364195790715789681540128833322140160)*x^29 + (11719150807939946422973982929579320064)*x^28 + (44771772678755427445011176888405768320)*x^27 + (132973165210813572587745754398158016960)*x^26 + (299693595350636950751718283186113723744)*x^25 + (480175529734751705526916689958292014992)*x^24 + (416319033199457748068523707574354375936)*x^23 + (-325081377131674815414013575490880060496)*x^22 + (-2032112242665550508602543448804216872656)*x^21 + (-4282683713470549115378665232787337749192)*x^20 + (-5638509825514686534623714940978435942984)*x^19 + (-4271685551242879382320230352725694678908)*x^18 + (470976641624567183131985127166142521374)*x^17 + (6775989690280362849916919607125098052985)*x^16 + (10951425845739014420891834705401259501352)*x^15 + (10042319991968071305632288378718553212753)*x^14 + (4379348653228665103753083536323365382488)*x^13 + (-2477255233776395173611006693589221231978)*x^12 + (-6563542921392647993031719247078595466976)*x^11 + (-6455093649181557183093817757405371244922)*x^10 + (-3685667039219628276928925631209203988298)*x^9 + (-781041765409402174901635607231967439179)*x^8 + (783321189075149732890768699868492396976)*x^7 + (1032146641852366076980311826015271873589)*x^6 + (682958887814770236301178691466260993876)*x^5 + (309559471138670018179079153153819529892)*x^4 + (101205923114265580224543429344476738848)*x^3 + (23364303952676848904164193404354442480)*x^2 + (3458032579653553185445755461738101312)*x^1 + (247037775672603342486480544367047616)) * ((256)*x^32 + (4608)*x^31 + (42112)*x^30 + (256640)*x^29 + (1155984)*x^28 + (4097216)*x^27 + (12107328)*x^26 + (31771680)*x^25 + (78427320)*x^24 + (186708720)*x^23 + (421445400)*x^22 + (871094784)*x^21 + (1603463697)*x^20 + (2590155960)*x^19 + (3651107076)*x^18 + (4485562296)*x^17 + (4803806742)*x^16 + (4485562296)*x^15 + (3651107076)*x^14 + (2590155960)*x^13 + (1603463697)*x^12 + (871094784)*x^11 + (421445400)*x^10 + (186708720)*x^9 + (78427320)*x^8 + (31771680)*x^7 + (12107328)*x^6 + (4097216)*x^5 + (1155984)*x^4 + (256640)*x^3 + (42112)*x^2 + (4608)*x^1 + (256)) + ((-24691307131889822909349432311453696)*x^31 + (-432097874808071900913615065450439680)*x^30 + (-3845674218629179056101094772009361920)*x^29 + (-22830251548639723284060910227735278336)*x^28 + (-100080476093079622488269463878087178368)*x^27 + (-345140625758862360026756525950578554304)*x^26 + (-995197904116336145268165258129891688800)*x^25 + (-2566830985887393373678646392403949329808)*x^24 + (-6281039546425418314088504512144490673408)*x^23 + (-14867886440314728177648741381501901081872)*x^22 + (-33215302782818503596396627697505275872336)*x^21 + (-67411360809419670127873211408794176418056)*x^20 + (-120952499978661407744351294598133672048248)*x^19 + (-189352209908724015161599603548494256825444)*x^18 + (-257486626510805153525953388674713500124942)*x^17 + (-303909102318669844683797237506501035526065)*x^16 + (-311398249972007298238523017942857988939944)*x^15 + (-276961962963734956974195672681068896216623)*x^14 + (-213695948624338774120179955677766407526890)*x^13 + (-142995706921544817840365707813017723166203)*x^12 + (-83172955404693188839077987768814877967636)*x^11 + (-42441072325833917835998124878696788572285)*x^10 + (-19433543171641077808786418908335365635956)*x^9 + (-8293993351535013883863592127143717227012)*x^8 + (-3418497897595014421667383416559361847408)*x^7 + (-1355620227671347292822341630783407561240)*x^6 + (-490141121271521085697392863232797675616)*x^5 + (-150182165118701576715866492467381206736)*x^4 + (-36428869965241781439578038546747897984)*x^3 + (-6545208616652679513685958329883808080)*x^2 + (-790421626388761408500344691027461824)*x^1 + (-49407555122707578846258522565095616)) * ((256)*x^32 + (3584)*x^31 + (26240)*x^30 + (133760)*x^29 + (524944)*x^28 + (1610752)*x^27 + (3796512)*x^26 + (6531936)*x^25 + (6805320)*x^24 + (-1212720)*x^23 + (-22754520)*x^22 + (-54936864)*x^21 + (-80659287)*x^20 + (-73514580)*x^19 + (-17256174)*x^18 + (72698172)*x^17 + (148669287)*x^16 + (160883448)*x^15 + (97454196)*x^14 + (-2989608)*x^13 + (-80894841)*x^12 + (-100947876)*x^11 + (-71669790)*x^10 + (-27199188)*x^9 + (4074801)*x^8 + (14761968)*x^7 + (12430608)*x^6 + (6749120)*x^5 + (2653600)*x^4 + (766720)*x^3 + (156928)*x^2 + (20480)*x^1 + (1280)) = 15120754753328110474641801216 := by ring
  rw [z₁, z₂] at ident
  norm_num at ident

set_option maxHeartbeats 0 in
private theorem neg_00 (x : ℝ) (hx : 0<x)
    (h₁ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₁ (-1) x) (D₁ (-1) x) false=0)
    (h₂ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₂ (-1) x) (D₂ (-1) x) false=0) : False := by
  have e₁ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₁ (-1) x) (D₁ (-1) x) false
      = 6 * ((-4)*x^12 + (-16)*x^11 + (-28)*x^10 + (-28)*x^9 + (-21)*x^8 + (-18)*x^7 + (18)*x^5 + (21)*x^4 + (28)*x^3 + (28)*x^2 + (16)*x^1 + (4)) * K x^2 := by
    simp [cleared, N₀, D₀, N₁, D₁, K]
    ring
  have e₂ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₂ (-1) x) (D₂ (-1) x) false
      = 6 * ((-4)*x^12 + (-32)*x^11 + (-116)*x^10 + (-252)*x^9 + (-369)*x^8 + (-390)*x^7 + (-294)*x^6 + (-120)*x^5 + (39)*x^4 + (82)*x^3 + (44)*x^2 + (8)*x^1) * K x^2 := by
    simp [cleared, N₀, D₀, N₂, D₂, K]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have kn : K x^2 ≠ 0 := by
    unfold K
    positivity
  have p₁ := (mul_eq_zero.mp h₁).resolve_right kn
  have p₂ := (mul_eq_zero.mp h₂).resolve_right kn
  have z₁ : ((-4)*x^12 + (-16)*x^11 + (-28)*x^10 + (-28)*x^9 + (-21)*x^8 + (-18)*x^7 + (18)*x^5 + (21)*x^4 + (28)*x^3 + (28)*x^2 + (16)*x^1 + (4))=0 := (mul_eq_zero.mp p₁).resolve_left (by norm_num)
  have z₂ : ((-4)*x^12 + (-32)*x^11 + (-116)*x^10 + (-252)*x^9 + (-369)*x^8 + (-390)*x^7 + (-294)*x^6 + (-120)*x^5 + (39)*x^4 + (82)*x^3 + (44)*x^2 + (8)*x^1)=0 := (mul_eq_zero.mp p₂).resolve_left (by norm_num)
  have ident : ((19192)*x^11 + (143940)*x^10 + (491012)*x^9 + (1008488)*x^8 + (1404242)*x^7 + (1413569)*x^6 + (984521)*x^5 + (309647)*x^4 + (-234235)*x^3 + (-304424)*x^2 + (-149116)*x^1 + (6318)) * ((-4)*x^12 + (-16)*x^11 + (-28)*x^10 + (-28)*x^9 + (-21)*x^8 + (-18)*x^7 + (18)*x^5 + (21)*x^4 + (28)*x^3 + (28)*x^2 + (16)*x^1 + (4)) + ((-19192)*x^11 + (-67172)*x^10 + (-107172)*x^9 + (-100000)*x^8 + (-73330)*x^7 + (-62773)*x^6 + (21803)*x^5 + (62795)*x^4 + (86963)*x^3 + (108378)*x^2 + (87760)*x^1 + (61922)) * ((-4)*x^12 + (-32)*x^11 + (-116)*x^10 + (-252)*x^9 + (-369)*x^8 + (-390)*x^7 + (-294)*x^6 + (-120)*x^5 + (39)*x^4 + (82)*x^3 + (44)*x^2 + (8)*x^1) = 25272 := by ring
  rw [z₁, z₂] at ident
  norm_num at ident

set_option maxHeartbeats 0 in
private theorem neg_01 (x : ℝ) (hx : 0<x)
    (h₁ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₁ (-1) x) (D₁ (-1) x) false=0)
    (h₂ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₂ (-1) x) (D₂ (-1) x) true=0) : False := by
  have e₁ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₁ (-1) x) (D₁ (-1) x) false
      = 6 * ((-4)*x^16 + (-24)*x^15 + (-72)*x^14 + (-140)*x^13 + (-197)*x^12 + (-216)*x^11 + (-183)*x^10 + (-106)*x^9 + (106)*x^7 + (183)*x^6 + (216)*x^5 + (197)*x^4 + (140)*x^3 + (72)*x^2 + (24)*x^1 + (4)) := by
    simp [cleared, N₀, D₀, N₁, D₁, K]
    ring
  have e₂ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₂ (-1) x) (D₂ (-1) x) true
      = 9 * ((256)*x^32 + (4608)*x^31 + (39552)*x^30 + (216448)*x^29 + (853136)*x^28 + (2599424)*x^27 + (6425440)*x^26 + (13321120)*x^25 + (23523976)*x^24 + (34931920)*x^23 + (40670392)*x^22 + (27511840)*x^21 + (-21024599)*x^20 + (-114211316)*x^19 + (-240131534)*x^18 + (-359488004)*x^17 + (-417949001)*x^16 + (-375168584)*x^15 + (-232513148)*x^14 + (-37879208)*x^13 + (138629671)*x^12 + (242157436)*x^11 + (258179362)*x^10 + (210613612)*x^9 + (139315201)*x^8 + (76159408)*x^7 + (34523344)*x^6 + (12895680)*x^5 + (3909280)*x^4 + (935680)*x^3 + (168192)*x^2 + (20480)*x^1 + (1280)) := by
    simp [cleared, N₀, D₀, N₂, D₂, K]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have p₁ := h₁
  have p₂ := h₂
  have z₁ : ((-4)*x^16 + (-24)*x^15 + (-72)*x^14 + (-140)*x^13 + (-197)*x^12 + (-216)*x^11 + (-183)*x^10 + (-106)*x^9 + (106)*x^7 + (183)*x^6 + (216)*x^5 + (197)*x^4 + (140)*x^3 + (72)*x^2 + (24)*x^1 + (4))=0 := (mul_eq_zero.mp p₁).resolve_left (by norm_num)
  have z₂ : ((256)*x^32 + (4608)*x^31 + (39552)*x^30 + (216448)*x^29 + (853136)*x^28 + (2599424)*x^27 + (6425440)*x^26 + (13321120)*x^25 + (23523976)*x^24 + (34931920)*x^23 + (40670392)*x^22 + (27511840)*x^21 + (-21024599)*x^20 + (-114211316)*x^19 + (-240131534)*x^18 + (-359488004)*x^17 + (-417949001)*x^16 + (-375168584)*x^15 + (-232513148)*x^14 + (-37879208)*x^13 + (138629671)*x^12 + (242157436)*x^11 + (258179362)*x^10 + (210613612)*x^9 + (139315201)*x^8 + (76159408)*x^7 + (34523344)*x^6 + (12895680)*x^5 + (3909280)*x^4 + (935680)*x^3 + (168192)*x^2 + (20480)*x^1 + (1280))=0 := (mul_eq_zero.mp p₂).resolve_left (by norm_num)
  have ident : ((-3393085911736568369408)*x^31 + (-58852096112456227116800)*x^30 + (-485740675085464592412032)*x^29 + (-2551848376235025772241152)*x^28 + (-9646216778754125228784272)*x^27 + (-28188880857686705500750800)*x^26 + (-66905750794327776903422960)*x^25 + (-133338072151545747572706640)*x^24 + (-225872815132737964797706008)*x^23 + (-317847362261689722537044936)*x^22 + (-335547898640924539945881184)*x^21 + (-151338564775282286881684224)*x^20 + (371216154719837379591598087)*x^19 + (1268346312741825109057470791)*x^18 + (2361094949170505339659153689)*x^17 + (3246148965332846683928275297)*x^16 + (3463164085874369397359423558)*x^15 + (2770074268205307615876532806)*x^14 + (1334344025665829807521044394)*x^13 + (-322536866828100652129184134)*x^12 + (-1607748001212924992563572837)*x^11 + (-2170722920841858333044063429)*x^10 + (-2036859032384696577140906611)*x^9 + (-1501107126885996514280622219)*x^8 + (-900976634154445850091831392)*x^7 + (-444895087591484693440614160)*x^6 + (-180228208678819107856719264)*x^5 + (-59128723642862713779550176)*x^4 + (-15321027199609526361458432)*x^3 + (-2993527242099191100822016)*x^2 + (-400708090380944864254720)*x^1 + (-28108619838594573981440)) * ((-4)*x^16 + (-24)*x^15 + (-72)*x^14 + (-140)*x^13 + (-197)*x^12 + (-216)*x^11 + (-183)*x^10 + (-106)*x^9 + (106)*x^7 + (183)*x^6 + (216)*x^5 + (197)*x^4 + (140)*x^3 + (72)*x^2 + (24)*x^1 + (4)) + ((-53016967370883880772)*x^15 + (-283360393306521979436)*x^14 + (-769778933110110193412)*x^13 + (-1357517583621882436512)*x^12 + (-1738581477067864528021)*x^11 + (-1752788633663125722673)*x^10 + (-1312362197104580170324)*x^9 + (-578538660259064285598)*x^8 + (355909688082260361978)*x^7 + (1164502920532416929804)*x^6 + (1673568063074676775283)*x^5 + (1792962370653040419191)*x^4 + (1470546275465809709952)*x^3 + (926911972045104302572)*x^2 + (373696499046898840516)*x^1 + (87847056585450132652)) * ((256)*x^32 + (4608)*x^31 + (39552)*x^30 + (216448)*x^29 + (853136)*x^28 + (2599424)*x^27 + (6425440)*x^26 + (13321120)*x^25 + (23523976)*x^24 + (34931920)*x^23 + (40670392)*x^22 + (27511840)*x^21 + (-21024599)*x^20 + (-114211316)*x^19 + (-240131534)*x^18 + (-359488004)*x^17 + (-417949001)*x^16 + (-375168584)*x^15 + (-232513148)*x^14 + (-37879208)*x^13 + (138629671)*x^12 + (242157436)*x^11 + (258179362)*x^10 + (210613612)*x^9 + (139315201)*x^8 + (76159408)*x^7 + (34523344)*x^6 + (12895680)*x^5 + (3909280)*x^4 + (935680)*x^3 + (168192)*x^2 + (20480)*x^1 + (1280)) = 9753074997873868800 := by ring
  rw [z₁, z₂] at ident
  norm_num at ident

set_option maxHeartbeats 0 in
private theorem neg_10 (x : ℝ) (hx : 0<x)
    (h₁ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₁ (-1) x) (D₁ (-1) x) true=0)
    (h₂ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₂ (-1) x) (D₂ (-1) x) false=0) : False := by
  have e₁ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₁ (-1) x) (D₁ (-1) x) true
      = 9 * ((256)*x^32 + (3584)*x^31 + (23680)*x^30 + (97152)*x^29 + (274064)*x^28 + (553152)*x^27 + (783232)*x^26 + (633184)*x^25 + (-281864)*x^24 + (-2152976)*x^23 + (-4749272)*x^22 + (-7398752)*x^21 + (-9285311)*x^20 + (-9929960)*x^19 + (-9493004)*x^18 + (-8679560)*x^17 + (-8290634)*x^16 + (-8679560)*x^15 + (-9493004)*x^14 + (-9929960)*x^13 + (-9285311)*x^12 + (-7398752)*x^11 + (-4749272)*x^10 + (-2152976)*x^9 + (-281864)*x^8 + (633184)*x^7 + (783232)*x^6 + (553152)*x^5 + (274064)*x^4 + (97152)*x^3 + (23680)*x^2 + (3584)*x^1 + (256)) := by
    simp [cleared, N₀, D₀, N₁, D₁, K]
    ring
  have e₂ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₂ (-1) x) (D₂ (-1) x) false
      = 6 * ((-4)*x^16 + (-40)*x^15 + (-192)*x^14 + (-588)*x^13 + (-1289)*x^12 + (-2148)*x^11 + (-2801)*x^10 + (-2868)*x^9 + (-2232)*x^8 + (-1178)*x^7 + (-209)*x^6 + (300)*x^5 + (351)*x^4 + (194)*x^3 + (60)*x^2 + (8)*x^1) := by
    simp [cleared, N₀, D₀, N₂, D₂, K]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have p₁ := h₁
  have p₂ := h₂
  have z₁ : ((256)*x^32 + (3584)*x^31 + (23680)*x^30 + (97152)*x^29 + (274064)*x^28 + (553152)*x^27 + (783232)*x^26 + (633184)*x^25 + (-281864)*x^24 + (-2152976)*x^23 + (-4749272)*x^22 + (-7398752)*x^21 + (-9285311)*x^20 + (-9929960)*x^19 + (-9493004)*x^18 + (-8679560)*x^17 + (-8290634)*x^16 + (-8679560)*x^15 + (-9493004)*x^14 + (-9929960)*x^13 + (-9285311)*x^12 + (-7398752)*x^11 + (-4749272)*x^10 + (-2152976)*x^9 + (-281864)*x^8 + (633184)*x^7 + (783232)*x^6 + (553152)*x^5 + (274064)*x^4 + (97152)*x^3 + (23680)*x^2 + (3584)*x^1 + (256))=0 := (mul_eq_zero.mp p₁).resolve_left (by norm_num)
  have z₂ : ((-4)*x^16 + (-40)*x^15 + (-192)*x^14 + (-588)*x^13 + (-1289)*x^12 + (-2148)*x^11 + (-2801)*x^10 + (-2868)*x^9 + (-2232)*x^8 + (-1178)*x^7 + (-209)*x^6 + (300)*x^5 + (351)*x^4 + (194)*x^3 + (60)*x^2 + (8)*x^1)=0 := (mul_eq_zero.mp p₂).resolve_left (by norm_num)
  have ident : ((53016967370883880772)*x^15 + (511894117256736232144)*x^14 + (2369515000761609962368)*x^13 + (6986532909668215700428)*x^12 + (14716104553876367115089)*x^11 + (23498421279466451134478)*x^10 + (29206940167737344674677)*x^9 + (28190383267071428219814)*x^8 + (20116109710502860532028)*x^7 + (8864569051702578466258)*x^6 + (-205269107404191167371)*x^5 + (-3912828197106730170346)*x^4 + (-3347147374075950622987)*x^3 + (-1449161523925424434928)*x^2 + (-307267973271908914580)*x^1 + (38097949210444800)) * ((256)*x^32 + (3584)*x^31 + (23680)*x^30 + (97152)*x^29 + (274064)*x^28 + (553152)*x^27 + (783232)*x^26 + (633184)*x^25 + (-281864)*x^24 + (-2152976)*x^23 + (-4749272)*x^22 + (-7398752)*x^21 + (-9285311)*x^20 + (-9929960)*x^19 + (-9493004)*x^18 + (-8679560)*x^17 + (-8290634)*x^16 + (-8679560)*x^15 + (-9493004)*x^14 + (-9929960)*x^13 + (-9285311)*x^12 + (-7398752)*x^11 + (-4749272)*x^10 + (-2152976)*x^9 + (-281864)*x^8 + (633184)*x^7 + (783232)*x^6 + (553152)*x^5 + (274064)*x^4 + (97152)*x^3 + (23680)*x^2 + (3584)*x^1 + (256)) + ((3393085911736568369408)*x^31 + (46333567151377392334848)*x^30 + (297962740669282070682752)*x^29 + (1185890565580863432388736)*x^28 + (3229114325090869774531728)*x^27 + (6237639101331718521412704)*x^26 + (8276310823721687792730560)*x^25 + (5612380357471180424247520)*x^24 + (-5599985011832505428764872)*x^23 + (-26606554514620917838166752)*x^22 + (-53938680069523694295629144)*x^21 + (-79865656791538622852140368)*x^20 + (-96169944545031708508533967)*x^19 + (-99253286345280043433043230)*x^18 + (-92433830796893021632885776)*x^17 + (-83936761775706829150405192)*x^16 + (-81616834805896714642463738)*x^15 + (-87531834979221897995888460)*x^14 + (-96323856226980770922884308)*x^13 + (-99180438892361575714080176)*x^12 + (-89705139951211670448201711)*x^11 + (-67911698625700702708585750)*x^10 + (-40131922858566209636732108)*x^9 + (-15053050632286247050487784)*x^8 + (1327959764924086453722824)*x^7 + (7956311391539115943652272)*x^6 + (7717325470195810405803168)*x^5 + (4743044364154475299435776)*x^4 + (2038175295696880448191120)*x^3 + (600106469045969161354528)*x^2 + (110300146385854814070336)*x^1 + (9815507263454805996160)) * ((-4)*x^16 + (-40)*x^15 + (-192)*x^14 + (-588)*x^13 + (-1289)*x^12 + (-2148)*x^11 + (-2801)*x^10 + (-2868)*x^9 + (-2232)*x^8 + (-1178)*x^7 + (-209)*x^6 + (300)*x^5 + (351)*x^4 + (194)*x^3 + (60)*x^2 + (8)*x^1) = 9753074997873868800 := by ring
  rw [z₁, z₂] at ident
  norm_num at ident

set_option maxHeartbeats 0 in
private theorem neg_11 (x : ℝ) (hx : 0<x)
    (h₁ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₁ (-1) x) (D₁ (-1) x) true=0)
    (h₂ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₂ (-1) x) (D₂ (-1) x) true=0) : False := by
  have e₁ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₁ (-1) x) (D₁ (-1) x) true
      = 9 * ((256)*x^32 + (3584)*x^31 + (23680)*x^30 + (97152)*x^29 + (274064)*x^28 + (553152)*x^27 + (783232)*x^26 + (633184)*x^25 + (-281864)*x^24 + (-2152976)*x^23 + (-4749272)*x^22 + (-7398752)*x^21 + (-9285311)*x^20 + (-9929960)*x^19 + (-9493004)*x^18 + (-8679560)*x^17 + (-8290634)*x^16 + (-8679560)*x^15 + (-9493004)*x^14 + (-9929960)*x^13 + (-9285311)*x^12 + (-7398752)*x^11 + (-4749272)*x^10 + (-2152976)*x^9 + (-281864)*x^8 + (633184)*x^7 + (783232)*x^6 + (553152)*x^5 + (274064)*x^4 + (97152)*x^3 + (23680)*x^2 + (3584)*x^1 + (256)) := by
    simp [cleared, N₀, D₀, N₁, D₁, K]
    ring
  have e₂ : cleared (N₀ (-1) x) (D₀ (-1) x) (N₂ (-1) x) (D₂ (-1) x) true
      = 9 * ((256)*x^32 + (4608)*x^31 + (39552)*x^30 + (216448)*x^29 + (853136)*x^28 + (2599424)*x^27 + (6425440)*x^26 + (13321120)*x^25 + (23523976)*x^24 + (34931920)*x^23 + (40670392)*x^22 + (27511840)*x^21 + (-21024599)*x^20 + (-114211316)*x^19 + (-240131534)*x^18 + (-359488004)*x^17 + (-417949001)*x^16 + (-375168584)*x^15 + (-232513148)*x^14 + (-37879208)*x^13 + (138629671)*x^12 + (242157436)*x^11 + (258179362)*x^10 + (210613612)*x^9 + (139315201)*x^8 + (76159408)*x^7 + (34523344)*x^6 + (12895680)*x^5 + (3909280)*x^4 + (935680)*x^3 + (168192)*x^2 + (20480)*x^1 + (1280)) := by
    simp [cleared, N₀, D₀, N₂, D₂, K]
    ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have p₁ := h₁
  have p₂ := h₂
  have z₁ : ((256)*x^32 + (3584)*x^31 + (23680)*x^30 + (97152)*x^29 + (274064)*x^28 + (553152)*x^27 + (783232)*x^26 + (633184)*x^25 + (-281864)*x^24 + (-2152976)*x^23 + (-4749272)*x^22 + (-7398752)*x^21 + (-9285311)*x^20 + (-9929960)*x^19 + (-9493004)*x^18 + (-8679560)*x^17 + (-8290634)*x^16 + (-8679560)*x^15 + (-9493004)*x^14 + (-9929960)*x^13 + (-9285311)*x^12 + (-7398752)*x^11 + (-4749272)*x^10 + (-2152976)*x^9 + (-281864)*x^8 + (633184)*x^7 + (783232)*x^6 + (553152)*x^5 + (274064)*x^4 + (97152)*x^3 + (23680)*x^2 + (3584)*x^1 + (256))=0 := (mul_eq_zero.mp p₁).resolve_left (by norm_num)
  have z₂ : ((256)*x^32 + (4608)*x^31 + (39552)*x^30 + (216448)*x^29 + (853136)*x^28 + (2599424)*x^27 + (6425440)*x^26 + (13321120)*x^25 + (23523976)*x^24 + (34931920)*x^23 + (40670392)*x^22 + (27511840)*x^21 + (-21024599)*x^20 + (-114211316)*x^19 + (-240131534)*x^18 + (-359488004)*x^17 + (-417949001)*x^16 + (-375168584)*x^15 + (-232513148)*x^14 + (-37879208)*x^13 + (138629671)*x^12 + (242157436)*x^11 + (258179362)*x^10 + (210613612)*x^9 + (139315201)*x^8 + (76159408)*x^7 + (34523344)*x^6 + (12895680)*x^5 + (3909280)*x^4 + (935680)*x^3 + (168192)*x^2 + (20480)*x^1 + (1280))=0 := (mul_eq_zero.mp p₂).resolve_left (by norm_num)
  have ident : ((-6778209394309294985601972736)*x^31 + (-118618664400412662248034522880)*x^30 + (-988280221022286885456522479104)*x^29 + (-5242891363006386869783800906880)*x^28 + (-20016180823846258054274717160352)*x^27 + (-59067515661371703328936016520240)*x^26 + (-141510846861027453516664037580208)*x^25 + (-284543509892083658457498997485152)*x^24 + (-486526035971273678139097639898208)*x^23 + (-693086868132609973288106228246776)*x^22 + (-748958922778921001925378487056680)*x^21 + (-378846429518845520788719352219704)*x^20 + (722647838289652157565555992502038)*x^19 + (2658869185538557097792195319316333)*x^18 + (5072062266988622898853303990021953)*x^17 + (7099415331118873808353368012153542)*x^16 + (7714219266609815495075082250026655)*x^15 + (6326988626144397863711200716084933)*x^14 + (3236292059950985797907832028118522)*x^13 + (-447463626621716107842213486886736)*x^12 + (-3398639478366834504405423531535020)*x^11 + (-4781922689211225862397586037059457)*x^10 + (-4589480109328945080013328431558283)*x^9 + (-3443319245685718627142824394922426)*x^8 + (-2100761768849595375936194208424585)*x^7 + (-1054025109825803803205352406068809)*x^6 + (-433937831773242900778582226601384)*x^5 + (-144769849785156814034019293120340)*x^4 + (-38187214035051154001910458784592)*x^3 + (-7611691853722086180537671811248)*x^2 + (-1044001291575147125124362604800)*x^1 + (-75927679761386371052865833920)) * ((256)*x^32 + (3584)*x^31 + (23680)*x^30 + (97152)*x^29 + (274064)*x^28 + (553152)*x^27 + (783232)*x^26 + (633184)*x^25 + (-281864)*x^24 + (-2152976)*x^23 + (-4749272)*x^22 + (-7398752)*x^21 + (-9285311)*x^20 + (-9929960)*x^19 + (-9493004)*x^18 + (-8679560)*x^17 + (-8290634)*x^16 + (-8679560)*x^15 + (-9493004)*x^14 + (-9929960)*x^13 + (-9285311)*x^12 + (-7398752)*x^11 + (-4749272)*x^10 + (-2152976)*x^9 + (-281864)*x^8 + (633184)*x^7 + (783232)*x^6 + (553152)*x^5 + (274064)*x^4 + (97152)*x^3 + (23680)*x^2 + (3584)*x^1 + (256)) + ((6778209394309294985601972736)*x^31 + (91505826823175482305626631936)*x^30 + (581587657363729186320404114944)*x^29 + (2286167259880705690841200982656)*x^28 + (6141573520982459190622327529376)*x^27 + (11680197484676918207568432674736)*x^26 + (15161735133047350056485332095280)*x^25 + (9643485069847665312056338794368)*x^24 + (-11771052693587824604428225616160)*x^23 + (-50955531710399388762596048121464)*x^22 + (-101053953072967672853045844409576)*x^21 + (-147657086082194849153290940297304)*x^20 + (-175998744670828338262872090044486)*x^19 + (-180226957261762655776497528957229)*x^18 + (-167089835894783271201714986951073)*x^17 + (-151883328113304446791399957586996)*x^16 + (-148577262861889406930206500025327)*x^15 + (-160113372059448621719199344660088)*x^14 + (-176027365182907369731231249019127)*x^13 + (-180219892886743042226075529880204)*x^12 + (-161542493627248819511262585849003)*x^11 + (-120793715728714950170609645705039)*x^10 + (-70040778484918466430527699639128)*x^9 + (-25086043489964122864793265956196)*x^8 + (3644957819529054557365497191080)*x^7 + (14751283015110022871733945460904)*x^6 + (13794171617602570207816264127280)*x^5 + (8281502711658233311995145461600)*x^4 + (3481544214367391872629624513680)*x^3 + (999962902569700958783214241424)*x^2 + (178428512699263863470065863552)*x^1 + (15185578059227962531426937024)) * ((256)*x^32 + (4608)*x^31 + (39552)*x^30 + (216448)*x^29 + (853136)*x^28 + (2599424)*x^27 + (6425440)*x^26 + (13321120)*x^25 + (23523976)*x^24 + (34931920)*x^23 + (40670392)*x^22 + (27511840)*x^21 + (-21024599)*x^20 + (-114211316)*x^19 + (-240131534)*x^18 + (-359488004)*x^17 + (-417949001)*x^16 + (-375168584)*x^15 + (-232513148)*x^14 + (-37879208)*x^13 + (138629671)*x^12 + (242157436)*x^11 + (258179362)*x^10 + (210613612)*x^9 + (139315201)*x^8 + (76159408)*x^7 + (34523344)*x^6 + (12895680)*x^5 + (3909280)*x^4 + (935680)*x^3 + (168192)*x^2 + (20480)*x^1 + (1280)) = 53896896881050692825907200 := by ring
  rw [z₁, z₂] at ident
  norm_num at ident

/-- Both sign choices and all four phase-branch pairs are impossible.
This is a real-field Bézout certificate, not a numerical root test. -/
theorem strict_residual_profiles_impossible (m x : ℝ) (hm : m=1 ∨ m=(-1)) (hx : 0<x)
    (h₀ : D₀ m x ≠ 0) (h₁ : D₁ m x ≠ 0) (h₂ : D₂ m x ≠ 0)
    (a : profileBranch (N₀ m x/D₀ m x) (N₁ m x/D₁ m x))
    (b : profileBranch (N₀ m x/D₀ m x) (N₂ m x/D₂ m x)) : False := by
  obtain ⟨i, hi⟩ := clearProfile h₀ h₁ a
  obtain ⟨j, hj⟩ := clearProfile h₀ h₂ b
  rcases hm with hm|hm
  · subst m
    cases i <;> cases j
    · exact pos_00 x hx hi hj
    · exact pos_01 x hx hi hj
    · exact pos_10 x hx hi hj
    · exact pos_11 x hx hi hj
  · subst m
    cases i <;> cases j
    · exact neg_00 x hx hi hj
    · exact neg_01 x hx hi hj
    · exact neg_10 x hx hi hj
    · exact neg_11 x hx hi hj

#print axioms strict_residual_profiles_impossible
/-- The normalized real parts from the two degenerate within-pair profiles.
The Hilbert-space scale is determined by the flatness sum 3/2. -/
theorem eliminate_physical_scaled_profiles (m x L : ℝ)
    (hm : m=1 ∨ m=(-1)) (hx : 0<x)
    (hf : L^2*(1+x^2+(x/(x+1))^2)=3/2)
    (h₀ : 1+m*L^2*x/(x+1)≠0)
    (h₁ : 1+m*L^2*x^2/(x+1)≠0)
    (h₂ : 1-m*L^2*x≠0)
    (a : profileBranch
      ((L*(x/(x+1))+m*L)^2/(1+m*L^2*x/(x+1))^2)
      ((L*x+m*L*(x/(x+1)))^2/(1+m*L^2*x^2/(x+1))^2))
    (b : profileBranch
      ((L*(x/(x+1))+m*L)^2/(1+m*L^2*x/(x+1))^2)
      ((L-m*L*x)^2/(1-m*L^2*x)^2)) : False := by
  have hp : 0<x+1 := by linarith
  have hk : 0<K x := by unfold K; positivity
  have hs : L^2 = 3*(x+1)^2/(2*K x^2) := by
    apply (eq_div_iff (by positivity : (2*K x^2 : ℝ)≠0)).2
    have f : 1+x^2+(x/(x+1))^2=K x^2/(x+1)^2 := by
      unfold K
      field_simp [hp.ne']
      ring
    rw [f, ← mul_div_assoc] at hf
    have e := (div_eq_iff (by positivity : ((x+1)^2 : ℝ)≠0)).mp hf
    nlinarith only [e]
  let T := 2*K x^2
  have hT : T≠0 := by dsimp [T]; positivity
  have e₀ : (1+m*L^2*x/(x+1))*T=2*K x^2+3*m*x*(x+1) := by
    rw [hs]
    dsimp [T]
    field_simp [hp.ne',hk.ne']
  have e₁ : (1+m*L^2*x^2/(x+1))*T=2*K x^2+3*m*x^2*(x+1) := by
    rw [hs]
    dsimp [T]
    field_simp [hp.ne',hk.ne']
  have e₂ : (1-m*L^2*x)*T=2*K x^2-3*m*x*(x+1)^2 := by
    rw [hs]
    dsimp [T]
    field_simp [hp.ne',hk.ne']
  have d₀ : D₀ m x≠0 := by
    unfold D₀
    rw [← e₀]
    exact pow_ne_zero _ (mul_ne_zero h₀ hT)
  have d₁ : D₁ m x≠0 := by
    unfold D₁
    rw [← e₁]
    exact pow_ne_zero _ (mul_ne_zero h₁ hT)
  have d₂ : D₂ m x≠0 := by
    unfold D₂
    rw [← e₂]
    exact pow_ne_zero _ (mul_ne_zero h₂ hT)
  have f₀ : (L*(x/(x+1))+m*L)^2/(1+m*L^2*x/(x+1))^2 = N₀ m x/D₀ m x := by
    unfold N₀ D₀
    rw [← e₀, mul_pow]
    have en : (L*(x/(x+1))+m*L)^2*T^2 = 6*K x^2*(x+m*(x+1))^2 := by
      have e : L*(x/(x+1))+m*L=L*(x+m*(x+1))/(x+1) := by
        field_simp [hp.ne']
      rw [e, div_pow, mul_pow, hs]
      dsimp [T]
      field_simp [hp.ne',hk.ne']
      ring
    rw [← en]
    field_simp [h₀,hT]
  have f₁ : (L*x+m*L*(x/(x+1)))^2/(1+m*L^2*x^2/(x+1))^2 = N₁ m x/D₁ m x := by
    unfold N₁ D₁
    rw [← e₁, mul_pow]
    have en : (L*x+m*L*(x/(x+1)))^2*T^2 = 6*K x^2*(x*(x+1)+m*x)^2 := by
      have e : L*x+m*L*(x/(x+1))=L*(x*(x+1)+m*x)/(x+1) := by
        field_simp [hp.ne']
      rw [e, div_pow, mul_pow, hs]
      dsimp [T]
      field_simp [hp.ne',hk.ne']
      ring
    rw [← en]
    field_simp [h₁,hT]
  have f₂ : (L-m*L*x)^2/(1-m*L^2*x)^2 = N₂ m x/D₂ m x := by
    unfold N₂ D₂
    rw [← e₂, mul_pow]
    have en : (L-m*L*x)^2*T^2 = 6*K x^2*((x+1)*(1-m*x))^2 := by
      have e : L-m*L*x=L*(1-m*x) := by ring
      rw [e,mul_pow,hs]
      dsimp [T]
      field_simp [hk.ne']
      ring
    rw [show ((x+1)*(1-m*x))^2=(x+1)^2*(1-m*x)^2 by ring] at en
    rw [← en]
    field_simp [h₂,hT]
  rw [f₀,f₁] at a
  rw [f₀,f₂] at b
  exact strict_residual_profiles_impossible m x hm hx d₀ d₁ d₂ a b

#print axioms eliminate_physical_scaled_profiles



/-- The opposite internal slots minimize different Born profiles;
the harmonic profile relations and shift cancellation force reciprocal ratios.
The two flatness sums then force the same overall scale. -/
theorem reciprocal_scaled_profiles
    (X Y r q : ℝ) (hX : 0<X) (hY : 0<Y) (hr : 0<r) (hq : 0<q)
    (flux : r*q/(1+r)+r*q/(1+q)=1)
    (flatX : (X*r/(1+r))^2+(X*r)^2+X^2=3/2)
    (flatY : (Y*q)^2+(Y*q/(1+q))^2+Y^2=3/2) :
    r*q=1 ∧ Y=X*r ∧ Y*q=X ∧ Y*q/(1+q)=X*r/(1+r) ∧
      X^2*(1+r^2+(r/(r+1))^2)=3/2 := by
  have hR : 0<1+r := by positivity
  have hQ : 0<1+q := by positivity
  have f := flux
  field_simp [hR.ne',hQ.ne'] at f
  have hz : (r*q-1)*(r+q+1)=0 := by linear_combination f
  have hprod : r*q=1 := by
    have hn : (r+q+1)≠0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
  have hqeq : q=1/r := by
    apply (eq_div_iff hr.ne').2
    simpa [mul_comm] using hprod
  have scaleX : X^2*(1+r^2+(r/(1+r))^2)=3/2 := by
    linear_combination flatX
  have scaleY : (Y/r)^2*(1+r^2+(r/(1+r))^2)=3/2 := by
    have e : (Y/r)^2*(1+r^2+(r/(1+r))^2)=
        (Y*q)^2+(Y*q/(1+q))^2+Y^2 := by
      rw [hqeq]
      field_simp [hr.ne',hR.ne']
      ring
    exact e.trans flatY
  have hp : 0<1+r^2+(r/(1+r))^2 := by positivity
  have hsq : (Y/r)^2=X^2 := by
    apply mul_right_cancel₀ hp.ne'
    exact scaleY.trans scaleX.symm
  have hroot : Y/r=X := by
    have hY' : 0<Y/r := div_pos hY hr
    have hz' : (Y/r-X)*(Y/r+X)=0 := by linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right (by positivity))
  have heY : Y=X*r := (div_eq_iff hr.ne').mp hroot
  refine ⟨hprod,heY,?_,?_,?_⟩
  · rw [hqeq,mul_one_div,hroot]
  · rw [hqeq,mul_one_div,hroot]
    field_simp [hr.ne',hR.ne']
    ring
  · simpa [add_comm r 1] using scaleX

#print axioms reciprocal_scaled_profiles



local notation "cc" => starRingEnd ℂ

private theorem unit_factor {u : ℂ} (hu : Complex.normSq u = 1) : u * cc u = 1 := by
  rw [Complex.mul_conj,hu]
  norm_num

/-- The two conjugate weighted closed-loop products cancel the common
unit phase exactly. No choice of cube root/angle branch is needed. -/
theorem real_cube_from_opposite_loops
    (u v w : ℂ) (hw : Complex.normSq w=1)
    (a : ((v*w)*(cc u)^2).im=0)
    (b : ((u*w)*(cc v)^2).im=0) :
    ((v*cc u)^3).im=0 := by
  let P := (v*w)*(cc u)^2
  let Q := (u*w)*(cc v)^2
  have e : P*cc Q=(v*cc u)^3 := by
    dsimp [P,Q]
    simp only [map_mul, map_pow, Complex.conj_conj]
    calc
      _ = (w*cc w)*(v*cc u)^3 := by ring
      _ = _ := by rw [unit_factor hw,one_mul]
  rw [← e,Complex.mul_im,Complex.conj_im,Complex.conj_re]
  change P.re * (-Q.im) + P.im*Q.re=0
  rw [show P.im=0 from a,show Q.im=0 from b]
  ring

private theorem profile_of_units_and_loops
    (u v w : ℂ) (hu : Complex.normSq u=1) (hv : Complex.normSq v=1)
    (hw : Complex.normSq w=1)
    (a : ((v*w)*(starRingEnd ℂ u)^2).im=0)
    (b : ((u*w)*(starRingEnd ℂ v)^2).im=0) :
    profileBranch (u.re^2) (v.re^2) := by
  let q := v * starRingEnd ℂ u
  have hq : Complex.normSq q=1 := by
    dsimp [q]
    rw [map_mul, Complex.normSq_conj, hu, hv, one_mul]
  have hc : (q^3).im=0 := real_cube_from_opposite_loops u v w hw a b
  have he : q*u=v := by
    dsimp [q]
    rw [mul_assoc, mul_comm (starRingEnd ℂ u) u, unit_factor hu, mul_one]
  have e := D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ResidualProfileRotation.profile_equations_of_unit_real_cube_rotation hq hu hc
  rw [he] at e
  rcases e with e|e
  · exact Or.inl e.symm
  · exact Or.inr (by simpa only [add_comm (v.re^2) (u.re^2), mul_comm (v.re^2) (u.re^2)] using e)

/-- Once the literal signed-plus chart supplies its harmonic reduction and
normalized opposite-loop reality, there is no residual degenerate profile.
No Gauss lemma, arithmetic decision axiom, or numerical root test is used. -/
theorem real_loops_exclude_strict_residual
    (m x L : ℝ) (u₀ u₁ u₂ : ℂ)
    (hm : m=1 ∨ m=(-1)) (hx : 0<x)
    (hf : L^2*(1+x^2+(x/(x+1))^2)=3/2)
    (d₀ : 1+m*L^2*x/(x+1)≠0)
    (d₁ : 1+m*L^2*x^2/(x+1)≠0)
    (d₂ : 1-m*L^2*x≠0)
    (n₀ : Complex.normSq u₀=1) (n₁ : Complex.normSq u₁=1)
    (n₂ : Complex.normSq u₂=1)
    (v₀ : u₀.re=(L*(x/(x+1))+m*L)/(1+m*L^2*x/(x+1)))
    (v₁ : u₁.re=(L*x+m*L*(x/(x+1)))/(1+m*L^2*x^2/(x+1)))
    (v₂ : u₂.re=(L-m*L*x)/(1-m*L^2*x))
    (l₀ : ((u₁*u₂)*(starRingEnd ℂ u₀)^2).im=0)
    (l₁ : ((u₀*u₂)*(starRingEnd ℂ u₁)^2).im=0)
    (l₂ : ((u₀*u₁)*(starRingEnd ℂ u₂)^2).im=0) : False := by
  have a := profile_of_units_and_loops u₀ u₁ u₂ n₀ n₁ n₂ l₀ l₁
  have l₀' : ((u₂*u₁)*(starRingEnd ℂ u₀)^2).im=0 := by rw [mul_comm u₂ u₁]; exact l₀
  have b := profile_of_units_and_loops u₀ u₂ u₁ n₀ n₂ n₁ l₀' l₂
  rw [v₀,v₁,div_pow,div_pow] at a
  rw [v₀,v₂,div_pow,div_pow] at b
  exact eliminate_physical_scaled_profiles m x L hm hx hf d₀ d₁ d₂ a b

#print axioms real_loops_exclude_strict_residual

end D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.ResidualElimination
