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
import Mathlib.Algebra.BigOperators.Fin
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

namespace D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.OddCrossSigns

/-- A same-sign pair contributes its squared modulus and an opposite-sign
pair contributes its square. Opposed literal triangles are conjugate. -/
theorem square_and_norm (d C t : ℂ) (hn : C.im ≠ 0)
    (left : d * (C * star C) = t) (right : d * (C * C) = star t) :
    d.im^2 * Complex.normSq C = C.im^2 * Complex.normSq d := by
  have hh : d * C = star d * star C := by
    have hc : C ≠ 0 := by intro e; exact hn (by simp [e])
    apply mul_right_cancel₀ hc
    calc
      (d*C)*C = star t := by simpa only [mul_assoc] using right
      _ = (star d * star C)*C := by rw [← left, star_mul, star_mul, star_star, mul_assoc]; ring
  have he := congrArg Complex.im hh
  simp only [Complex.mul_im, Complex.star_def, Complex.conj_im, Complex.conj_re] at he
  have zero : d.re * C.im + d.im * C.re = 0 := by linarith only [he]
  have eq : d.im*C.re = -(C.im*d.re) := by linarith only [zero, mul_comm C.im d.re]
  rw [Complex.normSq_apply, Complex.normSq_apply]
  nlinarith only [congrArg (fun x : ℝ => x^2) eq]

theorem square_and_norm_either (d C t : ℂ) (hn : C.im ≠ 0)
    (left : d * (C * star C) = t)
    (right : d * (C*C) = star t ∨ d * (star C * star C) = star t) :
    d.im^2 * Complex.normSq C = C.im^2 * Complex.normSq d := by
  rcases right with r|r
  · exact square_and_norm d C t hn left r
  · have R := square_and_norm d (star C) t (by simpa [Complex.star_def] using hn)
      (by simpa [mul_comm] using left) r
    simpa [Complex.star_def, Complex.normSq_apply] using R

def pick (C : ℂ) (b : Bool) := if b then C else star C

theorem square_and_norm_pairs (d C t : ℂ) (hn : C.im ≠ 0)
    (u v w x : Bool) (odd : (u ^^ v) ≠ (w ^^ x))
    (left : d * (pick C v * star (pick C u)) = t)
    (right : d * (pick C x * star (pick C w)) = star t) :
    d.im^2 * Complex.normSq C = C.im^2 * Complex.normSq d := by
  cases u <;> cases v <;> cases w <;> cases x <;> simp_all [pick]
  all_goals first
    | exact square_and_norm_either d C t hn (by simpa [mul_comm] using left)
        (by first | exact Or.inl right | exact Or.inr right)
    | exact square_and_norm_either d C (star t) hn (by simpa [mul_comm] using right)
        (by first | exact Or.inl (by simpa using left) | exact Or.inr (by simpa using left))

open scoped BigOperators

/-- Exact proportionality from a common nonzero raw imaginary part.
The squared norm of a cyclic raw factor is its middle Born coordinate
times the common product of all three coordinates. -/
theorem born_profiles_agree
    (a c : Fin 3 → ℝ) (d z : Fin 3 → ℂ) (I J A C : ℝ)
    (ha : ∑ i, a i = 3/2) (hc : ∑ i, c i = 3/2)
    (J0 : J ≠ 0) (A0 : 0 < A)
    (di : ∀ i, (d i).im = I) (zi : ∀ i, (z i).im = J)
    (ad : ∀ i, Complex.normSq (d i) = A * a i)
    (cz : ∀ i, Complex.normSq (z i) = C * c i)
    (prod : ∀ i, (d i).im^2 * Complex.normSq (z i) =
                     (z i).im^2 * Complex.normSq (d i)) :
    a = c := by
  have at_i (i : Fin 3) : (I^2*C)*c i = (J^2*A)*a i := by
    have hi := prod i
    rw [di i, zi i, ad i, cz i] at hi
    simpa only [mul_assoc] using hi
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => at_i i)
  rw [← Finset.mul_sum, ← Finset.mul_sum, ha, hc] at s
  have hs : I^2*C = J^2*A := by linarith only [s]
  funext i
  have h := at_i i
  rw [hs] at h
  exact (mul_left_cancel₀ (by positivity : J^2*A ≠ 0) h).symm

/-- Physical common cross Born, strict interior, and flat mass rule out
the branch once both within-pair profiles agree with the cross profile. -/
theorem equal_profiles_impossible (p : Fin 3 → ℝ)
    (inside : ∀ i, p i < 1) (flat : ∑ i, p i = 3/2)
    (rank : ∀ i, (2*p i-1)^2 = p i*p i) : False := by
  have e (i : Fin 3) : p i = 1/3 := by
    have q : (p i-1)*(3*p i-1)=0 := by nlinarith only [rank i]
    rcases mul_eq_zero.mp q with l|r
    · linarith only [inside i,l]
    · linarith only [r]
  have h : p = fun _ => 1/3 := funext e
  norm_num [h, Fin.sum_univ_three] at flat

/-- No number-field or Galois hypothesis in this odd-sign branch.
The two observed triangle-pair interfaces are used with their actual
conjugate RHS. Each group contributes its own common internal factor. -/
theorem odd_orientation_excludes
    (a b c : Fin 3 → ℝ) (d e z ta tb : Fin 3 → ℂ)
    (I H J A B C : ℝ)
    (u v w x : Bool) (odd : (u ^^ v) ≠ (w ^^ x))
    (inside : ∀ i, c i < 1)
    (ha : ∑ i, a i = 3/2) (hb : ∑ i, b i = 3/2) (hc : ∑ i, c i = 3/2)
    (J0 : J ≠ 0) (A0 : 0 < A) (B0 : 0 < B)
    (di : ∀ i, (d i).im = I) (ei : ∀ i, (e i).im = H) (zi : ∀ i, (z i).im = J)
    (ad : ∀ i, Complex.normSq (d i) = A*a i) (be : ∀ i, Complex.normSq (e i) = B*b i)
    (cz : ∀ i, Complex.normSq (z i) = C*c i)
    (a1 : ∀ i, d i * (pick (z i) v * star (pick (z i) u)) = ta i)
    (a2 : ∀ i, d i * (pick (z i) x * star (pick (z i) w)) = star (ta i))
    (b1 : ∀ i, e i * (pick (z i) u * star (pick (z i) w)) = tb i)
    (b2 : ∀ i, e i * (pick (z i) v * star (pick (z i) x)) = star (tb i))
    (rank : ∀ i, (2*c i-1)^2=a i*b i) : False := by
  have od' : (w ^^ u) ≠ (x ^^ v) := by
    cases u <;> cases v <;> cases w <;> cases x <;> simp_all
  have ga := born_profiles_agree a c d z I J A C ha hc J0 A0 di zi ad cz
    (fun i => square_and_norm_pairs (d i) (z i) (ta i) (by rwa [zi i])
      u v w x odd (a1 i) (a2 i))
  have gb := born_profiles_agree b c e z H J B C hb hc J0 B0 ei zi be cz
    (fun i => square_and_norm_pairs (e i) (z i) (tb i) (by rwa [zi i])
      w u x v od' (b1 i) (b2 i))
  exact equal_profiles_impossible c inside hc (by simpa only [ga,gb] using rank)

/-- Equal ordered Born profiles supply one consistent sign across
the three cyclic factors. No square-class nontriviality is required. -/
theorem actual_pick (z y : Fin 3 → ℂ) (J K : ℝ)
    (zi : ∀ i, (z i).im = J) (yi : ∀ i, (y i).im = K)
    (re : ∀ i, (y i).re = (z i).re)
    (norm : ∀ i, Complex.normSq (y i)=Complex.normSq (z i)) :
    ∃ b : Bool, ∀ i, y i=pick (z i) b := by
  have q := norm 0
  simp only [Complex.normSq_apply,re 0,zi 0,yi 0] at q
  have q' : (K-J)*(K+J)=0 := by nlinarith only [q]
  rcases mul_eq_zero.mp q' with h|h
  · refine ⟨true, fun i => ?_⟩
    apply Complex.ext (re i)
    rw [yi i, zi i]; linarith only [h]
  · refine ⟨false, fun i => ?_⟩
    apply Complex.ext (by simpa [pick,Complex.star_def] using re i)
    simp only [pick, Bool.false_eq_true, ite_false, Complex.star_def, Complex.conj_im,zi i,yi i]
    linarith only [h]

theorem odd_of_imag_product (Z : ℂ) (u v w x : Bool)
    (h : (pick Z u).im*(pick Z v).im*(pick Z w).im*(pick Z x).im < 0) :
    (u ^^ v) ≠ (w ^^ x) := by
  cases u <;> cases v <;> cases w <;> cases x <;> simp_all [pick,Complex.star_def]
  all_goals nlinarith only [h, sq_nonneg (Z.im^2)]

/-- Literal version: a negative product of the four observed crossing
imaginary parts rules out the scoped chart, with no chosen signs. -/
theorem actual_odd_orientation_excludes
    (a b c : Fin 3 → ℝ) (d e z ta tb : Fin 3 → ℂ)
    (q₀ q₁ q₂ q₃ : Fin 3 → ℂ) (I H J A B C K₀ K₁ K₂ K₃ : ℝ)
    (odd : (q₀ 0).im*(q₁ 0).im*(q₂ 0).im*(q₃ 0).im < 0)
    (inside : ∀ i, c i < 1)
    (ha : ∑ i, a i = 3/2) (hb : ∑ i, b i = 3/2) (hc : ∑ i, c i = 3/2)
    (A0 : 0 < A) (B0 : 0 < B)
    (di : ∀ i, (d i).im = I) (ei : ∀ i, (e i).im = H) (zi : ∀ i, (z i).im = J)
    (ad : ∀ i, Complex.normSq (d i) = A*a i) (be : ∀ i, Complex.normSq (e i) = B*b i)
    (cz : ∀ i, Complex.normSq (z i) = C*c i)
    (q0i : ∀ i, (q₀ i).im = K₀) (q1i : ∀ i, (q₁ i).im = K₁)
    (q2i : ∀ i, (q₂ i).im = K₂) (q3i : ∀ i, (q₃ i).im = K₃)
    (q0r : ∀ i, (q₀ i).re = (z i).re) (q1r : ∀ i, (q₁ i).re = (z i).re)
    (q2r : ∀ i, (q₂ i).re = (z i).re) (q3r : ∀ i, (q₃ i).re = (z i).re)
    (q0n : ∀ i, Complex.normSq (q₀ i)=Complex.normSq (z i))
    (q1n : ∀ i, Complex.normSq (q₁ i)=Complex.normSq (z i))
    (q2n : ∀ i, Complex.normSq (q₂ i)=Complex.normSq (z i))
    (q3n : ∀ i, Complex.normSq (q₃ i)=Complex.normSq (z i))
    (a1 : ∀ i, d i * (q₁ i * star (q₀ i)) = ta i)
    (a2 : ∀ i, d i * (q₃ i * star (q₂ i)) = star (ta i))
    (b1 : ∀ i, e i * (q₀ i * star (q₂ i)) = tb i)
    (b2 : ∀ i, e i * (q₁ i * star (q₃ i)) = star (tb i))
    (rank : ∀ i, (2*c i-1)^2=a i*b i) : False := by
  obtain ⟨u,hu⟩ := actual_pick z q₀ J K₀ zi q0i q0r q0n
  obtain ⟨v,hv⟩ := actual_pick z q₁ J K₁ zi q1i q1r q1n
  obtain ⟨w,hw⟩ := actual_pick z q₂ J K₂ zi q2i q2r q2n
  obtain ⟨x,hx⟩ := actual_pick z q₃ J K₃ zi q3i q3r q3n
  have J0 : J ≠ 0 := by
    intro he
    have zz : (z 0).im=0 := (zi 0).trans he
    have pq : (pick (z 0) u).im=0 := by cases u <;> simp [pick,Complex.star_def,zz]
    rw [hu 0,pq,zero_mul,zero_mul,zero_mul] at odd
    exact (lt_irrefl 0 odd)
  have O : (u ^^ v) ≠ (w ^^ x) :=
    odd_of_imag_product (z 0) u v w x (by simpa only [hu 0,hv 0,hw 0,hx 0] using odd)
  exact odd_orientation_excludes a b c d e z ta tb I H J A B C u v w x O inside
    ha hb hc J0 A0 B0 di ei zi ad be cz
    (fun i => by simpa only [hv i,hu i] using a1 i)
    (fun i => by simpa only [hx i,hw i] using a2 i)
    (fun i => by simpa only [hu i,hw i] using b1 i)
    (fun i => by simpa only [hv i,hx i] using b2 i) rank

#print axioms actual_odd_orientation_excludes
#print axioms odd_orientation_excludes
#print axioms square_and_norm_either
#print axioms born_profiles_agree
#print axioms equal_profiles_impossible
end D5.S3.Quantum.FourierCircuit.BipartiteNegativeMatch.OddCrossSigns
