/- GID: D5/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity
   generality: G
   mirror-B: D5/B/S3/Observer/MeasureSeparation/AdditiveMarginalFidelity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Pi, mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset]
   utility: none
   digest: For one finite additive-group packet, prescribed mismatch marginals determine exact guaranteed uniform-prior and worst-request fidelity, and an explicit uniform-mode mixture bounds finite adaptive lesson decision value. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Marginal-only additive packet fidelity and decision-value envelope

The protected RobustMinimaxKernelBound supplies an earlier Boolean
common-kernel obstruction and FreeInformationValue supplies free-ignorable
information monotonicity. Here a finite real probability law and a literal
one-packet experiment give a general q-ary construction with exact
heterogeneous marginals. The independent uniform mask makes the received
packet uniform for every encoded packet. The other branch uses independent
coordinate noise, with the required residual mismatch probabilities.

All code randomness is represented by a finite shared seed and conditional
encoder/decoder probability laws. The mask law is independent of the
request, all code randomness and shared seed. It is a universal
least-favorable law, even allowing a decoder to know that law. Request
fidelity means recovery of the actual q-ary request, not a downstream
address-system accuracy. No secrecy, security, or multiple-round result
is asserted.

A separate finite teaching experiment uses hidden state, private evidence,
a fixed lesson menu, an outcome kernel and actual expected payoff. In the
uniform branch the selected lesson is independent of private evidence at the
fixed public context. Even revealing the selected lesson and mixture flag
gives at most the weighted fixed-lesson and clean-adaptive bounds. The
unrevealed experiment is an exact mixture of the same branch policies.
Blackwell's comparison principle is the standard background; this is a
concrete finite extremal benchmark, not a priority claim. Intelligence
#106 and #108 concern distinct literal address experiments and are untouched.
-/


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S3.Observer.MeasureSeparation.AdditiveMarginalFidelity

universe u v w
open Finset

/-- Explicit real-valued probability law on a finite carrier. -/
structure Law (A : Type u) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law
variable {A : Type u} [Fintype A]

theorem mass_le_one (L : Law A) (a : A) : L.mass a ≤ 1 := by
  rw [← L.total]
  exact Finset.single_le_sum (fun b _ => L.nonneg b) (Finset.mem_univ a)

/-- Probability of a decidable event, independent of any choice of its
enumeration. -/
noncomputable def event (L : Law A) (P : A → Prop) : ℝ := by
  classical
  exact ∑ a, if P a then L.mass a else 0

theorem event_compl (L : Law A) (P : A → Prop) :
    L.event P + L.event (fun a => ¬ P a) = 1 := by
  classical
  unfold event
  rw [← Finset.sum_add_distrib, ← L.total]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : P a <;> simp [h]

theorem event_singleton (L : Law A) (a : A) :
    L.event (fun b => b = a) = L.mass a := by
  classical
  simp [event]

noncomputable def point (a : A) : Law A := by
  classical
  refine ⟨fun b => if b = a then 1 else 0,?_,?_⟩
  · intro b; split <;> norm_num
  · simp

noncomputable def uniform [Nonempty A] : Law A where
  mass _ := 1 / (Fintype.card A : ℝ)
  nonneg _ := by positivity
  total := by
    have h : (Fintype.card A : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Fintype.card_pos (α := A)))
    simp [Finset.sum_const,h]

noncomputable def mix (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (L R : Law A) : Law A where
  mass x := a * L.mass x + (1-a) * R.mass x
  nonneg x := add_nonneg (mul_nonneg ha (L.nonneg x))
    (mul_nonneg (sub_nonneg.mpr ha') (R.nonneg x))
  total := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,L.total,R.total]
    ring

theorem event_mix (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (L R : Law A) (P : A → Prop) :
    (mix a ha ha' L R).event P = a * L.event P + (1-a)*R.event P := by
  classical
  simp only [event,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

/-- Finite product probability with independent coordinates. -/
noncomputable def product {I : Type v} [Fintype I] [DecidableEq I]
    (L : I → Law A) : Law (I → A) where
  mass x := ∏ i, (L i).mass (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => (L i).nonneg (x i))
  total := by
    rw [← Fintype.prod_sum]
    simp only [Law.total,Finset.prod_const_one]

/-- Literal independent product has the prescribed coordinate event laws. -/
theorem product_event {I : Type v} [Fintype I] [DecidableEq I]
    (L : I → Law A) (i : I) (P : A → Prop) :
    (product L).event (fun x => P (x i)) = (L i).event P := by
  classical
  let f : I → A → ℝ := fun j a =>
    if j = i then (if P a then (L j).mass a else 0) else (L j).mass a
  have hprod (x : I → A) : (if P (x i) then ∏ j, (L j).mass (x j) else 0) =
      ∏ j, f j (x j) := by
    by_cases hp : P (x i)
    · simp only [hp,↓reduceIte]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j=i
      · subst j
        simp [f,hp]
      · simp [f,hj]
    · simp only [hp,↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,hp])
  unfold event
  change (∑ x : I → A, if P (x i) then (∏ j, (L j).mass (x j)) else 0) =
    ∑ a, if P a then (L i).mass a else 0
  rw [show (∑ x : I → A, if P (x i) then (∏ j, (L j).mass (x j)) else 0) =
    ∑ x, ∏ j, f j (x j) from Finset.sum_congr rfl (fun x _ => hprod x)]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [f]
  · intro j _ hj
    simp [f,hj,(L j).total]
  · simp

/-- The independent product of uniform coordinates is the uniform packet. -/
theorem product_uniform {I : Type v} [Fintype I] [DecidableEq I] [Nonempty A]
    (x : I → A) :
    (product (fun _ : I => uniform (A := A))).mass x =
      (uniform (A := I → A)).mass x := by
  simp [product,uniform]

end Law

variable {G : Type u} [Fintype G] [AddGroup G] [DecidableEq G]

/-- Uniform coordinate mismatch probability on a group of cardinality q. -/
noncomputable def erasureRate (G : Type u) [Fintype G] : ℝ :=
  1 - 1 / (Fintype.card G : ℝ)

omit [DecidableEq G] in
theorem uniform_mismatch :
    (Law.uniform (A := G)).event (fun g => g ≠ 0) = erasureRate G := by
  have hh := Law.event_compl (Law.uniform (A := G)) (fun g => g = 0)
  rw [Law.event_singleton] at hh
  unfold erasureRate
  simpa [Law.uniform] using (eq_sub_of_add_eq' hh)

/-- A coordinate with arbitrary mismatch probability in [0,1], with
equal mass on all nonzero group elements. -/
noncomputable def mismatchLaw (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : 1 < Fintype.card G) : Law G where
  mass g := if g = 0 then 1-r else r / ((Fintype.card G : ℝ)-1)
  nonneg g := by
    split
    · exact sub_nonneg.mpr hr'
    · have hqR : (1 : ℝ) < Fintype.card G := by exact_mod_cast hq
      exact div_nonneg hr (by linarith)
  total := by
    have hqR : (1 : ℝ) < Fintype.card G := by exact_mod_cast hq
    have hh := Finset.sum_erase_add (Finset.univ : Finset G)
      (fun g => if g = 0 then 1-r else r / ((Fintype.card G : ℝ)-1))
      (Finset.mem_univ (0:G))
    rw [show (∑ g ∈ (Finset.univ : Finset G).erase 0,
      if g = 0 then 1-r else r / ((Fintype.card G : ℝ)-1)) =
        ∑ _g ∈ (Finset.univ : Finset G).erase 0,
          r / ((Fintype.card G : ℝ)-1) from
      Finset.sum_congr rfl (fun g hg => by simp [(Finset.mem_erase.mp hg).1])] at hh
    rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ (0:G))] at hh
    simp only [Finset.card_univ, nsmul_eq_mul, ↓reduceIte] at hh
    rw [Nat.cast_sub (by omega)] at hh
    push_cast at hh
    have hne : (Fintype.card G : ℝ)-1 ≠ 0 := by linarith
    have hcalc : ((Fintype.card G : ℝ)-1) * (r / ((Fintype.card G : ℝ)-1)) = r := by
      field_simp
    rw [hcalc] at hh
    linarith

theorem mismatchLaw_exact (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : 1 < Fintype.card G) :
    (mismatchLaw (G := G) r hr hr' hq).event (fun g => g ≠ 0) = r := by
  have hh := Law.event_compl (mismatchLaw (G := G) r hr hr' hq) (fun g => g = 0)
  rw [Law.event_singleton] at hh
  have hm : (mismatchLaw (G := G) r hr hr' hq).mass 0 = 1-r := by simp [mismatchLaw]
  rw [hm] at hh
  linarith

variable {I : Type v} [Fintype I] [DecidableEq I]

noncomputable def mismatch (L : Law (I → G)) (i : I) : ℝ :=
  L.event (fun n => n i ≠ 0)

theorem uniform_packet_mismatch (i : I) :
    mismatch (Law.uniform (A := I → G)) i = erasureRate G := by
  rw [mismatch, ← uniform_mismatch (G := G), ← Law.product_event (fun _ : I => Law.uniform (A := G)) i]
  unfold Law.event
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x i = 0 <;> simp [h,Law.product_uniform]

/-- Marginal-only admissible additive masks. -/
def Admissible (p : I → ℝ) (L : Law (I → G)) : Prop :=
  ∀ i, mismatch L i = p i

omit [AddGroup G] [DecidableEq G] in
theorem erasureRate_pos (hq : 1 < Fintype.card G) : 0 < erasureRate G := by
  have hqR : (1:ℝ) < Fintype.card G := by exact_mod_cast hq
  unfold erasureRate
  have : 1 / (Fintype.card G : ℝ) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

omit [AddGroup G] [DecidableEq G] in
theorem erasureRate_le_one : erasureRate G ≤ 1 := by
  unfold erasureRate
  exact sub_le_self _ (by positivity)

/-- A single code-independent admissible mask law: uniform erasure with
weight alpha, and independent residual coordinate noise otherwise.
At alpha=1 the residual is arbitrary (here zero-rate). -/
theorem least_favorable_mixture (p : I → ℝ) (i₀ : I)
    (hq : 1 < Fintype.card G) (hmin : ∀ i, p i₀ ≤ p i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ erasureRate G) :
    ∃ alpha : ℝ, ∃ ha : 0 ≤ alpha, ∃ ha' : alpha ≤ 1,
      ∃ r : I → ℝ, ∃ hr0 : ∀ i, 0 ≤ r i, ∃ hr1 : ∀ i, r i ≤ 1,
        alpha = (Fintype.card G : ℝ) * p i₀ / ((Fintype.card G : ℝ)-1) ∧
        alpha * erasureRate G = p i₀ ∧
        (∀ i, alpha ≠ 1 → r i = (p i-p i₀)/(1-alpha)) ∧
        Admissible (G := G) p
          (Law.mix alpha ha ha' Law.uniform
            (Law.product (fun i => mismatchLaw (G := G) (r i) (hr0 i) (hr1 i) hq))) := by
  classical
  let e := erasureRate G
  have he : 0 < e := erasureRate_pos hq
  have he1 : e ≤ 1 := erasureRate_le_one
  let alpha := p i₀ / e
  have ha : 0 ≤ alpha := div_nonneg (hp0 i₀) he.le
  have ha' : alpha ≤ 1 := (div_le_iff₀ he).mpr (by simpa [e] using hp1 i₀)
  have hprod : alpha * e = p i₀ := div_mul_cancel₀ _ he.ne'
  let r : I → ℝ := fun i => if alpha = 1 then 0 else (p i-p i₀)/(1-alpha)
  have hr0 (i : I) : 0 ≤ r i := by
    dsimp [r]
    split
    · norm_num
    · exact div_nonneg (sub_nonneg.mpr (hmin i)) (sub_nonneg.mpr ha')
  have hr1 (i : I) : r i ≤ 1 := by
    dsimp [r]
    split
    · norm_num
    · rename_i hn
      have hden : 0 < 1-alpha := by
        have : alpha < 1 := lt_of_le_of_ne ha' hn
        linarith
      apply (div_le_iff₀ hden).mpr
      have hh : p i-p i₀ ≤ e*(1-alpha) := by
        rw [mul_sub,mul_one,mul_comm e alpha,hprod]
        linarith [hp1 i]
      have hh' := mul_le_mul_of_nonneg_right he1 hden.le
      linarith
  refine ⟨alpha,ha,ha',r,hr0,hr1,?_,hprod,?_,?_⟩
  · have hqR : (1:ℝ) < Fintype.card G := by exact_mod_cast hq
    have hneq : (Fintype.card G : ℝ) ≠ 0 := by linarith
    have hneq' : (Fintype.card G : ℝ)-1 ≠ 0 := by linarith
    change p i₀ / (1 - 1 / (Fintype.card G : ℝ)) = _
    field_simp
  · intro i hn
    simp [r,hn]
  · intro i
    unfold mismatch
    rw [Law.event_mix,
      Law.product_event (fun i => mismatchLaw (G := G) (r i) (hr0 i) (hr1 i) hq) i (fun g => g ≠ 0),
      mismatchLaw_exact]
    change alpha * mismatch (Law.uniform (A := I → G)) i + (1-alpha)*r i = p i
    rw [uniform_packet_mismatch,hprod]
    by_cases hh : alpha = 1
    · have hpstar : p i₀ = e := by rw [hh,one_mul] at hprod; exact hprod.symm
      rw [hh]
      have hpi : p i = p i₀ := le_antisymm (by rw [hpstar]; exact hp1 i) (hmin i)
      linarith
    · have hn : 1-alpha ≠ 0 := by intro heq; apply hh; linarith
      simp [r,hh]
      field_simp
      ring

namespace Law
variable {A : Type u} [Fintype A]

def expectation (L : Law A) (f : A → ℝ) : ℝ :=
  ∑ a, L.mass a * f a

theorem expectation_const (L : Law A) (c : ℝ) :
    L.expectation (fun _ => c) = c := by
  unfold expectation
  rw [← Finset.sum_mul,L.total,one_mul]

theorem expectation_mono (L : Law A) (f g : A → ℝ) (h : ∀ a, f a ≤ g a) :
    L.expectation f ≤ L.expectation g := by
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (h a) (L.nonneg a)

theorem expectation_le_const (L : Law A) (f : A → ℝ) (c : ℝ) (h : ∀ a, f a ≤ c) :
    L.expectation f ≤ c := by
  rw [← expectation_const L c]
  exact expectation_mono L f _ h

theorem expectation_sum {B : Type v} [Fintype B] (L : Law A) (f : B → A → ℝ) :
    L.expectation (fun a => ∑ b, f b a) = ∑ b, L.expectation (f b) := by
  unfold expectation
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem expectation_affine (L : Law A) (c d : ℝ) (f g : A → ℝ) :
    L.expectation (fun x => c*f x+d*g x) = c*L.expectation f+d*L.expectation g := by
  unfold expectation
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expectation_mix (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (L R : Law A) (f : A → ℝ) :
    (mix a ha ha' L R).expectation f =
      a*L.expectation f+(1-a)*R.expectation f := by
  simp only [expectation,mix,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem expectation_uniform [Nonempty A] (f : A → ℝ) :
    (uniform (A := A)).expectation f = (1/(Fintype.card A:ℝ)) * ∑ a, f a := by
  rw [Finset.mul_sum]
  rfl

theorem uniform_translate {B : Type v} [Fintype B] [AddGroup B]
    (b : B) (f : B → ℝ) :
    (uniform (A := B)).expectation (fun n => f (b+n)) = (uniform (A := B)).expectation f := by
  rw [expectation_uniform,expectation_uniform]
  exact congrArg _ (Equiv.sum_comp (Equiv.addLeft b) f)

theorem expectation_point (a : A) (f : A → ℝ) : (point a).expectation f = f a := by
  classical
  simp [expectation,point,ite_mul]

end Law

/-- Finite shared seed, independently randomized encoder and decoder;
all draw laws are encoded by nested expectations. The additive mask is
independent of request, seed, and private code randomness. -/
structure Strategy (S : Type w) [Fintype S] (I : Type v) [Fintype I] [DecidableEq I]
    (G : Type u) [Fintype G] where
  seed : Law S
  encode : S → G → Law (I → G)
  decode : S → (I → G) → Law G

variable {S : Type w} [Fintype S]

/-- Probability of correctly recovering the actual request m. -/
def success (T : Strategy S I G) (L : Law (I → G)) (m : G) : ℝ :=
  T.seed.expectation (fun s =>
    (T.encode s m).expectation (fun x =>
      L.expectation (fun n => (T.decode s (x+n)).mass m)))

/-- Equal-prior request fidelity. -/
noncomputable def averageSuccess (T : Strategy S I G) (L : Law (I → G)) : ℝ :=
  (Law.uniform (A := G)).expectation (success T L)

omit [DecidableEq G] in
theorem success_le_one (T : Strategy S I G) (L : Law (I → G)) (m : G) :
    success T L m ≤ 1 := by
  apply Law.expectation_le_const
  intro s
  apply Law.expectation_le_const
  intro x
  apply Law.expectation_le_const
  intro n
  exact Law.mass_le_one _ _

omit [DecidableEq G] in
theorem averageSuccess_le_one (T : Strategy S I G) (L : Law (I → G)) :
    averageSuccess T L ≤ 1 :=
  Law.expectation_le_const _ _ _ (success_le_one T L)

omit [DecidableEq G] in
/-- The uniform mask removes dependence on the encoder's chosen packet
at every seed and every request. -/
theorem success_uniform (T : Strategy S I G) (m : G) :
    success T (Law.uniform (A := I → G)) m =
      T.seed.expectation (fun s =>
        (Law.uniform (A := I → G)).expectation (fun y => (T.decode s y).mass m)) := by
  unfold success
  apply congrArg T.seed.expectation
  funext s
  have he : (fun x : I → G => (Law.uniform (A := I → G)).expectation
      (fun n => (T.decode s (x+n)).mass m)) =
        fun _ => (Law.uniform (A := I → G)).expectation (fun y => (T.decode s y).mass m) := by
    funext x
    exact Law.uniform_translate x (fun y => (T.decode s y).mass m)
  rw [he,Law.expectation_const]

omit [DecidableEq G] in
/-- A uniform mask branch is an erasure experiment, with mean request
fidelity exactly 1/q even for randomized codebooks and decisions. -/
theorem uniform_averageSuccess (T : Strategy S I G) :
    averageSuccess T (Law.uniform (A := I → G)) = 1/(Fintype.card G:ℝ) := by
  unfold averageSuccess
  rw [Law.expectation_uniform]
  simp_rw [success_uniform]
  rw [← Law.expectation_sum]
  have he (s : S) : (∑ m : G, (Law.uniform (A := I → G)).expectation
      (fun y => (T.decode s y).mass m)) = 1 := by
    rw [← Law.expectation_sum]
    simp [Law.total,Law.expectation_const]
  simp_rw [he,Law.expectation_const]
  ring

omit [DecidableEq G] in
theorem success_mix (T : Strategy S I G) (L R : Law (I → G))
    (alpha : ℝ) (ha : 0 ≤ alpha) (ha' : alpha ≤ 1) (m : G) :
    success T (Law.mix alpha ha ha' L R) m =
      alpha*success T L m+(1-alpha)*success T R m := by
  unfold success
  simp_rw [Law.expectation_mix,Law.expectation_affine]

omit [DecidableEq G] in
theorem averageSuccess_mix (T : Strategy S I G) (L R : Law (I → G))
    (alpha : ℝ) (ha : 0 ≤ alpha) (ha' : alpha ≤ 1) :
    averageSuccess T (Law.mix alpha ha ha' L R) =
      alpha*averageSuccess T L+(1-alpha)*averageSuccess T R := by
  unfold averageSuccess
  change Law.uniform.expectation (fun m => success T (Law.mix alpha ha ha' L R) m) = _
  simp_rw [success_mix,Law.expectation_affine]

/-- This single admissible law upper bounds average fidelity of every
strategy, with arbitrary finite shared seed and randomized code kernels. -/
theorem universal_upper_law (p : I → ℝ) (i₀ : I)
    (hq : 1 < Fintype.card G) (hmin : ∀ i, p i₀ ≤ p i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ erasureRate G) :
    ∃ L : Law (I → G), Admissible p L ∧
      ∀ (S : Type w) [Fintype S] (T : Strategy S I G), averageSuccess T L ≤ 1-p i₀ := by
  obtain ⟨alpha,ha,ha',r,hr0,hr1,_,he,_,had⟩ :=
    least_favorable_mixture (G := G) p i₀ hq hmin hp0 hp1
  let R := Law.product (fun i => mismatchLaw (G := G) (r i) (hr0 i) (hr1 i) hq)
  refine ⟨Law.mix alpha ha ha' Law.uniform R,had,?_⟩
  intro S _ T
  rw [averageSuccess_mix,uniform_averageSuccess]
  have hres := mul_le_mul_of_nonneg_left (averageSuccess_le_one T R) (sub_nonneg.mpr ha')
  unfold erasureRate at he
  nlinarith

/-- The simple strategy repeats the request and reads a designated
single coordinate. One shared state is sufficient. -/
noncomputable def readCoordinate (i : I) : Strategy Unit I G where
  seed := Law.point ()
  encode _ m := Law.point (fun _ => m)
  decode _ y := Law.point (y i)

theorem readCoordinate_success (i : I) (L : Law (I → G)) (m : G) :
    success (readCoordinate (G := G) i) L m = 1-mismatch L i := by
  classical
  unfold success
  simp only [readCoordinate,Law.expectation_point]
  change (∑ n, L.mass n * (Law.point (((fun _ : I => m)+n) i)).mass m) = _
  unfold mismatch
  have hcomp := Law.event_compl L (fun n => n i = 0)
  have hv : (∑ n, L.mass n * (Law.point (((fun _ : I => m)+n) i)).mass m) =
      L.event (fun n => n i = 0) := by
    unfold Law.event
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n i = 0
    · simp [Law.point,hn]
    · have hne : m ≠ m+n i := by
        intro hh
        apply hn
        exact add_left_cancel (by simpa using hh.symm : m+n i=m+0)
      simp [Law.point,hn,hne]
  rw [hv]
  linarith

/-- Under every admissible mask law, the best coordinate attains the
claimed accuracy on every request, and hence on the uniform prior. -/
theorem lower_read_best (p : I → ℝ) (i₀ : I) (L : Law (I → G))
    (hL : Admissible p L) :
    (∀ m, success (readCoordinate (G := G) i₀) L m = 1-p i₀) ∧
      averageSuccess (readCoordinate (G := G) i₀) L = 1-p i₀ := by
  have h (m : G) := readCoordinate_success i₀ L m
  have hh (m : G) : success (readCoordinate (G := G) i₀) L m = 1-p i₀ := by
    rw [h m,hL i₀]
  refine ⟨hh,?_⟩
  unfold averageSuccess
  change Law.uniform.expectation (fun m => success (readCoordinate (G := G) i₀) L m) = _
  simp_rw [hh]
  exact Law.expectation_const _ _

omit [DecidableEq G] in
/-- At least one request has correctness not exceeding the uniform mean.
This turns the universal average upper bound into a worst-request bound. -/
theorem some_request_le_average (T : Strategy S I G) (L : Law (I → G)) :
    ∃ m : G, success T L m ≤ averageSuccess T L := by
  classical
  by_contra! h
  have hs : (∑ _m : G, averageSuccess T L) < ∑ m : G, success T L m :=
    Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_univ _⟩ (fun m _ => h m)
  have hpos : 0 < 1 / (Fintype.card G : ℝ) := by positivity
  have hh := mul_lt_mul_of_pos_left hs hpos
  rw [← Law.expectation_uniform (fun _ : G => averageSuccess T L),
    Law.expectation_const,← Law.expectation_uniform] at hh
  exact (lt_irrefl _ hh)

omit [DecidableEq G] in
/-- Revealing the uniform/residual mixture flag to both sides only enlarges
the allowed strategies. Even with separate arbitrary strategies in the
two modes, the revealed average is at most 1-p*. -/
theorem revealed_mode_upper (Tuniform Tresidual : Strategy S I G)
    (R : Law (I → G)) (alpha pstar : ℝ) (_ha : 0 ≤ alpha) (ha' : alpha ≤ 1)
    (he : alpha * erasureRate G = pstar) :
    alpha * averageSuccess Tuniform (Law.uniform (A := I → G)) +
      (1-alpha)*averageSuccess Tresidual R ≤ 1-pstar := by
  rw [uniform_averageSuccess]
  have hres := mul_le_mul_of_nonneg_left (averageSuccess_le_one Tresidual R)
    (sub_nonneg.mpr ha')
  unfold erasureRate at he
  nlinarith

/-- Same one code-independent law bounds both mean and worst-request
correctness for every strategy. -/
theorem universal_mean_and_worst_upper (p : I → ℝ) (i₀ : I)
    (hq : 1 < Fintype.card G) (hmin : ∀ i, p i₀ ≤ p i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ erasureRate G) :
    ∃ L : Law (I → G), Admissible p L ∧
      ∀ (S : Type w) [Fintype S] (T : Strategy S I G),
        averageSuccess T L ≤ 1-p i₀ ∧ ∃ m, success T L m ≤ 1-p i₀ := by
  obtain ⟨L,hL,hu⟩ := universal_upper_law (G := G) p i₀ hq hmin hp0 hp1
  refine ⟨L,hL,?_⟩
  intro S _ T
  have hh := hu S T
  obtain ⟨m,hm⟩ := some_request_le_average T L
  exact ⟨hh,m,hm.trans hh⟩

/-- Guaranteed uniform-prior fidelity, optimized over all finite shared
seeds and stochastic encoder/decoder kernels. -/
def AverageGuarantees (p : I → ℝ) : Set ℝ :=
  {v | ∃ S : Type, ∃ _ : Fintype S, ∃ T : Strategy S I G,
    ∀ L, Admissible p L → v ≤ averageSuccess T L}

/-- Guaranteed per-message correctness, for all admissible mask laws. -/
def WorstRequestGuarantees (p : I → ℝ) : Set ℝ :=
  {v | ∃ S : Type, ∃ _ : Fintype S, ∃ T : Strategy S I G,
    ∀ L, Admissible p L → ∀ m, v ≤ success T L m}

/-- Exact minimax fidelity, both uniform-prior and worst-request, at every
nonempty packet width and arbitrary prescribed heterogeneous marginals.
The designated i₀ is any coordinate attaining the minimum mismatch rate. -/
theorem minimax_fidelity (p : I → ℝ) (i₀ : I)
    (hq : 1 < Fintype.card G) (hmin : ∀ i, p i₀ ≤ p i)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ erasureRate G) :
    IsGreatest (AverageGuarantees (G := G) p) (1-p i₀) ∧
      IsGreatest (WorstRequestGuarantees (G := G) p) (1-p i₀) := by
  obtain ⟨L,hL,hu⟩ := universal_mean_and_worst_upper (G := G) p i₀ hq hmin hp0 hp1
  constructor
  · constructor
    · exact ⟨Unit,inferInstance,readCoordinate (G := G) i₀,
        fun M hM => le_of_eq (lower_read_best p i₀ M hM).2.symm⟩
    · rintro v ⟨S,hS,T,hv⟩
      let := hS
      exact (hv L hL).trans (hu S T).1
  · constructor
    · exact ⟨Unit,inferInstance,readCoordinate (G := G) i₀,
        fun M hM m => le_of_eq ((lower_read_best p i₀ M hM).1 m).symm⟩
    · rintro v ⟨S,hS,T,hv⟩
      let := hS
      obtain ⟨m,hm⟩ := (hu S T).2
      exact (hv L hL m).trans hm

namespace Law

variable {A : Type u} [Fintype A] {B : Type v} [Fintype B]

theorem expectation_nonneg (L : Law A) (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) :
    0 ≤ L.expectation f :=
  Finset.sum_nonneg (fun a _ => mul_nonneg (L.nonneg a) (hf a))

/-- Finite probability composition: sampling A and then a conditional B. -/
def bind (L : Law A) (K : A → Law B) : Law B where
  mass b := L.expectation (fun a => (K a).mass b)
  nonneg b := expectation_nonneg L _ (fun a => (K a).nonneg b)
  total := by
    rw [← expectation_sum]
    simp [Law.total,expectation_const]

theorem law_ext (L R : Law A) (h : L.mass = R.mass) : L = R := by
  cases L
  cases R
  cases h
  rfl

theorem expectation_comm (L : Law A) (R : Law B) (f : A → B → ℝ) :
    L.expectation (fun a => R.expectation (fun b => f a b)) =
      R.expectation (fun b => L.expectation (fun a => f a b)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem bind_expectation (L : Law A) (K : A → Law B) (f : B → ℝ) :
    (L.bind K).expectation f =
      L.expectation (fun a => (K a).expectation f) := by
  simp only [expectation,bind,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end Law

section DecisionEnvelope

variable {Hidden Private Lesson Observation Action : Type*}
  [Fintype Hidden] [Fintype Private] [Fintype Lesson] [Fintype Observation] [Fintype Action]

/-- At a fixed public context, the receiver knows Private but not Hidden.
The lesson experiment depends on the hidden state and chosen lesson. The
final decision may use its private observation, the revealed selected
lesson and the experiment result. All lesson choices have the same
allowed budget; payoff can already include fixed costs. -/
def decisionValue (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation)
    (utility : Hidden → Action → ℝ)
    (chooseLesson : Private → Law Lesson)
    (decision : Private → Lesson → Observation → Law Action) : ℝ :=
  prior.expectation (fun p =>
    (chooseLesson p.2).expectation (fun l =>
      (experiment p.1 l).expectation (fun o =>
        (decision p.2 l o).expectation (utility p.1))))

/-- A single prechosen lesson (no receiver-private dependence). -/
noncomputable def fixedLessonValue (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation)
    (utility : Hidden → Action → ℝ) (l : Lesson)
    (decision : Private → Lesson → Observation → Law Action) : ℝ :=
  decisionValue prior experiment utility (fun _ => Law.point l) decision

/-- Randomizing a fixed lesson independently of the private evidence
cannot exceed the best prechosen-lesson value. -/
theorem fixed_mixture_value (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation)
    (utility : Hidden → Action → ℝ) (R : Law Lesson)
    (decision : Private → Lesson → Observation → Law Action) :
    decisionValue prior experiment utility (fun _ => R) decision =
      R.expectation (fun l => fixedLessonValue prior experiment utility l decision) := by
  unfold decisionValue
  rw [Law.expectation_comm]
  simp [fixedLessonValue,decisionValue,Law.expectation_point]

/-- The selected lesson distribution induced by independent additive
noise and a sender that observes only the received packet. -/
def lessonChoice (L : Law (I → G))
    (encode : Private → Law (I → G)) (select : (I → G) → Law Lesson)
    (e : Private) : Law Lesson :=
  (encode e).bind (fun x => L.bind (fun n => select (x+n)))

noncomputable def uniformLessonChoice (select : (I → G) → Law Lesson) : Law Lesson :=
  (Law.uniform (A := I → G)).bind select

omit [DecidableEq G] [Fintype Private] in
/-- The uniform mask branch makes the distribution of the selected lesson
independent of the private observation, even with a randomized encoder
and randomized sender choice. -/
theorem uniform_lesson_choice (encode : Private → Law (I → G))
    (select : (I → G) → Law Lesson) (e : Private) :
    lessonChoice (Law.uniform (A := I → G)) encode select e =
      uniformLessonChoice select := by
  apply Law.law_ext
  funext l
  change (encode e).expectation (fun x =>
    Law.uniform.expectation (fun n => (select (x+n)).mass l)) =
      Law.uniform.expectation (fun y => (select y).mass l)
  have he : (fun x : I → G => Law.uniform.expectation
      (fun n => (select (x+n)).mass l)) =
      fun _ => Law.uniform.expectation (fun y => (select y).mass l) := by
    funext x
    exact Law.uniform_translate x (fun y => (select y).mass l)
  rw [he,Law.expectation_const]

def noisyDecisionValue (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation)
    (utility : Hidden → Action → ℝ) (L : Law (I → G))
    (encode : Private → Law (I → G)) (select : (I → G) → Law Lesson)
    (decision : Private → Lesson → Observation → Law Action) : ℝ :=
  decisionValue prior experiment utility (lessonChoice L encode select) decision

omit [DecidableEq G] in
/-- Upper bound by the best prechosen lesson in the uniform-mask branch,
even if the selected lesson is revealed to the receiver as here. -/
theorem uniform_noisy_value_le_fixed (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation) (utility : Hidden → Action → ℝ)
    (encode : Private → Law (I → G)) (select : (I → G) → Law Lesson)
    (decision : Private → Lesson → Observation → Law Action) (Vfixed : ℝ)
    (hfixed : ∀ l d, fixedLessonValue prior experiment utility l d ≤ Vfixed) :
    noisyDecisionValue prior experiment utility Law.uniform encode select decision ≤ Vfixed := by
  unfold noisyDecisionValue
  have he : lessonChoice (Law.uniform (A := I → G)) encode select =
      fun _ => uniformLessonChoice select := funext (uniform_lesson_choice encode select)
  rw [he,fixed_mixture_value]
  exact Law.expectation_le_const _ _ _ (fun l => hfixed l decision)

omit [DecidableEq G] in
/-- Every additive-noise lesson policy is a valid clean private-dependent
lesson policy. This gives the clean optimum as an upper bound in the
residual branch, without needing any assertion of tightness. -/
theorem noisy_value_le_clean (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation) (utility : Hidden → Action → ℝ)
    (L : Law (I → G)) (encode : Private → Law (I → G)) (select : (I → G) → Law Lesson)
    (decision : Private → Lesson → Observation → Law Action) (Vclean : ℝ)
    (hclean : ∀ c d, decisionValue prior experiment utility c d ≤ Vclean) :
    noisyDecisionValue prior experiment utility L encode select decision ≤ Vclean :=
  hclean _ _

omit [DecidableEq G] in
/-- Revealing the independent uniform/residual mode, and allowing separate
policies in each mode, upper bounds the expected decision value by the
weighted clean and fixed values. These are bounds for the same lesson menu,
not for a changed experiment budget. -/
theorem revealed_decision_envelope (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation) (utility : Hidden → Action → ℝ)
    (R : Law (I → G)) (alpha : ℝ) (ha : 0 ≤ alpha) (ha' : alpha ≤ 1)
    (encU encR : Private → Law (I → G)) (selU selR : (I → G) → Law Lesson)
    (decU decR : Private → Lesson → Observation → Law Action) (Vclean Vfixed : ℝ)
    (hclean : ∀ c d, decisionValue prior experiment utility c d ≤ Vclean)
    (hfixed : ∀ l d, fixedLessonValue prior experiment utility l d ≤ Vfixed) :
    alpha * noisyDecisionValue prior experiment utility Law.uniform encU selU decU +
      (1-alpha)*noisyDecisionValue prior experiment utility R encR selR decR ≤
      (1-alpha)*Vclean + alpha*Vfixed := by
  have hu := uniform_noisy_value_le_fixed prior experiment utility encU selU decU Vfixed hfixed
  have hr := noisy_value_le_clean prior experiment utility R encR selR decR Vclean hclean
  have h₁ := mul_le_mul_of_nonneg_left hu ha
  have h₂ := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ha')
  linarith

/-- The least-favorable law with prescribed coordinate mismatch rates
admits exactly the uniform-mode weight in the decision envelope. The
statement explicitly permits revealed mode and different branch policies. -/
theorem marginal_decision_envelope
    (p : I → ℝ) (i₀ : I) (hq : 1 < Fintype.card G)
    (hmin : ∀ i, p i₀ ≤ p i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ erasureRate G)
    (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation) (utility : Hidden → Action → ℝ)
    (Vclean Vfixed : ℝ)
    (hclean : ∀ c d, decisionValue prior experiment utility c d ≤ Vclean)
    (hfixed : ∀ l d, fixedLessonValue prior experiment utility l d ≤ Vfixed) :
    ∃ alpha : ℝ, ∃ ha : 0 ≤ alpha, ∃ ha' : alpha ≤ 1, ∃ R : Law (I → G),
      alpha = (Fintype.card G : ℝ) * p i₀ / ((Fintype.card G : ℝ)-1) ∧
      Admissible p (Law.mix alpha ha ha' Law.uniform R) ∧
      ∀ (encU encR : Private → Law (I → G)) (selU selR : (I → G) → Law Lesson)
        (decU decR : Private → Lesson → Observation → Law Action),
        alpha*noisyDecisionValue prior experiment utility Law.uniform encU selU decU +
          (1-alpha)*noisyDecisionValue prior experiment utility R encR selR decR ≤
          (1-alpha)*Vclean + alpha*Vfixed := by
  obtain ⟨alpha,ha,ha',r,hr0,hr1,hform,_,_,had⟩ :=
    least_favorable_mixture (G := G) p i₀ hq hmin hp0 hp1
  let R := Law.product (fun i => mismatchLaw (G := G) (r i) (hr0 i) (hr1 i) hq)
  exact ⟨alpha,ha,ha',R,hform,had,fun encU encR selU selR decU decR =>
    revealed_decision_envelope prior experiment utility R alpha ha ha' encU encR
      selU selR decU decR Vclean Vfixed hclean hfixed⟩

omit [DecidableEq G] in
/-- Unrevealed mode is the same mixture of branch values with the same
policy in both branches. -/
theorem noisyDecisionValue_mix (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation) (utility : Hidden → Action → ℝ)
    (L R : Law (I → G)) (alpha : ℝ) (ha : 0 ≤ alpha) (ha' : alpha ≤ 1)
    (encode : Private → Law (I → G)) (select : (I → G) → Law Lesson)
    (decision : Private → Lesson → Observation → Law Action) :
    noisyDecisionValue prior experiment utility (Law.mix alpha ha ha' L R) encode select decision =
      alpha*noisyDecisionValue prior experiment utility L encode select decision +
        (1-alpha)*noisyDecisionValue prior experiment utility R encode select decision := by
  unfold noisyDecisionValue decisionValue lessonChoice
  simp_rw [Law.bind_expectation,Law.expectation_mix,Law.expectation_affine]

/-- Actual unrevealed-protocol decision-value upper bound with the same
least-favorable law independent of the chosen lesson policies. -/
theorem marginal_unrevealed_decision_envelope
    (p : I → ℝ) (i₀ : I) (hq : 1 < Fintype.card G)
    (hmin : ∀ i, p i₀ ≤ p i) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ erasureRate G)
    (prior : Law (Hidden × Private))
    (experiment : Hidden → Lesson → Law Observation) (utility : Hidden → Action → ℝ)
    (Vclean Vfixed : ℝ)
    (hclean : ∀ c d, decisionValue prior experiment utility c d ≤ Vclean)
    (hfixed : ∀ l d, fixedLessonValue prior experiment utility l d ≤ Vfixed) :
    ∃ L : Law (I → G), Admissible p L ∧
      ∀ (encode : Private → Law (I → G)) (select : (I → G) → Law Lesson)
        (decision : Private → Lesson → Observation → Law Action),
        noisyDecisionValue prior experiment utility L encode select decision ≤
          (1 - (Fintype.card G : ℝ) * p i₀ / ((Fintype.card G : ℝ)-1))*Vclean +
          ((Fintype.card G : ℝ) * p i₀ / ((Fintype.card G : ℝ)-1))*Vfixed := by
  obtain ⟨alpha,ha,ha',R,hAlpha,hL,hu⟩ :=
    marginal_decision_envelope (G := G) p i₀ hq hmin hp0 hp1 prior experiment
      utility Vclean Vfixed hclean hfixed
  refine ⟨Law.mix alpha ha ha' Law.uniform R,hL,?_⟩
  intro encode select decision
  rw [noisyDecisionValue_mix,← hAlpha]
  exact hu encode encode select select decision decision

end DecisionEnvelope

omit [DecidableEq I] in
/-- A finite nonempty packet always admits a coordinate attaining the
minimum mismatch probability. -/
theorem minimum_coordinate [Nonempty I] (p : I → ℝ) :
    ∃ i₀, ∀ i, p i₀ ≤ p i := by
  classical
  obtain ⟨i₀,_,hi⟩ := Finset.exists_min_image (Finset.univ : Finset I) p Finset.univ_nonempty
  exact ⟨i₀,fun i => hi i (Finset.mem_univ i)⟩

/-- At the upper marginal endpoint every coordinate is uniform-noise
mismatched and a purely uniform mask is admissible. -/
theorem uniform_endpoint_law (p : I → ℝ) (i₀ : I)
    (hmin : ∀ i, p i₀ ≤ p i) (hp1 : ∀ i, p i ≤ erasureRate G)
    (he : p i₀ = erasureRate G) :
    Admissible p (Law.uniform (A := I → G)) := by
  intro i
  rw [uniform_packet_mismatch]
  exact le_antisymm (he ▸ hmin i) (hp1 i)

#print axioms Law.mass_le_one
#print axioms Law.event_compl
#print axioms Law.event_singleton
#print axioms Law.event_mix
#print axioms Law.product_event
#print axioms Law.product_uniform
#print axioms uniform_mismatch
#print axioms mismatchLaw_exact
#print axioms uniform_packet_mismatch
#print axioms erasureRate_pos
#print axioms erasureRate_le_one
#print axioms least_favorable_mixture
#print axioms Law.expectation_const
#print axioms Law.expectation_mono
#print axioms Law.expectation_le_const
#print axioms Law.expectation_sum
#print axioms Law.expectation_affine
#print axioms Law.expectation_mix
#print axioms Law.expectation_uniform
#print axioms Law.uniform_translate
#print axioms Law.expectation_point
#print axioms success_le_one
#print axioms averageSuccess_le_one
#print axioms success_uniform
#print axioms uniform_averageSuccess
#print axioms success_mix
#print axioms averageSuccess_mix
#print axioms universal_upper_law
#print axioms readCoordinate_success
#print axioms lower_read_best
#print axioms some_request_le_average
#print axioms revealed_mode_upper
#print axioms universal_mean_and_worst_upper
#print axioms minimax_fidelity
#print axioms Law.expectation_nonneg
#print axioms Law.law_ext
#print axioms Law.expectation_comm
#print axioms Law.bind_expectation
#print axioms fixed_mixture_value
#print axioms uniform_lesson_choice
#print axioms uniform_noisy_value_le_fixed
#print axioms noisy_value_le_clean
#print axioms revealed_decision_envelope
#print axioms marginal_decision_envelope
#print axioms noisyDecisionValue_mix
#print axioms marginal_unrevealed_decision_envelope
#print axioms minimum_coordinate
#print axioms uniform_endpoint_law

end D5.S3.Observer.MeasureSeparation.AdditiveMarginalFidelity
