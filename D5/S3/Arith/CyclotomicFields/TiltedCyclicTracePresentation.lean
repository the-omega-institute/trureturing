/- GID: D5/S3/Arith/CyclotomicFields/TiltedCyclicTracePresentation
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/TiltedCyclicTracePresentation
   mirror-E: none(waiver:actual-cyclic-trace-coefficient-presentation)
   anchors: []
   utility: none
   digest: Exact weighted rotation-trace colon and two-generator relation witnesses in a twisted cyclic coefficient readout. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryGoldenGenus
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Arith.CyclotomicFields.TiltedCyclicTracePresentation
open OrdinaryGoldenGenus
set_option autoImplicit false

variable {R A : Type*} [CommRing R] [CommRing A]

/-- The actual coefficient rotation of a twisted cyclic word:
the wrapped coefficient is multiplied by the twisting scalar. -/
def wrapped (v : A) {n : ℕ} (a : Fin (n+1) → A) : Fin (n+1) → A :=
  Fin.cases (v*a (Fin.last n)) (fun i => a i.castSucc)

private theorem wrapped_fixed_iff (v : A) {n : ℕ} (a : Fin (n+1) → A) :
    wrapped v a=a ↔ ∃ c : A, (v-1)*c=0 ∧ ∀ i, a i=c := by
  constructor
  · intro h
    have hc : ∀ i : Fin (n+1), a i=a 0 := by
      intro i
      refine Fin.induction rfl ?_ i
      intro j ih
      have hj := congrFun h j.succ
      change a j.castSucc=a j.succ at hj
      exact hj.symm.trans ih
    have hz := congrFun h 0
    change v*a (Fin.last n)=a 0 at hz
    rw [hc] at hz
    refine ⟨a 0,?_,hc⟩
    rw [sub_mul,one_mul,hz,sub_self]
  · rintro ⟨c,hc,ha⟩
    funext i
    refine Fin.cases ?_ ?_ i
    · change v*a (Fin.last n)=a 0
      rw [ha,ha]
      rw [sub_mul,one_mul] at hc
      exact sub_eq_zero.mp hc
    · intro j
      change a j.castSucc=a j.succ
      rw [ha,ha]

private def mulRotation (Z : R) : R →+ R where
  toFun r := Z*r
  map_zero' := mul_zero Z
  map_add' := mul_add Z

private theorem mulRotation_power (Z : R) (m : ℕ) :
    power (mulRotation Z) m 1=Z^m := by
  induction m with
  | zero => simp [power]
  | succ m ih =>
    rw [power,ih]
    change Z*Z^m=Z^(m+1)
    rw [pow_succ,mul_comm]

/-- The weighted norm generator is the protected actual rotation trace,
not an unrelated scalar with a postulated difference identity. -/
def traceWeight (p Z : R) (t m : ℕ) : R :=
  p^t * trace (mulRotation Z) m 1

private theorem weighted_trace_difference (p Z : R) (t m : ℕ) :
    (Z-1)*traceWeight p Z t m=p^t*(Z^m-1) := by
  have h := trace_is_difference (mulRotation Z) m (1:R)
  change Z*trace (mulRotation Z) m 1-trace (mulRotation Z) m 1=
    power (mulRotation Z) m 1-1 at h
  rw [mulRotation_power] at h
  unfold traceWeight
  calc
    _=p^t*(Z*trace (mulRotation Z) m 1-trace (mulRotation Z) m 1) := by ring
    _=_ := by rw [h]

/-- A twisted coefficient readout modulo a nonzero-divisor candidate x.
The hypotheses describe the actual finite coefficient-ring attachment:
kernel principal x, true rotation on coordinates, scalar lifting, and
the coefficient profile of the actual weighted rotation trace. -/
structure Readout (x Z p : R) (t n : ℕ) (v d : A) where
  coeff : R →+ (Fin (n+1) → A)
  scalar : R →+* A
  scalar_surj : Function.Surjective scalar
  coeff_ker : ∀ r : R, coeff r=0 ↔ ∃ a : R, x*a=r
  coeff_rot : ∀ r : R, coeff ((Z-1)*r)=wrapped v (coeff r)-coeff r
  coeff_weight : ∀ b : R, ∀ i : Fin (n+1),
    coeff (traceWeight p Z t (n+1)*b) i=d*scalar b
  scalar_ann : ∀ c : A, (v-1)*c=0 ↔ ∃ e : A, c=d*e

/-- Exact colon presentation for the literal twisted cyclic coefficient
readout: projection of row cycles onto the second coordinate gives
precisely xR plus the weighted actual trace generator. -/
theorem twisted_trace_colon_presentation
    (x Z p : R) (t n : ℕ) (v d : A)
    (C : Readout x Z p t n v d) (r : R) :
    (∃ a : R, x*a=(Z-1)*r) ↔
      ∃ a b : R, r=x*a+traceWeight p Z t (n+1)*b := by
  constructor
  · intro hr
    have h0 : C.coeff ((Z-1)*r)=0 := (C.coeff_ker _).2 hr
    rw [C.coeff_rot,sub_eq_zero] at h0
    obtain ⟨c,hc,hconst⟩ := (wrapped_fixed_iff v (C.coeff r)).1 h0
    obtain ⟨e,he⟩ := (C.scalar_ann c).1 hc
    obtain ⟨b,hb⟩ := C.scalar_surj e
    have hzero : C.coeff (r-traceWeight p Z t (n+1)*b)=0 := by
      rw [map_sub,sub_eq_zero]
      funext i
      rw [hconst i,C.coeff_weight b i,hb,he]
    obtain ⟨a,ha⟩ := (C.coeff_ker _).1 hzero
    exact ⟨a,b,by rw [ha]; ring⟩
  · rintro ⟨a,b,rfl⟩
    have hzero : C.coeff (x*a)=0 := (C.coeff_ker _).2 ⟨a,rfl⟩
    have hconst : ∀ i : Fin (n+1),
        C.coeff (x*a+traceWeight p Z t (n+1)*b) i=d*C.scalar b := by
      intro i
      rw [map_add,hzero]
      change 0+C.coeff (traceWeight p Z t (n+1)*b) i=_
      rw [zero_add,C.coeff_weight]
    have hann : (v-1)*(d*C.scalar b)=0 :=
      (C.scalar_ann _).2 ⟨C.scalar b,rfl⟩
    have hfix := (wrapped_fixed_iff v _).2 ⟨_,hann,hconst⟩
    apply (C.coeff_ker _).1
    rw [C.coeff_rot,hfix,sub_self]

/-- Exact relation witnesses for the two-generator weighted trace
presentation. The readout determines the annihilator of the trace
coefficient. The protected rotation trace supplies the actual
difference term, including the zero twist boundary. The relation f
is a supplied evaluated Fox relation, not a formal claim of a
number-field realization. -/
theorem twisted_trace_relation_syzygies
    (x Z p : R) (t n : ℕ) (v d : A)
    (C : Readout x Z p t n v d)
    (hx : ∀ r : R, x*r=0 → r=0)
    (hann : ∀ b : R, d*C.scalar b=0 ↔
      ∃ r s : R, b=p*r+(Z-1)*s)
    (U W F epsilon f : R)
    (hU : x*U=p*traceWeight p Z t (n+1))
    (hW : x*W=p^t*(Z^(n+1)-1))
    (hf : f=x*F+traceWeight p Z t (n+1)*epsilon)
    (a b : R) :
    (∃ c : R, x*a+traceWeight p Z t (n+1)*b=f*c) ↔
      ∃ c r s : R, a=F*c-U*r-W*s ∧
        b=epsilon*c+p*r+(Z-1)*s := by
  let g := traceWeight p Z t (n+1)
  have hw : x*W=(Z-1)*g := hW.trans (weighted_trace_difference p Z t (n+1)).symm
  change f=x*F+g*epsilon at hf
  change (∃ c : R, x*a+g*b=f*c) ↔ _
  constructor
  · rintro ⟨c,hc⟩
    have hz : x*(a-F*c)+g*(b-epsilon*c)=0 := by
      rw [hf] at hc
      linear_combination hc
    have hread : C.coeff (g*(b-epsilon*c))=0 := by
      apply (C.coeff_ker _).2
      refine ⟨-(a-F*c),?_⟩
      linear_combination -hz
    have hscalar0 := congrFun hread (0 : Fin (n+1))
    change C.coeff (traceWeight p Z t (n+1)*(b-epsilon*c)) 0=0 at hscalar0
    rw [C.coeff_weight] at hscalar0
    obtain ⟨r,s,hrs⟩ := (hann _).1 hscalar0
    have hxa : x*(a-F*c+U*r+W*s)=0 := by
      change x*U=p*g at hU
      linear_combination hz - g*hrs + r*hU + s*hw
    have ha := hx _ hxa
    exact ⟨c,r,s,by linear_combination ha,by linear_combination hrs⟩
  · rintro ⟨c,r,s,ha,hb⟩
    refine ⟨c,?_⟩
    change x*U=p*g at hU
    rw [ha,hb,hf]
    linear_combination -r*hU-s*hw

end D5.S3.Arith.CyclotomicFields.TiltedCyclicTracePresentation
