/- GID: D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm
   mirror-E: none(waiver:actual-cyclic-jet-norm)
   anchors: []
   utility: none
   digest: Finite second-order normalized jet products and cyclic norms in actual cube-zero algebras. -/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Arith.CyclotomicFields.ReflectionCyclicJetNorm

/-- Normalized coordinates for z(1+aε+bε²). The scalar is retained
rather than discarded before forming the multiplicative product. -/
@[ext] structure Jet (F : Type*) where
  scalar : F
  first : F
  second : F

section Basic
variable {F : Type*} [CommRing F]
private def oneJet : Jet F := ⟨1,0,0⟩
private def mulJet (u v : Jet F) : Jet F :=
  ⟨u.scalar*v.scalar,u.first+v.first,u.second+v.second+u.first*v.first⟩

instance : CommMonoid (Jet F) where
  one := oneJet
  mul := mulJet
  one_mul u := by
    change mulJet oneJet u = u
    apply Jet.ext <;> simp [oneJet,mulJet]
  mul_one u := by
    change mulJet u oneJet = u
    apply Jet.ext <;> simp [oneJet,mulJet]
  mul_assoc u v w := by
    change mulJet (mulJet u v) w = mulJet u (mulJet v w)
    apply Jet.ext <;> dsimp [mulJet] <;> ring
  mul_comm u v := by
    change mulJet u v = mulJet v u
    apply Jet.ext <;> dsimp [mulJet] <;> ring

@[simp] private theorem scalar_one : (1 : Jet F).scalar = 1 := rfl
@[simp] private theorem first_one : (1 : Jet F).first = 0 := rfl
@[simp] private theorem second_one : (1 : Jet F).second = 0 := rfl
@[simp] private theorem scalar_mul (u v : Jet F) :
    (u*v).scalar=u.scalar*v.scalar := rfl
@[simp] private theorem first_mul (u v : Jet F) :
    (u*v).first=u.first+v.first := rfl
@[simp] private theorem second_mul (u v : Jet F) :
    (u*v).second=u.second+v.second+u.first*v.first := rfl
end Basic

section Product
variable {F : Type*} [Field F]

def logSecond (u : Jet F) : F := u.second-u.first^2/2

/-- Exact original #43129 independent normalized log identity, used
as a private live helper of the finite product theorem below. -/
private theorem jet_log_product (a b c d : F) (h2 : (2:F) ≠ 0) :
    (b + d + a*c) - (a+c)^2 / 2 = (b-a^2/2)+(d-c^2/2) := by
  apply (mul_right_inj' h2).mp
  field_simp [h2]
  ring

/-- All three actual product coordinates are computed simultaneously
for an arbitrary finite family. The second coordinate is normalized
before summing, including nonconstant first coordinates. -/
theorem jet_prod_readout {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → Jet F) (h2 : (2:F)≠0) :
    (∏ i ∈ s,u i).scalar=(∏ i ∈ s,(u i).scalar) ∧
    (∏ i ∈ s,u i).first=(∑ i ∈ s,(u i).first) ∧
    logSecond (∏ i ∈ s,u i)=(∑ i ∈ s,logSecond (u i)) := by
  induction s using Finset.induction_on with
  | empty => simp [logSecond]
  | @insert i s hi ih =>
      rcases ih with ⟨hz,ha,hb⟩
      rw [Finset.prod_insert hi,Finset.prod_insert hi,
          Finset.sum_insert hi,Finset.sum_insert hi]
      refine ⟨by simp only [scalar_mul,hz],by simp only [first_mul,ha],?_⟩
      have he : logSecond (u i*(∏ j ∈ s,u j)) =
          logSecond (u i)+logSecond (∏ j ∈ s,u j) := by
        unfold logSecond
        simp only [first_mul,second_mul]
        exact jet_log_product _ _ _ _ h2
      rw [he,hb]
end Product

section Cyclic
/-- The original #42859 equal-residue product collapse is itself a
direct product computation; here it is consumed in the cyclic norm. -/
private theorem residueNorm_eq (p : ℕ) [Fact (Nat.Prime p)]
    (residue : Fin p → ZMod p) (z : ZMod p)
    (h : ∀ i, residue i = z) (hf : z ^ p = z) :
    ∏ i, residue i = z := by
  calc
    (∏ i, residue i) = ∏ _ : Fin p, z := Finset.prod_congr rfl (fun i _ => h i)
    _ = z ^ p := by simp
    _ = z := hf

/-- The arithmetic orbit sum cancels in the prime residue field. -/
private theorem sumIndex (p : ℕ) [Fact p.Prime] (h2 : (2:ZMod p)≠0) :
    (∑ i : Fin p,(i.val : ZMod p))=0 := by
  have hnat : (∑ i : Fin p,i.val)*2=p*(p-1) := by
    have hEq : (∑ i : Fin p,i.val) = ∑ i ∈ Finset.range p,i :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ => i) p
    rw [hEq]
    exact Finset.sum_range_id_mul_two p
  have he := congrArg (fun n : ℕ => (n:ZMod p)) hnat
  push_cast at he
  have hz : (p:ZMod p)=0 := by simp
  rw [hz,zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_right h2

def orbitJet (p : ℕ) (z a b c : ZMod p) (i : Fin p) : Jet (ZMod p) :=
  ⟨z,a,b+(i.val:ZMod p)*c*a⟩

/-- The complete p-cycle of a ramification-break-one arithmetic jet
has constant residue product and both normalized principal coefficients
zero. This is a finite multiplicative norm, not merely the one-product
log identity. -/
theorem cyclic_norm_coordinates (p : ℕ) [Fact p.Prime]
    (z a b c : ZMod p) (h2 : (2:ZMod p)≠0) (hf : z^p=z) :
    (∏ i : Fin p,orbitJet p z a b c i) = (⟨z,0,0⟩ : Jet (ZMod p)) := by
  let u := orbitJet p z a b c
  obtain ⟨hz,ha,hb⟩ := jet_prod_readout Finset.univ u h2
  have hZ : (∏ i : Fin p,u i).scalar=z := hz.trans
    (residueNorm_eq p (fun i => (u i).scalar) z (fun _ => rfl) hf)
  have hA : (∏ i : Fin p,u i).first=0 := by
    rw [ha]
    simp [u,orbitJet,Finset.sum_const,nsmul_eq_mul]
  have hsum : (∑ i : Fin p,logSecond (u i))=0 := by
    have he (i : Fin p) : logSecond (u i) =
        (b-a^2/2)+(i.val:ZMod p)*(c*a) := by
      unfold logSecond u orbitJet
      ring
    simp_rw [he,Finset.sum_add_distrib,←Finset.sum_mul,sumIndex p h2]
    simp [Finset.sum_const,nsmul_eq_mul]
  have hB : (∏ i : Fin p,u i).second=0 := by
    rw [hsum] at hb
    unfold logSecond at hb
    rw [hA] at hb
    simpa using hb
  exact Jet.ext hZ hA hB
end Cyclic

section Actual
variable {F R : Type*} [CommRing F] [CommRing R]
/-- Evaluate the normalized jet in an actual commutative algebra containing
a specified cube-zero element. This proves actual multiplication, rather
than identifying a coordinate law with the algebra by assertion. -/
def liftHom (C : F →+* R) (e : R) (he : e^3=0) : Jet F →* R where
  toFun u := C u.scalar*(1+C u.first*e+C u.second*e^2)
  map_one' := by simp
  map_mul' u v := by
    simp only [scalar_mul,first_mul,second_mul,map_mul,map_add]
    linear_combination
      -(C u.scalar*C v.scalar*(C u.first*C v.second+C u.second*C v.first+
        C u.second*C v.second*e))*he

/-- In any actual ZMod p-algebra with cube-zero e, the entire p-fold
break-one jet cycle has exactly constant norm C z in that algebra.
The field application must supply this local jet model and the orbit
formula; neither field existence nor a WSS prime is asserted. -/
theorem cyclic_norm_actual (p : ℕ) [Fact p.Prime]
    (C : ZMod p →+* R) (e : R) (he : e^3=0)
    (z a b c : ZMod p) (h2 : (2:ZMod p)≠0) (hf : z^p=z) :
    (∏ i : Fin p,C z*(1+C a*e+C (b+(i.val:ZMod p)*c*a)*e^2)) = C z := by
  have h := congrArg (liftHom C e he) (cyclic_norm_coordinates p z a b c h2 hf)
  rw [map_prod] at h
  simpa [liftHom,orbitJet] using h

/-- A genuine ring action fixing the base residue algebra and sending
e to e+C(c)e² realizes the arithmetic orbit formula by induction.
No assumed list of conjugate coefficients is needed. -/
theorem actual_rotation_iterate (p : ℕ) [Fact p.Prime]
    (C : ZMod p →+* R) (S : R →+* R) (e : R) (he : e^3=0)
    (z a b c : ZMod p) (hfix : ∀ u, S (C u)=C u)
    (hrot : S e=e+C c*e^2) (k : ℕ) :
    (S^[k]) (C z*(1+C a*e+C b*e^2)) =
      C z*(1+C a*e+C (b+(k:ZMod p)*c*a)*e^2) := by
  have hsq : (e+C c*e^2)^2=e^2 := by
    linear_combination (2*C c+(C c)^2*e)*he
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply',ih]
      simp only [map_mul,map_add,map_one,map_pow,hfix,hrot,hsq,Nat.cast_succ]
      ring

/-- The complete norm of an actual cyclic ring action, not just a
formal list of coordinates, has no first or second principal digit. -/
theorem actual_rotation_norm (p : ℕ) [Fact p.Prime]
    (C : ZMod p →+* R) (S : R →+* R) (e : R) (he : e^3=0)
    (z a b c : ZMod p) (hfix : ∀ u, S (C u)=C u)
    (hrot : S e=e+C c*e^2) (h2 : (2:ZMod p)≠0) (hf : z^p=z) :
    (∏ i : Fin p,(S^[i.val]) (C z*(1+C a*e+C b*e^2)))=C z := by
  simp_rw [actual_rotation_iterate p C S e he z a b c hfix hrot]
  exact cyclic_norm_actual p C e he z a b c h2 hf
end Actual

#print axioms actual_rotation_iterate
#print axioms actual_rotation_norm
#print axioms jet_prod_readout
#print axioms cyclic_norm_coordinates
#print axioms cyclic_norm_actual
end D5.S3.Arith.CyclotomicFields.ReflectionCyclicJetNorm
