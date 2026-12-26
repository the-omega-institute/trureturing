/- GID: D5/S3/Quantum/Recovery/Projection/TwinIncidenceCompression
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/TwinIncidenceCompression
   mirror-E: none(waiver:physical-incidence-twin-compression)
   anchors: []
   utility: none
   digest: Exact recovery-cone compression on integer branching twin packets. -/
import D5.S3.Quantum.Recovery.Projection.SymmetricRowRisk
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators

namespace TwinIncidenceCompression
open IncidenceRecoveryCone SymmetricRowRisk
noncomputable section
variable {G : Type*} [Fintype G] [DecidableEq G]

/-- A physical twin class has m_g source columns, with constant route
coefficients between classes and a nonnegative own-route excess on
each individual diagonal. -/
abbrev Packet (m : G → ℕ) := Σ g, Fin (m g)

def kernel (m : G → ℕ) (C : G → G → ℝ) (e : G → ℝ)
    (l i : Packet m) : ℝ := by
  classical
  exact C l.1 i.1 + if l=i then e l.1 else 0

def compressed (m : G → ℕ) (C : G → G → ℝ) (e : G → ℝ)
    (l i : G) : ℝ := by
  classical
  exact C l i + if l=i then e l/(m l:ℝ) else 0

def mass (m : G → ℕ) (p : Packet m → ℝ) (g : G) : ℝ :=
  ∑ i : Fin (m g), p ⟨g,i⟩

private theorem mass_prob (m : G → ℕ) (p : Packet m → ℝ) (hp : prob p) :
    prob (mass m p) := by
  constructor
  · intro g
    exact Finset.sum_nonneg (fun i _ => hp.1 ⟨g,i⟩)
  · unfold mass
    rw [← Fintype.sum_sigma]
    exact hp.2

private theorem kernel_bilinear (m : G → ℕ) (C : G → G → ℝ) (e : G → ℝ)
    (p q : Packet m → ℝ) :
    bilinear (kernel m C e) p q =
      bilinear C (mass m p) (mass m q) +
      ∑ g, e g * ∑ i : Fin (m g), p ⟨g,i⟩ * q ⟨g,i⟩ := by
  classical
  unfold bilinear kernel
  simp_rw [add_mul,Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro g _
    have h (i : Fin (m g)) :
        (∑ l : Packet m, C g l.1*p l*q ⟨g,i⟩) =
          (∑ h : G, C g h*mass m p h)*q ⟨g,i⟩ := by
      rw [← Finset.sum_mul,Fintype.sum_sigma]
      simp_rw [mass,Finset.mul_sum]
    simp_rw [h,← Finset.mul_sum,mass]
    rw [Finset.sum_mul]
  · have h (l : Packet m) :
        (∑ i : Packet m,(if l=i then e l.1 else 0)*p i*q l)=e l.1*p l*q l := by
      have h' (i : Packet m) :
          (if l=i then e l.1 else 0)*p i*q l =
            if l=i then e l.1*p l*q l else 0 := by
        by_cases hi : l=i
        · subst i; simp
        · simp [hi]
      simp_rw [h']
      simp
    simp_rw [h]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem compressed_bilinear (m : G → ℕ) (C : G → G → ℝ) (e : G → ℝ)
    (P Q : G → ℝ) :
    bilinear (compressed m C e) P Q = bilinear C P Q +
      ∑ g, (e g/(m g:ℝ))*P g*Q g := by
  classical
  unfold bilinear compressed
  simp_rw [add_mul,Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  have h (i : G) : (if g=i then e g/(m g:ℝ) else 0)*P i*Q g =
      if g=i then e g/(m g:ℝ)*P g*Q g else 0 := by
    by_cases hi : g=i
    · subst i; simp
    · simp [hi]
  simp_rw [h]
  simp

/-- The correction to the squared fidelity is monotone on the
positive orthant if the diagonal correction is at most one. -/
private theorem corrected_fidelity_mono (a f F : G → ℝ)
    (ha : ∀ g, a g≤1) (hf : ∀ g,0≤f g)
    (hle : ∀ g,f g≤F g) :
    (∑ g,f g)^2-∑ g,a g*(f g)^2 ≤
      (∑ g,F g)^2-∑ g,a g*(F g)^2 := by
  classical
  let K : G → G → ℝ := fun g h => if g=h then 1-a g else 1
  have hK (g h : G) : 0≤K g h := by
    unfold K
    split
    · exact sub_nonneg.mpr (ha g)
    · exact zero_le_one
  have he (v : G → ℝ) :
      (∑ g,v g)^2-∑ g,a g*(v g)^2 =
      ∑ g,∑ h,K g h*v g*v h := by
    have h (g h : G) : K g h*v g*v h =
        v g*v h-(if g=h then a g*(v g)^2 else 0) := by
      unfold K
      by_cases hh : g=h
      · subst h
        simp only [if_true]
        ring
      · simp [hh]
    simp_rw [h,Finset.sum_sub_distrib]
    have hz (g : G) : (∑ h,if g=h then a g*(v g)^2 else 0)=a g*(v g)^2 := by simp
    simp_rw [hz]
    rw [show (∑ g,∑ h,v g*v h)=(∑ g,v g)^2 by
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]
      ring]
  rw [he,he]
  apply Finset.sum_le_sum
  intro g _
  apply Finset.sum_le_sum
  intro h _
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hle g) (hK g h)) (hle h)
    (hf h) (mul_nonneg (hK g h) ((hf g).trans (hle g)))

/-- Uniform class lifts preserve the exact full row test even if
the original own-route excess is negative. Used before redirecting
arbitrary symmetric within-class routes. -/
private theorem uniform_lift_necessary (m : G → ℕ) (hm : ∀ g,0<m g)
    (C : G → G → ℝ) (e : G → ℝ) (t : ℝ) :
    (∀ p q : Packet m → ℝ,prob p → prob q → rowProbability t (kernel m C e) p q) →
    (∀ P Q : G → ℝ,prob P → prob Q → rowProbability t (compressed m C e) P Q) := by
  classical
  have hmR (g : G) : 0<(m g:ℝ) := by exact_mod_cast hm g
  intro H P Q hP hQ
  let p : Packet m → ℝ := fun i => P i.1/(m i.1:ℝ)
  let q : Packet m → ℝ := fun i => Q i.1/(m i.1:ℝ)
  have hp : ∀ g,mass m p g=P g := by
    intro g
    simp only [mass,p,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [(hmR g).ne'] <;> ring
  have hq : ∀ g,mass m q g=Q g := by
    intro g
    simp only [mass,q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [(hmR g).ne'] <;> ring
  have hp' : prob p := ⟨fun i => div_nonneg (hP.1 i.1) (hmR i.1).le,by
    rw [Fintype.sum_sigma]
    change (∑ g,mass m p g)=1
    simpa only [hp] using hP.2⟩
  have hq' : prob q := ⟨fun i => div_nonneg (hQ.1 i.1) (hmR i.1).le,by
    rw [Fintype.sum_sigma]
    change (∑ g,mass m q g)=1
    simpa only [hq] using hQ.2⟩
  have h := H p q hp' hq'
  change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear (kernel m C e) p q at h
  change (∑ g,Real.sqrt (P g*Q g))^2≤t+bilinear (compressed m C e) P Q
  have hf (g : G) :
      (∑ i : Fin (m g),Real.sqrt (p ⟨g,i⟩*q ⟨g,i⟩)) =
      Real.sqrt (P g*Q g) := by
    dsimp [p,q]
    simp only [div_mul_div_comm,←pow_two,Real.sqrt_div (mul_nonneg (hP.1 g) (hQ.1 g)),
      Real.sqrt_sq (hmR g).le,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [(hmR g).ne'] <;> ring
  have hd (g : G) :
      e g* (∑ i : Fin (m g),p ⟨g,i⟩*q ⟨g,i⟩)=
        e g/(m g:ℝ)*P g*Q g := by
    simp only [p,q,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [(hmR g).ne'] <;> ring
  rw [Fintype.sum_sigma,kernel_bilinear] at h
  simp_rw [hf,hd] at h
  rw [show mass m p=P from funext hp,show mass m q=Q from funext hq] at h
  rw [compressed_bilinear]
  exact h

/-- Exact equivalence of full individual-packet and compressed row
probability tests.  The compressed diagonal receives precisely the
own-route excess divided by its class cardinality. Uniform lifts
attain the reduction, not just an upper relaxation. -/
theorem twin_row_compression (m : G → ℕ) (hm : ∀ g,0<m g)
    (C : G → G → ℝ) (e : G → ℝ) (he0 : ∀ g,0≤e g)
    (he1 : ∀ g,e g≤(m g:ℝ)) (t : ℝ) :
    (∀ p q : Packet m → ℝ,prob p → prob q → rowProbability t (kernel m C e) p q) ↔
    (∀ P Q : G → ℝ,prob P → prob Q → rowProbability t (compressed m C e) P Q) := by
  classical
  have hmR (g : G) : 0<(m g:ℝ) := by exact_mod_cast hm g
  constructor
  · exact uniform_lift_necessary m hm C e t
  · intro H p q hp hq
    let P := mass m p
    let Q := mass m q
    let f (g : G) : ℝ := ∑ i : Fin (m g),Real.sqrt (p ⟨g,i⟩*q ⟨g,i⟩)
    let F (g : G) : ℝ := Real.sqrt (P g*Q g)
    let a (g : G) : ℝ := e g/(m g:ℝ)
    have hP := mass_prob m p hp
    have hQ := mass_prob m q hq
    have hf (g : G) : 0≤f g := Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
    have hF (g : G) : f g≤F g := by
      apply Real.le_sqrt_of_sq_le
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin (m g) => Real.sqrt (p ⟨g,i⟩))
        (fun i : Fin (m g) => Real.sqrt (q ⟨g,i⟩))
      simp_rw [Real.sq_sqrt (hp.1 _),Real.sq_sqrt (hq.1 _),
        ← Real.sqrt_mul (hp.1 _)] at h
      exact h
    have ha (g : G) : a g≤1 := (div_le_one (hmR g)).2 (he1 g)
    have hD (g : G) :
        a g*(f g)^2≤e g*∑ i : Fin (m g),p ⟨g,i⟩*q ⟨g,i⟩ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin (m g) => Real.sqrt (p ⟨g,i⟩*q ⟨g,i⟩)) (fun _ => (1:ℝ))
      simp only [mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_one,Real.sq_sqrt (mul_nonneg (hp.1 _) (hq.1 _))] at h
      have h' : (f g)^2/(m g:ℝ)≤∑ i : Fin (m g),p ⟨g,i⟩*q ⟨g,i⟩ :=
        (div_le_iff₀ (hmR g)).2 h
      have h'' := mul_le_mul_of_nonneg_left h' (he0 g)
      dsimp only [a]
      calc
        _ = e g*((f g)^2/(m g:ℝ)) := by ring
        _ ≤ _ := h''
    have hmono := corrected_fidelity_mono a f F ha hf hF
    have hsum := Finset.sum_le_sum (fun g (_ : g∈Finset.univ) => hD g)
    have hc := H P Q hP hQ
    change (∑ g,F g)^2≤t+bilinear (compressed m C e) P Q at hc
    rw [compressed_bilinear] at hc
    have he : (∑ g,a g*(F g)^2)=∑ g,(e g/(m g:ℝ))*P g*Q g := by
      dsimp [a,F]
      apply Finset.sum_congr rfl
      intro g _
      rw [Real.sq_sqrt (mul_nonneg (hP.1 g) (hQ.1 g))] <;> ring
    rw [← he] at hc
    change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear (kernel m C e) p q
    rw [Fintype.sum_sigma,kernel_bilinear]
    change (∑ g,f g)^2≤t+(bilinear C P Q+
      ∑ g,e g*∑ i : Fin (m g),p ⟨g,i⟩*q ⟨g,i⟩)
    linarith


/-- Redistribute a symmetric within-twin cross route to the own route.
The coefficient gain is k/r ≥ 1 for the actual multiplicity and
Schmidt denominators.  For all positive class sizes, redirecting does
not destroy any feasible full row probability cone. -/
theorem twin_redirect_preserves (m : G → ℕ) (hm : ∀ g,0<m g)
    (C : G → G → ℝ) (d κ : G → ℝ)
    (hc : ∀ g,0≤C g g) (hd : ∀ g,0≤d g)
    (hκ : ∀ g,1≤κ g)
    (hbudget : ∀ g,d g+((m g:ℝ)-1)*C g g*κ g≤(m g:ℝ))
    (t : ℝ)
    (H : ∀ p q : Packet m → ℝ,prob p → prob q →
      rowProbability t (kernel m C (fun g => d g-C g g)) p q) :
    ∀ p q : Packet m → ℝ,prob p → prob q →
      rowProbability t
        (kernel m (fun g h => if g=h then 0 else C g h)
          (fun g => d g+((m g:ℝ)-1)*C g g*κ g)) p q := by
  classical
  let e : G → ℝ := fun g => d g-C g g
  let E : G → ℝ := fun g => d g+((m g:ℝ)-1)*C g g*κ g
  let D : G → G → ℝ := fun g h => if g=h then 0 else C g h
  have hmR (g : G) : 0<(m g:ℝ) := by exact_mod_cast hm g
  have hm1 (g : G) : 1≤(m g:ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (hm g))
  have hE (g : G) : d g≤E g := by
    dsimp [E]
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hm1 g)) (hc g)) (zero_le_one.trans (hκ g))
    linarith
  have hE0 (g : G) : 0≤E g := (hd g).trans (hE g)
  apply (twin_row_compression m hm D E hE0 hbudget t).2
  have h := uniform_lift_necessary m hm C e t H
  intro P Q hP hQ
  have hle (g j : G) : compressed m C e g j≤compressed m D E g j := by
    unfold compressed
    by_cases hgj : g=j
    · subst j
      simp only [if_true,D,zero_add]
      apply (le_div_iff₀ (hmR g)).2
      have hh : (C g g+e g/(m g:ℝ))*(m g:ℝ)=
          C g g*(m g:ℝ)+e g := by
        field_simp [(hmR g).ne'] <;> ring
      rw [hh]
      dsimp [e,E]
      have h := mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (hm1 g)) (hc g))
        (sub_nonneg.mpr (hκ g))
      nlinarith only [h]
    · simp [D,hgj]
  have hs := h P Q hP hQ
  unfold rowProbability at *
  exact hs.trans (add_le_add (le_refl t)
    (Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle g j) (hP.1 j)) (hQ.1 g)))

#print axioms twin_row_compression
#print axioms twin_redirect_preserves
end
end TwinIncidenceCompression
