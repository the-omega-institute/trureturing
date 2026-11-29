/- GID: D5/S3/Zeros/FiniteBessel/NativePolarizedTrace
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/NativePolarizedTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native Bessel trace as a polarized finite chain-character sum. -/
import D5.S3.Zeros.FiniteBessel.ActualTransport
import D5.S3.Zeros.FiniteBessel.BesselTrace
import D5.S3.Zeros.GRH.Lib.General.Groups.CentralProjections
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Logic.Equiv.Prod

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open Classical Matrix Finset NumberField Fint

namespace FiniteBesselTensor

variable {I : Type} [Fintype I] {G : I → Type}
  [∀ i, Group (G i)] [∀ i, Fintype (G i)]

private theorem split_sum (μ : ∀ i, G i → ℂ) (f : (∀ i, G i) → ℂ) (i : I) :
    (∑ z : ∀ j, G j, (∏ j, μ j (z j)) * f z) =
    ∑ z : ∀ j : {j // j ≠ i}, G j.val,
      (∏ j : {j // j ≠ i}, μ j.val (z j)) *
        ∑ g : G i, μ i g * f ((Equiv.piSplitAt i G).symm (g, z)) := by
  let e := Equiv.piSplitAt i G
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have hmain : e.symm (g, z) i = g := by simp [e, Equiv.piSplitAt]
  have hrest (j : {j // j ≠ i}) : e.symm (g, z) j.val = z j := by
    simp [e, Equiv.piSplitAt, j.property]
  have hp : (∏ j, μ j (e.symm (g, z) j)) =
      μ i g * ∏ j : {j // j ≠ i}, μ j.val (z j) := by
    rw [Fintype.prod_eq_mul_prod_compl i, hmain]
    congr 1
    rw [Finset.prod_subtype (p := fun j ↦ j ≠ i) {i}ᶜ (by simp)]
    simp only [hrest]
  rw [hp]
  ring

private theorem split_class (f : (∀ i, G i) → ℂ)
    (hf : ∀ g z, f (g * z * g⁻¹) = f z) (i : I)
    (z : ∀ j : {j // j ≠ i}, G j.val) :
    ∀ g t : G i,
      f ((Equiv.piSplitAt i G).symm (g * t * g⁻¹, z)) =
        f ((Equiv.piSplitAt i G).symm (t, z)) := by
  intro g t
  have he : (Equiv.piSplitAt i G).symm (g * t * g⁻¹, z) =
      Pi.mulSingle i g * (Equiv.piSplitAt i G).symm (t, z) * (Pi.mulSingle i g)⁻¹ := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [Equiv.piSplitAt, Pi.mulSingle]
    · simp [Equiv.piSplitAt, Pi.mulSingle, hji]
  rw [he, hf]

private theorem replace_one (μ ν : ∀ i, G i → ℂ) (i : I)
    (hsame : ∀ j, j ≠ i → μ j = ν j)
    (hlocal : ∀ (φ : G i → ℂ), (∀ g t, φ (g * t * g⁻¹) = φ t) →
      (∑ g, μ i g * φ g) = ∑ g, ν i g * φ g)
    (f : (∀ i, G i) → ℂ) (hf : ∀ g z, f (g * z * g⁻¹) = f z) :
    (∑ z, (∏ j, μ j (z j)) * f z) = ∑ z, (∏ j, ν j (z j)) * f z := by
  rw [split_sum μ f i, split_sum ν f i]
  apply Finset.sum_congr rfl
  intro z _
  have hp : (∏ j : {j // j ≠ i}, μ j.val (z j)) =
      ∏ j : {j // j ≠ i}, ν j.val (z j) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [hsame j.val j.property]
  rw [hp, hlocal (fun g ↦ f ((Equiv.piSplitAt i G).symm (g, z)))
    (split_class f hf i z)]

/-- A finite tensorization of local class-sum identities. The function is central
on the full dependent product, while each local measure may be noncentral. -/
theorem pi_class_sum (μ ν : ∀ i, G i → ℂ)
    (hlocal : ∀ i (φ : G i → ℂ), (∀ g t, φ (g * t * g⁻¹) = φ t) →
      (∑ g, μ i g * φ g) = ∑ g, ν i g * φ g)
    (f : (∀ i, G i) → ℂ) (hf : ∀ g z, f (g * z * g⁻¹) = f z) :
    (∑ z, (∏ j, μ j (z j)) * f z) = ∑ z, (∏ j, ν j (z j)) * f z := by
  let mixed (T : Finset I) : ∀ i, G i → ℂ := fun i ↦ if i ∈ T then ν i else μ i
  have hT (T : Finset I) :
      (∑ z, (∏ j, μ j (z j)) * f z) = ∑ z, (∏ j, mixed T j (z j)) * f z := by
    induction T using Finset.induction_on with
    | empty => simp [mixed]
    | @insert i T hi ih =>
      refine ih.trans (replace_one (mixed T) (mixed (insert i T)) i ?_ ?_ f hf)
      · intro j hji
        simp [mixed, hji]
      · intro φ hφ
        simpa [mixed, hi] using hlocal i φ hφ
  simpa [mixed] using hT univ

theorem sum_subgroup_weight {H : Type} [Group H] [Fintype H]
    (U : Subgroup H) (χ φ : H → ℂ) :
    (∑ g : H, (if g ∈ U then χ g else 0) * φ g) = ∑ u : U, χ u.val * φ u.val := by
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem pi_supported_sum (H : ∀ i, Subgroup (G i)) (χ : ∀ i, G i → ℂ)
    (f : (∀ i, G i) → ℂ) :
    (∑ z, (∏ j, if z j ∈ H j then χ j (z j) else 0) * f z) =
      ∑ z : Subgroup.pi Set.univ H, (∏ j, χ j (z.val j)) * f z.val := by
  have hw (z : ∀ i, G i) :
      (∏ j, if z j ∈ H j then χ j (z j) else 0) =
      if z ∈ Subgroup.pi Set.univ H then ∏ j, χ j (z j) else 0 := by
    by_cases hz : z ∈ Subgroup.pi Set.univ H
    · rw [if_pos hz]
      have hcoords : ∀ j, z j ∈ H j := by
        simpa only [Subgroup.mem_pi, Set.mem_univ, forall_true_left] using hz
      apply Finset.prod_congr rfl
      intro j _
      exact if_pos (hcoords j)
    · rw [if_neg hz]
      obtain ⟨j, hj⟩ : ∃ j, z j ∉ H j := by
        simpa only [Subgroup.mem_pi, Set.mem_univ, forall_true_left, not_forall] using hz
      exact Finset.prod_eq_zero (mem_univ j) (if_neg hj)
  simp_rw [hw]
  exact sum_subgroup_weight (Subgroup.pi Set.univ H) (fun z ↦ ∏ j, χ j (z j)) f

end FiniteBesselTensor

namespace FiniteBesselActual

variable (s : Shape) {F : Type} [Field F]

def endpointSource : Subgroup (GL s.BesselIndex F) :=
  (FiniteBesselSlide.U (F := F) (K := s.κ) (ell := 2 * s.ϱ) (2 * s.ϱ)).comap
    (relabelGL s).toMonoidHom

def endpointSourceEquiv : endpointSource (F := F) s ≃*
    FiniteBesselSlide.U (F := F) (K := s.κ) (ell := 2 * s.ϱ) (2 * s.ϱ) where
  toFun A := ⟨relabelGL s A.val, A.property⟩
  invFun A := ⟨(relabelGL s).symm A.val, by
    change relabelGL s ((relabelGL s).symm A.val) ∈ _
    simpa only [MulEquiv.apply_symm_apply] using A.property⟩
  left_inv A := by apply Subtype.ext; exact (relabelGL s).symm_apply_apply A.val
  right_inv A := by apply Subtype.ext; exact (relabelGL s).apply_symm_apply A.val
  map_mul' A B := by apply Subtype.ext; exact (relabelGL s).map_mul A.val B.val

theorem source_hook_weight_to_endpoint [Fintype F] {m : ℕ} (hρ : s.ϱ = m + 1)
    (N : F) (hN : N ≠ 0) (θ : AddChar F ℂ) (hθ : θ ≠ 1)
    (φ : GL s.BesselIndex F → ℂ) (hφ : ∀ g z, φ (g * z * g⁻¹) = φ z) :
    (∑ A : GL s.BesselIndex F,
      (if A ∈ unitriangular FI.level F then θ (sourceHook s hρ N A) else 0) * φ A) =
    ∑ A : GL s.BesselIndex F,
      (if A ∈ endpointSource s then
        θ (FiniteBesselSlide.chain (chainWeight s N) (relabelGL s A)) else 0) * φ A := by
  rw [FiniteBesselTensor.sum_subgroup_weight, FiniteBesselTensor.sum_subgroup_weight]
  rw [source_hook_to_endpoint s hρ N hN θ hθ φ hφ]
  rw [← (endpointSourceEquiv (F := F) s).toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  change θ (FiniteBesselSlide.chain (chainWeight s N) (relabelGL s A.val)) *
    φ ((relabelGL s).symm (relabelGL s A.val)) = _
  rw [MulEquiv.symm_apply_apply]

variable {I : Type} [Fintype I] (Fields : I → Type)
  [∀ w, Field (Fields w)]

def endpointPiEquiv :
    Subgroup.pi Set.univ (fun w ↦ endpointSource (F := Fields w) s) ≃
    Subgroup.pi Set.univ (fun w ↦ FiniteBesselSlide.U
      (F := Fields w) (K := s.κ) (ell := 2 * s.ϱ) (2 * s.ϱ)) where
  toFun A := ⟨fun w ↦ relabelGL s (A.val w), by
    simpa only [Subgroup.mem_pi, Set.mem_univ, forall_true_left,
      endpointSource, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom] using A.property⟩
  invFun A := ⟨fun w ↦ (relabelGL s).symm (A.val w), by
    simpa only [Subgroup.mem_pi, Set.mem_univ, forall_true_left,
      endpointSource, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] using A.property⟩
  left_inv A := by apply Subtype.ext; funext w; exact (relabelGL s).symm_apply_apply (A.val w)
  right_inv A := by apply Subtype.ext; funext w; exact (relabelGL s).apply_symm_apply (A.val w)

end FiniteBesselActual

namespace Filling

variable {E : Type} [Field E] [CMType E] {s : Shape} (S : Filling E s)

private theorem marked_residue_ne_zero (i : Fin 2) (w : S.chosenPlaces i) :
    (S.N : ResField w.val) ≠ 0 := by
  letI : Fact (S.levelPrime i).Prime := ⟨(S.levelPrime_prime i).1⟩
  letI : CharP (ResField w.val) (S.levelPrime i) := charP_of_card_eq_prime
    (by simpa only [Fintype.card_eq_nat_card] using S.card_resField_eq_levelPrime i w)
  intro hzero
  have hd : S.levelPrime i ∣ S.N :=
    (CharP.cast_eq_zero_iff (ResField w.val) (S.levelPrime i) S.N).mp hzero
  have he : S.N = S.levelPrime i :=
    (S.N_prime.dvd_iff_eq (S.levelPrime_prime i).1.ne_one).mp hd
  exact (S.levelPrime_prime i).2 he.symm

variable [StablyUnram E] [S.IsAdmissible]

/-- Polarization on the actual residue product, with the original native theta
family, amplitude indices, column dimension and covolume all retained. -/
theorem exists_native_polarized_trace_formula :
    ∃ θ : ∀ p : (Σ i, S.chosenPlaces i), AddChar (ResField p.2.val) ℂ,
      (∀ p, θ p ≠ 1) ∧
      ∀ (i : Fin 2)
        (x : ℂ[∀ w : S.chosenPlaces i, GL s.BesselIndex (ResField w.val)]),
        IsClassFunction x.coeff →
      (∑ a, x.coeff a * ∑ y : S.Classes × S.BesselCoord,
        S.amplitudeSum (S.ratMiddle E).besselS y.1 (Pi.mulSingle i a)⁻¹ y.1
          (y.2, y.2) / S.unipCovolume) =
        (S.columnDim : ℂ) *
          ∑ u : Subgroup.pi Set.univ (fun w : S.chosenPlaces i ↦
              FiniteBesselSlide.U (F := ResField w.val) (K := s.κ)
                (ell := 2 * s.ϱ) (2 * s.ϱ)),
            x.coeff (fun w ↦ (FiniteBesselActual.relabelGL s).symm (u.val w)) *
              ∏ w : S.chosenPlaces i, θ ⟨i, w⟩
                (FiniteBesselSlide.chain (FiniteBesselActual.chainWeight s
                  (S.N : ResField w.val)) (u.val w)) := by
  let m := s.ϱ - 1
  have hρ : s.ϱ = m + 1 := by have h := S.ϱ_le; dsimp [m]; omega
  obtain ⟨θ, hθ, htrace⟩ := S.exists_native_bessel_hook_trace_formula
  refine ⟨θ, hθ, ?_⟩
  intro i x hx
  let G : S.chosenPlaces i → Type := fun w ↦ GL s.BesselIndex (ResField w.val)
  let H : ∀ w : S.chosenPlaces i, Subgroup (G w) := fun w ↦
    unitriangular FI.level (ResField w.val)
  let K : ∀ w : S.chosenPlaces i, Subgroup (G w) := fun w ↦
    FiniteBesselActual.endpointSource s
  let χ : ∀ w : S.chosenPlaces i, G w → ℂ := fun w A ↦
    θ ⟨i, w⟩ (FiniteBesselActual.sourceHook s hρ (S.N : ResField w.val) A)
  let ψ : ∀ w : S.chosenPlaces i, G w → ℂ := fun w A ↦
    θ ⟨i, w⟩ (FiniteBesselSlide.chain
      (FiniteBesselActual.chainWeight s (S.N : ResField w.val))
      (FiniteBesselActual.relabelGL s A))
  let μ : ∀ w : S.chosenPlaces i, G w → ℂ := fun w A ↦ if A ∈ H w then χ w A else 0
  let ν : ∀ w : S.chosenPlaces i, G w → ℂ := fun w A ↦ if A ∈ K w then ψ w A else 0
  have hlocal (w : S.chosenPlaces i) (φ : G w → ℂ)
      (hφ : ∀ g z, φ (g * z * g⁻¹) = φ z) :
      (∑ A, μ w A * φ A) = ∑ A, ν w A * φ A := by
    exact FiniteBesselActual.source_hook_weight_to_endpoint s hρ
      (S.N : ResField w.val) (S.marked_residue_ne_zero i w)
      (θ ⟨i, w⟩) (hθ ⟨i, w⟩) φ hφ
  have htensor := FiniteBesselTensor.pi_class_sum μ ν hlocal x.coeff
    (fun g z ↦ hx z g)
  have hsource := FiniteBesselTensor.pi_supported_sum H χ x.coeff
  have hend := FiniteBesselTensor.pi_supported_sum K ψ x.coeff
  have hsums :
      (∑ u : Subgroup.pi Set.univ H, (∏ w, χ w (u.val w)) * x.coeff u.val) =
        ∑ u : Subgroup.pi Set.univ K, (∏ w, ψ w (u.val w)) * x.coeff u.val :=
    hsource.symm.trans (htensor.trans hend)
  rw [htrace i x.coeff]
  congr 1
  calc
    _ = ∑ u : Subgroup.pi Set.univ H, (∏ w, χ w (u.val w)) * x.coeff u.val := by
      apply Finset.sum_congr rfl
      intro u _
      change x.coeff u.val * (∏ w, χ w (u.val w)) =
        (∏ w, χ w (u.val w)) * x.coeff u.val
      ring
    _ = _ := hsums
    _ = _ := by
      rw [← (FiniteBesselActual.endpointPiEquiv s
        (fun w : S.chosenPlaces i ↦ ResField w.val)).sum_comp]
      apply Finset.sum_congr rfl
      intro u _
      change (∏ w, ψ w (u.val w)) * x.coeff u.val =
        x.coeff (fun w ↦ (FiniteBesselActual.relabelGL s).symm
          (FiniteBesselActual.relabelGL s (u.val w))) *
          ∏ w, θ ⟨i, w⟩ (FiniteBesselSlide.chain
            (FiniteBesselActual.chainWeight s (S.N : ResField w.val))
            (FiniteBesselActual.relabelGL s (u.val w)))
      simp only [MulEquiv.symm_apply_apply]
      change (∏ w, ψ w (u.val w)) * x.coeff u.val =
        x.coeff u.val * (∏ w, ψ w (u.val w))
      ring

end Filling
