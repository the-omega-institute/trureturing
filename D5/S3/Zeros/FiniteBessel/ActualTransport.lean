/- GID: D5/S3/Zeros/FiniteBessel/ActualTransport
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/ActualTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact transport of the native Bessel hook into the polarized chain. -/
import D5.S3.Zeros.FiniteBessel.ActualCarrier
import D5.S3.Zeros.FiniteBessel.BesselTrace
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.LinearAlgebra.Matrix.Reindex

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open Classical Matrix Finset

namespace FiniteBesselActual

variable (s : Shape) {F : Type} [Field F]

/-- Relabelling acts on the actual matrix group; it changes neither entries nor products. -/
def relabelGL : GL s.BesselIndex F ≃*
    GL (FiniteBesselSlide.Index s.κ (2 * s.ϱ)) F :=
  Units.mapEquiv (Matrix.reindexRingEquiv F (carrierEquiv s)).toMulEquiv

@[simp] theorem relabel_entry (A : GL s.BesselIndex F) (i j : s.BesselIndex) :
    relabelGL s A (carrierEquiv s i) (carrierEquiv s j) = A i j := by
  change A ((carrierEquiv s).symm (carrierEquiv s i))
    ((carrierEquiv s).symm (carrierEquiv s j)) = A i j
  simp

theorem initial_mem_iff (A : GL s.BesselIndex F) :
    relabelGL s A ∈ FiniteBesselSlide.U s.ϱ ↔ A ∈ unitriangular FI.level F := by
  constructor
  · intro h i j hij
    have hh := h (carrierEquiv s i) (carrierEquiv s j)
      (by simpa only [initial_level] using hij)
    simpa only [relabel_entry, Matrix.one_apply,
      (carrierEquiv s).injective.eq_iff] using hh
  · intro h i j hij
    obtain ⟨i, rfl⟩ := (carrierEquiv s).surjective i
    obtain ⟨j, rfl⟩ := (carrierEquiv s).surjective j
    have hh := h i j (by simpa only [initial_level] using hij)
    simpa only [relabel_entry, Matrix.one_apply,
      (carrierEquiv s).injective.eq_iff] using hh

/-- The source finite Bessel unipotent is exactly the initial slide group. -/
def initialUnipotentEquiv : unitriangular (n := s.BesselIndex) FI.level F ≃*
    FiniteBesselSlide.U (F := F) (K := s.κ) (ell := 2 * s.ϱ) s.ϱ where
  toFun A := ⟨relabelGL s A.val, (initial_mem_iff s A.val).mpr A.property⟩
  invFun A := ⟨(relabelGL s).symm A.val, (initial_mem_iff s _).mp
    (by simpa only [MulEquiv.apply_symm_apply] using A.property)⟩
  left_inv A := by apply Subtype.ext; exact (relabelGL s).symm_apply_apply A.val
  right_inv A := by apply Subtype.ext; exact (relabelGL s).apply_symm_apply A.val
  map_mul' A B := by apply Subtype.ext; exact (relabelGL s).map_mul A.val B.val

/-- Left frame edges retain their order; right-tail edges run in reverse order. -/
def edgeEquiv : (Fin s.ϱ ⊕ Fin s.ϱ) ≃ Fin (2 * s.ϱ) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

theorem edge_left_val (a : Fin s.ϱ) : (edgeEquiv s (.inl a)).val = a.val := rfl

theorem edge_right_val (a : Fin s.ϱ) :
    (edgeEquiv s (.inr a)).val = 2 * s.ϱ - 1 - a.val := by
  change s.ϱ + (s.ϱ - 1 - a.val) = 2 * s.ϱ - 1 - a.val
  have := a.isLt
  omega

private theorem left_edge_row (a : Fin s.ϱ) :
    carrierEquiv s (.inl a) = .inl (edgeEquiv s (.inl a)).castSucc := by
  apply congrArg Sum.inl
  apply Fin.ext
  exact (edge_left_val s a).symm

private theorem left_edge_col (a : Fin s.ϱ) :
    carrierEquiv s (s.besselFrame a.succ) = .inl (edgeEquiv s (.inl a)).succ := by
  by_cases ha : a.val + 1 < s.ϱ
  · let b : Fin s.ϱ := ⟨a.val + 1, ha⟩
    have hf : s.besselFrame a.succ = .inl b := by
      have he : a.succ = b.castSucc := Fin.ext rfl
      rw [he, besselFrame_castSucc]
    rw [hf, carrier_left]
    apply congrArg Sum.inl
    apply Fin.ext
    change a.val + 1 = (edgeEquiv s (.inl a)).val + 1
    rw [edge_left_val]
  · have hlast : a.succ = s.top := by apply Fin.ext; dsimp [Shape.top]; omega
    rw [hlast, besselFrame_last, carrier_z]
    apply congrArg Sum.inl
    apply Fin.ext
    change s.ϱ = (edgeEquiv s (.inl a)).val + 1
    rw [edge_left_val]
    omega

private theorem right_edge_col (a : Fin s.ϱ) :
    carrierEquiv s (eStar a) = .inl (edgeEquiv s (.inr a)).succ := by
  rw [carrier_right]
  apply congrArg Sum.inl
  apply Fin.ext
  change 2 * s.ϱ - a.val = (edgeEquiv s (.inr a)).val + 1
  rw [edge_right_val]
  have := a.isLt
  omega

private theorem right_edge_row (a : Fin s.ϱ) (ha : a.val + 1 < s.ϱ) :
    carrierEquiv s (eStar (⟨a.val + 1, ha⟩ : Fin s.ϱ)) =
      .inl (edgeEquiv s (.inr a)).castSucc := by
  rw [carrier_right]
  apply congrArg Sum.inl
  apply Fin.ext
  change 2 * s.ϱ - (a.val + 1) = (edgeEquiv s (.inr a)).val
  rw [edge_right_val]
  omega

private theorem right_edge_last_row (a : Fin s.ϱ) (ha : ¬a.val + 1 < s.ϱ) :
    carrierEquiv s s.z = .inl (edgeEquiv s (.inr a)).castSucc := by
  rw [carrier_z]
  apply congrArg Sum.inl
  apply Fin.ext
  change s.ϱ = (edgeEquiv s (.inr a)).val
  rw [edge_right_val]
  have := a.isLt
  omega

private def rightRoot (N : F) (A : GL s.BesselIndex F) (a : Fin s.ϱ) : F :=
  if h : a.val + 1 < s.ϱ then
    A (eStar (⟨a.val + 1, h⟩ : Fin s.ϱ)) (eStar a)
  else -N * A s.z (eStar a)

/-- A direct equality of the actual source entries with the weighted chain entries.
No representation or character supplier is assumed. -/
theorem chain_eq_two_tails (N : F) (A : GL s.BesselIndex F) :
    FiniteBesselSlide.chain (chainWeight s N) (relabelGL s A) =
      (∑ a : Fin s.ϱ, A (.inl a) (s.besselFrame a.succ)) +
        ∑ a : Fin s.ϱ, rightRoot s N A a := by
  unfold FiniteBesselSlide.chain
  rw [← (edgeEquiv s).sum_comp]
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    have hw : chainWeight s N (edgeEquiv s (.inl a)) = 1 := by
      unfold chainWeight
      rw [edge_left_val]
      exact if_neg (by have := a.isLt; omega)
    rw [hw, one_mul, ← left_edge_row, ← left_edge_col, relabel_entry]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a.val + 1 < s.ϱ
    · have hw : chainWeight s N (edgeEquiv s (.inr a)) = 1 := by
        unfold chainWeight
        rw [edge_right_val]
        exact if_neg (by omega)
      rw [hw, one_mul, ← right_edge_row s a ha, ← right_edge_col, relabel_entry]
      exact (dif_pos ha).symm
    · have hw : chainWeight s N (edgeEquiv s (.inr a)) = -N := by
        unfold chainWeight
        rw [edge_right_val]
        exact if_pos (by have := a.isLt; omega)
      rw [hw, ← right_edge_last_row s a ha, ← right_edge_col, relabel_entry]
      exact (dif_neg ha).symm

/-- This is the exponent in the native trace theorem, with its exact Fin telescope. -/
def sourceHook {m : ℕ} (hρ : s.ϱ = m + 1) (N : F) (A : GL s.BesselIndex F) : F :=
  let q : Fin (m + 1) ≃ Fin s.ϱ := finCongr hρ.symm
  (∑ a : Fin m, A (.inl (q a.castSucc)) (.inl (q a.succ))) +
    (∑ a : Fin m, A (eStar (q a.succ)) (eStar (q a.castSucc))) +
    A (.inl (q (Fin.last m))) s.z -
    A (s.indexX₀ s.k₀) (eStar (q (Fin.last m))) -
    N * A s.z (eStar (q (Fin.last m)))

theorem sourceHook_eq_chain {m : ℕ} (hρ : s.ϱ = m + 1)
    (N : F) (A : GL s.BesselIndex F) :
    sourceHook s hρ N A =
      FiniteBesselSlide.chain (chainWeight s N) (relabelGL s A) -
        A (s.indexX₀ s.k₀) (eStar ((finCongr hρ.symm) (Fin.last m))) := by
  let q : Fin (m + 1) ≃ Fin s.ϱ := finCongr hρ.symm
  have hf (a : Fin m) : s.besselFrame (q a.castSucc).succ = .inl (q a.succ) := by
    have he : (q a.castSucc).succ = (q a.succ).castSucc := Fin.ext rfl
    rw [he, besselFrame_castSucc]
  have hg : s.besselFrame (q (Fin.last m)).succ = s.z := by
    have he : (q (Fin.last m)).succ = s.top := by
      apply Fin.ext
      simp [q, Shape.top, hρ]
    rw [he, besselFrame_last]
  have hleft : (∑ a : Fin s.ϱ, A (.inl a) (s.besselFrame a.succ)) =
      (∑ a : Fin m, A (.inl (q a.castSucc)) (.inl (q a.succ))) +
        A (.inl (q (Fin.last m))) s.z := by
    rw [← q.sum_comp (fun a ↦ A (.inl a) (s.besselFrame a.succ)),
      Fin.sum_univ_castSucc]
    simp only [hf, hg]
  have hcast (a : Fin m) : rightRoot s N A (q a.castSucc) =
      A (eStar (q a.succ)) (eStar (q a.castSucc)) := by
    have ha : (q a.castSucc).val + 1 < s.ϱ := by
      change a.val + 1 < s.ϱ
      have := a.isLt
      omega
    unfold rightRoot
    rw [dif_pos ha]
    have he : (⟨(q a.castSucc).val + 1, ha⟩ : Fin s.ϱ) = q a.succ := Fin.ext rfl
    rw [he]
  have hlast : rightRoot s N A (q (Fin.last m)) =
      -N * A s.z (eStar (q (Fin.last m))) := by
    have hn : ¬(q (Fin.last m)).val + 1 < s.ϱ := by simp [q, hρ]
    exact dif_neg hn
  have hright : (∑ a : Fin s.ϱ, rightRoot s N A a) =
      (∑ a : Fin m, A (eStar (q a.succ)) (eStar (q a.castSucc))) -
        N * A s.z (eStar (q (Fin.last m))) := by
    rw [← q.sum_comp (rightRoot s N A), Fin.sum_univ_castSucc, hlast]
    simp only [hcast]
    ring
  rw [chain_eq_two_tails, hleft, hright]
  dsimp only [sourceHook, q]
  ring

/-- The same additive character is carried through the explicit source exponent equality. -/
theorem sourceHook_character {m : ℕ} (hρ : s.ϱ = m + 1)
    (N : F) (θ : AddChar F ℂ) (A : GL s.BesselIndex F) :
    θ (sourceHook s hρ N A) =
      θ (-A (s.indexX₀ s.k₀) (eStar ((finCongr hρ.symm) (Fin.last m)))) *
        θ (FiniteBesselSlide.chain (chainWeight s N) (relabelGL s A)) := by
  rw [sourceHook_eq_chain, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm]

/-- Exact transport of the original unipotent sum, before any hook exchange. -/
theorem source_sum_transport [Fintype F] {m : ℕ} (hρ : s.ϱ = m + 1)
    (N : F) (θ : AddChar F ℂ) (f : GL s.BesselIndex F → ℂ) :
    (∑ A : unitriangular (n := s.BesselIndex) FI.level F,
      θ (sourceHook s hρ N A.val) * f A.val) =
    ∑ B : FiniteBesselSlide.U (F := F) (K := s.κ) (ell := 2 * s.ϱ) s.ϱ,
      θ (-((relabelGL s).symm B.val) (s.indexX₀ s.k₀)
        (eStar ((finCongr hρ.symm) (Fin.last m)))) *
      θ (FiniteBesselSlide.chain (chainWeight s N) B.val) *
      f ((relabelGL s).symm B.val) := by
  rw [← (initialUnipotentEquiv s).toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  change θ (sourceHook s hρ N A.val) * f A.val =
    θ (-((relabelGL s).symm (relabelGL s A.val)) (s.indexX₀ s.k₀)
      (eStar ((finCongr hρ.symm) (Fin.last m)))) *
    θ (FiniteBesselSlide.chain (chainWeight s N) (relabelGL s A.val)) *
    f ((relabelGL s).symm (relabelGL s A.val))
  rw [MulEquiv.symm_apply_apply, sourceHook_character]

def markedSuccessor {m : ℕ} (hρ : s.ϱ = m + 1) : Fin (2 * s.ϱ + 1) :=
  ⟨s.ϱ + 1, by omega⟩

theorem marked_entry {m : ℕ} (hρ : s.ϱ = m + 1) (A : GL s.BesselIndex F) :
    relabelGL s A (.inr s.k₀) (.inl (markedSuccessor s hρ)) =
      A (s.indexX₀ s.k₀) (eStar ((finCongr hρ.symm) (Fin.last m))) := by
  have hj : carrierEquiv s (eStar ((finCongr hρ.symm) (Fin.last m))) =
      .inl (markedSuccessor s hρ) := by
    rw [carrier_right]
    apply congrArg Sum.inl
    apply Fin.ext
    change 2 * s.ϱ - m = s.ϱ + 1
    omega
  rw [← hj, ← carrier_middle s s.k₀, relabel_entry]

theorem source_sum_transport_explicit [Fintype F] {m : ℕ} (hρ : s.ϱ = m + 1)
    (N : F) (θ : AddChar F ℂ) (f : GL s.BesselIndex F → ℂ) :
    (∑ A : unitriangular (n := s.BesselIndex) FI.level F,
      θ (sourceHook s hρ N A.val) * f A.val) =
    ∑ B : FiniteBesselSlide.U (F := F) (K := s.κ) (ell := 2 * s.ϱ) s.ϱ,
      θ (-B.val (.inr s.k₀) (.inl (markedSuccessor s hρ))) *
      θ (FiniteBesselSlide.chain (chainWeight s N) B.val) *
      f ((relabelGL s).symm B.val) := by
  rw [source_sum_transport]
  apply Finset.sum_congr rfl
  intro B _
  have he := marked_entry s hρ ((relabelGL s).symm B.val)
  rw [MulEquiv.apply_symm_apply] at he
  rw [← he]

/-- The same native additive character is retained from the exact source hook sum
through all rho slides. The only source scalar condition is N nonzero. -/
theorem source_hook_to_endpoint [Fintype F] {m : ℕ} (hρ : s.ϱ = m + 1)
    (N : F) (hN : N ≠ 0) (θ : AddChar F ℂ) (hθ : θ ≠ 1)
    (f : GL s.BesselIndex F → ℂ)
    (hf : ∀ g z, f (g * z * g⁻¹) = f z) :
    (∑ A : unitriangular (n := s.BesselIndex) FI.level F,
      θ (sourceHook s hρ N A.val) * f A.val) =
    ∑ B : FiniteBesselSlide.U (F := F) (K := s.κ) (ell := 2 * s.ϱ) (2 * s.ϱ),
      θ (FiniteBesselSlide.chain (chainWeight s N) B.val) *
      f ((relabelGL s).symm B.val) := by
  let f' : GL (FiniteBesselSlide.Index s.κ (2 * s.ϱ)) F → ℂ :=
    fun B ↦ f ((relabelGL s).symm B)
  have hf' : ∀ g z, f' (g * z * g⁻¹) = f' z := by
    intro g z
    simpa only [f', map_mul, map_inv] using
      hf ((relabelGL s).symm g) ((relabelGL s).symm z)
  let a : Fin (2 * s.ϱ) := ⟨s.ϱ, by omega⟩
  have hslide := FiniteBesselSlide.slide_sum a (chainWeight s N) θ hθ
    (chainWeight_ne_zero s hN a) (fun v ↦ θ (-v s.k₀)) (fun _ ↦ 1)
    (by simp) rfl f' hf'
  change (∑ B : FiniteBesselSlide.U (F := F) (K := s.κ) (ell := 2 * s.ϱ) s.ϱ,
      θ (-B.val (.inr s.k₀) (.inl (markedSuccessor s hρ))) *
      θ (FiniteBesselSlide.chain (chainWeight s N) B.val) * f' B.val) =
    (∑ B : FiniteBesselSlide.U (F := F) (K := s.κ) (ell := 2 * s.ϱ) (s.ϱ + 1),
      1 * θ (FiniteBesselSlide.chain (chainWeight s N) B.val) * f' B.val) at hslide
  simp only [one_mul] at hslide
  have hit := FiniteBesselSlide.iterate_sum (chainWeight s N) θ hθ
    (chainWeight_ne_zero s hN) f' hf' (s.ϱ + 1) m (by omega)
  have he : s.ϱ + 1 + m = 2 * s.ϱ := by omega
  rw [he] at hit
  exact (source_sum_transport_explicit s hρ N θ f).trans (hslide.trans hit)

end FiniteBesselActual
