/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ConnectionKernels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic and diagonal symmetries of the connection-set kernel sum. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.KernelContraction
import D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42

/-! Cyclic and diagonal symmetries of the connection-set kernel sum. -/

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42 (connection)

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels

variable {G X K : Type*} [Group G] [MulAction G X] [Field K]

def DiagonalInvariant (G : Type*) [Group G] [MulAction G X] (f : TripleKernel K X) : Prop :=
  ∀ u : G, ∀ a b c, f (u • a) (u • b) (u • c) = f a b c

/-- The orbit input for cyclic kernels. For the repeated class the repeated
positions are fixed, and signed orbit comparisons quantify only over distinct triples. -/
structure TripleClassTransitive (G : Type*) [Group G] [MulAction G X]
    (T : TripleKernel K X) : Prop where
  diagonal : ∀ a b : X, ∃ u : G, u • a = b
  repeated : ∀ a b a' b' : X, a ≠ b → a' ≠ b' → ∃ u : G, u • a = a' ∧ u • b = b'
  signed : ∀ a b c a' b' c' : X, DistinctTriple a b c → DistinctTriple a' b' c' →
    T a b c = T a' b' c' → ∃ u : G, u • a = a' ∧ u • b = b' ∧ u • c = c'

theorem kernelClassValues_of_diagonalInvariant {T f : TripleKernel K X}
    (horbit : TripleClassTransitive G T) (hf : DiagonalInvariant G f) : KernelClassValues T f := by
  classical
  have select (P : X → Prop) (g : X → K)
      (hg : ∀ x y, P x → P y → g x = g y) : ∃ v, ∀ x, P x → g x = v := by
    by_cases h : ∃ x, P x
    · obtain ⟨x, hx⟩ := h
      exact ⟨g x, fun y hy => hg y x hy hx⟩
    · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩
  obtain ⟨d, hd⟩ := select (fun _ => True) (fun a => f a a a) (by
    intro a b _ _
    obtain ⟨u, hu⟩ := horbit.diagonal a b
    simpa only [hu] using (hf u a a a).symm)
  have selectPairs :
      ∃ r, ∀ a b, a ≠ b → f a a b = r := by
    by_cases h : ∃ a b : X, a ≠ b
    · obtain ⟨a, b, hab⟩ := h
      refine ⟨f a a b, fun a' b' h' => ?_⟩
      obtain ⟨u, hu, hv⟩ := horbit.repeated a b a' b' hab h'
      simpa only [hu, hv] using hf u a a b
    · exact ⟨0, fun a b hab => (h ⟨a, b, hab⟩).elim⟩
  have selectSign (s : K) : ∃ v, ∀ a b c, DistinctTriple a b c → T a b c = s → f a b c = v := by
    by_cases h : ∃ a b c : X, DistinctTriple a b c ∧ T a b c = s
    · obtain ⟨a, b, c, hdist, hsign⟩ := h
      refine ⟨f a b c, fun a' b' c' hdist' hsign' => ?_⟩
      obtain ⟨u, ha, hb, hc⟩ := horbit.signed a b c a' b' c' hdist hdist' (hsign.trans hsign'.symm)
      simpa only [ha, hb, hc] using hf u a b c
    · exact ⟨0, fun a b c hd hs => (h ⟨a, b, c, hd, hs⟩).elim⟩
  obtain ⟨r, hr⟩ := selectPairs
  obtain ⟨p, hp⟩ := selectSign 1
  obtain ⟨m, hm⟩ := selectSign (-1)
  exact ⟨d, r, p, m, fun a => hd a trivial, hr, hp, hm⟩

def pairShift (p : G × G) (f : TripleKernel K X) : TripleKernel K X :=
  fun a b c => f (p.1 • a) (p.2 • b) c

/-- The rotation of a pair of shifts induced by cycling a diagonally invariant tensor. -/
def rotatePair : Equiv.Perm (G × G) where
  toFun p := (p.2⁻¹, p.2⁻¹ * p.1)
  invFun p := (p.1⁻¹ * p.2, p.1⁻¹)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def conjugatePair (u : G) : Equiv.Perm (G × G) :=
  (MulAut.conj (u, u)).toEquiv

omit [Field K] in
theorem pairShift_cycle (p : G × G) {f : TripleKernel K X}
    (hfc : CyclicKernel f) (hfi : DiagonalInvariant G f) (a b c : X) :
    pairShift p f b c a = pairShift (rotatePair p) f a b c := by
  unfold pairShift
  rw [hfc a (p.1 • b) (p.2 • c)]
  simpa [rotatePair, mul_smul] using (hfi p.2⁻¹ a (p.1 • b) (p.2 • c)).symm

omit [Field K] in
theorem pairShift_conj (u : G) (p : G × G) {f : TripleKernel K X}
    (hf : DiagonalInvariant G f) (a b c : X) :
    pairShift (conjugatePair u p) f (u • a) (u • b) (u • c) = pairShift p f a b c := by
  change f ((u * p.1 * u⁻¹) • (u • a)) ((u * p.2 * u⁻¹) • (u • b)) (u • c) =
    f (p.1 • a) (p.2 • b) c
  simpa only [mul_smul, inv_smul_smul] using hf u (p.1 • a) (p.2 • b) c

/-- The action of the product group on a product of two copies of the carrier. -/
scoped instance coordinatewiseAction : MulAction (G × G) (X × X) where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul x := Prod.ext (one_smul G x.1) (one_smul G x.2)
  mul_smul g h x := Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2)

theorem coordinatewiseAction_apply (g : G × G) (x : X × X) :
    g • x = (g.1 • x.1, g.2 • x.2) := rfl

theorem actKernel_sourceRow (C : Finset (G × G)) (f : TripleKernel K X) (a b c : X) :
    actKernel (sourceRowActionSum K C) f a b c = ∑ p ∈ C, pairShift p f a b c := by
  unfold actKernel
  rw [sourceRowActionSum_apply]
  rfl

theorem actKernel_sourceRow_cycle (C : Finset (G × G)) {f : TripleKernel K X}
    (hfc : CyclicKernel f) (hfi : DiagonalInvariant G f)
    (hC : ∀ p, p ∈ C ↔ rotatePair p ∈ C) :
    CyclicKernel (actKernel (sourceRowActionSum K C) f) := by
  intro a b c
  simp only [actKernel_sourceRow]
  exact Finset.sum_equiv rotatePair hC fun p _ => pairShift_cycle p hfc hfi a b c

theorem actKernel_sourceRow_diagonalInvariant (C : Finset (G × G)) {f : TripleKernel K X}
    (hfi : DiagonalInvariant G f) (hC : ∀ u p, p ∈ C ↔ conjugatePair u p ∈ C) :
    DiagonalInvariant G (actKernel (sourceRowActionSum K C) f) := by
  intro u a b c
  simp only [actKernel_sourceRow]
  exact (Finset.sum_equiv (conjugatePair u) (hC u) fun p _ => (pairShift_conj u p hfi a b c).symm).symm

variable [Fintype X]

theorem triplePairing_cycle_right {h : TripleKernel K X} (hh : CyclicKernel h)
    (f : TripleKernel K X) :
    triplePairing h (fun a b c => f b c a) = triplePairing h f := by
  unfold triplePairing
  calc
    _ = ∑ c : X, ∑ a : X, ∑ b : X, h b c a * f b c a := by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      rw [hh a b c]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]

theorem triplePairing_pairShift_rotate {f h : TripleKernel K X} (p : G × G)
    (hfc : CyclicKernel f) (hfi : DiagonalInvariant G f) (hhc : CyclicKernel h) :
    triplePairing h (pairShift (rotatePair p) f) = triplePairing h (pairShift p f) := by
  have he : pairShift (rotatePair p) f = fun a b c => pairShift p f b c a := by
    funext a b c
    exact (pairShift_cycle p hfc hfi a b c).symm
  rw [he, triplePairing_cycle_right hhc]

theorem triplePairing_pairShift_conj {f h : TripleKernel K X} (u : G) (p : G × G)
    (hfi : DiagonalInvariant G f) (hhi : DiagonalInvariant G h) :
    triplePairing h (pairShift (conjugatePair u p) f) = triplePairing h (pairShift p f) := by
  unfold triplePairing
  rw [← Equiv.sum_comp (MulAction.toPerm u)]
  apply sum_congr rfl
  intro c _
  rw [← Equiv.sum_comp (MulAction.toPerm u)]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (MulAction.toPerm u)]
  apply sum_congr rfl
  intro b _
  change h (u • a) (u • b) (u • c) * pairShift (conjugatePair u p) f (u • a) (u • b) (u • c) = _
  rw [hhi u a b c, pairShift_conj u p hfi a b c]

theorem triplePairing_actKernel_sourceRow (C : Finset (G × G)) (f h : TripleKernel K X) :
    triplePairing h (actKernel (sourceRowActionSum K C) f) =
      ∑ p ∈ C, triplePairing h (pairShift p f) := by
  simp only [triplePairing, actKernel_sourceRow, mul_sum]
  simp_rw [sum_comm (s := (univ : Finset X)) (t := C)]

theorem equalityKernel_diagonalInvariant [DecidableEq X] : DiagonalInvariant G (equalityKernel K (X := X)) := by
  intro u a b c
  have h (x y : X) : eqIndicator K (u • x) (u • y) = eqIndicator K x y := by
    unfold eqIndicator
    exact if_congr ((MulAction.toPerm u).injective.eq_iff) rfl rfl
  simp only [equalityKernel, h]

section Connection

theorem rotatePair_first (x : G) : rotatePair (x, x⁻¹) = (x, x ^ 2) := by
  simp [rotatePair, pow_two]

theorem rotatePair_second (x : G) : rotatePair (x, x ^ 2) = ((x ^ 2)⁻¹, x⁻¹) := by
  simp [rotatePair, pow_two, mul_assoc]

theorem rotatePair_third (x : G) : rotatePair ((x ^ 2)⁻¹, x⁻¹) = (x, x⁻¹) := by
  simp [rotatePair, pow_two]

theorem connection_rotate (h : G) (p : G × G) :
    p ∈ connection h ↔ rotatePair p ∈ connection h := by
  have move (p : G × G) (hp : p ∈ connection h) : rotatePair p ∈ connection h := by
    obtain ⟨x, hx, rfl | rfl | rfl⟩ := hp
    · exact ⟨x, hx, Or.inr (Or.inl (rotatePair_first x))⟩
    · exact ⟨x, hx, Or.inr (Or.inr (rotatePair_second x))⟩
    · exact ⟨x, hx, Or.inl (rotatePair_third x)⟩
  refine ⟨move p, fun hp => ?_⟩
  have hrot : rotatePair (rotatePair (rotatePair p)) = p := by
    ext <;> simp [rotatePair, mul_assoc]
  exact hrot ▸ move _ (move _ hp)

theorem connection_conj (h u : G) (p : G × G) :
    p ∈ connection h ↔ conjugatePair u p ∈ connection h := by
  have move (u : G) (p : G × G) (hp : p ∈ connection h) :
      conjugatePair u p ∈ connection h := by
    obtain ⟨x, hx, rfl | rfl | rfl⟩ := hp
    all_goals
      have hc : IsConj h (MulAut.conj u x) := hx.trans (isConj_iff.mpr ⟨u, rfl⟩)
      refine ⟨_, hc, ?_⟩
    · exact Or.inl (Prod.ext rfl (map_inv (MulAut.conj u) x))
    · exact Or.inr (Or.inl (Prod.ext rfl (map_pow (MulAut.conj u) x 2)))
    · exact Or.inr (Or.inr (Prod.ext (by
        change MulAut.conj u ((x ^ 2)⁻¹) = ((MulAut.conj u x) ^ 2)⁻¹
        rw [map_inv, map_pow]) (map_inv (MulAut.conj u) x)))
  refine ⟨move u p, fun hp => ?_⟩
  have he : conjugatePair u⁻¹ (conjugatePair u p) = p := by
    have e : ∀ x : G, u⁻¹ * (u * x * u⁻¹) * (u⁻¹)⁻¹ = x := fun x => by group
    exact Prod.ext (e p.1) (e p.2)
  exact he ▸ move u⁻¹ _ hp

theorem triplePairing_actKernel_connection (C : Finset (G × G)) (h₀ : G)
    (hC : ∀ p, p ∈ C ↔ p ∈ connection h₀)
    {f h : TripleKernel K X} (hfc : CyclicKernel f) (hfi : DiagonalInvariant G f)
    (hhc : CyclicKernel h) (hhi : DiagonalInvariant G h) :
    triplePairing h (actKernel (sourceRowActionSum K C) f) =
      (C.card : K) * triplePairing h (pairShift (h₀, h₀⁻¹) f) := by
  rw [triplePairing_actKernel_sourceRow]
  calc
    _ = ∑ p ∈ C, triplePairing h (pairShift (h₀, h₀⁻¹) f) := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨x, hx, rfl | rfl | rfl⟩ := (hC p).mp hp
      all_goals
        obtain ⟨u, rfl⟩ := isConj_iff.mp hx
        have hc : conjugatePair u (h₀, h₀⁻¹) = (u * h₀ * u⁻¹, (u * h₀ * u⁻¹)⁻¹) :=
          Prod.ext rfl (map_inv (MulAut.conj u) h₀)
        try rw [← rotatePair_second, ← rotatePair_first]
        try rw [← rotatePair_first]
        repeat rw [triplePairing_pairShift_rotate _ hfc hfi hhc]
        rw [← hc, triplePairing_pairShift_conj u _ hfi hhi]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Connection
end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Kernels
