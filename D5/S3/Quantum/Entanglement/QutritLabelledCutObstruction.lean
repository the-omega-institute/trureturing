/- GID: D5/S3/Quantum/Entanglement/QutritLabelledCutObstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/QutritLabelledCutObstruction
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/Entanglement/QutritLabelledCutObstruction.claim; result=D5/S3/Quantum/Entanglement/QutritLabelledCutObstruction.result; claim=D5/S3/Quantum/Entanglement/QutritLabelledCutObstruction.claim
   digest: The closed state-independent labelled-cut reduction question for four qutrits. -/

import D5.S3.Quantum.Entanglement.PrimeBipartiteReplicaContraction
import D5.S3.Quantum.Entanglement.PrimeBipartitePauli
import D5.S3.Quantum.Entanglement.PrimeReplicaCovariance
import D5.S3.Quantum.Entanglement.PrimeLineReplica
import D5.S3.Quantum.Entanglement.QutritLineReplicaRanks
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Quantum.Entanglement.QutritLabelledCutObstruction

open D5.S3.Quantum.Entanglement.PrimeBipartiteReplica
open Matrix
open scoped BigOperators Classical

/-- Four singleton-cut entropies minus the three paired-cut entropies. -/
def I3Prime (p n : ℕ) [NeZero p] [NeZero n] {V : Type*} [Fintype V]
    (party : V → Fin 4) (ψ : (V → ZMod p) → ℂ) : ℝ :=
  (∑ i : Fin 4, SPrime p n 2 (cutAllocation i.castSucc.castSucc.castSucc ∘ party) ψ) -
    ∑ i : Fin 3, SPrime p n 2 (cutAllocation ⟨4 + i.val, by omega⟩ ∘ party) ψ

/-- The four-party genuine-entropy prescription for an arbitrary real convention. -/
def GM4Prime (p n : ℕ) [NeZero p] [NeZero n] {V : Type*} [Fintype V]
    (a : ℝ) (party : V → Fin 4) (ψ : (V → ZMod p) → ℂ) : ℝ :=
  SPrime p n 4 party ψ -
    (1 / 3 : ℝ) * ∑ i : Fin 6, SPrime p n 3 (mergerAllocation i ∘ party) ψ +
    (1 / 3 : ℝ) * ∑ i : Fin 4,
      SPrime p n 2 (cutAllocation i.castSucc.castSucc.castSucc ∘ party) ψ -
    a * I3Prime p n party ψ

/-- The actual normalized four-qutrit cycle amplitude. -/
def cycleState (x : Fin 4 → ZMod 3) : ℂ :=
  (1 / 9 : ℂ) * ZMod.stdAddChar (x 0 * x 1 + x 0 * x 2 + x 1 * x 3 - x 2 * x 3)

/-- A qutrit Bell pair on AB with computational-basis product states on C and D. -/
def bellState (x : Fin 4 → ZMod 3) : ℂ :=
  if x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0 then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0

/-- The four-qutrit GHZ amplitude. -/
def ghzState (x : Fin 4 → ZMod 3) : ℂ :=
  if x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0

/-- Party permutations act on the actual amplitude in the computational basis. -/
def permuteState (σ : Equiv.Perm (Fin 4)) (ψ : (Fin 4 → ZMod 3) → ℂ)
    (x : Fin 4 → ZMod 3) : ℂ := ψ (x ∘ σ)

/-- A single convention and seven state-independent coefficients for every actual pure stabilizer. -/
def claim : Prop :=
  ∃ a : ℝ, ∃ coeff : Cut4 → ℝ, ∀ ψ : (Fin 4 → ZMod 3) → ℂ,
    IsPurePrimePauliStabilizer 3 ψ → (∑ x, ‖ψ x‖ ^ 2 = 1) →
      GM4Prime 3 3 a id ψ = ∑ cut : Cut4, coeff cut * SPrime 3 3 2 (cutAllocation cut) ψ

private lemma uniform_support_normalized {X : Type*} [Fintype X] (P : X → Prop)
    (hcard : Fintype.card {x // P x} = 3) :
    ∑ x : X, ‖(if P x then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 = 1 := by
  have h (x : X) :
      ‖(if P x then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 =
        if P x then (1 / 3 : ℝ) else 0 := by
    split_ifs <;>
      norm_num [Complex.norm_real, Real.norm_eq_abs, abs_inv, inv_pow, sq_abs, Real.sq_sqrt]
  simp_rw [h]
  have hc : (Finset.univ.filter P).card = 3 := by
    simpa only [Fintype.card_subtype] using hcard
  simp [Finset.sum_ite, hc]

/-- The computational-basis Bell witness has unit squared Hilbert norm. -/
theorem bellState_normalized : ∑ x, ‖bellState x‖ ^ 2 = 1 := by
  let e : ZMod 3 ≃ {x : Fin 4 → ZMod 3 // x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0} :=
    { toFun := fun a => ⟨![a, a, 0, 0], by simp⟩
      invFun := fun x => x.1 0
      left_inv := by intro a; rfl
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        fin_cases i <;> simp [x.2.1, x.2.2.1, x.2.2.2] }
  have hcard : Fintype.card {x : Fin 4 → ZMod 3 // x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0} = 3 :=
    (Fintype.card_congr e).symm.trans (ZMod.card 3)
  have hc : (Finset.univ.filter (fun x : Fin 4 → ZMod 3 => x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0)).card = 3 := by
    simpa only [Fintype.card_subtype] using hcard
  have hv (x : Fin 4 → ZMod 3) : ‖bellState x‖ ^ 2 =
      if x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0 then (1 / 3 : ℝ) else 0 := by
    by_cases hx : x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0 <;>
      norm_num [bellState, hx, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        inv_pow, sq_abs, Real.sq_sqrt]
  simp_rw [hv]
  simp [Finset.sum_ite, hc]

/-- The computational-basis GHZ witness has unit squared Hilbert norm. -/
theorem ghzState_normalized : ∑ x, ‖ghzState x‖ ^ 2 = 1 := by
  let e : ZMod 3 ≃ {x : Fin 4 → ZMod 3 // x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3} :=
    { toFun := fun a => ⟨fun _ => a, by simp⟩
      invFun := fun x => x.1 0
      left_inv := by intro a; rfl
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        fin_cases i <;> simp [x.2.1, x.2.2.1, x.2.2.2] }
  have hcard : Fintype.card {x : Fin 4 → ZMod 3 // x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3} = 3 :=
    (Fintype.card_congr e).symm.trans (ZMod.card 3)
  have hc : (Finset.univ.filter (fun x : Fin 4 → ZMod 3 => x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3)).card = 3 := by
    simpa only [Fintype.card_subtype] using hcard
  have hv (x : Fin 4 → ZMod 3) : ‖ghzState x‖ ^ 2 =
      if x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 then (1 / 3 : ℝ) else 0 := by
    by_cases hx : x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 <;>
      norm_num [ghzState, hx, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        inv_pow, sq_abs, Real.sq_sqrt]
  simp_rw [hv]
  simp [Finset.sum_ite, hc]

private lemma dual_dot {V : Type*} [Fintype V] [DecidableEq V]
    (f : (V → ZMod 3) →ₗ[ZMod 3] ZMod 3) (x : V → ZMod 3) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ x = f x := by
  calc
    _ = ∑ i, f (Pi.single i (x i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : Pi.single i (x i) = x i • Pi.single i (1 : ZMod 3) := by
        simpa only [smul_eq_mul, mul_one] using Pi.single_smul' i (x i) (1 : ZMod 3)
      rw [hi, map_smul]
      simp [smul_eq_mul, mul_comm]
    _ = _ := by rw [← map_sum, Finset.univ_sum_single]

private theorem subspace_pauli {V : Type*} [Fintype V] [DecidableEq V]
    (H : Submodule (ZMod 3) (V → ZMod 3)) (s : ℂ) (hs : s ≠ 0) :
    IsPurePrimePauliStabilizer 3 (fun x => if x ∈ H then s else 0) := by
  let P : (ZMod 3 × (V → ZMod 3) × (V → ZMod 3)) → Prop :=
    fun g => g.1 = 0 ∧ g.2.1 ∈ H ∧ ∀ h ∈ H, g.2.2 ⬝ᵥ h = 0
  let S := Finset.univ.filter P
  have fix (g : ZMod 3 × (V → ZMod 3) × (V → ZMod 3)) (hg : g ∈ S) :
      pauliOp g.1 g.2.1 g.2.2 *ᵥ (fun x => if x ∈ H then s else 0) =
        (fun x => if x ∈ H then s else 0) := by
    rcases (Finset.mem_filter.mp hg).2 with ⟨ht, ha, hb⟩
    funext x
    rw [pauliOp_action, ht]
    by_cases hx : x ∈ H
    · have hxa := H.sub_mem hx ha
      simp [hx, hxa, hb _ hxa]
    · have hxa : x - g.2.1 ∉ H := by simpa only [H.sub_mem_iff_left ha] using hx
      simp [hx, hxa]
  refine ⟨?_, S, ?_⟩
  · intro hz
    have he := congrFun hz 0
    simp [H.zero_mem, hs] at he
  · intro φ
    constructor
    · intro hφ
      have hin (x : V → ZMod 3) (hx : x ∈ H) : φ x = φ 0 := by
        have hg : (0, x, (0 : V → ZMod 3)) ∈ S := by simp [S, P, hx]
        have he := congrFun (hφ _ hg) x
        simpa [pauliOp_action] using he.symm
      have hout (x : V → ZMod 3) (hx : x ∉ H) : φ x = 0 := by
        obtain ⟨f, hfx, hfH⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
        let b : V → ZMod 3 := fun i => f (Pi.single i 1)
        have hb (h : V → ZMod 3) (hh : h ∈ H) : b ⬝ᵥ h = 0 := by
          rw [dual_dot]
          have hm := Submodule.mem_map_of_mem (f := f) hh
          rw [hfH] at hm
          exact hm
        have hg : (0, (0 : V → ZMod 3), b) ∈ S := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, rfl, H.zero_mem, hb⟩
        have he := congrFun (hφ _ hg) x
        rw [pauliOp_action] at he
        simp only [zero_add, sub_zero] at he
        rw [show b ⬝ᵥ x = f x from dual_dot f x] at he
        by_contra hz
        have hc : ZMod.stdAddChar (f x) = ZMod.stdAddChar (0 : ZMod 3) := by
          simpa using (mul_right_cancel₀ hz (he.trans (one_mul (φ x)).symm))
        exact hfx (ZMod.injective_stdAddChar hc)
      refine ⟨φ 0 / s, ?_⟩
      funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ H
      · rw [if_pos hx, hin x hx, div_mul_cancel₀ _ hs]
      · rw [if_neg hx, mul_zero, hout x hx]
    · rintro ⟨z, rfl⟩ g hg
      rw [Matrix.mulVec_smul, fix g hg]

private def bellSubspace : Submodule (ZMod 3) (Fin 4 → ZMod 3) where
  carrier := {x | x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨h₀, h₂, h₃⟩ ⟨g₀, g₂, g₃⟩; simp_all
  smul_mem' := by rintro a x ⟨h₀, h₂, h₃⟩; simp_all

private def ghzSubspace : Submodule (ZMod 3) (Fin 4 → ZMod 3) where
  carrier := {x | x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3}
  zero_mem' := by simp
  add_mem' := by rintro x y ⟨h₀, h₁, h₂⟩ ⟨g₀, g₁, g₂⟩; simp_all
  smul_mem' := by rintro a x ⟨h₀, h₁, h₂⟩; simp_all

/-- The Bell-product witness is an actual native qutrit Pauli stabilizer. -/
theorem bellState_pauli : IsPurePrimePauliStabilizer 3 bellState := by
  have he : bellState = (fun x : Fin 4 → ZMod 3 =>
      if x ∈ bellSubspace then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0) := by
    funext x
    by_cases hx : x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0 <;> simp [bellState, bellSubspace, hx]
  rw [he]
  exact subspace_pauli bellSubspace (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) (by norm_num)

/-- The GHZ witness is an actual native qutrit Pauli stabilizer. -/
theorem ghzState_pauli : IsPurePrimePauliStabilizer 3 ghzState := by
  have he : ghzState = (fun x : Fin 4 → ZMod 3 =>
      if x ∈ ghzSubspace then (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) else 0) := by
    funext x
    by_cases hx : x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 <;> simp [ghzState, ghzSubspace, hx]
  rw [he]
  exact subspace_pauli ghzSubspace (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) (by norm_num)

private def cycleVertices : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 3] ![1, 2]
  invFun := ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]
  left_inv x := by cases x with
    | inl i => fin_cases i <;> rfl
    | inr i => fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def cycleEdges : Matrix (Fin 2) (Fin 2) (ZMod 3) := ![![1, 1], ![1, -1]]

private lemma cycle_graph : cycleState = reindexState cycleVertices (graphState cycleEdges) := by
  funext x
  simp only [cycleState, reindexState, graphState]
  have hs : amplitudeScale 3 (Fin 2 ⊕ Fin 2) = (1 / 9 : ℂ) := by
    have hsqrt : Real.sqrt (81 : ℝ) = 9 := by
      rw [show (81 : ℝ) = (9 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    norm_num [amplitudeScale, Fintype.card_sum, hsqrt]
  rw [hs]
  congr 1
  congr 1
  simp [phase, Fin.sum_univ_two, cycleEdges, cycleVertices, Function.comp_apply]
  ring

/-- The actual qutrit cycle has unit Hilbert norm. -/
theorem cycleState_normalized : ∑ x, ‖cycleState x‖ ^ 2 = 1 := by
  rw [cycle_graph]
  refine Eq.trans ?_ (graphState_normalized cycleEdges)
  let e : (Fin 4 → ZMod 3) ≃ (Fin 2 ⊕ Fin 2 → ZMod 3) :=
    Equiv.arrowCongr cycleVertices.symm (Equiv.refl (ZMod 3))
  exact @Fintype.sum_equiv _ _ ℝ
    (inferInstance : Fintype (Fin 4 → ZMod 3))
    (@Pi.instFintype (Fin 2 ⊕ Fin 2) (fun _ => ZMod 3)
      (@instDecidableEqSum (Fin 2) (Fin 2)
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)))
      inferInstance (fun _ => ZMod.fintype 3))
    inferInstance e _ _ (fun x => rfl)

/-- The actual qutrit cycle is a unique common native Pauli eigenline. -/
theorem cycleState_pauli : IsPurePrimePauliStabilizer 3 cycleState := by
  rw [cycle_graph]
  exact pauli_reindex cycleVertices (graphState cycleEdges) (graphState_pauli cycleEdges)

private lemma bell_line : bellState = lineState 0 (![1, 1, 0, 0] : Fin 4 → ZMod 3) := by
  funext x
  have h : (∀ i : Fin 4, x i = (![1, 1, 0, 0] : Fin 4 → ZMod 3) i * x 0) ↔
      x 0 = x 1 ∧ x 2 = 0 ∧ x 3 = 0 := by
    constructor
    · intro h
      exact ⟨by simpa using (h 1).symm, by simpa using h 2, by simpa using h 3⟩
    · rintro ⟨h₁, h₂, h₃⟩ i
      fin_cases i <;> simp_all
  simp only [bellState, lineState, h, Nat.cast_ofNat]

private lemma ghz_line : ghzState = lineState 0 (fun _ : Fin 4 => (1 : ZMod 3)) := by
  funext x
  have h : (∀ i : Fin 4, x i = (1 : ZMod 3) * x 0) ↔
      x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 := by
    constructor
    · intro h
      simp only [one_mul] at h
      exact ⟨(h 1).symm, (h 1).trans (h 2).symm, (h 2).trans (h 3).symm⟩
    · rintro ⟨h₁, h₂, h₃⟩ i
      fin_cases i <;> simp_all
  simp only [ghzState, lineState, h, Nat.cast_ofNat]

/-- The Bell-product entropy is computed from its actual support translation constraints. -/
theorem bellState_entropy {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 2 ≤ k)
    (c : Fin 4 → Fin k) :
    SPrime 3 n k c bellState =
      ((lineConstraint (p := 3) (n := n) k 0 c (![1, 1, 0, 0] : Fin 4 → ZMod 3)).rank : ℝ) * Real.log 3 /
        (((n : ℝ) - 1) * (n : ℝ) ^ (k - 2)) := by
  rw [bell_line]
  exact lineState_entropy 0 c _ rfl hn hk

/-- The GHZ entropy is computed from its actual support translation constraints. -/
theorem ghzState_entropy {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : 2 ≤ k)
    (c : Fin 4 → Fin k) :
    SPrime 3 n k c ghzState =
      ((lineConstraint (p := 3) (n := n) k 0 c (fun _ : Fin 4 => (1 : ZMod 3))).rank : ℝ) * Real.log 3 /
        (((n : ℝ) - 1) * (n : ℝ) ^ (k - 2)) := by
  rw [ghz_line]
  exact lineState_entropy 0 c _ rfl hn hk

private def rankEntry {m n : ℕ} (rows : Fin m → ℕ) : Matrix (Fin m) (Fin n) (ZMod 3) :=
  fun i j => (rows i / 3 ^ j.val : ℕ)

private def cycleRankQRows : Fin 40 → ℕ :=
  ![28000319435494284619262206, 328357030484735090166, 1969591835912321478600, 32865087592218233911694958,
    33982146118970570385525969, 41800242294729078263701821, 27999006324238797972619581, 656647352242671503115,
    15078155540300666382018627, 6463051431031040779737378, 38767476106262223663283800, 37490556503097474431669064,
    24250639980206215943724528, 8137490221710574417436625, 47381923701597060205620921, 12924789834192503195812545,
    15075857858274260380918359, 38766491352042306387178140, 19383245767748197313237196, 49056362558990414556643152,
    15953288698765525583721312, 37171162607245221068494263, 21536939680792488923300316, 51688655147173680811057167,
    8588187138013989357439602, 31720455596967905013451128, 17841094468283478482803098, 53044684679680473590562852,
    45068040439113731667082326, 49215895446992085573211854, 55996043112232289289301221, 18959794329835702363657014,
    44165334128381897000322078, 52938987253470895793131260, 48179592184920938050601565, 30472762954835125047198465,
    7419628707015098736389484, 55997465486823211584749139, 32760373602942194884252227, 16015329182212069480343703]

private def cycleRankURows : Fin 40 → ℕ :=
  ![54651128242426709179, 13122, 25011959750767201, 87976926778098899258,
    31223447998470972611, 85876944976245611528, 54662238737962344351, 16677181699679691,
    51227469753516046565, 941819800068, 83167127587870770024, 34231823096867155077,
    74028480007809801649, 64114072442638869319, 15774637598645486079, 51227469436213856831,
    3043775242379632563836, 5083731656658, 17736419553093892305199, 76598172256584861120,
    17784156166648158832110, 3032384646267576884986, 17736419553376321841680, 2994548865906036058632,
    89503049358659673934, 98178435535090152556, 83646187909926174370, 49089325638783280979,
    41895778007050881271, 76598172277505567526, 109274453556401660098, 14754473693642627552,
    92923279516781253573, 58278063849829696211, 19827192751663930905, 51671090816172589187,
    27641076065468082916, 109268902121432608880, 107327909851910992287, 56609341936914463498]

private def cycleRankColumns : Fin 40 → Fin 54 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 45, 46]

private def cycleRankMRows : Fin 54 → ℕ :=
  ![2701711060943469652, 300212147386453260, 900636442159359780, 72946198645473680604,
    8105727979434238020, 24317183938302714060, 1969547363427789022032, 218854655444724387176,
    656563966334173161528, 53177778812550313160316, 5909075697007559516580, 17727227091022678549740,
    1435800027938858455328532, 159545043819204106947660, 478635131457612320842980, 38766600754349171320655856,
    4307716183118510112785208, 12923148549355530338355624, 2954312844000262206552, 8862938134925779033776,
    26588814404777337101328, 79766446788007079576904, 239299329642996033911952, 717897988928988101735856,
    2153694063138937367415444, 6461081900345642495493708, 19383245701036927486481124, 150109886491969150,
    450329659475907450, 1350988978427722350, 4052966935283167050, 12158900805849501150,
    36476702417548503450, 109430107252645470986, 328290321757936412958, 984870965273809238874,
    2954612895821428779450, 8863838687464286338350, 26591516062392859015050, 79774548187178577045150,
    239323644561535731135450, 717970933684607193406350, 2153912801053820805417438, 6461738403161462416252314,
    19385215209484387248756942, 5908625420748573009168, 17725876262245719027504, 53177628786737157082512,
    159532886360211471247536, 478598659080634413742608, 1435795977241903241227824, 4307387931710459303554476,
    12922163795131377910663428, 38766491385394133731990284]

private def cycleRankM : Matrix (Fin 54) (Fin 54) (ZMod 3) := rankEntry cycleRankMRows

private def cycleReplicaIndex : Fin 54 ≃ Fin 2 × Replica 3 4 where
  toFun i := (⟨i.val / 27, by omega⟩, fun j => (i.val / 3 ^ j.val : ℕ))
  invFun ur := ⟨ur.1.val * 27 + (ur.2 0).val + 3 * (ur.2 1).val + 9 * (ur.2 2).val, by
    have h₀ := (ur.2 0).val_lt
    have h₁ := (ur.2 1).val_lt
    have h₂ := (ur.2 2).val_lt
    have hu := ur.1.isLt
    norm_num at h₀ h₁ h₂
    omega⟩
  left_inv := by decide
  right_inv := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleRank_factor :
    cycleRankM = cycleRankM.submatrix id cycleRankColumns * rankEntry cycleRankQRows := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleRank_leftInverse :
    rankEntry (n := 54) cycleRankURows * cycleRankM.submatrix id cycleRankColumns = 1 := by
  ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem cycleRank_computed : cycleRankM.rank = 40 :=
  rank_from_columns _ _ _ _ cycleRank_factor cycleRank_leftInverse

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleRank_bridge :
    cycleRankM = (replicaMatrix 3 4 cycleEdges cycleVertices).submatrix
      cycleReplicaIndex cycleReplicaIndex := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem cycle_rank : (replicaMatrix 3 4 cycleEdges cycleVertices).rank = 40 := by
  have h := cycleRank_computed
  rw [cycleRank_bridge, Matrix.rank_submatrix] at h
  exact h

/-- The full four-party entropy of the actual cycle follows from its checked replica rank. -/
theorem cycleState_entropy : SPrime 3 3 4 id cycleState = (20 / 9 : ℝ) * Real.log 3 := by
  have hdim : (replicaMatrix 3 4 cycleEdges cycleVertices).rank +
      Module.finrank (ZMod 3)
        (LinearMap.ker (replicaMatrix 3 4 cycleEdges cycleVertices).mulVecLin) = 54 := by
    simpa [Matrix.rank, Replica] using
      (replicaMatrix 3 4 cycleEdges cycleVertices).mulVecLin.finrank_range_add_finrank_ker
  have hnullity : Module.finrank (ZMod 3)
      (LinearMap.ker (replicaMatrix 3 4 cycleEdges cycleVertices).mulVecLin) = 14 := by
    rw [cycle_rank] at hdim
    omega
  have hrank : (replicaMatrix 3 4 cycleEdges cycleVertices).rank = 54 - 14 := by
    rw [hnullity] at hdim
    omega
  have he : SPrime 3 3 4 id (reindexState cycleVertices (graphState cycleEdges)) =
      SPrime 3 3 4 (id ∘ cycleVertices) (graphState cycleEdges) := by
    simp only [SPrime, native_eq_conj_source, sourceZ_reindex]
  rw [cycle_graph, he]
  simp only [Function.id_comp]
  rw [graphState_entropy (by decide : 2 ≤ 3) (by decide : 2 ≤ 4), hrank]
  norm_num <;> ring

private def cycleReplicaIndex18 : Fin 18 ≃ Fin 2 × Replica 3 3 where
  toFun i := (⟨i.val / 9, by omega⟩, fun j => (i.val / 3 ^ j.val : ℕ))
  invFun ur := ⟨ur.1.val * 9 + (ur.2 0).val + 3 * (ur.2 1).val, by
    have h₀ := (ur.2 0).val_lt
    have h₁ := (ur.2 1).val_lt
    have hu := ur.1.isLt
    norm_num at h₀ h₁
    omega⟩
  left_inv := by decide
  right_inv := by decide

private def cycleReplicaIndex6 : Fin 6 ≃ Fin 2 × Replica 3 2 where
  toFun i := (⟨i.val / 3, by omega⟩, fun j => (i.val / 3 ^ j.val : ℕ))
  invFun ur := ⟨ur.1.val * 3 + (ur.2 0).val, by
    have h₀ := (ur.2 0).val_lt
    have hu := ur.1.isLt
    norm_num at h₀
    omega⟩
  left_inv := by decide
  right_inv := by decide

private def cycleMergerMRows : Fin 6 → Fin 18 → ℕ :=
  ![![9585621, 1121931, 3365793, 258811767, 30292137, 90876411, 14703201, 43086087, 129258261, 
      570814, 1712442, 5137274, 15411978, 46235934, 138706398, 28722600, 86167800, 258465492],
    ![487, 57, 171, 13149, 1539, 4617, 747, 2189, 6567, 98470, 295410, 374472, 2658690, 
      7976070, 10110744, 71745266, 215235798, 272635812],
    ![374464, 98472, 295416, 10110528, 2658744, 7976232, 272629980, 71746724, 215240172, 
      217000, 137838, 413514, 5859000, 3721626, 11164878, 157838724, 100444538, 301333614],
    ![9586108, 1121988, 3365964, 258824916, 30293676, 90881028, 14703948, 43088276, 129264828, 
      570862, 1712586, 5137758, 15413274, 46239822, 138719466, 28718228, 86154684, 258464052],
    ![374464, 98472, 295416, 10110528, 2658744, 7976232, 272629980, 71746724, 215240172, 
      14388273, 43164819, 129494457, 1082565, 3247695, 9743085, 29229255, 87687765, 263063295],
    ![374464, 98472, 295416, 10110528, 2658744, 7976232, 272629980, 71746724, 215240172, 55, 
      165, 495, 1485, 4455, 13365, 731, 2193, 6579]]

private def cycleMergerQRows : Fin 6 → Fin 12 → ℕ :=
  ![![100442368, 272629254, 301327560, 71745102, 157851828, 215248914, 86113125, 258339375, 
      28874961, 258811767, 30292137, 90876411],
    ![215246728, 13125, 157851108, 13149, 157851180, 215246970, 157851828, 215248914, 
      100816326, 273042576, 311424426, 82904796],
    ![4375, 13125, 1467, 13149, 1539, 4617, 373977, 413343, 10097379, 11160261, 272629233, 
      301327047],
    ![194520529, 52625784, 184954599, 70163361, 223218423, 138719466, 235973655, 176985162, 
      116405262, 349215786, 55978452, 379980315],
    ![100446724, 301340172, 157839444, 272642382, 71746074, 215238222, 28717497, 86152491, 
      258457473, 29229255, 87687765, 263063295],
    ![272642356, 301340172, 13131, 272642382, 301340250, 13365, 272643084, 301342356, 
      158211954, 215646948, 167935356, 226393866]]

private def cycleMergerURows : Fin 6 → Fin 12 → ℕ :=
  ![![359399, 407519, 2396224, 1851664, 57404376, 43053282, 4374, 13122, 1458, 13128, 257341, 
      4376],
    ![43046995, 30, 57395992, 27, 57395983, 43046994, 57395902, 43046751, 28855443, 114910004, 
      90345057, 17537878],
    ![2165591, 1181040, 3267557, 1062936, 3188808, 2126223, 19685, 78740, 531495, 2125980, 
      3268286, 593800],
    ![9074189, 12872985, 8326170, 13817844, 6377778, 4782969, 6377940, 4783455, 2146097, 
      6436887, 3366054, 6909435],
    ![4374, 3280, 1458, 141058, 414819, 220889, 39366, 118098, 354294, 1102248, 1398312, 
      1184230],
    ![3324240, 13122, 4409356, 3363606, 131220, 4251879, 4426488, 3319866, 1131031, 4297810, 
      1681830, 1128600]]

private def cycleMergerColumns : Fin 6 → Fin 12 → Fin 18 :=
  ![![0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14],
    ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13],
    ![0, 1, 2, 3, 4, 5, 9, 10, 12, 13, 15, 16],
    ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12],
    ![0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14],
    ![0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13]]

private def cycleMergerMatrix (i : Fin 6) : Matrix (Fin 18) (Fin 18) (ZMod 3) := rankEntry (cycleMergerMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleMerger_factor : ∀ i : Fin 6,
    cycleMergerMatrix i = (cycleMergerMatrix i).submatrix id (cycleMergerColumns i) * rankEntry (cycleMergerQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleMerger_leftInverse : ∀ i : Fin 6,
    rankEntry (n := 18) (cycleMergerURows i) * (cycleMergerMatrix i).submatrix id (cycleMergerColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleMerger_bridge (i : Fin 6) :
    cycleMergerMatrix i = (replicaMatrix 3 3 cycleEdges (mergerAllocation i ∘ cycleVertices)).submatrix cycleReplicaIndex18 cycleReplicaIndex18 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem cycleMerger_rank (i : Fin 6) :
    (replicaMatrix 3 3 cycleEdges (mergerAllocation i ∘ cycleVertices)).rank = 12 := by
  have h := rank_from_columns (cycleMergerMatrix i) (cycleMergerColumns i)
    (rankEntry (cycleMergerQRows i)) (rankEntry (cycleMergerURows i)) (cycleMerger_factor i) (cycleMerger_leftInverse i)
  rw [cycleMerger_bridge, Matrix.rank_submatrix] at h
  exact h

private def cycleSingletonMRows : Fin 4 → Fin 6 → ℕ :=
  ![![532, 140, 420, 0, 0, 0],
    ![19, 5, 15, 19, 5, 15],
    ![513, 135, 405, 297, 189, 567],
    ![0, 0, 0, 142, 426, 524]]

private def cycleSingletonQRows : Fin 4 → Fin 2 → ℕ :=
  ![![532, 588],
    ![19, 21],
    ![513, 567],
    ![316, 426]]

private def cycleSingletonURows : Fin 4 → Fin 2 → ℕ :=
  ![![1, 4],
    ![1, 4],
    ![1, 4],
    ![108, 81]]

private def cycleSingletonColumns : Fin 4 → Fin 2 → Fin 6 :=
  ![![0, 1],
    ![0, 1],
    ![3, 4],
    ![0, 1]]

private def cycleSingletonMatrix (i : Fin 4) : Matrix (Fin 6) (Fin 6) (ZMod 3) := rankEntry (cycleSingletonMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleSingleton_factor : ∀ i : Fin 4,
    cycleSingletonMatrix i = (cycleSingletonMatrix i).submatrix id (cycleSingletonColumns i) * rankEntry (cycleSingletonQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleSingleton_leftInverse : ∀ i : Fin 4,
    rankEntry (n := 6) (cycleSingletonURows i) * (cycleSingletonMatrix i).submatrix id (cycleSingletonColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cycleSingleton_bridge (i : Fin 4) :
    cycleSingletonMatrix i = (replicaMatrix 3 2 cycleEdges (cutAllocation i.castSucc.castSucc.castSucc ∘ cycleVertices)).submatrix cycleReplicaIndex6 cycleReplicaIndex6 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem cycleSingleton_rank (i : Fin 4) :
    (replicaMatrix 3 2 cycleEdges (cutAllocation i.castSucc.castSucc.castSucc ∘ cycleVertices)).rank = 2 := by
  have h := rank_from_columns (cycleSingletonMatrix i) (cycleSingletonColumns i)
    (rankEntry (cycleSingletonQRows i)) (rankEntry (cycleSingletonURows i)) (cycleSingleton_factor i) (cycleSingleton_leftInverse i)
  rw [cycleSingleton_bridge, Matrix.rank_submatrix] at h
  exact h

private def cyclePairedMRows : Fin 3 → Fin 6 → ℕ :=
  ![![513, 135, 405, 7, 21, 11],
    ![19, 5, 15, 135, 405, 513],
    ![532, 140, 420, 316, 194, 582]]

private def cyclePairedQRows : Fin 3 → Fin 4 → ℕ :=
  ![![19, 21, 513, 567],
    ![19, 21, 513, 567],
    ![19, 21, 513, 567]]

private def cyclePairedURows : Fin 3 → Fin 4 → ℕ :=
  ![![108, 81, 1, 18],
    ![1, 4, 216, 162],
    ![56, 224, 29, 116]]

private def cyclePairedColumns : Fin 3 → Fin 4 → Fin 6 :=
  ![![0, 1, 3, 4],
    ![0, 1, 3, 4],
    ![0, 1, 3, 4]]

private def cyclePairedMatrix (i : Fin 3) : Matrix (Fin 6) (Fin 6) (ZMod 3) := rankEntry (cyclePairedMRows i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cyclePaired_factor : ∀ i : Fin 3,
    cyclePairedMatrix i = (cyclePairedMatrix i).submatrix id (cyclePairedColumns i) * rankEntry (cyclePairedQRows i) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cyclePaired_leftInverse : ∀ i : Fin 3,
    rankEntry (n := 6) (cyclePairedURows i) * (cyclePairedMatrix i).submatrix id (cyclePairedColumns i) = 1 := by
  intro i
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cyclePaired_bridge (i : Fin 3) :
    cyclePairedMatrix i = (replicaMatrix 3 2 cycleEdges (cutAllocation ⟨4 + i.val, by omega⟩ ∘ cycleVertices)).submatrix cycleReplicaIndex6 cycleReplicaIndex6 := by
  fin_cases i <;> ext u v <;> fin_cases u <;> fin_cases v <;> decide +kernel

private theorem cyclePaired_rank (i : Fin 3) :
    (replicaMatrix 3 2 cycleEdges (cutAllocation ⟨4 + i.val, by omega⟩ ∘ cycleVertices)).rank = 4 := by
  have h := rank_from_columns (cyclePairedMatrix i) (cyclePairedColumns i)
    (rankEntry (cyclePairedQRows i)) (rankEntry (cyclePairedURows i)) (cyclePaired_factor i) (cyclePaired_leftInverse i)
  rw [cyclePaired_bridge, Matrix.rank_submatrix] at h
  exact h

/-- Individual source coarsenings of the actual normalized cycle amplitude. -/
theorem cycleState_entropies :
    SPrime 3 3 4 id cycleState = (20 / 9 : ℝ) * Real.log 3 ∧
    (∀ i : Fin 6, SPrime 3 3 3 (mergerAllocation i) cycleState = 2 * Real.log 3) ∧
    (∀ i : Fin 4, SPrime 3 3 2 (cutAllocation i.castSucc.castSucc.castSucc) cycleState = Real.log 3) ∧
    (∀ i : Fin 3, SPrime 3 3 2 (cutAllocation ⟨4 + i.val, by omega⟩) cycleState = 2 * Real.log 3) := by
  refine ⟨cycleState_entropy, ?_, ?_, ?_⟩
  · intro i
    rw [cycle_graph, SPrime_reindex, graphState_entropy (by decide : 2 ≤ 3) (by decide : 2 ≤ 3), cycleMerger_rank]
    norm_num <;> ring
  · intro i
    rw [cycle_graph, SPrime_reindex, graphState_entropy (by decide : 2 ≤ 3) (by decide : 2 ≤ 2), cycleSingleton_rank]
    norm_num <;> ring
  · intro i
    rw [cycle_graph, SPrime_reindex, graphState_entropy (by decide : 2 ≤ 3) (by decide : 2 ≤ 2), cyclePaired_rank]
    norm_num <;> ring

/-- The actual Bell-product entropy for every source merger and cut. -/
theorem bellState_entropies :
    SPrime 3 3 4 id bellState = Real.log 3 ∧
    (∀ i : Fin 6, SPrime 3 3 3 (mergerAllocation i) bellState = if i = 0 then 0 else Real.log 3) ∧
    (∀ i : Cut4, SPrime 3 3 2 (cutAllocation i) bellState =
      (![1, 1, 0, 0, 0, 1, 1] : Cut4 → ℝ) i * Real.log 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bellState_entropy (by decide) (by decide)]
    have h := lineRanks.1
    simp only [bellDirection] at h
    rw [h]
    norm_num
  · intro i
    rw [bellState_entropy (by decide) (by decide)]
    have h := lineRanks.2.1 i
    simp only [bellDirection] at h
    rw [h]
    fin_cases i <;> norm_num
  · intro i
    rw [bellState_entropy (by decide) (by decide)]
    have h := lineRanks.2.2.1 i
    simp only [bellDirection] at h
    rw [h]
    fin_cases i <;> norm_num

/-- The actual GHZ entropy for every source merger and cut. -/
theorem ghzState_entropies :
    SPrime 3 3 4 id ghzState = (13 / 9 : ℝ) * Real.log 3 ∧
    (∀ i : Fin 6, SPrime 3 3 3 (mergerAllocation i) ghzState = (4 / 3 : ℝ) * Real.log 3) ∧
    (∀ i : Cut4, SPrime 3 3 2 (cutAllocation i) ghzState = Real.log 3) := by
  have hd : D5.S3.Quantum.Entanglement.QutritLabelledCutObstruction.ghzDirection =
      (fun _ : Fin 4 => (1 : ZMod 3)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [ghzState_entropy (by decide) (by decide)]
    have h : (lineConstraint (p := 3) (n := 3) 4 0 id
        (fun _ : Fin 4 => (1 : ZMod 3))).rank = 26 := by
      have h := lineRanks.2.2.2.1
      rw [hd] at h
      exact h
    rw [h]
    norm_num
    ring
  · intro i
    rw [ghzState_entropy (by decide) (by decide)]
    have h : (lineConstraint (p := 3) (n := 3) 3 0 (mergerAllocation i)
        (fun _ : Fin 4 => (1 : ZMod 3))).rank = 8 := by
      have h := lineRanks.2.2.2.2.1 i
      rw [hd] at h
      exact h
    rw [h]
    norm_num
    ring
  · intro i
    rw [ghzState_entropy (by decide) (by decide)]
    have h : (lineConstraint (p := 3) (n := 3) 2 0 (cutAllocation i)
        (fun _ : Fin 4 => (1 : ZMod 3))).rank = 2 := by
      have h := lineRanks.2.2.2.2.2 i
      rw [hd] at h
      exact h
    rw [h]
    norm_num

private lemma bell_gm (a : ℝ) : GM4Prime 3 3 a id bellState = 0 := by
  simp only [GM4Prime, I3Prime, Function.comp_id]
  simp_rw [bellState_entropies.1, bellState_entropies.2.1, bellState_entropies.2.2]
  norm_num [Fin.sum_univ_succ]
  ring

private lemma ghz_gm (a : ℝ) : GM4Prime 3 3 a id ghzState = (1 / 9 - a) * Real.log 3 := by
  simp only [GM4Prime, I3Prime, Function.comp_id]
  simp_rw [ghzState_entropies.1, ghzState_entropies.2.1, ghzState_entropies.2.2]
  norm_num [Fin.sum_univ_succ]
  ring

private lemma cycle_gm (a : ℝ) : GM4Prime 3 3 a id cycleState = (-4 / 9 + 2 * a) * Real.log 3 := by
  simp only [GM4Prime, I3Prime, Function.comp_id]
  simp_rw [cycleState_entropies.1, cycleState_entropies.2.1,
    cycleState_entropies.2.2.1, cycleState_entropies.2.2.2]
  norm_num [Fin.sum_univ_succ]
  ring

private def partyRows : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2],
    ![0, 2, 1, 3], ![0, 2, 3, 1],
    ![0, 3, 1, 2], ![0, 3, 2, 1],
    ![1, 0, 2, 3], ![1, 0, 3, 2],
    ![1, 2, 0, 3], ![1, 2, 3, 0],
    ![1, 3, 0, 2], ![1, 3, 2, 0],
    ![2, 0, 1, 3], ![2, 0, 3, 1],
    ![2, 1, 0, 3], ![2, 1, 3, 0],
    ![2, 3, 0, 1], ![2, 3, 1, 0],
    ![3, 0, 1, 2], ![3, 0, 2, 1],
    ![3, 1, 0, 2], ![3, 1, 2, 0],
    ![3, 2, 0, 1], ![3, 2, 1, 0]]

set_option maxRecDepth 100000 in
private theorem partyRows_bijective : ∀ i : Fin 24, Function.Bijective (partyRows i) := by decide +kernel

private def partyPerm (i : Fin 24) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (partyRows i) (partyRows_bijective i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem partyPerm_bijective : Function.Bijective partyPerm := by
  apply (Fintype.bijective_iff_injective_and_card partyPerm).2
  constructor
  · have hi : Function.Injective partyRows := by decide +kernel
    intro i j h
    exact hi (congrArg Equiv.toFun h)
  · norm_num [Fintype.card_perm]

private def allPartyPermutations : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  Equiv.ofBijective partyPerm partyPerm_bijective

private def cutAction : Fin 24 → Cut4 → Cut4 :=
  ![![0, 1, 2, 3, 4, 5, 6], ![0, 1, 3, 2, 4, 6, 5],
    ![0, 2, 1, 3, 5, 4, 6], ![0, 3, 1, 2, 6, 4, 5],
    ![0, 2, 3, 1, 5, 6, 4], ![0, 3, 2, 1, 6, 5, 4],
    ![1, 0, 2, 3, 4, 6, 5], ![1, 0, 3, 2, 4, 5, 6],
    ![2, 0, 1, 3, 5, 6, 4], ![3, 0, 1, 2, 6, 5, 4],
    ![2, 0, 3, 1, 5, 4, 6], ![3, 0, 2, 1, 6, 4, 5],
    ![1, 2, 0, 3, 6, 4, 5], ![1, 3, 0, 2, 5, 4, 6],
    ![2, 1, 0, 3, 6, 5, 4], ![3, 1, 0, 2, 5, 6, 4],
    ![2, 3, 0, 1, 4, 5, 6], ![3, 2, 0, 1, 4, 6, 5],
    ![1, 2, 3, 0, 6, 5, 4], ![1, 3, 2, 0, 5, 6, 4],
    ![2, 1, 3, 0, 6, 4, 5], ![3, 1, 2, 0, 5, 4, 6],
    ![2, 3, 1, 0, 4, 6, 5], ![3, 2, 1, 0, 4, 5, 6]]

private def cutFlip : Fin 24 → Cut4 → Bool :=
  ![![false, false, false, false, false, false, false],
    ![false, false, false, false, false, false, false],
    ![false, false, false, false, false, false, false],
    ![false, false, false, false, false, false, false],
    ![false, false, false, false, false, false, false],
    ![false, false, false, false, false, false, false],
    ![true, true, false, false, false, true, true],
    ![true, true, false, false, false, true, true],
    ![true, true, false, false, false, true, true],
    ![true, true, false, false, false, true, true],
    ![true, true, false, false, false, true, true],
    ![true, true, false, false, false, true, true],
    ![true, false, true, false, true, false, true],
    ![true, false, true, false, true, false, true],
    ![true, false, true, false, true, false, true],
    ![true, false, true, false, true, false, true],
    ![true, false, true, false, true, false, true],
    ![true, false, true, false, true, false, true],
    ![true, false, false, true, true, true, false],
    ![true, false, false, true, true, true, false],
    ![true, false, false, true, true, true, false],
    ![true, false, false, true, true, true, false],
    ![true, false, false, true, true, true, false],
    ![true, false, false, true, true, true, false]]

private def cutLabels (i : Fin 24) (j : Cut4) : Equiv.Perm (Fin 2) :=
  if cutFlip i j then Equiv.swap 0 1 else Equiv.refl _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem cut_transport : ∀ i : Fin 24, ∀ j : Cut4,
    cutAllocation j ∘ allPartyPermutations i = cutLabels i j ∘ cutAllocation (cutAction i j) := by
  decide +kernel

private def singleAction : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2],
    ![0, 2, 1, 3], ![0, 3, 1, 2],
    ![0, 2, 3, 1], ![0, 3, 2, 1],
    ![1, 0, 2, 3], ![1, 0, 3, 2],
    ![2, 0, 1, 3], ![3, 0, 1, 2],
    ![2, 0, 3, 1], ![3, 0, 2, 1],
    ![1, 2, 0, 3], ![1, 3, 0, 2],
    ![2, 1, 0, 3], ![3, 1, 0, 2],
    ![2, 3, 0, 1], ![3, 2, 0, 1],
    ![1, 2, 3, 0], ![1, 3, 2, 0],
    ![2, 1, 3, 0], ![3, 1, 2, 0],
    ![2, 3, 1, 0], ![3, 2, 1, 0]]

private def pairAction : Fin 24 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1],
    ![1, 0, 2], ![2, 0, 1],
    ![1, 2, 0], ![2, 1, 0],
    ![0, 2, 1], ![0, 1, 2],
    ![1, 2, 0], ![2, 1, 0],
    ![1, 0, 2], ![2, 0, 1],
    ![2, 0, 1], ![1, 0, 2],
    ![2, 1, 0], ![1, 2, 0],
    ![0, 1, 2], ![0, 2, 1],
    ![2, 1, 0], ![1, 2, 0],
    ![2, 0, 1], ![1, 0, 2],
    ![0, 2, 1], ![0, 1, 2]]

private theorem singleAction_bijective : ∀ i : Fin 24, Function.Bijective (singleAction i) := by decide +kernel
private theorem pairAction_bijective : ∀ i : Fin 24, Function.Bijective (pairAction i) := by decide +kernel
private def singlePerm (i : Fin 24) : Equiv.Perm (Fin 4) := Equiv.ofBijective (singleAction i) (singleAction_bijective i)
private def pairPerm (i : Fin 24) : Equiv.Perm (Fin 3) := Equiv.ofBijective (pairAction i) (pairAction_bijective i)
private theorem cut_single : ∀ i : Fin 24, ∀ j : Fin 4,
    cutAction i j.castSucc.castSucc.castSucc = (singlePerm i j).castSucc.castSucc.castSucc := by decide +kernel
private theorem cut_pair : ∀ i : Fin 24, ∀ j : Fin 3,
    cutAction i ⟨4+j.val, by omega⟩ = ⟨4+(pairPerm i j).val, by omega⟩ := by decide +kernel

private def mergerAction : Fin 24 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 2, 1, 4, 3, 5],
    ![1, 0, 2, 3, 5, 4], ![2, 0, 1, 4, 5, 3],
    ![1, 2, 0, 5, 3, 4], ![2, 1, 0, 5, 4, 3],
    ![0, 3, 4, 1, 2, 5], ![0, 4, 3, 2, 1, 5],
    ![1, 3, 5, 0, 2, 4], ![2, 4, 5, 0, 1, 3],
    ![1, 5, 3, 2, 0, 4], ![2, 5, 4, 1, 0, 3],
    ![3, 0, 4, 1, 5, 2], ![4, 0, 3, 2, 5, 1],
    ![3, 1, 5, 0, 4, 2], ![4, 2, 5, 0, 3, 1],
    ![5, 1, 3, 2, 4, 0], ![5, 2, 4, 1, 3, 0],
    ![3, 4, 0, 5, 1, 2], ![4, 3, 0, 5, 2, 1],
    ![3, 5, 1, 4, 0, 2], ![4, 5, 2, 3, 0, 1],
    ![5, 3, 1, 4, 2, 0], ![5, 4, 2, 3, 1, 0]]

private def mergerLabelRows : Fin 24 → Fin 6 → Fin 3 → Fin 3 :=
  ![![![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2]],
    ![![0, 2, 1], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![0, 1, 2]],
    ![![0, 1, 2], ![0, 1, 2], ![0, 2, 1], ![0, 1, 2], ![0, 2, 1], ![0, 2, 1]],
    ![![0, 1, 2], ![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![0, 2, 1], ![0, 2, 1]],
    ![![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![0, 2, 1], ![0, 1, 2], ![0, 2, 1]],
    ![![0, 2, 1], ![0, 2, 1], ![0, 2, 1], ![0, 2, 1], ![0, 1, 2], ![0, 2, 1]],
    ![![0, 1, 2], ![1, 0, 2], ![1, 0, 2], ![1, 0, 2], ![1, 0, 2], ![1, 0, 2]],
    ![![0, 2, 1], ![1, 0, 2], ![1, 0, 2], ![1, 0, 2], ![1, 0, 2], ![1, 0, 2]],
    ![![0, 1, 2], ![1, 0, 2], ![1, 2, 0], ![1, 0, 2], ![1, 2, 0], ![1, 2, 0]],
    ![![0, 1, 2], ![1, 0, 2], ![1, 2, 0], ![1, 2, 0], ![1, 2, 0], ![1, 2, 0]],
    ![![0, 2, 1], ![1, 2, 0], ![1, 0, 2], ![1, 2, 0], ![1, 0, 2], ![1, 2, 0]],
    ![![0, 2, 1], ![1, 2, 0], ![1, 0, 2], ![1, 2, 0], ![1, 2, 0], ![1, 2, 0]],
    ![![1, 0, 2], ![0, 1, 2], ![2, 0, 1], ![1, 0, 2], ![2, 0, 1], ![2, 0, 1]],
    ![![1, 0, 2], ![0, 2, 1], ![2, 0, 1], ![1, 0, 2], ![2, 0, 1], ![2, 0, 1]],
    ![![1, 0, 2], ![0, 1, 2], ![2, 1, 0], ![1, 0, 2], ![2, 1, 0], ![2, 1, 0]],
    ![![1, 0, 2], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0], ![2, 1, 0], ![2, 1, 0]],
    ![![1, 2, 0], ![0, 2, 1], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0], ![2, 0, 1]],
    ![![1, 2, 0], ![0, 2, 1], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0], ![2, 1, 0]],
    ![![2, 0, 1], ![2, 0, 1], ![0, 1, 2], ![2, 0, 1], ![1, 0, 2], ![2, 0, 1]],
    ![![2, 0, 1], ![2, 0, 1], ![0, 2, 1], ![2, 0, 1], ![1, 0, 2], ![2, 0, 1]],
    ![![2, 0, 1], ![2, 1, 0], ![0, 1, 2], ![2, 1, 0], ![1, 0, 2], ![2, 1, 0]],
    ![![2, 0, 1], ![2, 1, 0], ![0, 1, 2], ![2, 1, 0], ![1, 2, 0], ![2, 1, 0]],
    ![![2, 1, 0], ![2, 0, 1], ![0, 2, 1], ![2, 1, 0], ![1, 2, 0], ![2, 0, 1]],
    ![![2, 1, 0], ![2, 0, 1], ![0, 2, 1], ![2, 1, 0], ![1, 2, 0], ![2, 1, 0]]]

private theorem mergerAction_bijective : ∀ i : Fin 24, Function.Bijective (mergerAction i) := by decide +kernel
private theorem mergerLabels_bijective : ∀ i : Fin 24, ∀ j : Fin 6, Function.Bijective (mergerLabelRows i j) := by decide +kernel
private def mergerPerm (i : Fin 24) : Equiv.Perm (Fin 6) := Equiv.ofBijective (mergerAction i) (mergerAction_bijective i)
private def mergerLabels (i : Fin 24) (j : Fin 6) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (mergerLabelRows i j) (mergerLabels_bijective i j)
private theorem merger_transport : ∀ i : Fin 24, ∀ j : Fin 6,
    mergerAllocation j ∘ allPartyPermutations i = mergerLabels i j ∘ mergerAllocation (mergerPerm i j) := by decide +kernel

private lemma cut_entropy_permutation (i : Fin 24) (j : Cut4) (ψ : (Fin 4 → ZMod 3) → ℂ) :
    SPrime 3 3 2 (cutAllocation j) (permuteState (allPartyPermutations i) ψ) =
      SPrime 3 3 2 (cutAllocation (cutAction i j)) ψ := by
  change SPrime 3 3 2 (cutAllocation j) (reindexState (allPartyPermutations i) ψ) = _
  rw [SPrime_reindex, cut_transport, SPrime_party_permutation]

private lemma gm_permutation (i : Fin 24) (a : ℝ) (ψ : (Fin 4 → ZMod 3) → ℂ) :
    GM4Prime 3 3 a id (permuteState (allPartyPermutations i) ψ) = GM4Prime 3 3 a id ψ := by
  have hfull : SPrime 3 3 4 id (permuteState (allPartyPermutations i) ψ) = SPrime 3 3 4 id ψ := by
    change SPrime 3 3 4 id (reindexState (allPartyPermutations i) ψ) = _
    rw [SPrime_reindex]
    simpa only [Function.comp_id, Function.id_comp] using SPrime_party_permutation (allPartyPermutations i) id ψ
  have hmer : (∑ j : Fin 6, SPrime 3 3 3 (mergerAllocation j) (permuteState (allPartyPermutations i) ψ)) =
      ∑ j : Fin 6, SPrime 3 3 3 (mergerAllocation j) ψ := by
    calc
      _ = ∑ j : Fin 6, SPrime 3 3 3 (mergerAllocation (mergerPerm i j)) ψ := by
        apply Finset.sum_congr rfl
        intro j _
        change SPrime 3 3 3 (mergerAllocation j) (reindexState (allPartyPermutations i) ψ) = _
        rw [SPrime_reindex, merger_transport, SPrime_party_permutation]
      _ = _ := Equiv.sum_comp (mergerPerm i) (fun j : Fin 6 => SPrime 3 3 3 (mergerAllocation j) ψ)
  have hsingle : (∑ j : Fin 4, SPrime 3 3 2 (cutAllocation j.castSucc.castSucc.castSucc)
      (permuteState (allPartyPermutations i) ψ)) =
      ∑ j : Fin 4, SPrime 3 3 2 (cutAllocation j.castSucc.castSucc.castSucc) ψ := by
    calc
      _ = ∑ j : Fin 4, SPrime 3 3 2 (cutAllocation (singlePerm i j).castSucc.castSucc.castSucc) ψ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [cut_entropy_permutation, cut_single]
      _ = _ := Equiv.sum_comp (singlePerm i) (fun j : Fin 4 => SPrime 3 3 2 (cutAllocation j.castSucc.castSucc.castSucc) ψ)
  have hpair : (∑ j : Fin 3, SPrime 3 3 2 (cutAllocation ⟨4+j.val, by omega⟩)
      (permuteState (allPartyPermutations i) ψ)) =
      ∑ j : Fin 3, SPrime 3 3 2 (cutAllocation ⟨4+j.val, by omega⟩) ψ := by
    calc
      _ = ∑ j : Fin 3, SPrime 3 3 2 (cutAllocation ⟨4+(pairPerm i j).val, by omega⟩) ψ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [cut_entropy_permutation, cut_pair]
      _ = _ := Equiv.sum_comp (pairPerm i) (fun j : Fin 3 => SPrime 3 3 2 (cutAllocation ⟨4 + j.val, by omega⟩) ψ)
  simp only [GM4Prime, I3Prime, Function.comp_id]
  rw [hfull, hmer, hsingle, hpair]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma cut_average (coeff f : Cut4 → ℝ) :
    (∑ i : Fin 24, ∑ j : Cut4, coeff j * f (cutAction i j)) =
      6 * (∑ j : Fin 4, coeff j.castSucc.castSucc.castSucc) *
        (∑ j : Fin 4, f j.castSucc.castSucc.castSucc) +
      8 * (∑ j : Fin 3, coeff ⟨4+j.val, by omega⟩) *
        (∑ j : Fin 3, f ⟨4+j.val, by omega⟩) := by
  simp [Fin.sum_univ_succ, cutAction]
  ring

/-- No real convention or state-independent labelled seven-cut vector works on all actual qutrit stabilizers. -/
theorem result : ¬ claim := by
  rintro ⟨a, coeff, hclaim⟩
  let α := (∑ j : Fin 4, coeff j.castSucc.castSucc.castSucc) / 4
  let β := (∑ j : Fin 3, coeff ⟨4+j.val, by omega⟩) / 3
  have havg (ψ : (Fin 4 → ZMod 3) → ℂ) (hp : IsPurePrimePauliStabilizer 3 ψ)
      (hn : ∑ x, ‖ψ x‖ ^ 2 = 1) :
      GM4Prime 3 3 a id ψ = α * (∑ j : Fin 4, SPrime 3 3 2 (cutAllocation j.castSucc.castSucc.castSucc) ψ) +
        β * (∑ j : Fin 3, SPrime 3 3 2 (cutAllocation ⟨4+j.val, by omega⟩) ψ) := by
    have he (i : Fin 24) := hclaim (permuteState (allPartyPermutations i) ψ)
      (pauli_reindex (allPartyPermutations i) ψ hp) (by
        change (∑ x, ‖reindexState (allPartyPermutations i) ψ x‖ ^ 2) = 1
        refine Eq.trans ?_ hn
        let e : (Fin 4 → ZMod 3) ≃ (Fin 4 → ZMod 3) :=
          Equiv.arrowCongr (allPartyPermutations i).symm (Equiv.refl (ZMod 3))
        refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x _ y _ h; exact e.injective h
        · intro y _
          exact ⟨e.symm y, Finset.mem_univ _, e.apply_symm_apply y⟩
        · intro x _; rfl)
    have hsum := congrArg (fun f : Fin 24 → ℝ => ∑ i, f i) (funext he)
    simp_rw [gm_permutation, cut_entropy_permutation] at hsum
    rw [cut_average coeff (fun j => SPrime 3 3 2 (cutAllocation j) ψ)] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    apply mul_left_cancel₀ (show (24 : ℝ) ≠ 0 by norm_num)
    calc
      _ = _ := hsum
      _ = _ := by dsimp [α, β]; ring
  have hb := havg bellState bellState_pauli bellState_normalized
  have hg := havg ghzState ghzState_pauli ghzState_normalized
  have hc := havg cycleState cycleState_pauli cycleState_normalized
  rw [bell_gm] at hb
  rw [ghz_gm] at hg
  rw [cycle_gm] at hc
  simp_rw [bellState_entropies.2.2] at hb
  simp_rw [ghzState_entropies.2.2] at hg
  simp_rw [cycleState_entropies.2.2.1, cycleState_entropies.2.2.2] at hc
  norm_num [Fin.sum_univ_succ] at hb hg hc
  have hz : Real.log 3 = 0 := by
    linear_combination -9 * hg - (9 / 2 : ℝ) * hc + 27 * hb
  have hp := (nativeZ_positive cycleEdges cycleVertices (n := 3) (k := 4)).1
  have hreal : ((3 : ℂ) ^ 40)⁻¹ = ((((3 : ℝ) ^ 40)⁻¹ : ℝ) : ℂ) := by simp
  have hv : (nativeZ 3 3 4 cycleVertices (graphState cycleEdges)).re =
      ((3 : ℝ) ^ 40)⁻¹ := by
    rw [nativeZ_rank, cycle_rank]
    simpa only [Nat.cast_ofNat, Complex.ofReal_natCast, Complex.ofReal_ofNat,
      Complex.ofReal_re] using congrArg Complex.re hreal
  have hlt : (nativeZ 3 3 4 cycleVertices (graphState cycleEdges)).re < 1 := by
    rw [hv]
    norm_num
  have hzero : Real.log (nativeZ 3 3 4 cycleVertices (graphState cycleEdges)).re = 0 := by
    rw [hv, Real.log_inv, Real.log_pow, hz]
    ring
  exact (Real.log_neg hp hlt).ne hzero

end D5.S3.Quantum.Entanglement.QutritLabelledCutObstruction
