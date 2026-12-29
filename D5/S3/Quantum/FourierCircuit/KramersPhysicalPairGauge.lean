/- GID: D5/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersPhysicalPairGauge
   mirror-E: none(waiver:physical-pair-phase-factorization)
   anchors: []
   utility: none
   digest: Constructive unit complex row/column determinant-phase criterion for physical paired blocks and common family gauge. -/
import D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Complex
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.KramersPhysicalPairGauge
open D5.S3.Quantum.FourierCircuit.KramersSharedNormalIncidentBridge

private theorem unit_mul_conj (z : ℂ) (hz : normSq z=1) : z*conj z=1 := by
  rw [Complex.mul_conj,hz]
  norm_num

private theorem unit_conj_mul (z : ℂ) (hz : normSq z=1) : conj z*z=1 := by
  rw [mul_comm,unit_mul_conj z hz]

private theorem unit_ne_zero (z : ℂ) (hz : normSq z=1) : z≠0 := by
  intro h
  rw [h,Complex.normSq_zero] at hz
  norm_num at hz

/-- Multiplicative rank-one for each transition's determinant-phase matrix. -/
def PhaseRankOne {K I J : Type} (P : K→I→J→ℂ) (i0 : I) (j0 : J) : Prop :=
  ∀ k i j, P k i j*P k i0 j0=P k i j0*P k i0 j

/-- Equality of normalized physical row signatures across transitions. -/
def CommonRowSignature {K I J : Type} (P : K→I→J→ℂ) (k0 : K) (i0 : I) (j0 : J) : Prop :=
  ∀ k i, P k i j0*P k0 i0 j0=P k0 i j0*P k i0 j0

/-- One common row phase and independently chosen column phases. -/
def FamilyPhaseGauge {K I J : Type} (P : K→I→J→ℂ) : Prop :=
  ∃ (L : I→ℂ) (R : K→J→ℂ),
    (∀ i, normSq (L i)=1) ∧ (∀ k j, normSq (R k j)=1) ∧
    ∀ k i j, L i*R k j*P k i j=1

theorem family_phase_gauge_iff {K I J : Type} (P : K→I→J→ℂ)
    (k0 : K) (i0 : I) (j0 : J) (hP : ∀ k i j, normSq (P k i j)=1) :
    FamilyPhaseGauge P ↔ PhaseRankOne P i0 j0 ∧ CommonRowSignature P k0 i0 j0 := by
  constructor
  · rintro ⟨L,R,hL,hR,hG⟩
    have hf (k : K) (i : I) (j : J) :
        P k i j=conj (L i)*conj (R k j) := by
      calc
        P k i j=(conj (L i)*L i)*(conj (R k j)*R k j)*P k i j := by
          rw [unit_conj_mul _ (hL i),unit_conj_mul _ (hR k j)]
          ring
        _=conj (L i)*conj (R k j)*(L i*R k j*P k i j) := by ring
        _=conj (L i)*conj (R k j) := by rw [hG,mul_one]
    constructor
    · intro k i j
      simp only [hf]
      ring
    · intro k i
      simp only [hf]
      ring
  · rintro ⟨hRank,hSig⟩
    let L : I→ℂ := fun i => P k0 i0 j0*conj (P k0 i j0)
    let R : K→J→ℂ := fun k j => conj (P k i0 j)
    have hrow (k : K) (i : I) : L i*P k i j0=P k i0 j0 := by
      dsimp [L]
      calc
        _=conj (P k0 i j0)*(P k i j0*P k0 i0 j0) := by ring
        _=conj (P k0 i j0)*(P k0 i j0*P k i0 j0) := by rw [hSig k i]
        _=_ := by rw [←mul_assoc,unit_conj_mul _ (hP k0 i j0),one_mul]
    have hall (k : K) (i : I) (j : J) : L i*P k i j=P k i0 j := by
      calc
        _=(conj (P k i0 j0)*P k i0 j0)*(L i*P k i j) := by
          rw [unit_conj_mul _ (hP k i0 j0),one_mul]
        _=conj (P k i0 j0)*(L i*(P k i j*P k i0 j0)) := by ring
        _=conj (P k i0 j0)*(L i*(P k i j0*P k i0 j)) := by rw [hRank k i j]
        _=conj (P k i0 j0)*((L i*P k i j0)*P k i0 j) := by ring
        _=_ := by rw [hrow,←mul_assoc,unit_conj_mul _ (hP k i0 j0),one_mul]
    refine ⟨L,R,?_,?_,?_⟩
    · intro i
      simp [L,Complex.normSq_mul,Complex.normSq_conj,hP]
    · intro k j
      simp [R,Complex.normSq_conj,hP]
    · intro k i j
      calc
        _=R k j*(L i*P k i j) := by ring
        _=1 := by rw [hall]; exact unit_conj_mul _ (hP k i0 j)

structure UnitPhysicalBlocks (K I J : Type) where
  a : K→I→J→ℂ
  b : K→I→J→ℂ
  c : K→I→J→ℂ
  d : K→I→J→ℂ
  a_unit : ∀ k i j, normSq (a k i j)=1
  b_unit : ∀ k i j, normSq (b k i j)=1
  c_unit : ∀ k i j, normSq (c k i j)=1
  d_unit : ∀ k i j, normSq (d k i j)=1

def determinantPhase {K I J : Type} (H : UnitPhysicalBlocks K I J) : K→I→J→ℂ :=
  fun k i j => H.a k i j*H.d k i j

def BlockHadamardSigns {K I J : Type} (H : UnitPhysicalBlocks K I J) : Prop :=
  ∀ k i j, H.a k i j*H.d k i j= -(H.b k i j*H.c k i j)

/-- Actual ray rephase: first row/column phases chosen 1 and the second
row/column phases L,R, respectively. Complex blocks are then the literal
quaternion form with top components a and b R. -/
def PhysicalBlockGauge {K I J : Type} (H : UnitPhysicalBlocks K I J) : Prop :=
  ∃ (L : I→ℂ) (R : K→J→ℂ),
    (∀ i, normSq (L i)=1) ∧ (∀ k j, normSq (R k j)=1) ∧
    ∀ k i j, L i*H.c k i j= -(conj (H.b k i j*R k j)) ∧
             L i*R k j*H.d k i j=conj (H.a k i j)

theorem physical_block_gauge_iff {K I J : Type} (H : UnitPhysicalBlocks K I J)
    (k0 : K) (i0 : I) (j0 : J) :
    PhysicalBlockGauge H ↔ BlockHadamardSigns H ∧
      PhaseRankOne (determinantPhase H) i0 j0 ∧
      CommonRowSignature (determinantPhase H) k0 i0 j0 := by
  have hP (k : K) (i : I) (j : J) : normSq (determinantPhase H k i j)=1 := by
    simp [determinantPhase,Complex.normSq_mul,H.a_unit,H.d_unit]
  rw [← family_phase_gauge_iff _ k0 i0 j0 hP]
  constructor
  · rintro ⟨L,R,hL,hR,hG⟩
    have hAD (k : K) (i : I) (j : J) : L i*R k j*(H.a k i j*H.d k i j)=1 := by
      calc
        _=H.a k i j*(L i*R k j*H.d k i j) := by ring
        _=_ := by rw [(hG k i j).2,unit_mul_conj _ (H.a_unit k i j)]
    refine ⟨?_, ⟨L,R,hL,hR,hAD⟩⟩
    intro k i j
    have hBC : L i*R k j*(H.b k i j*H.c k i j)= -1 := by
      calc
        _=(H.b k i j*R k j)*(L i*H.c k i j) := by ring
        _=_ := by
          rw [(hG k i j).1,mul_neg,unit_mul_conj]
          simp [Complex.normSq_mul,H.b_unit,hR]
    apply mul_left_cancel₀ (mul_ne_zero (unit_ne_zero _ (hL i)) (unit_ne_zero _ (hR k j)))
    rw [hAD,mul_neg,hBC,neg_neg]
  · rintro ⟨hSigns, L,R,hL,hR,hG⟩
    refine ⟨L,R,hL,hR,?_⟩
    intro k i j
    have hAD := hG k i j
    change L i*R k j*(H.a k i j*H.d k i j)=1 at hAD
    have hb : normSq (H.b k i j*R k j)=1 := by
      simp [Complex.normSq_mul,H.b_unit,hR]
    constructor
    · apply mul_left_cancel₀ (unit_ne_zero _ hb)
      calc
        _=L i*R k j*(H.b k i j*H.c k i j) := by ring
        _= -(L i*R k j*(H.a k i j*H.d k i j)) := by
          have h : H.b k i j*H.c k i j= -(H.a k i j*H.d k i j) := by
            rw [hSigns k i j,neg_neg]
          rw [h,mul_neg]
        _= -1 := by rw [hAD]
        _=_ := by rw [mul_neg,unit_mul_conj _ hb]
    · apply mul_left_cancel₀ (unit_ne_zero _ (H.a_unit k i j))
      calc
        _=L i*R k j*(H.a k i j*H.d k i j) := by ring
        _=1 := hAD
        _=_ := (unit_mul_conj _ (H.a_unit k i j)).symm

theorem actual_quaternion_block_attachment {K I J : Type} (M : UnitPhysicalBlocks K I J)
    (h : PhysicalBlockGauge M) :
    ∃ (L : I→ℂ) (R : K→J→ℂ) (q : K→I→J→H),
      (∀ i, normSq (L i)=1) ∧ (∀ k j, normSq (R k j)=1) ∧
      ∀ k i j, alpha (q k i j)=M.a k i j ∧ beta (q k i j)=M.b k i j*R k j ∧
        L i*M.c k i j= -(conj (beta (q k i j))) ∧
        L i*R k j*M.d k i j=conj (alpha (q k i j)) ∧
        Quaternion.normSq (q k i j)=2 := by
  obtain ⟨L,R,hL,hR,hG⟩ := h
  let q : K→I→J→H := fun k i j => qOf (M.a k i j) (M.b k i j*R k j)
  refine ⟨L,R,q,hL,hR,?_⟩
  intro k i j
  simp only [q,alpha_qOf,beta_qOf]
  refine ⟨trivial,trivial,(hG k i j).1,(hG k i j).2,?_⟩
  rw [normSq_components,alpha_qOf,beta_qOf,Complex.normSq_mul,M.a_unit,M.b_unit,hR]
  norm_num

/-- Unrestricted actual row/column ray rephases, before canonicalizing
the pair products. No mixing of either row or column ray is permitted. -/
def FullRayPhaseGauge {K I J : Type} (M : UnitPhysicalBlocks K I J) : Prop :=
  ∃ (l0 l1 : I→ℂ) (r0 r1 : K→J→ℂ),
    (∀ i, normSq (l0 i)=1) ∧ (∀ i, normSq (l1 i)=1) ∧
    (∀ k j, normSq (r0 k j)=1) ∧ (∀ k j, normSq (r1 k j)=1) ∧
    ∀ k i j, l1 i*M.c k i j*r0 k j= -(conj (l0 i*M.b k i j*r1 k j)) ∧
             l1 i*M.d k i j*r1 k j=conj (l0 i*M.a k i j*r0 k j)

theorem full_ray_phase_gauge_iff {K I J : Type} (M : UnitPhysicalBlocks K I J) :
    FullRayPhaseGauge M ↔ PhysicalBlockGauge M := by
  constructor
  · rintro ⟨l0,l1,r0,r1,hl0,hl1,hr0,hr1,hG⟩
    refine ⟨fun i=>l0 i*l1 i,fun k j=>r0 k j*r1 k j,?_,?_,?_⟩
    · intro i
      simp [Complex.normSq_mul,hl0,hl1]
    · intro k j
      simp [Complex.normSq_mul,hr0,hr1]
    · intro k i j
      have h0:=unit_mul_conj _ (hl0 i)
      have h1:=unit_mul_conj _ (hr0 k j)
      constructor
      · calc
          _=(l0 i*l1 i*M.c k i j)*(r0 k j*conj (r0 k j)) := by rw [h1,mul_one]
          _=l0 i*conj (r0 k j)*(l1 i*M.c k i j*r0 k j) := by ring
          _=l0 i*conj (r0 k j)*(-(conj (l0 i*M.b k i j*r1 k j))) := by rw [(hG k i j).1]
          _= -(conj (M.b k i j*(r0 k j*r1 k j)))*(l0 i*conj (l0 i)) := by
            simp only [map_mul]
            ring
          _=_ := by rw [h0,mul_one]
      · calc
          _=l0 i*r0 k j*(l1 i*M.d k i j*r1 k j) := by ring
          _=l0 i*r0 k j*conj (l0 i*M.a k i j*r0 k j) := by rw [(hG k i j).2]
          _=conj (M.a k i j)*(l0 i*conj (l0 i))*(r0 k j*conj (r0 k j)) := by
            simp only [map_mul]
            ring
          _=_ := by rw [h0,h1]; ring
  · rintro ⟨L,R,hL,hR,hG⟩
    refine ⟨fun _=>1,L,fun _ _=>1,R,?_,hL,?_,hR,?_⟩
    · intro i
      norm_num
    · intro k j
      norm_num
    · intro k i j
      constructor
      · simpa using (hG k i j).1
      · rw [one_mul,mul_one]
        calc
          _=L i*R k j*M.d k i j := by ring
          _=_ := (hG k i j).2

theorem full_ray_phase_criterion {K I J : Type} (M : UnitPhysicalBlocks K I J)
    (k0 : K) (i0 : I) (j0 : J) :
    FullRayPhaseGauge M ↔ BlockHadamardSigns M ∧
      PhaseRankOne (determinantPhase M) i0 j0 ∧
      CommonRowSignature (determinantPhase M) k0 i0 j0 := by
  rw [full_ray_phase_gauge_iff,physical_block_gauge_iff _ k0 i0 j0]

end D5.S3.Quantum.FourierCircuit.KramersPhysicalPairGauge
#print axioms D5.S3.Quantum.FourierCircuit.KramersPhysicalPairGauge.family_phase_gauge_iff
#print axioms D5.S3.Quantum.FourierCircuit.KramersPhysicalPairGauge.physical_block_gauge_iff
#print axioms D5.S3.Quantum.FourierCircuit.KramersPhysicalPairGauge.actual_quaternion_block_attachment

#print axioms D5.S3.Quantum.FourierCircuit.KramersPhysicalPairGauge.full_ray_phase_gauge_iff
#print axioms D5.S3.Quantum.FourierCircuit.KramersPhysicalPairGauge.full_ray_phase_criterion
