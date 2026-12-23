/- GID: D5/S3/Observer/Conditioning/SignedBlockProbes
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SignedBlockProbes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All ternary block responses identify the distinguished fibre, the underlying partition and the relative signs on each fibre. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.SignedBlockProbes

/-- Each labelled clock lies in one of three blocks. Block zero carries the distinguished role. -/
structure Partition (n : ℕ) where
  block : Fin n → Fin 3
  flip : Fin n → Bool

abbrev Probe (n : ℕ) := Fin n → ℤ
def ternary {n : ℕ} (h : Probe n) := ∀ i, h i = -1 ∨ h i = 0 ∨ h i = 1
private def sign (b : Bool) : ℤ := if b then -1 else 1
private theorem sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> decide
private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> decide

def coherent {n : ℕ} (p : Partition n) (h : Probe n) :=
  ∀ i j, p.block i = p.block j → sign (p.flip i) * h i = sign (p.flip j) * h j

def active {n : ℕ} (p : Partition n) (h : Probe n) :=
  ∃ i, p.block i = 0 ∧ h i ≠ 0

/-- Zero means incoherence within a block. For coherent probes the sign reports role activity. -/
def response {n : ℕ} (p : Partition n) (h : Probe n) : ℤ := by
  classical
  exact if coherent p h then (if active p h then -1 else 1) else 0

/-- The occupied fibres, their internal sign comparisons, and the labels in the distinguished fibre. -/
def sameData {n : ℕ} (p q : Partition n) : Prop :=
  (∀ i j, p.block i = p.block j ↔ q.block i = q.block j) ∧
  (∀ i j, p.block i = p.block j → (p.flip i = p.flip j ↔ q.flip i = q.flip j)) ∧
  (∀ i, p.block i = 0 ↔ q.block i = 0)

private def indicator {n : ℕ} (p : Partition n) (i : Fin n) (j : Fin n) : ℤ :=
  if p.block i = p.block j then sign (p.flip j) else 0

private theorem basis_ok {n : ℕ} (p : Partition n) (i : Fin n) :
    ternary (indicator p i) ∧ coherent p (indicator p i) := by
  constructor
  · intro j
    unfold indicator sign
    split
    · split <;> simp
    · simp
  · intro j k same
    by_cases member : p.block i = p.block j
    · have other := member.trans same
      simp only [indicator,ite_eq_left member,ite_eq_left other,sign_sq]
    · have other : p.block i ≠ p.block k := fun h => member (h.trans same.symm)
      simp [indicator,member,other]

private theorem nonzero_iff {n : ℕ} (p : Partition n) (h : Probe n) :
    response p h ≠ 0 ↔ coherent p h := by
  classical
  by_cases hc : coherent p h <;> by_cases ha : active p h <;> simp [response,hc,ha]

private theorem neg_iff {n : ℕ} (p : Partition n) (h : Probe n) (coh : coherent p h) :
    response p h = -1 ↔ active p h := by
  classical
  by_cases ha : active p h <;> simp [response,coh,ha]

private theorem basis_role {n : ℕ} (p : Partition n) (i : Fin n) :
    active p (indicator p i) ↔ p.block i=0 := by
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases same : p.block i=p.block j
    · exact same.trans hj
    · simp [indicator,same] at h
  · intro h
    exact ⟨i,h,by simp [indicator,sign_ne]⟩

private theorem inside {n : ℕ} (p q : Partition n)
    (agree : ∀ h, ternary h → response p h = response q h) (i j : Fin n)
    (qpair : q.block i=q.block j) : p.block i=p.block j := by
  have basis := basis_ok p i
  have valid := (nonzero_iff p _).mpr basis.2
  rw [agree _ basis.1] at valid
  have same := (nonzero_iff q _).mp valid i j qpair
  by_contra opposite
  simp [indicator,opposite,sign_ne] at same

private theorem pair_signs (a b c d : Bool)
    (h : sign c * sign a = sign d * sign b) : (a=b ↔ c=d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [sign]

private theorem forward {n : ℕ} (p q : Partition n)
    (agree : ∀ h, ternary h → response p h = response q h) : sameData p q := by
  have pair (i j : Fin n) : p.block i=p.block j ↔ q.block i=q.block j :=
    ⟨inside q p (fun h he => (agree h he).symm) i j,inside p q agree i j⟩
  refine ⟨pair,?_,?_⟩
  · intro i j same
    have basis := basis_ok p i
    have valid := (nonzero_iff p _).mpr basis.2
    rw [agree _ basis.1] at valid
    have equal := (nonzero_iff q _).mp valid i j ((pair i j).mp same)
    exact pair_signs _ _ _ _ (by simpa [indicator,same] using equal)
  · intro i
    have basis := basis_ok p i
    have valid := (nonzero_iff p _).mpr basis.2
    rw [agree _ basis.1] at valid
    have activity : active p (indicator p i) ↔ active q (indicator p i) := by
      rw [←neg_iff p _ basis.2,←neg_iff q _ ((nonzero_iff q _).mp valid),agree _ basis.1]
    rw [←basis_role p i,activity]
    constructor
    · rintro ⟨j,role,nonzero⟩
      by_cases h : p.block i=p.block j
      · exact ((pair i j).mp h).trans role
      · simp [indicator,h] at nonzero
    · intro role
      exact ⟨i,role,by simp [indicator,sign_ne]⟩

private theorem transfer (a b c d : Bool) (x y : ℤ) (relation : a=b ↔ c=d) :
    (sign a*x=sign b*y ↔ sign c*x=sign d*y) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [sign] <;> omega

private theorem backward {n : ℕ} (p q : Partition n) (eq : sameData p q) (h : Probe n) :
    response p h = response q h := by
  obtain ⟨pair,localSign,role⟩ := eq
  have match_ (i j : Fin n) (within : p.block i=p.block j) :=
    transfer _ _ _ _ (h i) (h j) (localSign i j within)
  have consistent : coherent p h ↔ coherent q h := by
    constructor
    · intro good i j same
      have h₀ := (pair i j).mpr same
      exact (match_ i j h₀).mp (good i j h₀)
    · intro good i j same
      exact (match_ i j same).mpr (good i j ((pair i j).mp same))
  have enabled : active p h ↔ active q h := by
    unfold active
    simp_rw [role]
  classical
  by_cases hp : coherent p h <;> by_cases ha : active p h <;> simp_all [response]

/-- A clock partition together with one submitted coefficient vector. -/
structure Reading where
  n : ℕ
  partition : Partition n
  probe : Probe n

def read (x : Reading) : ℤ := response x.partition x.probe

/-- The entire family of ternary readouts determines exactly the partition data. -/
def recoveryLaw {n : ℕ} (p q : Partition n) (r : Reading → ℤ) : Prop :=
  (∀ h, ternary h → r ⟨n,p,h⟩ = r ⟨n,q,h⟩) ↔ sameData p q

/-- Ternary probes distinguish two labelled signed partitions exactly when one of the
same-fibre relation, the relative signs, or the membership in the distinguished fibre differs. -/
theorem signed_partition_recovery (n : ℕ) (p q : Partition n) :
    recoveryLaw p q read := by
  exact ⟨forward p q,fun eq h _ => backward p q eq h⟩

end D5.S3.Observer.Conditioning.SignedBlockProbes
