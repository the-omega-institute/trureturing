/- GID: D5/S3/Geometry/AngularReadouts/ExactOneCommonSignCertificate
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneCommonSignCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed-width matching, bounded ranks and signs give a locally verifiable certificate that no positive rational choice cancels the geometric coordinate sum. Construction and checking include empty and malformed cases. -/
import D5.S3.Geometry.AngularReadouts.ExactOneAlternatingParity
import D5.S3.Geometry.AngularReadouts.SignedRankCertificate

namespace D5.S3.Geometry.AngularReadouts.ExactOneCommonSignCertificate
open ExactOneAlternatingParity ExactOneSignedCancellation ExactOneMatchingSupport SignedMatchingIsolation
open SignedRankCertificate
set_option autoImplicit false

def rowWidth (n : ℕ) := n.log2+1
def rankWidth (n : ℕ) := (2*n).log2+1
abbrev Raw (n : ℕ) := Fin n → BitVec (rowWidth n) × BitVec (rankWidth n) × Bool

def bits (n : ℕ) := n*(rowWidth n+rankWidth n+1)

private theorem fits (n : ℕ) : n<2^(n.log2+1) := by
  by_cases zero : n=0
  · simp [zero]
  · exact (Nat.log2_lt zero).mp (by omega)

def pack {n : ℕ} (p : Fin n → Fin n) (C : Labels n) : Raw n := fun i =>
  (BitVec.ofNatLT (p i).val ((p i).isLt.trans (fits n)),
   BitVec.ofNatLT (C i).1.val (by have h := (C i).1.isLt; have := fits (2*n); unfold rankWidth; omega),
   (C i).2)

def InRange {n : ℕ} (c : Raw n) := ∀ i, (c i).1.toNat<n ∧ (c i).2.1.toNat ≤ 2*n
instance {n : ℕ} (c : Raw n) : Decidable (InRange c) := by unfold InRange; infer_instance

def row {n : ℕ} {c : Raw n} (h : InRange c) (i : Fin n) : Fin n := ⟨(c i).1.toNat,(h i).1⟩
def labels {n : ℕ} {c : Raw n} (h : InRange c) (i : Fin n) : Fin (2*n+1) × Bool :=
  (⟨(c i).2.1.toNat,Nat.lt_succ_of_le (h i).2⟩,(c i).2.2)

def verify {n : ℕ} (E neg : Edges n) (c : Raw n) : Bool :=
  if h : InRange c then
    let f := row h
    decide (∀ i j, f i=f j → i=j) && decide (∀ j, E (f j) j=true) &&
      SignedRankCertificate.check (arc E neg f) (labels h)
  else false

theorem verify_iff {n : ℕ} (E neg : Edges n) (c : Raw n) :
    verify E neg c=true ↔ ∃ h : InRange c, Function.Injective (row h) ∧
      (∀ j, E (row h j) j=true) ∧ Local (arc E neg (row h)) (labels h) := by
  by_cases h : InRange c <;> simp [verify,h,Function.Injective,SignedRankCertificate.check_iff,and_assoc]

/-- The bounds are forced by construction and every packed field reads back exactly. -/
theorem pack_verify {n : ℕ} (E neg : Edges n) (p : Perm n) (ok : Supported E p) (C : Labels n) :
    verify E neg (pack p C)=true ↔ Local (arc E neg p) C := by
  have h : InRange (pack p C) := fun i => ⟨(p i).isLt,Nat.le_of_lt_succ (C i).1.isLt⟩
  rw [verify_iff]
  exact ⟨fun ⟨_,_,_,localOK⟩ => localOK,fun localOK => ⟨h,p.injective,ok,localOK⟩⟩

def generate {n : ℕ} (E neg : Edges n) (f : Fin n → Fin n) : Raw n :=
  pack f (certificate (arc E neg f))

theorem generated_iff {n : ℕ} (E neg : Edges n) (p : Perm n) (ok : Supported E p) :
    verify E neg (generate E neg p)=true ↔ ¬ Mixed E neg := by
  rw [generate,pack_verify E neg p ok,←parity_iff E neg p ok]
  exact ⟨SignedRankCertificate.sound,SignedRankCertificate.complete _⟩

theorem certified {n : ℕ} (E neg : Edges n) :
    (∃ c : Raw n, verify E neg c=true) ↔ (∃ p, Feasible E p) ∧ ¬ Mixed E neg := by
  constructor
  · rintro ⟨c,pass⟩
    obtain ⟨h,inj,edges,localOK⟩ := (verify_iff E neg c).mp pass
    let p : Perm n := Equiv.ofBijective (row h) ⟨inj,Finite.surjective_of_injective inj⟩
    have ok : Supported E p := edges
    exact ⟨(decision E).mpr ⟨p,ok⟩,fun mixed => SignedRankCertificate.sound localOK ((parity_iff E neg p ok).mpr mixed)⟩
  · rintro ⟨yes,same⟩
    obtain ⟨p,ok⟩ := (decision E).mp yes
    exact ⟨generate E neg p,(generated_iff E neg p ok).mpr same⟩

theorem geometric {n : ℕ} (E neg : Edges n) :
    (∃ c : Raw n, verify E neg c=true) ↔ ¬ ∃ w : Matrix (Fin n) (Fin n) ℚ, (∀ i j, 0<w i j) ∧
      ExactOneMatchingWeights.total E (signed neg w)=0 := by
  rw [certified,cancellation_iff]
  tauto

theorem bit_count (n : ℕ) : bits n = n*(n.log2+(2*n).log2+3) := by unfold bits rowWidth rankWidth; ring

end D5.S3.Geometry.AngularReadouts.ExactOneCommonSignCertificate
