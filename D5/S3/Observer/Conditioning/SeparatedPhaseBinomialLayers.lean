/- GID: D5/S3/Observer/Conditioning/SeparatedPhaseBinomialLayers
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SeparatedPhaseBinomialLayers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-level circle phases with no vanishing multiple through four occupy at most 127 of every eight-bit slice, and a strict majority fits into adjacent Hamming layers. -/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers

abbrev Phase := AddCircle (1 : ℝ)

/-- The phases at Hamming weight k have common value origin+k·contrast. -/
structure Trial where
  origin : Phase
  contrast : Phase

/-- A layer is eligible when its prediction belongs to the two allowed target levels. -/
def eligible (t : Trial) (k : ℕ) : Bool := by
  classical
  exact decide (t.origin + k • t.contrast = 0 ∨ t.origin + k • t.contrast = t.contrast)

/-- Count eligible vertices by splitting a Boolean cube along one coordinate at a time. -/
def binomialMass (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => (p s).toNat
  | n+1, s => binomialMass p n s + binomialMass p n (s+1)

/-- The allowed levels include each prediction at most once, regardless of its assigned role. -/
def mass (t : Trial) (n s : ℕ) : ℕ := binomialMass (eligible t) n s

/-- The first four positive integer multiples do not vanish. -/
def separation (t : Trial) : Prop :=
  ∀ k : ℤ, 1 ≤ k → k ≤ 4 → k • t.contrast ≠ 0

private theorem separated (t : Trial) (h : separation t) (s d : ℕ)
    (hd : d = 2 ∨ d = 3) (first : eligible t s = true) : eligible t (s+d) ≠ true := by
  intro second
  simp only [eligible,decide_eq_true_eq] at first second
  have label {v : Phase} (hv : v=0 ∨ v=t.contrast) :
      ∃ a : ℤ, (a=0 ∨ a=1) ∧ v=a • t.contrast := by
    rcases hv with h0|h1
    · exact ⟨0,Or.inl rfl,by simpa using h0⟩
    · exact ⟨1,Or.inr rfl,by simpa using h1⟩
  obtain ⟨a,ha,fa⟩ := label first
  obtain ⟨b,hb,fb⟩ := label second
  rw [add_nsmul,←add_assoc,fa] at fb
  have dlo : 2 ≤ (d:ℤ) ∧ (d:ℤ) ≤ 3 := by rcases hd with rfl|rfl <;> decide
  apply h (a+d-b) (by omega) (by omega)
  rw [sub_smul,add_smul,natCast_zsmul,fb,sub_self]

private def windowWeight (v : Fin 9 → Bool) (k : ℕ) : Bool := v ⟨k%9,Nat.mod_lt k (by decide)⟩

private def validWindow (v : Fin 9 → Bool) : Prop :=
  ∀ i j : Fin 9, v i = true → v j = true → j.val ≠ i.val+2 ∧ j.val ≠ i.val+3

private def shortWindow (v : Fin 9 → Bool) (m : Fin 8) : Prop :=
  ∀ i j : Fin 9, i.val ≤ m.val → j.val ≤ m.val → v i = true → v j = true → j.val ≤ i.val+1

private instance (v : Fin 9 → Bool) : Decidable (validWindow v) := by
  unfold validWindow
  infer_instance

private instance (v : Fin 9 → Bool) (m : Fin 8) : Decidable (shortWindow v m) := by
  unfold shortWindow
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem window_certificate :
    ∀ v : Fin 9 → Bool, validWindow v →
      binomialMass (windowWeight v) 8 0 ≤ 127 ∧
      ∀ m : Fin 8, 2^m.val < 2*binomialMass (windowWeight v) m.val 0 → shortWindow v m := by
  decide +kernel

private theorem transfer (p q : ℕ → Bool) (n a b : ℕ)
    (agree : ∀ j ≤ n, p (a+j) = q (b+j)) : binomialMass p n a = binomialMass q n b := by
  induction n generalizing a b with
  | zero => simpa [binomialMass] using congrArg Bool.toNat (agree 0 le_rfl)
  | succ n ih =>
    simp only [binomialMass]
    congr 1
    · exact ih a b fun j hj => agree j (by omega)
    · apply ih
      intro j hj
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using agree (j+1) (by omega)

private theorem local_window (t : Trial) (sep : separation t) (s : ℕ) :
    ∃ v : Fin 9 → Bool, validWindow v ∧
      (∀ i : Fin 9, v i = eligible t (s+i.val)) ∧
      ∀ n ≤ 8, mass t n s = binomialMass (windowWeight v) n 0 := by
  let v := fun i : Fin 9 => eligible t (s+i.val)
  refine ⟨v,?_,fun _ => rfl,?_⟩
  · intro i j hi hj
    have clash (d : ℕ) (hd : d=2 ∨ d=3) (eq : j.val=i.val+d) : False := by
      apply separated t sep (s+i.val) d hd hi
      simpa [v,eq,Nat.add_assoc] using hj
    exact ⟨clash 2 (Or.inl rfl),clash 3 (Or.inr rfl)⟩
  · intro n hn
    apply transfer
    intro j hj
    simp [windowWeight,v,Nat.mod_eq_of_lt (show j<9 by omega)]

private theorem wide (t : Trial) (sep : separation t) (r s : ℕ) :
    mass t (8+r) s ≤ 127*2^r := by
  induction r generalizing s with
  | zero =>
    obtain ⟨v,valid,_,eq⟩ := local_window t sep s
    simpa [eq 8 le_rfl] using (window_certificate v valid).1
  | succ r ih =>
    have left := ih s
    have right := ih (s+1)
    change mass t (8+r) s + mass t (8+r) (s+1) ≤ _
    rw [pow_succ]
    omega

/-- The Boolean cube and the first Hamming layer of its phase sweep. -/
structure Observation where
  phases : Trial
  bits : ℕ
  start : ℕ

/-- Eligible addresses in the actual supplied phase sweep. -/
def count (o : Observation) : ℕ := mass o.phases o.bits o.start

/-- From eight active bits onward a two-level circle sweep accepts at most
127/256 of the addresses. A strict majority requires at most seven bits and
all eligible Hamming layers differ by at most one. -/
theorem phase_layer_concentration (o : Observation) (h : separation o.phases) :
    (8 ≤ o.bits → count o ≤ 127*2^(o.bits-8)) ∧
    (2^o.bits < 2*count o → o.bits ≤ 7 ∧
      ∀ i j : ℕ, i ≤ o.bits → j ≤ o.bits → eligible o.phases (o.start+i)=true →
        eligible o.phases (o.start+j)=true → j ≤ i+1) := by
  have large (hn : 8 ≤ o.bits) : count o ≤ 127*2^(o.bits-8) := by
    have lim := wide o.phases h (o.bits-8) o.start
    simpa only [show 8+(o.bits-8) = o.bits by omega,count] using lim
  refine ⟨large,?_⟩
  intro majority
  have small : o.bits ≤ 7 := by
    by_contra! bigger
    have lim := large bigger
    have p : 2^o.bits = 256*2^(o.bits-8) := by
      calc
        _ = 2^(8+(o.bits-8)) := by congr 1; omega
        _ = _ := by rw [pow_add];norm_num
    omega
  obtain ⟨v,valid,samples,eq⟩ := local_window o.phases h o.start
  have m : 2^o.bits < 2*binomialMass (windowWeight v) o.bits 0 := by
    simpa only [count,eq o.bits (by omega)] using majority
  have short := (window_certificate v valid).2 ⟨o.bits,by omega⟩ m
  refine ⟨small,?_⟩
  intro i j hi hj a b
  let I : Fin 9 := ⟨i,by omega⟩
  let J : Fin 9 := ⟨j,by omega⟩
  exact short I J hi hj ((samples I).trans a) ((samples J).trans b)

end D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers
