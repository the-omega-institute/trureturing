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

private def Sparse (p : ℕ → Bool) : Prop :=
  ∀ i j, p i = true → p j = true → j≠i+2 ∧ j≠i+3

private theorem mass_mono (p q : ℕ → Bool) (n s : ℕ)
    (cover : ∀ i≤n, p (s+i)=true → q (s+i)=true) : binomialMass p n s ≤ binomialMass q n s := by
  induction n generalizing s with
  | zero =>
    have h := cover 0 (by omega)
    simp only [Nat.add_zero] at h
    change (p s).toNat≤(q s).toNat
    cases hp : p s <;> simp_all
  | succ n ih =>
    apply Nat.add_le_add (ih s fun i hi => cover i (by omega)) (ih (s+1) ?_)
    intro i hi
    simpa only [Nat.add_assoc,Nat.add_comm 1 i] using cover (i+1) (by omega)

private theorem no_pair (p : ℕ → Bool) (n s : ℕ)
    (no : ∀ i≤n, ¬(p (s+i)=true ∧ p (s+i+1)=true)) : binomialMass p (n+1) s ≤ 2^n := by
  induction n generalizing s with
  | zero =>
    have h := no 0 le_rfl
    simp only [Nat.add_zero] at h
    change (p s).toNat+(p (s+1)).toNat≤1
    cases hp : p s <;> cases hq : p (s+1) <;> simp_all
  | succ n ih =>
    have l := ih s fun i hi => no i (by omega)
    have r := ih (s+1) (by
      intro i hi
      simpa only [Nat.add_assoc,Nat.add_comm 1 i] using no (i+1) (by omega))
    change binomialMass p (n+1) s + binomialMass p (n+1) (s+1) ≤ _
    rw [pow_succ]
    omega

private theorem shift_mass (p : ℕ → Bool) (n start s : ℕ) :
    binomialMass (fun i => p (start+i)) n s = binomialMass p n (start+s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [binomialMass,ih,Nat.add_assoc]

private def envelope (a i : ℕ) := decide (i = a ∨ i = a + 1 ∨ i + 4 ≤ a ∨ a + 5 ≤ i)

private theorem cluster (p : ℕ → Bool) (sparse : Sparse p) (a : ℕ)
    (left : p a = true) (right : p (a + 1) = true) (i : ℕ) (hi : p i = true) : envelope a i = true := by
  have a₁ := sparse a i left hi; have a₂ := sparse i a hi left
  have b₁ := sparse (a + 1) i right hi; have b₂ := sparse i (a + 1) hi right
  unfold envelope; apply decide_eq_true
  omega

private theorem narrow (p : ℕ → Bool) (sp : Sparse p) (n : ℕ) (small : n ≤ 7)
    (maj : 2^n < 2*binomialMass p n 0) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n)
    (pi : p i = true) (pj : p j = true) : j ≤ i + 1 := by
  rcases n with _|n
  · omega
  have adj : ∃ a ≤ n, p a = true ∧ p (a + 1) = true := by
    by_contra! no
    have cap := no_pair p n 0 (by simpa using no)
    rw [pow_succ] at maj
    omega
  obtain ⟨a,ha,l,r⟩ := adj
  have cov := cluster p sp a l r
  have supp (k : ℕ) (hk : p k = true) := of_decide_eq_true (cov k hk)
  by_contra! wide
  have si := supp i pi; have sj := supp j pj
  have edge : 4 ≤ a ∨ a + 5 ≤ n + 1 := by omega
  have upper := mass_mono p (envelope a) (n + 1) 0 (by simpa using fun k (_ : k ≤ n + 1) => cov k)
  have cap : 2*binomialMass (envelope a) (n + 1) 0 ≤ 2^(n + 1) := by
    have bound : n ≤ 6 := by omega
    interval_cases n <;> interval_cases a <;> first | omega | decide
  omega

private theorem eight (p : ℕ → Bool) (sp : Sparse p) : binomialMass p 8 0 ≤ 127 := by
  have cap (i : ℕ) : (p i).toNat≤1 := by cases p i <;> decide
  have exclude (i j : ℕ) (dist : j=i+2 ∨ j=i+3) : (p i).toNat+(p j).toNat≤1 := by
    cases l : p i <;> cases r : p j <;> first | decide | have h := sp i j l r;omega
  have upper : binomialMass p 8 0 =
      (p 0).toNat+8*(p 1).toNat+28*(p 2).toNat+56*(p 3).toNat+70*(p 4).toNat+
        56*(p 5).toNat+28*(p 6).toNat+8*(p 7).toNat+(p 8).toNat := by
    simp only [binomialMass]; ring
  rw [upper]
  have c₀:=cap 0; have c₁:=cap 1; have c₂:=cap 2; have c₃:=cap 3; have c₄:=cap 4
  have c₅:=cap 5; have c₆:=cap 6; have c₇:=cap 7; have c₈:=cap 8
  have e₀₃:=exclude 0 3 (by decide); have e₁₃:=exclude 1 3 (by decide)
  have e₁₄:=exclude 1 4 (by decide); have e₂₄:=exclude 2 4 (by decide)
  have e₂₅:=exclude 2 5 (by decide); have e₃₅:=exclude 3 5 (by decide)
  have e₃₆:=exclude 3 6 (by decide); have e₄₆:=exclude 4 6 (by decide)
  have e₄₇:=exclude 4 7 (by decide); have e₅₇:=exclude 5 7 (by decide)
  have e₅₈:=exclude 5 8 (by decide)
  by_cases middle : (p 4).toNat=0 <;> by_cases left : (p 3).toNat=0 <;>
    by_cases right : (p 5).toNat=0 <;> omega

private theorem shift_sparse (t : Trial) (sep : separation t) (s : ℕ) :
    Sparse (fun i => eligible t (s+i)) := by
  intro i j l r
  have bad (d : ℕ) (hd : d=2 ∨ d=3) (eq : j=i+d) : False :=
    separated t sep (s+i) d hd l (by simpa [eq,Nat.add_assoc] using r)
  exact ⟨bad 2 (Or.inl rfl),bad 3 (Or.inr rfl)⟩

private theorem wide (t : Trial) (sep : separation t) (r s : ℕ) :
    mass t (8+r) s ≤ 127*2^r := by
  induction r generalizing s with
  | zero =>
    have cap := eight _ (shift_sparse t sep s)
    simpa only [shift_mass,Nat.add_zero,pow_zero,mul_one,mass] using cap
  | succ r ih =>
    have left := ih s; have right := ih (s+1)
    change mass t (8+r) s + mass t (8+r) (s+1) ≤ _
    rw [pow_succ];omega

/-- The Boolean cube and the first Hamming layer of its phase sweep. -/
structure Observation where
  phases : Trial
  bits : ℕ
  start : ℕ

/-- Eligible addresses in the actual supplied phase sweep. -/
def count (o : Observation) : ℕ := mass o.phases o.bits o.start

/-- The large-dimension bound and the layer restriction at a strict majority. -/
def concentrationLaw (o : Observation) (value : ℕ) : Prop :=
  (8 ≤ o.bits → value ≤ 127 * 2 ^ (o.bits - 8)) ∧
    (2 ^ o.bits < 2 * value → o.bits ≤ 7 ∧
      ∀ i j : ℕ, i ≤ o.bits → j ≤ o.bits → eligible o.phases (o.start+i) = true →
        eligible o.phases (o.start+j) = true → j ≤ i+1)

/-- From eight active bits onward a two-level circle sweep accepts at most
127/256 of the addresses. A strict majority requires at most seven bits and
all eligible Hamming layers differ by at most one. -/
theorem phase_layer_concentration (o : Observation) (h : separation o.phases) :
    concentrationLaw o (count o) := by
  unfold concentrationLaw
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
  refine ⟨small,?_⟩
  intro i j hi hj l r
  apply narrow _ (shift_sparse o.phases h o.start) o.bits small _ i j hi hj l r
  simpa only [shift_mass,Nat.add_zero,count,mass] using majority

end D5.S3.Observer.Conditioning.SeparatedPhaseBinomialLayers
