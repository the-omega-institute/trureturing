/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondTopEdgeSupport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondTopEdgeSupport
   mirror-E: none(waiver:literal-signed-diamond-sampler)
   anchors: []
   utility: none
   digest: Exact near-top coefficient support retains the correlated one-cap correction and separates it from the additive multi-cap sector. -/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondTopEdgeSupport

def IsThrough (x : ℕ) : Prop := x=0 ∨ x=3 ∨ x=4 ∨ x=5

def ThroughWord (n d : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length=n ∧ xs.sum=d ∧ ∀ x∈xs, IsThrough x

private theorem sum_zero_or_ge_three (xs : List ℕ)
    (h : ∀ x∈xs, IsThrough x) : xs.sum=0 ∨ 3≤xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.sum_cons]
    rcases hx with rfl|rfl|rfl|rfl <;> omega

private theorem sum_replicate_nat (n x : ℕ) :
    (List.replicate n x).sum=n*x := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem through_exists (n d : ℕ) (hd : 3≤d) (hn : d/3≤n) :
    ThroughWord n d := by
  let k := d/3
  let r := d%3
  have hk : 1≤k := by dsimp [k]; omega
  have hrr : r<3 := by dsimp [r]; omega
  have hd' : d=3*k+r := by dsimp [k,r]; omega
  refine ⟨(3+r)::(List.replicate (k-1) 3 ++ List.replicate (n-k) 0), ?_, ?_, ?_⟩
  · simp only [List.length_cons,List.length_append,List.length_replicate]
    change k≤n at hn
    omega
  · simp only [List.sum_cons,List.sum_append,sum_replicate_nat]
    omega
  · intro x hx
    simp only [List.mem_cons,List.mem_append,List.mem_replicate] at hx
    rcases hx with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · unfold IsThrough
      omega
    · simp [IsThrough]
    · simp [IsThrough]

theorem through_zero (n : ℕ) : ThroughWord n 0 :=
  ⟨List.replicate n 0, by simp, by simp,
    by intro x hx; rcases List.mem_replicate.mp hx with ⟨_,rfl⟩; simp [IsThrough]⟩

def Lone (n d : ℕ) : Prop :=
  1≤n ∧ ∃ c t : ℕ, (c=3 ∨ c=4 ∨ c=5) ∧ c+t=d ∧ ThroughWord (n-1) t

def Multi (n d : ℕ) : Prop :=
  ∃ k t : ℕ, 2≤k ∧ k≤n ∧ 5*k+t=d ∧ ThroughWord (n-k) t

/-- Deficit support of the one-cap sector, retaining the actual port-corrected
cap alphabet three, four, five. -/
theorem lone_supported (n d : ℕ) (h : d<3*n) : Lone n d ↔ 3≤d := by
  constructor
  · rintro ⟨_,c,t,hc,ht,_⟩
    rcases hc with rfl|rfl|rfl <;> omega
  · intro hd
    let k:=d/3
    let r:=d%3
    have hk : 1≤k := by dsimp [k]; omega
    have hkr : k<n := by dsimp [k]; omega
    have hr : r<3 := by dsimp [r]; omega
    have hsum : d=3*k+r := by dsimp [k,r]; omega
    refine ⟨by omega,3+r,3*(k-1),by omega,by omega,?_⟩
    rcases eq_or_lt_of_le hk with eq|lt
    · have ht : 3*(k-1)=0 := by omega
      rw [ht]
      exact through_zero _
    · exact through_exists _ _ (by omega) (by omega)

/-- Deficit support for at least two caps; the holes eleven and twelve are
geometric rather than numerical truncation artifacts. -/
theorem multi_supported (n d : ℕ) (h : d<3*n) :
    Multi n d ↔ d=10 ∨ 13≤d := by
  constructor
  · rintro ⟨k,t,hk,_,hs,xs,_,ht,hxs⟩
    have hh := sum_zero_or_ge_three xs hxs
    omega
  · intro hd
    have hn : 2≤n := by omega
    refine ⟨2,d-10,by omega,hn,by omega,?_⟩
    rcases hd with h10|h13
    · rw [h10]
      exact through_zero _
    · exact through_exists _ _ (by omega) (by omega)

/-- In the actual near-top window only the one-cap sector occupies the two holes. -/
theorem lone_only_holes (n d : ℕ) (hw : d<3*n) (hd : d=11 ∨ d=12) :
    Lone n d ∧ ¬ Multi n d := by
  rw [lone_supported n d hw, multi_supported n d hw]
  omega

/-- Count ten is the first shared support once it lies in the window. -/
theorem first_shared (n d : ℕ) (hw : d<3*n) (hd : d≤10) :
    Lone n d ∧ Multi n d ↔ d=10 := by
  rw [lone_supported n d hw, multi_supported n d hw]
  omega


private theorem add_positive (a b : ℕ) : 0<a+b ↔ 0<a ∨ 0<b := by omega

private theorem mul_positive (a b : ℕ) : 0<a*b ↔ 0<a ∧ 0<b := by
  constructor
  · intro h
    constructor
    · by_contra! h0
      have hz : a=0 := by omega
      simp [hz] at h
    · by_contra! h0
      have hz : b=0 := by omega
      simp [hz] at h
  · rintro ⟨ha,hb⟩
    exact Nat.mul_pos ha hb

/-- One exact positive-weight convolution step. No subtraction is used outside
its degree range. -/
def step (f : ℕ → ℕ) (d : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,w)::ts => (if j≤d then w*f (d-j) else 0) + step f d ts

theorem step_pos (f : ℕ → ℕ) (d : ℕ) (W : List (ℕ × ℕ)) :
    0 < step f d W ↔ ∃ j w, (j,w) ∈ W ∧ j≤d ∧ 0<w ∧ 0 < f (d-j) := by
  induction W with
  | nil => simp [step]
  | cons p ts ih =>
    rcases p with ⟨j,w⟩
    rw [step, add_positive, ih]
    simp only [List.mem_cons,Prod.mk.injEq]
    by_cases hj : j≤d
    · simp only [hj,ite_true,mul_positive]
      constructor
      · rintro (⟨hw,hf⟩ | ⟨r,s,hm,hr,hs,hf⟩)
        · exact ⟨j,w,Or.inl ⟨rfl,rfl⟩,hj,hw,hf⟩
        · exact ⟨r,s,Or.inr hm,hr,hs,hf⟩
      · rintro ⟨r,s,⟨rfl,rfl⟩|hm,hr,hs,hf⟩
        · exact Or.inl ⟨hs,hf⟩
        · exact Or.inr ⟨r,s,hm,hr,hs,hf⟩
    · simp only [hj,ite_false,Nat.lt_irrefl,false_or]
      constructor
      · rintro ⟨r,s,hm,hr,hs,hf⟩
        exact ⟨r,s,Or.inr hm,hr,hs,hf⟩
      · rintro ⟨r,s,⟨rfl,rfl⟩|hm,hr,hs,hf⟩
        · exact False.elim (hj hr)
        · exact ⟨r,s,hm,hr,hs,hf⟩

def WThrough : List (ℕ × ℕ) := [(0,8),(3,16),(4,8),(5,14)]
def WLone : List (ℕ × ℕ) := [(3,10),(4,5),(5,3)]

private theorem through_good (j : ℕ) :
    (∃ w, (j,w)∈WThrough ∧ 0<w) ↔ IsThrough j := by
  unfold WThrough IsThrough
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨w, ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩, _⟩ <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨8,by simp⟩
    · exact ⟨16,by simp⟩
    · exact ⟨8,by simp⟩
    · exact ⟨14,by simp⟩

private theorem lone_good (j : ℕ) :
    (∃ w, (j,w)∈WLone ∧ 0<w) ↔ j=3 ∨ j=4 ∨ j=5 := by
  unfold WLone
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨w, ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩, _⟩ <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨10,by simp⟩
    · exact ⟨5,by simp⟩
    · exact ⟨3,by simp⟩

def throughCount : ℕ → ℕ → ℕ
  | 0,d => if d=0 then 1 else 0
  | n+1,d => step (throughCount n) d WThrough

theorem through_count_pos (n d : ℕ) :
    0 < throughCount n d ↔ ThroughWord n d := by
  induction n generalizing d with
  | zero =>
    constructor
    · intro h
      have hd : d=0 := by by_contra hf; simp [throughCount,hf] at h
      subst d
      exact through_zero _
    · rintro ⟨xs,hs,ht,_⟩
      have hz := List.length_eq_zero_iff.mp hs
      subst xs
      simp at ht
      simp [throughCount,ht]
  | succ n ih =>
    rw [throughCount,step_pos]
    constructor
    · rintro ⟨j,w,hmem,hd,hw,h⟩
      obtain ⟨xs,hl,hh,hall⟩ := (ih _).1 h
      have hj := (through_good j).1 ⟨w,hmem,hw⟩
      refine ⟨j::xs,by simp [hl],?_,?_⟩
      · simp only [List.sum_cons,hh]; omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hm
        · exact hj
        · exact hall x hm
    · rintro ⟨xs,hl,hs,hall⟩
      cases xs with
      | nil => simp at hl
      | cons j xs =>
        have hj := hall j (by simp)
        obtain ⟨w,hm,hw⟩ := (through_good j).2 hj
        simp only [List.sum_cons] at hs
        simp only [List.length_cons] at hl
        refine ⟨j,w,hm,by omega,hw,(ih _).2 ⟨xs,by omega,by omega,?_⟩⟩
        intro x hx
        exact hall x (List.mem_cons_of_mem _ hx)

/-- Exact rooted one-cap multiplicity for the literal positive-weight table. -/
def loneCount (n d : ℕ) : ℕ := n * step (throughCount (n-1)) d WLone

theorem lone_count_pos (n d : ℕ) :
    0 < loneCount n d ↔ Lone n d := by
  rw [loneCount,mul_positive,step_pos]
  constructor
  · rintro ⟨hn,j,w,hm,hd,hw,ht⟩
    exact ⟨by omega,j,d-j,(lone_good j).1 ⟨w,hm,hw⟩,
      by omega,(through_count_pos _ _).1 ht⟩
  · rintro ⟨hn,j,t,hj,he,ht⟩
    obtain ⟨w,hm,hw⟩ := (lone_good j).2 hj
    refine ⟨by omega,j,w,hm,by omega,hw,?_⟩
    have hh : d-j=t := by omega
    exact (through_count_pos _ _).2 (by rwa [hh])

theorem exact_lone_positive (n d : ℕ) (h : d<3*n) :
    0 < loneCount n d ↔ 3≤d := (lone_count_pos n d).trans (lone_supported n d h)


def boundedCount (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k+1 => f (k+1)+boundedCount f k

theorem bounded_positive (f : ℕ → ℕ) (n : ℕ) :
    0 < boundedCount f n ↔ ∃ k, k≤n ∧ 0<f k := by
  induction n with
  | zero => simp [boundedCount]
  | succ n ih =>
    rw [boundedCount,add_positive,ih]
    constructor
    · rintro (h|⟨k,hk,h⟩)
      · exact ⟨n+1,by omega,h⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨k,hk,h⟩
      by_cases e : k=n+1
      · exact Or.inl (e ▸ h)
      · exact Or.inr ⟨k,by omega,h⟩

/-- Choose the k additive cap positions and multiply their literal weight.
k=0 and k=1 are excluded rather than subtracted. -/
def multiTerm (n d k : ℕ) : ℕ :=
  if 2≤k ∧ 5*k≤d then n.choose k * 18^k * throughCount (n-k) (d-5*k) else 0

def multiCount (n d : ℕ) : ℕ := boundedCount (multiTerm n d) n

theorem multi_count_pos (n d : ℕ) :
    0 < multiCount n d ↔ Multi n d := by
  rw [multiCount,bounded_positive]
  constructor
  · rintro ⟨k,hkn,h⟩
    by_cases hk : 2≤k ∧ 5*k≤d
    · rw [multiTerm,ite_eq_left hk,mul_positive] at h
      exact ⟨k,d-5*k,hk.1,hkn,by omega,(through_count_pos _ _).1 h.2⟩
    · simp [multiTerm,hk] at h
  · rintro ⟨k,t,hk,hkn,ht,hw⟩
    have hc := (through_count_pos _ _).2 hw
    refine ⟨k,hkn,?_⟩
    rw [multiTerm,ite_eq_left (show 2≤k ∧ 5*k≤d by omega)]
    have hh : d-5*k=t := by omega
    rw [hh]
    exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hkn) (Nat.pow_pos (by decide))) hc

theorem exact_multi_positive (n d : ℕ) (h : d<3*n) :
    0 < multiCount n d ↔ d=10 ∨ 13≤d :=
  (multi_count_pos n d).trans (multi_supported n d h)


theorem through_count_zero (n : ℕ) :
    throughCount n 0 = 8^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [throughCount,step,WThrough,ih,Nat.pow_succ,Nat.mul_comm]

theorem physical_top_count (n : ℕ) :
    loneCount n 3 = n*(10*8^(n-1)) := by
  simp [loneCount,step,WLone,through_count_zero]

theorem no_cap_in_upper_window (n d b : ℕ) (h : d<3*n)
    (hmark : d+b=6*n) : ¬ b≤3*n := by omega

/-- The corrected top-edge count is positive at deficit three and vanishes
strictly above, for every necklace with at least two tiles. -/
theorem exact_top_edge (n : ℕ) (hn : 2≤n) :
    0 < loneCount n 3 + multiCount n 3 ∧
      ∀ d<3, loneCount n d + multiCount n d=0 := by
  refine ⟨(add_positive _ _).2 (Or.inl ((exact_lone_positive n 3 (by omega)).2 (by omega))),?_⟩
  intro d hd
  have l := exact_lone_positive n d (by omega)
  have m := exact_multi_positive n d (by omega)
  have h0 : ¬ 0<loneCount n d := by omega
  have h1 : ¬ 0<multiCount n d := by omega
  omega

/-- A through tile with positive loss is a deficit-five tile; even it
can lose no more than six repeated incidences. -/
def AdmissibleWalkTile (x : ℕ × ℕ) : Prop :=
  x.2≤12 ∧ (x.1=5 → 6≤x.2) ∧ (x.1≠5 → x.2=12)

theorem walk_deficit_bound (xs : List (ℕ × ℕ))
    (h : ∀ x∈xs, AdmissibleWalkTile x) :
    (xs.map Prod.snd).sum ≤ 12*xs.length ∧
    5*(12*xs.length-(xs.map Prod.snd).sum) ≤ 6*(xs.map Prod.fst).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k,l⟩ := x
    obtain ⟨h₁,h₂,h₃⟩ := h (k,l) (by simp)
    obtain ⟨i₁,i₂⟩ := ih (by intro y hy; exact h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    by_cases hk : k=5
    · specialize h₂ hk
      omega
    · specialize h₃ hk
      omega

end D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondTopEdgeSupport
