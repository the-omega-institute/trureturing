/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignCounting
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignCounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adaptive single-bit sign queries compute the Boolean permanent, and therefore any exact marked-grid root. The query trace has bounded length and bounded rational labels and omits local comparisons outside the current count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATThresholdSign
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCountingQueries
import D5.S3.Geometry.AngularReadouts.BinaryBoxMinimum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignCounting
set_option autoImplicit false

open KleinOctantSATOneEdgeCancellation KleinOctantSATThresholdSign KleinOctantSATRootOracle
open KleinOctantSATCountingQueries
variable {q : ℕ}

structure Probe (q : ℕ) where
  input : Query q
  top : ℕ
  bottom : ℕ

def probe (x : Query q) (N k : ℕ) : Probe q := ⟨x,numerator k,denominator N k⟩

def weight (p : Probe q) : ℚ := -(p.top:ℚ)/(p.bottom:ℚ)

def Accurate (ask : Probe q → Bool) := ∀ (x : Query q) (k : ℕ), k<(matchings x.1).card →
  (ask (probe x (matchings x.1).card k)=true ↔ (around x.1 x.2).card≤k)

theorem exact (q : ℕ) : Accurate (fun p : Probe q => signBit p.input (weight p)) := by
  intro x k hk
  exact sign_iff x rfl hk

def test (ask : Probe q → Bool) (x : Query q) (N k : ℕ) :=
  if k<N then ask (probe x N k) else true

/-- Thresholds above the known total are resolved locally and omitted from the physical trace. -/
def step (ask : Probe q → Bool) (x : Query q) (N : ℕ) : ℕ × List (Probe q) :=
  let out := BinaryBoxMinimum.bisect (test ask x N) N.size 0
  (out.1,(out.2.filter (fun k => k<N)).map (probe x N))

def Small (p : Probe q) := 0<p.top ∧ 0<p.bottom ∧ p.top<2^(q*q+2) ∧ p.bottom<2^(q*q+2)

theorem step_spec {ask : Probe q → Bool} (ok : Accurate ask) (x : Query q)
    (N : ℕ) (total : (matchings x.1).card=N) :
    (step ask x N).1=(matchings (remove x.1 x.2)).card ∧
    (step ask x N).2.length≤N.size ∧ ∀ p∈(step ask x N).2, Small p := by
  have parts := counts x.1 x.2
  rw [total] at parts
  have cap : (around x.1 x.2).card≤N := by omega
  have correct (k : ℕ) : test ask x N k=true ↔ (around x.1 x.2).card≤k := by
    by_cases h : k<N
    · simpa [test,h,total] using ok x k (by simpa [total] using h)
    · simp [test,h,show (around x.1 x.2).card≤k by omega]
  obtain ⟨found,len,_⟩ := BinaryBoxMinimum.recover (test ask x N) (around x.1 x.2).card N.size 0
    (Nat.zero_le _) (by simpa only [Nat.zero_add] using cap.trans_lt (Nat.lt_size_self N)) (fun k _ _ => correct k)
  rw [remove_eq]
  refine ⟨found,?_,?_⟩
  · change (List.map _ (List.filter _ _)).length≤_
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans_eq len
  · intro p mem
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp mem
    have hk := of_decide_eq_true (List.mem_filter.mp h).2
    have part := parts_bound hk
    exact ⟨part.1,part.2.2.1,weight_bits x total hk⟩

def run (ask : Probe q → Bool) (N : ℕ) : List (Query q) → ℕ × List (Probe q)
  | [] => (N,[])
  | x::xs =>
    let (remaining,used) := step ask x N
    let (result,rest) := run ask remaining xs
    (result,used++rest)

theorem prefix_spec {ask : Probe q → Bool} (ok : Accurate ask) (E : Mask q) (es : List (Edge q)) :
    let out := run ask (matchings E).card (queries remove E es)
    out.1=(matchings (es.foldl remove E)).card ∧
    out.2.length≤es.length*q.factorial.size ∧ ∀ p∈out.2, Small p := by
  induction es generalizing E with
  | nil => simp [queries,run]
  | cons e es ih =>
    obtain ⟨first,n,items⟩ := step_spec ok (E,e) _ rfl
    specialize ih (remove E e)
    dsimp only at ih
    simp only [queries,run,first,List.foldl_cons,List.length_append,List.length_cons]
    refine ⟨ih.1,?_,?_⟩
    · have lim := n.trans (Nat.size_le_size (count_bound _))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add lim ih.2.1).trans_eq (Nat.add_comm ..)
    · intro p hp
      exact (List.mem_append.mp hp).elim (items p) (ih.2.2 p)

def count (ask : Probe q → Bool) (E : Mask q) := run ask q.factorial (requests E)

theorem count_spec {ask : Probe q → Bool} (ok : Accurate ask) (E : Mask q) :
    (count ask E).1=(matchings E).card ∧
    (count ask E).2.length≤q*q*q.factorial.size ∧ ∀ p∈(count ask E).2, Small p := by
  have initial : (matchings (full q)).card=q.factorial := by simp [matchings,full,Fintype.card_perm]
  have spec := prefix_spec ok (full q) (missing E)
  simp only [initial,final_mask] at spec
  have len := request_bound E
  rw [requests,query_length] at len
  exact ⟨spec.1,spec.2.1.trans (Nat.mul_le_mul_right _ len),spec.2.2⟩

theorem polynomial_budget : q*q*q.factorial.size≤q*q*(q*q+1) :=
  Nat.mul_le_mul_left _ (Nat.size_le.mpr (binary_bound (le_refl q.factorial)))

/-- Two sign-based counts implement the optional exact root on arbitrary masks. -/
def root (ask : Probe q → Bool) (x : Query q) : Option ℚ :=
  fromCounts (count ask x.1).1 (count ask (remove x.1 x.2)).1

theorem root_spec {ask : Probe q → Bool} (ok : Accurate ask) (x : Query q) :
    root ask x=response x := by
  rw [root,(count_spec ok _).1,(count_spec ok _).1,two_counts]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignCounting
