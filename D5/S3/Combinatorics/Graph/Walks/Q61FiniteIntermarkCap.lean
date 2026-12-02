/- GID: D5/S3/Combinatorics/Graph/Walks/Q61FiniteIntermarkCap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61FiniteIntermarkCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Set.Finite.List]
   utility: none
   digest: Same-length capped replacements and exact physical payoff optimization. -/
import D5.S3.Combinatorics.Graph.Walks.Q61QuadraticReturnBound
import D5.S3.Combinatorics.Graph.Walks.Q61MarkedReturnPayoff
import Mathlib.Data.Set.Finite.List

/-! Same-length replacement for the original Q6.1 min-plus words. A mark
adds a common reward to its matrix. The original matrices enter through
their row differences and unperturbed mean bound. For the original
singleton marks the latter follows from the identity assignment in
`wrappedReturnMatrix_starReset` and `returnLoss_nonneg`. -/

namespace Q61FiniteIntermarkCap

open Maths MeyerovitchYoungQ61Complete Q61AssignmentGuards Q61TightWalkPayoff
open Q61QuadraticReturnBound Q61MarkedReturnPayoff
open Filter
open scoped Topology

noncomputable section

variable {V E : Type*} {G : EdgeGraph V E} {P : V}

/-- Pairwise differences of the actual, untranslated score vector. -/
def Spread (B : ℝ) (x : Score) : Prop := ∀ j k, x j - x k ≤ B

def Unmarked (marked : E → Bool) (a : List E) : Prop :=
  markCount marked a = 0

/-- A nonempty word whose sole mark is its final edge. -/
def FinalMark (marked : E → Bool) (a : List E) : Prop :=
  ∃ pre f, a = pre ++ [f] ∧ Unmarked marked pre ∧ marked f = true

private theorem unmarked_append {marked : E → Bool} {a b : List E}
    (ha : Unmarked marked a) (hb : Unmarked marked b) :
    Unmarked marked (a ++ b) := by
  unfold Unmarked markCount at *
  rw [List.countP_append, ha, hb]

private theorem unmarked_single {marked : E → Bool} {f : E} (hf : marked f ≠ true) :
    Unmarked marked [f] := by
  simp [Unmarked, markCount, hf]

private theorem FinalMark.prepend {marked : E → Bool} {a b : List E}
    (ha : Unmarked marked a) (hb : FinalMark marked b) :
    FinalMark marked (a ++ b) := by
  obtain ⟨pre, f, rfl, hp, hf⟩ := hb
  exact ⟨a ++ pre, f, (List.append_assoc a pre [f]).symm, unmarked_append ha hp, hf⟩

private theorem FinalMark.ne_nil {marked : E → Bool} {a : List E}
    (ha : FinalMark marked a) : a ≠ [] := by
  obtain ⟨pre, f, rfl, _, _⟩ := ha
  simp

private theorem FinalMark.count {marked : E → Bool} {a : List E}
    (ha : FinalMark marked a) : markCount marked a = 1 := by
  obtain ⟨pre, f, rfl, hp, hf⟩ := ha
  unfold Unmarked markCount at hp
  simp [markCount, List.countP_append, hp, hf]

/-- In play order, a concatenation of capped pieces between marks. -/
inductive CappedBody (marked : E → Bool) (D : ℕ) : List E → Prop where
  | nil : CappedBody marked D []
  | snoc {a b : List E} (pre : CappedBody marked D a) (last : FinalMark marked b)
      (bound : b.length ≤ D) : CappedBody marked D (a ++ b)

private theorem CappedBody.append {marked : E → Bool} {D : ℕ} {a b : List E}
    (ha : CappedBody marked D a) (hb : CappedBody marked D b) :
    CappedBody marked D (a ++ b) := by
  induction hb with
  | nil => simpa only [List.append_nil] using ha
  | snoc _ hlast hlen ih =>
    simpa only [List.append_assoc] using CappedBody.snoc ih hlast hlen

/-- Only gaps between consecutive marks are capped. -/
def Capped (marked : E → Bool) (D : ℕ) (a : List E) : Prop :=
  Unmarked marked a ∨
    ∃ first body tail, a = (first ++ body) ++ tail ∧
      FinalMark marked first ∧ CappedBody marked D body ∧ Unmarked marked tail

def intermarkCap (p k : ℕ) : ℕ := max (2 * p - 1) (p * k - 1)

private theorem scores_append (A : E → Payoff) (x : Score) (a b : List E) :
    endpointScores A x (a ++ b) = endpointScores A (endpointScores A x a) b := by
  simp only [endpointScores, List.foldl_append]

private theorem mean_add_const (x : Score) (d : ℝ) :
    meanScore (fun i => x i + d) = meanScore x + d := by
  unfold meanScore
  ring

private theorem output_spread {M : E → Payoff} {marked : E → Bool} {reward B : ℝ}
    (hrow : ∀ f i j k, M f i j - M f i k ≤ B) (x : Score) {a : List E}
    (ha : a ≠ []) : Spread B (endpointScores (rewardMatrices M marked reward) x a) := by
  rw [endpointScores_reward]
  intro j k
  change (endpointScores M x a j + (markCount marked a : ℝ) * reward) -
    (endpointScores M x a k + (markCount marked a : ℝ) * reward) ≤ B
  induction a using List.reverseRecOn with
  | nil => exact (ha rfl).elim
  | append_singleton a f _ =>
    simp only [endpointScores_snoc]
    let y := endpointScores M x a
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
      (fun i => y i + M f i k)
    change endpointUpdate (M f) y k = y i + M f i k at hi
    linarith only [hi, endpointUpdate_le (M f) y i j, hrow f i j k]

private theorem unperturbed_word_mean_le {M : E → Payoff}
    (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
    (x : Score) (a : List E) : meanScore (endpointScores M x a) ≤ meanScore x := by
  induction a using List.reverseRecOn with
  | nil => exact le_rfl
  | append_singleton a f ih =>
    rw [endpointScores_snoc]
    exact (hmean f _).trans ih

theorem rewarded_word_mean_le {M : E → Payoff} {marked : E → Bool} {reward : ℝ}
    (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
    (x : Score) (a : List E) :
    meanScore (endpointScores (rewardMatrices M marked reward) x a) ≤
      meanScore x + (markCount marked a : ℝ) * reward := by
  rw [endpointScores_reward, mean_add_const]
  exact add_le_add (unperturbed_word_mean_le hmean x a) le_rfl

private theorem score_le_mean_add {B : ℝ} {x : Score} (hx : Spread B x) (j : Fin 3) :
    x j ≤ meanScore x + B := by
  unfold meanScore
  linarith only [hx j 0, hx j 1, hx j 2]

theorem one_mark_upper {M : E → Payoff} {marked : E → Bool} {reward B : ℝ}
    (hrow : ∀ f i j k, M f i j - M f i k ≤ B)
    (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
    {a : List E} (ha : FinalMark marked a) {x : Score} (hx : Spread B x)
    (i j : Fin 3) :
    endpointScores (rewardMatrices M marked reward) x a j ≤ x i + reward + 2 * B := by
  have hm := rewarded_word_mean_le (marked := marked) (reward := reward) hmean x a
  rw [ha.count, Nat.cast_one, one_mul] at hm
  have hy := score_le_mean_add (output_spread (marked := marked) (reward := reward)
    hrow x ha.ne_nil) j
  have h0 := hx 0 i
  have h1 := hx 1 i
  have h2 := hx 2 i
  unfold meanScore at hm hy
  linarith only [hm, hy, h0, h1, h2]

private theorem scores_lower {A : E → Payoff} (a : List E) {x : Score} {m g : ℝ}
    (hx : ∀ i, m ≤ x i) (hzero : ∀ j, g ≤ endpointScores A (fun _ => 0) a j)
    (j : Fin 3) : m + g ≤ endpointScores A x a j := by
  have hx' : (fun _ : Fin 3 => (0 : ℝ) + m) ≤ x :=
    fun i => by simpa only [zero_add] using hx i
  calc
    m + g ≤ endpointScores A (fun _ => 0) a j + m := by linarith only [hzero j]
    _ = endpointScores A (fun _ => 0 + m) a j :=
      (congrFun (endpointScores_add_const A a (fun _ => 0) m) j).symm
    _ ≤ endpointScores A x a j := endpointScores_mono A a hx' j

/-- The preparation bound is tested at zero, only for the remainders that
can occur. It can be supplied by the finite maximum in equation (3). -/
structure PositiveReturn (G : EdgeGraph V E) (P : V) (M : E → Payoff)
    (marked : E → Bool) (reward : ℝ) where
  prep : E
  prep_source : G.source prep = P
  prep_target : G.target prep = P
  prep_unmarked : marked prep = false
  word : G.Walk P P
  final_mark : FinalMark marked word.edges
  gain : ℝ
  gain_pos : 0 < gain
  gain_le : gain ≤ matrixMinimum (rewardMatrices M marked reward) word.edges
  prepLoss : ℝ
  prep_bound : ∀ r < word.length, ∀ j,
    -prepLoss ≤ endpointScores M (fun _ => 0) (List.replicate r prep) j

private def repeatWalk (u : G.Walk P P) : ℕ → G.Walk P P
  | 0 => .nil
  | k + 1 => (repeatWalk u k).append u

private theorem repeat_length (u : G.Walk P P) (k : ℕ) :
    (repeatWalk u k).length = k * u.length := by
  induction k with
  | zero => simp [repeatWalk]
  | succ k ih => rw [repeatWalk, EdgeGraph.Walk.length_append, ih, Nat.succ_mul]

private theorem exists_copies {g threshold : ℝ} (hg : 0 < g) :
    ∃ k : ℕ, threshold ≤ (k : ℝ) * g := by
  obtain ⟨k, hk⟩ := exists_nat_gt (threshold / g)
  exact ⟨k, ((div_lt_iff₀ hg).mp hk).le⟩

section Replacement

variable {M : E → Payoff} {marked : E → Bool} {reward B : ℝ}
variable (d : PositiveReturn G P M marked reward)

local notation "Mᵣ" => rewardMatrices M marked reward

private def prepWalk : G.Walk P P :=
  ((EdgeGraph.Walk.nil : G.Walk P P).concat d.prep d.prep_source).castFinish d.prep_target

private theorem prep_length : (prepWalk d).length = 1 := by
  simp [prepWalk]

private theorem repeat_prep_edges (r : ℕ) :
    (repeatWalk (prepWalk d) r).edges = List.replicate r d.prep := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [repeatWalk, EdgeGraph.Walk.edges_append, ih, List.replicate_succ']
    simp [prepWalk]

private theorem prep_unmarked (r : ℕ) : Unmarked marked (repeatWalk (prepWalk d) r).edges := by
  have hone : Unmarked marked (prepWalk d).edges := by
    simpa only [prepWalk, EdgeGraph.Walk.edges_castFinish, EdgeGraph.Walk.edges_concat,
      EdgeGraph.Walk.edges, List.nil_append] using
      (unmarked_single (marked := marked) (f := d.prep) (by simp [d.prep_unmarked]))
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [repeatWalk, EdgeGraph.Walk.edges_append]
    exact unmarked_append ih hone

private theorem word_length_pos : 0 < d.word.length := by
  have hn := List.length_pos_iff_ne_nil.mpr d.final_mark.ne_nil
  simpa only [EdgeGraph.Walk.edges_length] using hn

/-- The least number of return copies that pays for one mark, both spread
allowances, and the preparation loss. -/
noncomputable def kStar (B : ℝ) : ℕ :=
  Nat.find (exists_copies (threshold := reward + 2 * B + d.prepLoss) d.gain_pos)

theorem kStar_spec (B : ℝ) :
    reward + 2 * B + d.prepLoss ≤ (kStar d B : ℝ) * d.gain :=
  Nat.find_spec (exists_copies (threshold := reward + 2 * B + d.prepLoss) d.gain_pos)

theorem kStar_min (B : ℝ) {k : ℕ}
    (hk : reward + 2 * B + d.prepLoss ≤ (k : ℝ) * d.gain) : kStar d B ≤ k :=
  Nat.find_min' (exists_copies (threshold := reward + 2 * B + d.prepLoss) d.gain_pos) hk

private theorem kStar_pos (he : 0 < reward) (hB : 0 ≤ B) : 0 < kStar d B := by
  have hprep : 0 ≤ d.prepLoss := by
    have h := d.prep_bound 0 (word_length_pos d) 0
    change -d.prepLoss ≤ 0 at h
    linarith
  have hk := kStar_spec d B
  by_contra! hn
  have hz : kStar d B = 0 := by omega
  rw [hz, Nat.cast_zero, zero_mul] at hk
  linarith

private theorem repeat_return_lower (k : ℕ) (x : Score) (m : ℝ)
    (hx : ∀ i, m ≤ x i) (j : Fin 3) :
    m + (k : ℝ) * d.gain ≤ endpointScores Mᵣ x (repeatWalk d.word k).edges j := by
  induction k generalizing j with
  | zero => simpa [repeatWalk, EdgeGraph.Walk.edges, endpointScores] using hx j
  | succ k ih =>
    rw [repeatWalk, EdgeGraph.Walk.edges_append, scores_append]
    have hu (i : Fin 3) : d.gain ≤ endpointScores Mᵣ (fun _ => 0) d.word.edges i := by
      calc
        d.gain ≤ matrixMinimum Mᵣ d.word.edges := d.gain_le
        _ ≤ _ := by
          rw [matrixMinimum_eq_inf]
          exact Finset.inf'_le _ (Finset.mem_univ i)
    have h := scores_lower d.word.edges ih hu j
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact h

/-- The replacement in play order, with `n / p` copies of the return. -/
def replacement (n : ℕ) : G.Walk P P :=
  (repeatWalk (prepWalk d) (n % d.word.length)).append
    (repeatWalk d.word (n / d.word.length))

theorem replacement_length (n : ℕ) : (replacement d n).length = n := by
  rw [replacement, EdgeGraph.Walk.length_append, repeat_length, repeat_length,
    prep_length, Nat.mul_one, Nat.mul_comm (n / d.word.length) d.word.length]
  exact Nat.mod_add_div n d.word.length

private theorem replacement_lower (n : ℕ) (x : Score) (m : ℝ)
    (hx : ∀ i, m ≤ x i) (j : Fin 3) :
    m - d.prepLoss + ((n / d.word.length : ℕ) : ℝ) * d.gain ≤
      endpointScores Mᵣ x (replacement d n).edges j := by
  let r := n % d.word.length
  have hr : r < d.word.length := Nat.mod_lt _ (word_length_pos d)
  have hzero (i : Fin 3) :
      -d.prepLoss ≤ endpointScores Mᵣ (fun _ => 0) (repeatWalk (prepWalk d) r).edges i := by
    have hn := prep_unmarked d r
    change markCount marked (repeatWalk (prepWalk d) r).edges = 0 at hn
    rw [endpointScores_reward, hn, Nat.cast_zero, zero_mul]
    simpa only [add_zero, repeat_prep_edges] using d.prep_bound r hr i
  have hprep (i : Fin 3) :
      m - d.prepLoss ≤ endpointScores Mᵣ x (repeatWalk (prepWalk d) r).edges i := by
    simpa only [sub_eq_add_neg] using scores_lower _ hx hzero i
  rw [replacement, EdgeGraph.Walk.edges_append, scores_append]
  exact repeat_return_lower d _ _ _ hprep j

private theorem replacement_cappedBody (n : ℕ) (hk : 0 < n / d.word.length) :
    CappedBody marked (intermarkCap d.word.length (kStar d B)) (replacement d n).edges := by
  let p := d.word.length
  let r := n % p
  let prep := repeatWalk (prepWalk d) r
  let D := intermarkCap p (kStar d B)
  have hp := word_length_pos d
  have hr : r < p := Nat.mod_lt _ hp
  have hD : 2 * p - 1 ≤ D := le_max_left _ _
  have hshort : d.word.edges.length ≤ D := by
    rw [EdgeGraph.Walk.edges_length]
    exact (show p ≤ 2 * p - 1 by omega).trans hD
  have hrepeated (k : ℕ) :
      CappedBody marked D (prep.append (repeatWalk d.word (k + 1))).edges := by
    induction k with
    | zero =>
      have hlen : (prep.edges ++ d.word.edges).length ≤ D := by
        rw [List.length_append, EdgeGraph.Walk.edges_length, EdgeGraph.Walk.edges_length]
        have hprep : prep.length = r := by
          dsimp only [prep]
          rw [repeat_length, prep_length, Nat.mul_one]
        rw [hprep]
        exact (show r + p ≤ 2 * p - 1 by omega).trans hD
      have hblock : FinalMark marked (prep.edges ++ d.word.edges) :=
        d.final_mark.prepend (prep_unmarked d r)
      have hbody := CappedBody.snoc (CappedBody.nil (marked := marked) (D := D)) hblock hlen
      simpa only [repeatWalk, EdgeGraph.Walk.edges_append, EdgeGraph.Walk.edges,
        List.nil_append] using hbody
    | succ k ih =>
      have hbody := CappedBody.snoc ih d.final_mark hshort
      simpa only [repeatWalk, EdgeGraph.Walk.edges_append, EdgeGraph.Walk.edges,
        List.nil_append, List.append_assoc] using hbody
  change CappedBody marked D (prep.append (repeatWalk d.word (n / p))).edges
  obtain ⟨k, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [h]
  exact hrepeated k

variable (hrow : ∀ f i j k, M f i j - M f i k ≤ B)
variable (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)

include hrow hmean in
/-- Replacement of a long piece after a mark. The same walk works for
every real input with the actual intermark spread. -/
theorem replacement_dominates (u : G.Walk P P) (hu : FinalMark marked u.edges)
    (hlen : d.word.length * kStar d B ≤ u.length) (x : Score) (hx : Spread B x) :
    endpointScores Mᵣ x u.edges ≤ endpointScores Mᵣ x (replacement d u.length).edges := by
  have hk : kStar d B ≤ u.length / d.word.length :=
    (Nat.le_div_iff_mul_le (word_length_pos d)).2 (by simpa only [Nat.mul_comm] using hlen)
  have hkReal : (kStar d B : ℝ) ≤ ((u.length / d.word.length : ℕ) : ℝ) := by
    exact_mod_cast hk
  have hgain := (kStar_spec d B).trans
    (mul_le_mul_of_nonneg_right hkReal d.gain_pos.le)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3)) x
  have hmin (l : Fin 3) : x i ≤ x l := by
    rw [← hi]
    exact Finset.inf'_le x (Finset.mem_univ l)
  intro j
  have hlo := replacement_lower d u.length x (x i) hmin j
  have hhi := one_mark_upper (reward := reward) hrow hmean hu hx i j
  linarith only [hgain, hlo, hhi]

include hrow hmean in
private theorem cap_piece (he : 0 < reward) (u : G.Walk P P) (hu : FinalMark marked u.edges) :
    ∃ v : G.Walk P P, v.length = u.length ∧
      CappedBody marked (intermarkCap d.word.length (kStar d B)) v.edges ∧
      (∀ x, Spread B x → endpointScores Mᵣ x u.edges ≤ endpointScores Mᵣ x v.edges) := by
  let p := d.word.length
  let k := kStar d B
  let D := intermarkCap p k
  by_cases hlong : p * k ≤ u.length
  · have hB : 0 ≤ B := by simpa only [sub_self] using hrow d.prep 0 0 0
    have hk : k ≤ u.length / p :=
      (Nat.le_div_iff_mul_le (word_length_pos d)).2 (by simpa only [Nat.mul_comm] using hlong)
    exact ⟨replacement d u.length, replacement_length d _,
      replacement_cappedBody d _ ((kStar_pos d he hB).trans_le hk),
      fun x hx => replacement_dominates d hrow hmean u hu hlong x hx⟩
  · have hlen : u.edges.length ≤ D := by
      rw [EdgeGraph.Walk.edges_length]
      exact (show u.length ≤ p * k - 1 by omega).trans (le_max_right _ _)
    refine ⟨u, rfl, ?_, fun _ _ => le_rfl⟩
    simpa only [List.nil_append] using
      CappedBody.snoc (CappedBody.nil (marked := marked) (D := D)) hu hlen

end Replacement

section Walks

variable {M : E → Payoff} {marked : E → Bool} {reward B : ℝ}
variable (d : PositiveReturn G P M marked reward)
variable (hrow : ∀ f i j k, M f i j - M f i k ≤ B)
variable (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
variable (htarget : ∀ f, marked f = true → G.target f = P)
variable (he : 0 < reward)

local notation "Mᵣ" => rewardMatrices M marked reward

/-- A walk split at its first and last marks, with a new capped body.
The shared prefix lets us compare all real initial scores, and also lets
a Bob walk start at a specified vertex by using its row on the first edge. -/
private structure Processed (D : ℕ) {s t : V} (w : G.Walk s t) where
  first : List E
  oldBody : List E
  newBody : G.Walk P P
  newPrefix : G.Walk s P
  tail : G.Walk P t
  old_split : w.edges = (first ++ oldBody) ++ tail.edges
  new_split : newPrefix.edges = first ++ newBody.edges
  first_mark : FinalMark marked first
  body_cap : CappedBody marked D newBody.edges
  tail_unmarked : Unmarked marked tail.edges
  body_length : newBody.edges.length = oldBody.length
  dominates : ∀ x, Spread B x → endpointScores Mᵣ x oldBody ≤ endpointScores Mᵣ x newBody.edges

include hrow hmean htarget he in
private theorem process {s t : V} (w : G.Walk s t) :
    Unmarked marked w.edges ∨
      Nonempty (Processed (P := P) (M := M) (marked := marked) (reward := reward) (B := B)
        (intermarkCap d.word.length (kStar d B)) w) := by
  classical
  induction w with
  | nil => exact Or.inl rfl
  | @concat t w f hf ih =>
    rcases ih with hfree | hprocessed
    · by_cases hm : marked f = true
      · refine Or.inr ⟨{
          first := (w.concat f hf).edges
          oldBody := []
          newBody := .nil
          newPrefix := (w.concat f hf).castFinish (htarget f hm)
          tail := (EdgeGraph.Walk.nil : G.Walk P P).castFinish (htarget f hm).symm
          old_split := by simp [EdgeGraph.Walk.edges]
          new_split := by simp [EdgeGraph.Walk.edges]
          first_mark := ⟨w.edges, f, rfl, hfree, hm⟩
          body_cap := .nil
          tail_unmarked := by rw [EdgeGraph.Walk.edges_castFinish] <;> rfl
          body_length := rfl
          dominates := fun _ _ => le_rfl }⟩
      · exact Or.inl (unmarked_append hfree (unmarked_single hm))
    · obtain ⟨track⟩ := hprocessed
      by_cases hm : marked f = true
      · let piece := (track.tail.concat f hf).castFinish (htarget f hm)
        have hpiece : piece.edges = track.tail.edges ++ [f] := by simp [piece]
        have hfinal : FinalMark marked piece.edges :=
          ⟨track.tail.edges, f, hpiece, track.tail_unmarked, hm⟩
        obtain ⟨newPiece, hlen, hcap, hdom⟩ := cap_piece d hrow hmean he piece hfinal
        refine Or.inr ⟨{
          first := track.first
          oldBody := track.oldBody ++ piece.edges
          newBody := track.newBody.append newPiece
          newPrefix := track.newPrefix.append newPiece
          tail := (EdgeGraph.Walk.nil : G.Walk P P).castFinish (htarget f hm).symm
          old_split := ?_
          new_split := ?_
          first_mark := track.first_mark
          body_cap := by
            rw [EdgeGraph.Walk.edges_append]
            exact track.body_cap.append hcap
          tail_unmarked := by rw [EdgeGraph.Walk.edges_castFinish] <;> rfl
          body_length := ?_
          dominates := ?_ }⟩
        · simp only [EdgeGraph.Walk.edges_concat, track.old_split, hpiece,
            EdgeGraph.Walk.edges_castFinish, EdgeGraph.Walk.edges, List.append_nil,
            List.append_assoc]
        · simp only [EdgeGraph.Walk.edges_append, track.new_split, List.append_assoc]
        · simp only [EdgeGraph.Walk.edges_append, List.length_append, track.body_length,
            newPiece.edges_length, piece.edges_length, hlen]
        · intro x hx
          simp only [EdgeGraph.Walk.edges_append, scores_append]
          have hspread : Spread B (endpointScores Mᵣ x track.oldBody) := by
            by_cases hnil : track.oldBody = []
            · simpa only [hnil, endpointScores, List.foldl_nil] using hx
            · exact output_spread hrow x hnil
          exact (hdom _ hspread).trans
            (endpointScores_mono Mᵣ newPiece.edges (track.dominates x hx))
      · refine Or.inr ⟨{
          first := track.first
          oldBody := track.oldBody
          newBody := track.newBody
          newPrefix := track.newPrefix
          tail := track.tail.concat f hf
          old_split := ?_
          new_split := track.new_split
          first_mark := track.first_mark
          body_cap := track.body_cap
          tail_unmarked := unmarked_append track.tail_unmarked (unmarked_single hm)
          body_length := track.body_length
          dominates := track.dominates }⟩
        simp only [EdgeGraph.Walk.edges_concat, track.old_split, List.append_assoc]

/-- Product row from a fixed Bob start. The empty product has the
min-plus identity as its endpoint scores. -/
def productRow (A : E → Payoff) (i : Fin 3) : List E → Fin 3 → WithTop ℝ
  | [], j => if i = j then 0 else ⊤
  | f :: a, j => ↑(endpointScores A (A f i) a j : ℝ)

include hrow hmean htarget he in
/-- A single capped walk works for all finite initial scores and all fixed
Bob starts. Its type preserves the two Alice endpoints. -/
theorem exists_capped_walk {s t : V} (w : G.Walk s t) :
    ∃ q : G.Walk s t, q.length = w.length ∧
      Capped marked (intermarkCap d.word.length (kStar d B)) q.edges ∧
      (∀ x, endpointScores Mᵣ x w.edges ≤ endpointScores Mᵣ x q.edges) ∧
      (∀ i, productRow Mᵣ i w.edges ≤ productRow Mᵣ i q.edges) := by
  classical
  rcases process d hrow hmean htarget he w with hfree | hprocessed
  · exact ⟨w, rfl, Or.inl hfree, fun _ => le_rfl, fun _ => le_rfl⟩
  obtain ⟨track⟩ := hprocessed
  let q := track.newPrefix.append track.tail
  have hq : q.edges = (track.first ++ track.newBody.edges) ++ track.tail.edges := by
    change (track.newPrefix.append track.tail).edges = _
    rw [EdgeGraph.Walk.edges_append, track.new_split]
  have hlen : q.length = w.length := by
    rw [← q.edges_length, ← w.edges_length, hq, track.old_split]
    simp only [List.length_append, track.body_length]
  refine ⟨q, hlen, Or.inr ⟨_, _, _, hq, track.first_mark, track.body_cap, track.tail_unmarked⟩,
    ?_, ?_⟩
  · intro x
    simp only [track.old_split, hq, scores_append]
    exact endpointScores_mono Mᵣ track.tail.edges
      (track.dominates _ (output_spread hrow x track.first_mark.ne_nil))
  · intro i j
    have hn := track.first_mark.ne_nil
    cases hfirst : track.first with
    | nil => exact (hn hfirst).elim
    | cons f pre =>
      simp only [track.old_split, hq, hfirst, List.cons_append, productRow,
        WithTop.coe_le_coe, scores_append]
      have hspread : Spread B (endpointScores Mᵣ (Mᵣ f i) pre) := by
        by_cases hnil : pre = []
        · subst pre
          intro j k
          change (M f i j + (if marked f then reward else 0)) -
            (M f i k + (if marked f then reward else 0)) ≤ B
          linarith only [hrow f i j k]
        · exact output_spread hrow (Mᵣ f i) hnil
      exact endpointScores_mono Mᵣ track.tail.edges (track.dominates _ hspread) j

end Walks

/-- Bob may add arbitrary real terminal scores before the final minimum. -/
def terminalPayoff (terminal x : Score) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => x j + terminal j)

theorem terminalPayoff_mono (terminal : Score) : Monotone (terminalPayoff terminal) := by
  intro x y hxy
  unfold terminalPayoff
  apply Finset.le_inf' Finset.univ_nonempty _
  intro j hj
  exact (Finset.inf'_le (fun j => x j + terminal j) hj).trans (add_le_add (hxy j) le_rfl)

private theorem terminalPayoff_zero_le_mean (x : Score) :
    terminalPayoff (fun _ => 0) x ≤ meanScore x := by
  have h (j : Fin 3) : terminalPayoff (fun _ => 0) x ≤ x j := by
    unfold terminalPayoff
    simpa only [add_zero] using
      (Finset.inf'_le (fun k => x k + (0 : ℝ)) (Finset.mem_univ j))
  unfold meanScore
  linarith only [h 0, h 1, h 2]

/-- The unmarked suffix bound from §4 holds for every length, including zero. -/
theorem unmarked_suffix_upper {M : E → Payoff} {marked : E → Bool} {reward : ℝ}
    (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
    (x : Score) {a : List E} (ha : Unmarked marked a) :
    terminalPayoff (fun _ => 0) (endpointScores (rewardMatrices M marked reward) x a) ≤
      meanScore x := by
  have hm := rewarded_word_mean_le (marked := marked) (reward := reward) hmean x a
  change markCount marked a = 0 at ha
  rw [ha, Nat.cast_zero, zero_mul, add_zero] at hm
  exact (terminalPayoff_zero_le_mean _).trans hm

/-- On an original axis boundary, two coordinates equal `m` and the
remaining coordinate is at most `m + B`. -/
theorem axis_suffix_upper {M : E → Payoff} {marked : E → Bool} {reward m z B : ℝ}
    (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
    {x : Score} (hx : x = ![m, m + z, m] ∨ x = ![m, m, m + z])
    (hz : z ≤ B) {a : List E} (ha : Unmarked marked a) :
    terminalPayoff (fun _ => 0) (endpointScores (rewardMatrices M marked reward) x a) ≤
      m + B / 3 := by
  refine (unmarked_suffix_upper hmean x ha).trans ?_
  rcases hx with rfl | rfl <;> simp [meanScore] <;> linarith only [hz]

/-- Alice's allowed endpoint pairs may prescribe either endpoint or leave
both free. The set records edge words so finiteness only needs finite edges. -/
def horizonWords (G : EdgeGraph V E) (allow : V → V → Prop) (T : ℕ) : Set (List E) :=
  {a | ∃ (s t : V) (w : G.Walk s t), allow s t ∧ w.length = T ∧ w.edges = a}

section Optimization

variable {M : E → Payoff} {marked : E → Bool} {reward B : ℝ}
variable (d : PositiveReturn G P M marked reward)
variable (hrow : ∀ f i j k, M f i j - M f i k ≤ B)
variable (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
variable (htarget : ∀ f, marked f = true → G.target f = P)
variable (he : 0 < reward)

local notation "Mᵣ" => rewardMatrices M marked reward

include hrow hmean htarget he in
/-- Exact finite-horizon optimization for any real initial score and any
monotone terminal objective. The capped words are an actual subset of the
same physical horizon and share its attained optimum whenever it is nonempty. -/
theorem exists_common_horizon_maximum [Finite E] (allow : V → V → Prop) (T : ℕ)
    (hw : (horizonWords G allow T).Nonempty) (x : Score)
    {payoff : Score → ℝ} (hpayoff : Monotone payoff) :
    ∃ value, IsGreatest ((fun a => payoff (endpointScores Mᵣ x a)) '' horizonWords G allow T)
          value ∧
      IsGreatest ((fun a => payoff (endpointScores Mᵣ x a)) ''
        (horizonWords G allow T ∩ {a | Capped marked (intermarkCap d.word.length (kStar d B)) a}))
        value := by
  let paths := horizonWords G allow T
  let cost : List E → ℝ := fun a => payoff (endpointScores Mᵣ x a)
  have hfinite : paths.Finite := (List.finite_length_eq E T).subset (by
    rintro a ⟨s, t, w, _, hT, rfl⟩
    exact w.edges_length.trans hT)
  obtain ⟨a, ha, hmax⟩ := paths.exists_max_image cost hfinite hw
  have haPaths : a ∈ paths := ha
  obtain ⟨s, t, w, hallow, hT, hwa⟩ := ha
  obtain ⟨q, hlen, hcap, hdom, _⟩ := exists_capped_walk d hrow hmean htarget he w
  have hq : q.edges ∈ paths := ⟨s, t, q, hallow, hlen.trans hT, rfl⟩
  have hweak : cost a ≤ cost q.edges := by
    rw [← hwa]
    exact hpayoff (hdom x)
  have heq : cost q.edges = cost a := (hmax q.edges hq).antisymm hweak
  refine ⟨cost a, ⟨⟨a, haPaths, rfl⟩, ?_⟩, ⟨⟨q.edges, ⟨hq, hcap⟩, heq⟩, ?_⟩⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact hmax b hb
  · rintro _ ⟨b, hb, rfl⟩
    exact hmax b hb.1

end Optimization

section Rates

variable {M : E → Payoff} {marked : E → Bool} {reward B : ℝ}
variable (d : PositiveReturn G P M marked reward)
variable (hrow : ∀ f i j k, M f i j - M f i k ≤ B)
variable (hmean : ∀ f x, meanScore (endpointUpdate (M f) x) ≤ meanScore x)
variable (htarget : ∀ f, marked f = true → G.target f = P)
variable (he : 0 < reward)

local notation "Mᵣ" => rewardMatrices M marked reward

/-- Zero-start rates of nonempty physical concatenations of capped pieces. -/
def cappedRates (D : ℕ) (A : E → Payoff) (marked : E → Bool)
    (G : EdgeGraph V E) (P : V) : Set ℝ :=
  {r | ∃ w : G.Walk P P, 0 < w.length ∧ CappedBody marked D w.edges ∧
      r = matrixMinimum A w.edges / (w.length : ℝ)}

private theorem matrixMinimum_eq_terminal (A : E → Payoff) (a : List E) :
    matrixMinimum A a = terminalPayoff (fun _ => 0) (endpointScores A (fun _ => 0) a) := by
  simp only [matrixMinimum_eq_inf, terminalPayoff, add_zero]

private theorem mean_near_coordinate {x : Score} {B : ℝ} (hx : Spread B x) (j : Fin 3) :
    x j - 2 * B / 3 ≤ meanScore x ∧ meanScore x ≤ x j + 2 * B / 3 := by
  unfold meanScore
  fin_cases j
  · change x 0 - 2 * B / 3 ≤ _ ∧ _ ≤ x 0 + 2 * B / 3
    exact ⟨by linarith only [hx 0 1, hx 0 2], by linarith only [hx 1 0, hx 2 0]⟩
  · change x 1 - 2 * B / 3 ≤ _ ∧ _ ≤ x 1 + 2 * B / 3
    exact ⟨by linarith only [hx 1 0, hx 1 2], by linarith only [hx 0 1, hx 2 1]⟩
  · change x 2 - 2 * B / 3 ≤ _ ∧ _ ≤ x 2 + 2 * B / 3
    exact ⟨by linarith only [hx 2 0, hx 2 1], by linarith only [hx 0 2, hx 1 2]⟩

include hrow hmean htarget he in
/-- An upper bound on the capped body rates bounds the full horizon, with a
constant allowance for the first mark and the unmarked suffix. -/
theorem matrixMinimum_le_of_cappedRates {β : ℝ} (hβ : 0 ≤ β)
    (hupper : β ∈ upperBounds
      (cappedRates (intermarkCap d.word.length (kStar d B)) Mᵣ marked G P))
    {s t : V} (w : G.Walk s t) :
    matrixMinimum Mᵣ w.edges ≤ β * (w.length : ℝ) + reward + 4 * B / 3 := by
  classical
  have hB : 0 ≤ B := by simpa only [sub_self] using hrow d.prep 0 0 0
  rcases process d hrow hmean htarget he w with hfree | hprocessed
  · rw [matrixMinimum_eq_terminal]
    have h := unmarked_suffix_upper (reward := reward) hmean (fun _ => 0) hfree
    have h0 : meanScore (fun _ => 0) = 0 := by norm_num [meanScore]
    linarith only [h, h0, mul_nonneg hβ (Nat.cast_nonneg w.length), he, hB]
  obtain ⟨track⟩ := hprocessed
  let x := endpointScores Mᵣ (fun _ => 0) track.first
  let y := endpointScores Mᵣ x track.newBody.edges
  have hx : Spread B x := output_spread hrow _ track.first_mark.ne_nil
  have hxUpper (j : Fin 3) : x j ≤ reward + 2 * B / 3 := by
    have hm := rewarded_word_mean_le (marked := marked) (reward := reward)
      hmean (fun _ => 0) track.first
    have hcount := track.first_mark.count
    rw [hcount, Nat.cast_one, one_mul] at hm
    have h0 : meanScore (fun _ => 0) = 0 := by norm_num [meanScore]
    linarith only [hm, h0, (mean_near_coordinate hx j).1]
  have hy : Spread B y := by
    by_cases hnil : track.newBody.edges = []
    · simpa only [y, hnil, endpointScores, List.foldl_nil] using hx
    · exact output_spread hrow x hnil
  have hx' : x ≤ (fun _ : Fin 3 => (0 : ℝ) + (reward + 2 * B / 3)) :=
    fun j => by simpa only [zero_add] using hxUpper j
  have hshift (j : Fin 3) :
      y j ≤ endpointScores Mᵣ (fun _ => 0) track.newBody.edges j +
        (reward + 2 * B / 3) := by
    calc
      y j ≤ endpointScores Mᵣ (fun _ => 0 + (reward + 2 * B / 3)) track.newBody.edges j :=
        endpointScores_mono Mᵣ track.newBody.edges hx' j
      _ = _ := congrFun
        (endpointScores_add_const Mᵣ track.newBody.edges (fun _ => 0) (reward + 2 * B / 3)) j
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin 3))
    (endpointScores Mᵣ (fun _ => 0) track.newBody.edges)
  rw [← matrixMinimum_eq_inf Mᵣ track.newBody.edges] at hj
  have hmeanY : meanScore y ≤ matrixMinimum Mᵣ track.newBody.edges + reward + 4 * B / 3 := by
    linarith only [(mean_near_coordinate hy j).2, hshift j, hj]
  have hbody : matrixMinimum Mᵣ track.newBody.edges ≤ β * (track.newBody.length : ℝ) := by
    by_cases hpos : 0 < track.newBody.length
    · have hmem : matrixMinimum Mᵣ track.newBody.edges / (track.newBody.length : ℝ) ∈
          cappedRates (intermarkCap d.word.length (kStar d B)) Mᵣ marked G P :=
        ⟨track.newBody, hpos, track.body_cap, rfl⟩
      have hr := hupper hmem
      have hreal : 0 < (track.newBody.length : ℝ) := by exact_mod_cast hpos
      exact (div_le_iff₀ hreal).mp hr
    · have hl : track.newBody.length = 0 := by omega
      have hn : track.newBody.edges = [] :=
        List.length_eq_zero_iff.mp (track.newBody.edges_length.trans hl)
      rw [matrixMinimum_eq_terminal, hn, hl]
      simp [endpointScores, terminalPayoff]
  have hlen : track.newBody.length ≤ w.length := by
    have hs := congrArg List.length track.old_split
    simp only [List.length_append, EdgeGraph.Walk.edges_length] at hs
    have hb := track.body_length
    rw [EdgeGraph.Walk.edges_length] at hb
    omega
  have hlenReal : (track.newBody.length : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hlen
  calc
    matrixMinimum Mᵣ w.edges =
        terminalPayoff (fun _ => 0)
          (endpointScores Mᵣ (endpointScores Mᵣ x track.oldBody) track.tail.edges) := by
      simp only [matrixMinimum_eq_terminal, track.old_split, scores_append, x]
    _ ≤ terminalPayoff (fun _ => 0) (endpointScores Mᵣ y track.tail.edges) :=
      terminalPayoff_mono _ (endpointScores_mono Mᵣ track.tail.edges (track.dominates x hx))
    _ ≤ meanScore y := unmarked_suffix_upper hmean y track.tail_unmarked
    _ ≤ _ := by
      linarith only [hmeanY, hbody, mul_le_mul_of_nonneg_left hlenReal hβ]

include hrow hmean htarget he in
/-- If the normalized free-endpoint maxima converge, their limit is the
supremum of the capped physical word rates. The reverse inequality uses
periodic repetitions of a single such word at `P`. -/
theorem value_eq_cappedRate {best : ℕ → ℝ} {value β : ℝ}
    (hbest : ∀ T, IsGreatest ((matrixMinimum Mᵣ) '' horizonWords G (fun _ _ => True) T)
        (best T))
    (hlim : Tendsto (fun T : ℕ => best T / (T : ℝ)) atTop (𝓝 value))
    (hsup : IsLUB (cappedRates (intermarkCap d.word.length (kStar d B)) Mᵣ marked G P) β) :
    value = β := by
  have hp := word_length_pos d
  have hlen : d.word.edges.length ≤ intermarkCap d.word.length (kStar d B) := by
    rw [EdgeGraph.Walk.edges_length]
    exact (show d.word.length ≤ 2 * d.word.length - 1 by omega).trans (le_max_left _ _)
  have hu : CappedBody marked (intermarkCap d.word.length (kStar d B)) d.word.edges := by
    simpa only [List.nil_append] using CappedBody.snoc CappedBody.nil d.final_mark hlen
  have hmem : matrixMinimum Mᵣ d.word.edges / (d.word.length : ℝ) ∈
      cappedRates (intermarkCap d.word.length (kStar d B)) Mᵣ marked G P :=
    ⟨d.word, hp, hu, rfl⟩
  have hβ : 0 ≤ β := (div_nonneg (d.gain_pos.le.trans d.gain_le) (Nat.cast_nonneg _)).trans
    (hsup.1 hmem)
  apply le_antisymm
  · apply value_le_of_finite_upper (e := reward + 4 * B / 3) (K := β) _ hlim
    intro T _
    obtain ⟨a, ⟨s, t, w, _, hT, rfl⟩, hvalue⟩ := (hbest T).1
    rw [← hvalue, ← hT]
    simpa only [add_assoc, add_comm, add_left_comm] using
      matrixMinimum_le_of_cappedRates d hrow hmean htarget he hβ hsup.1 w
  · apply hsup.2
    rintro r ⟨w, hn, _, rfl⟩
    apply Q61ApproximateReturnStability.loop_rate_le_value Mᵣ w hn _ hlim
    intro s t q
    exact (hbest q.length).2 ⟨q.edges, ⟨s, t, q, True.intro, rfl, rfl⟩, rfl⟩

end Rates

/-- The audited (e=7/4) instance has (p=2), (g=1/12), (B≥3),
and (B₀≥0). Every admissible threshold therefore retains its 19-edge
intermark piece. -/
theorem audited_cap_lower_bound {B B₀ : ℝ} {k : ℕ} (hB : 3 ≤ B) (hB₀ : 0 ≤ B₀)
    (hk : (7 / 4 : ℝ) + 2 * B + B₀ ≤ (k : ℝ) * (1 / 12 : ℝ)) :
    185 ≤ intermarkCap 2 k := by
  have hkReal : (93 : ℝ) ≤ (k : ℝ) := by linarith
  have hkNat : 93 ≤ k := by exact_mod_cast hkReal
  exact (show 185 ≤ 2 * k - 1 by omega).trans (le_max_right _ _)

end

end Q61FiniteIntermarkCap
