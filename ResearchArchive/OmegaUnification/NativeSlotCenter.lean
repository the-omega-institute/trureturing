import NativeSlotChord
import Mathlib.Analysis.InnerProductSpace.PiL2
import NativeSlotVariance
import Mathlib.Analysis.Convex.StdSimplex
namespace NativeSlotCenter
open NativeSlotVariance Finset Filter
open scoped Topology RealInnerProductSpace
noncomputable section
variable {ι E F : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem move [DecidableEq ι] (p : ι → ℝ) (y : ι → F) (r : ι → ℝ) (i : ι)
    (t : ℝ) (a : 0 ≤ t) (b : t ≤ 1) :
    dual ((1-t) • p + t • Pi.single i 1) y r =
      dual p y r + t*(‖y i-mean p y‖^2-r i-dual p y r-t*‖y i-mean p y‖^2) := by
  have e : mean ((1-t) • p + t • Pi.single i 1) y =
      (1-t) • mean p y + t • y i := by
    unfold mean
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,mul_smul,sum_add_distrib,
      ← smul_sum]
    simp [Pi.single_apply,ite_smul]
  unfold dual
  rw [e,norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (y i),norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg a,abs_of_nonneg (sub_nonneg.mpr b)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,sum_add_distrib,
    ← mul_sum]
  simp [Pi.single_apply,ite_mul]
  ring

theorem center (x : ι → E) (y : ι → F) (K : ℝ) (k : 0 ≤ K)
    (h : ∀ i j, ‖y i-y j‖^2 ≤ K*‖x i-x j‖^2) :
    ∃ z : F, ∀ i, ‖y i-z‖^2 ≤ K*‖x i‖^2 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ => exact ⟨0,fun i => isEmptyElim i⟩
  | inr hi =>
    let r := fun i => K*‖x i‖^2
    have c : Continuous (fun p => dual p y r) := by
      unfold dual mean
      fun_prop
    obtain ⟨p,hp,m⟩ := (isCompact_stdSimplex ℝ ι).exists_isMaxOn
      ⟨_,single_mem_stdSimplex ℝ hi.some⟩ c.continuousOn
    have a : dual p y r ≤ 0 := certificate x y K k h p hp.1 hp.2
    refine ⟨mean p y,?_⟩
    intro i
    let d := ‖y i-mean p y‖^2
    have e : d-r i-dual p y r ≤ 0 := by
      have u : Tendsto (fun t : ℝ => t*d) (𝓝[>] 0) (𝓝 0) := by
        simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
          nhdsWithin_le_nhds).mul_const d
      apply ge_of_tendsto u
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds zero_lt_one)] with t ht bt
      have pt : 0 < t := ht
      have b : t ≤ 1 := le_of_lt bt
      have v : dual ((1-t) • p + t • Pi.single i 1) y r ≤ dual p y r :=
        m ((convex_stdSimplex ℝ ι) hp (single_mem_stdSimplex ℝ i)
          (sub_nonneg.mpr b) pt.le (by ring))
      rw [move p y r i t pt.le b] at v
      unfold d
      nlinarith
    change d ≤ r i
    linarith

theorem arbitrary {J : Type} [ProperSpace F] (x : J → E) (y : J → F)
    (K : ℝ) (k : 0 ≤ K) (h : ∀ i j, ‖y i-y j‖^2 ≤ K*‖x i-x j‖^2) :
    ∃ z : F, ∀ i, ‖y i-z‖^2 ≤ K*‖x i‖^2 := by
  classical
  cases isEmpty_or_nonempty J with
  | inl _ => exact ⟨0,fun i => isEmptyElim i⟩
  | inr hj =>
    let a := hj.some
    let t := fun s : Finset J => {z : F | ∀ i ∈ insert a s, ‖y i-z‖^2 ≤ K*‖x i‖^2}
    have c (s : Finset J) : IsClosed (t s) := by
      unfold t
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) continuous_const
    have d : Directed (· ⊇ ·) t := by
      intro s u
      exact ⟨s ∪ u,fun _ hz i hi => hz i (insert_subset_insert a (subset_union_left) hi),
        fun _ hz i hi => hz i (insert_subset_insert a (subset_union_right) hi)⟩
    have b (s : Finset J) : (t s).Nonempty := by
      obtain ⟨z,hz⟩ := center (fun i : ↥(insert a s) => x i) (fun i => y i.val)
        K k (fun i j => h i j)
      exact ⟨z,fun i hi => hz ⟨i,hi⟩⟩
    have m (s : Finset J) : IsCompact (t s) := by
      apply (isCompact_closedBall (y a) (Real.sqrt (K*‖x a‖^2))).of_isClosed_subset (c s)
      intro z hz
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
      exact Real.le_sqrt_of_sq_le (hz a (mem_insert_self _ _))
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t d b m c
    exact ⟨z,fun i => Set.mem_iInter.mp hz {i} i (by simp)⟩

theorem extend {J : Type} [ProperSpace F] (x : J → E) (y : J → F)
    (K : ℝ) (k : 0 ≤ K) (h : ∀ i j, ‖y i-y j‖^2 ≤ K*‖x i-x j‖^2) :
    ∃ f : E → F, (∀ i, f (x i) = y i) ∧ ∀ a b, ‖f a-f b‖^2 ≤ K*‖a-b‖^2 := by
  classical
  let S : Set (Set (E × F)) := {s | ∀ p ∈ s, ∀ q ∈ s,
    ‖p.2-q.2‖^2 ≤ K*‖p.1-q.1‖^2}
  have u (c : Set (Set (E × F))) (hc : c ⊆ S) (d : IsChain (· ⊆ ·) c) (_ : c.Nonempty) :
      ∃ s ∈ S, ∀ t ∈ c, t ⊆ s := by
    refine ⟨⋃₀ c,?_,fun t ht => Set.subset_sUnion_of_mem ht⟩
    intro p hp q hq
    obtain ⟨s,hs,a⟩ := Set.mem_sUnion.mp hp
    obtain ⟨t,ht,b⟩ := Set.mem_sUnion.mp hq
    rcases d.total hs ht with e|e
    · exact hc ht p (e a) q b
    · exact hc hs p a q (e b)
  have g : Set.range (fun i => (x i,y i)) ∈ S := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact h i j
  obtain ⟨m,sub,hm⟩ := zorn_subset_nonempty S u _ g
  have total (a : E) : ∃ b : F, (a,b) ∈ m := by
    obtain ⟨b,hb⟩ := arbitrary (fun i : m => i.val.1-a) (fun i => i.val.2) K k
      (by intro i j; rw [sub_sub_sub_cancel_right]; exact hm.1 _ i.property _ j.property)
    have e : insert (a,b) m ∈ S := by
      rintro p (rfl|hp) q (rfl|hq)
      · simp
      · rw [norm_sub_rev,norm_sub_rev _ q.1]
        exact hb ⟨q,hq⟩
      · exact hb ⟨p,hp⟩
      · exact hm.1 p hp q hq
    exact ⟨b,hm.2 e (Set.subset_insert _ _) (Set.mem_insert _ _)⟩
  choose f hf using total
  refine ⟨f,?_,fun a b => hm.1 _ (hf a) _ (hf b)⟩
  intro i
  have v : ‖f (x i)-y i‖^2 ≤ K*‖x i-x i‖^2 :=
    hm.1 _ (hf _) _ (sub ⟨i,rfl⟩)
  apply sub_eq_zero.mp
  simpa using v

open NativeSlotFirst in
theorem decoder :
    ∃ f : EuclideanSpace ℝ (Fin 18) → ℂ,
      (∀ x : ℝ, f (WithLp.toLp 2 (fun i : Fin 18 => signal (x+θ i.val))) =
        (⟨Real.cos (6*x),Real.sin (6*x)⟩ : ℂ)) ∧
      ∀ a b, ‖f a-f b‖^2 ≤ 4/21*‖a-b‖^2 := by
  apply extend _ _ _ (by norm_num)
  intro x y
  have h := NativeSlotChord.sharp.1 x y
  rw [← Fin.sum_univ_eq_sum_range (fun k => (signal (x+θ k)-signal (y+θ k))^2) 18] at h
  rw [Complex.sq_norm,Complex.normSq_apply,EuclideanSpace.norm_sq_eq]
  simp only [Complex.sub_re,Complex.sub_im,PiLp.sub_apply,
    Real.norm_eq_abs,sq_abs,← sq]
  rw [add_comm]
  exact h

#print axioms decoder
#print axioms extend
#print axioms arbitrary
#print axioms center
#print axioms move
end
end NativeSlotCenter
