import NativeSlotNegative
namespace NativeSlotSignedRange
open Real Filter NativeSlotWave NativeSlotHeightLaw NativeSlotPrimeArc
open NativeSlotCycle NativeSlotAllAngles NativeSlotLimitInterval
open scoped Topology
noncomputable section

def attain (h T : ℕ → ℝ) : Set ℝ := {L | ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧
    Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n) atTop (𝓝 L)}

theorem closed (h T : ℕ → ℝ) : IsClosed (attain h T) := by
  apply IsSeqClosed.isClosed
  intro L l m u
  change ∀ i, ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧
    Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n) atTop (𝓝 (L i)) at m
  choose y a p q using m
  let e (i : ℕ) : ℝ := 1/(i+1 : ℝ)
  let E (i n : ℕ) := (full (y i n) (h n)-finite (y i n) (h n) (T n))/h n
  have w (i : ℕ) : ∀ᶠ n in atTop,
      |y i n*T n/log (T n)| < e i ∧ |E i n - L i| < e i := by
    have ep : 0 < e i := by unfold e; positivity
    have v := (q i).sub_const (L i)
    rw [sub_self] at v
    have g := (p i).abs
    have j := v.abs
    rw [abs_zero] at g j
    exact (g.eventually_lt_const ep).and (j.eventually_lt_const ep)
  obtain ⟨f,hf,hw⟩ := diagonal _ w
  have z : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => y (f n) n,fun n => a _ _,?_,?_⟩
  · exact squeeze_zero_norm' (hw.mono fun _ hn => hn.1.le) (z.comp hf)
  · have v : Tendsto (fun n => E (f n) n - L (f n)) atTop (𝓝 0) :=
      squeeze_zero_norm' (hw.mono fun _ hn => hn.2.le) (z.comp hf)
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using v.add (u.comp hf)

theorem interpolate (rh : RiemannHypothesis) (h T : ℕ → ℝ)
    (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (A B : ℝ) (ha : A ∈ attain h T) (hb : B ∈ attain h T)
    (t : ℝ) (p : 0 ≤ t) (r : t ≤ 1) : (1-t)*A + t*B ∈ attain h T := by
  obtain ⟨u,a,hu,eu⟩ := ha
  obtain ⟨v,c,hv,ev⟩ := hb
  let E (n : ℕ) (x : ℝ) := (full x (h n) - finite x (h n) (T n))/h n
  have cg : Continuous G := NativeSlotEndpoint.uniform.continuous
    (Eventually.frequently (Eventually.of_forall fun s => by unfold F; fun_prop))
  have ce (n : ℕ) : ContinuousOn (E n) (Set.uIcc (u n) (v n)) := by
    let g (x : ℝ) := ((∑ i : Fin 18, 2*G (x+i.val*h n)*alt i)/18 - finite x (h n) (T n))/h n
    have j : Continuous g := by unfold g finite F; fun_prop
    apply j.continuousOn.congr
    intro x hx
    have xp : 0 < x := (lt_min (a n) (c n)).trans_le hx.1
    unfold E g full
    rw [(spectral rh _ _ xp (b n).le).tsum_eq]
    have w (i : Fin 18) : sample x (h n) i = 2*G (x+i.val*h n) := by
      have := b n
      exact NativeSlotPrimeHalf.twice rh _ (by positivity)
    simp only [dot,w]
  have pick (n : ℕ) : ∃ x ∈ Set.uIcc (u n) (v n),
      E n x = (1-t)*E n (u n) + t*E n (v n) := by
    apply intermediate_value_uIcc (ce n)
    rcases le_total (E n (u n)) (E n (v n)) with l|l
    · rw [Set.uIcc_of_le l]
      constructor <;> nlinarith
    · rw [Set.uIcc_comm,Set.uIcc_of_le l]
      constructor <;> nlinarith
  choose y hy ey using pick
  have pos (n : ℕ) : 0 < y n := (lt_min (a n) (c n)).trans_le (hy n).1
  refine ⟨y,pos,?_,?_⟩
  · have s := hu.add hv
    rw [zero_add] at s
    apply squeeze_zero' _ _ s
    · filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
      exact div_nonneg (mul_nonneg (pos n).le (by linarith)) (log_pos hn).le
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    rw [← add_div,← add_mul]
    have j : y n ≤ u n + v n := (hy n).2.trans (max_le (by linarith [c n]) (by linarith [a n]))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right j (by linarith)) (log_pos hn).le
  · have l := (eu.const_mul (1-t)).add (ev.const_mul t)
    exact l.congr' (Eventually.of_forall fun n => (ey n).symm)


theorem signedRange (rh : RiemannHypothesis) (h T : ℕ → ℝ) (d : ℝ)
    (q : 0 < d) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    ∃ m : ℝ, -(d⁻¹/π/18) ≤ m ∧ m ≤ -1/(1800*π*d) ∧
      attain h T = Set.Icc m (d⁻¹/π/18) := by
  let U := d⁻¹/π/18
  have top : U ∈ attain h T := NativeSlotEndpoint.boundary rh h T d q b ht hh
  have neg : -1/(1800*π*d) ∈ attain h T := NativeSlotNegative.signedLimit rh h T d q b ht hh
  have bound (x : ℝ) (hx : x ∈ attain h T) : -U ≤ x ∧ x ≤ U := by
    obtain ⟨y,a,hy,e⟩ := hx
    exact abs_le.mp (((NativeSlotSharpEndpoint.sharp rh h T d q b ht hh |x|).mp
      ⟨y,a,hy,e.abs⟩).2)
  have bb : BddBelow (attain h T) := ⟨-U,fun x hx => (bound x hx).1⟩
  let m := sInf (attain h T)
  have bot : m ∈ attain h T := (closed h T).csInf_mem ⟨U,top⟩ bb
  have mn : m ≤ -1/(1800*π*d) := csInf_le bb neg
  refine ⟨m,(bound m bot).1,mn,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨csInf_le bb hx,(bound x hx).2⟩
  · rintro ⟨l,r⟩
    have up : 0 < U := by unfold U; positivity
    have np : -1/(1800*π*d) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have g : 0 < U-m := by linarith
    have j := interpolate rh h T b ht m U bot top ((x-m)/(U-m))
      (div_nonneg (sub_nonneg.mpr l) g.le) ((div_le_one g).mpr (by change x ≤ U at r; linarith))
    convert j using 1
    field_simp
    ring

#print axioms signedRange
#print axioms closed
#print axioms interpolate
end
end NativeSlotSignedRange
