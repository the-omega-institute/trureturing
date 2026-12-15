import NativeSlotJointContrast
namespace NativeSlotJointOpt
open Real Filter NativeSlotEighteen NativeSlotScalarCode NativeSlotDirectional
open NativeSlotIsolatedHit NativeSlotCycle NativeSlotProjectedCorner NativeSlotDecoder
open NativeSlotFiniteProbe NativeSlotHeightLaw NativeSlotRobustHit
open NativeSlotJointPair (M onlyTwo)
open scoped Topology
noncomputable section

def Good (B r : ℝ) (D : ℝ → Vec → Fin 18 → Prop) := ∀ y h, Valid B y h →
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (c : ℝ) (u w : Vec), |c-full y h| ≤ r*t →
    (∀ i, |u i-traceAt y h i t| ≤ r*t) → (∀ i, |w i-traceAt y h i (-t)| ≤ r*t) →
    ∀ k, D t (NativeSlotRawProbe.raw t c u w) k ↔ Hit y h k

theorem realize (B r : ℝ) (D : ℝ → Vec → Fin 18 → Prop) (g : Good B r D)
    (y h : ℝ) (v : Valid B y h) (q : 0 ≤ r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : Vec, ‖x-probe y h t‖ ≤ 2*r →
      ∀ k, D t x k ↔ Hit y h k := by
  filter_upwards [g y h v,self_mem_nhdsWithin] with t ok pt
  change 0 < t at pt
  intro x hx
  let w (a : ℝ) : Vec := fun i => traceAt y h i a + (x i - probe y h t i)*t/2
  have b (a : ℝ) (i : Fin 18) : |w a i-traceAt y h i a| ≤ r*t := by
    have z := (norm_le_pi_norm (x-probe y h t) i).trans hx
    rw [Pi.sub_apply,Real.norm_eq_abs] at z
    unfold w
    rw [add_sub_cancel_left,abs_div,abs_mul,abs_of_pos pt,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith
  have eq : NativeSlotRawProbe.raw t (full y h) (w t) (w (-t)) = x := by
    funext i
    unfold NativeSlotRawProbe.raw w
    rw [NativeSlotRawProbe.identity]
    field_simp
    ring
  have l := ok (full y h) (w t) (w (-t)) (by simp [mul_nonneg q pt.le]) (b t) (b (-t))
  rwa [eq] at l

theorem shape (y h B : ℝ) (v : Valid B y h) (cap : B < log 3)
    (i : Fin 18) (hit : Hit y h i) (t : ℝ) :
    scan y h t = M*|(i.val:ℝ)-t| * alt i/18 := by
  have l (j : Fin 18) (ne : j ≠ i) : atom (y+j.val*h) = 0 := by
    by_contra nz
    have eq := (onlyTwo y h B v cap j ((support y h j).mp nz)).trans
      (onlyTwo y h B v cap i hit).symm
    apply ne
    apply Fin.ext
    exact_mod_cast mul_right_cancel₀ v.2.1.ne' (add_left_cancel eq)
  unfold scan
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ n => by rw [l j n]; ring),
    onlyTwo y h B v cap i hit,show atom (log 2) = M by simpa [M,floorSignal] using dyadic 0]

theorem upper (rh : RiemannHypothesis) (B r : ℝ) (lo : log 2 < B) (cap : B < log 3)
    (q : 0 ≤ r) (D : ℝ → Vec → Fin 18 → Prop) (g : Good B r D) : r ≤ M/36 := by
  have pos := log_pos (by norm_num : (1:ℝ)<2)
  let h := min (log 2/4) ((B-log 2)/18)
  have hp : 0 < h := by unfold h; exact lt_min (by linarith) (by linarith)
  have a : h ≤ log 2/4 := min_le_left _ _
  have b : h ≤ (B-log 2)/18 := min_le_right _ _
  let y := log 2 - 2*h
  have v : Valid B (log 2) h := ⟨pos,hp,by linarith⟩
  have w : Valid B y h := by unfold y; exact ⟨by linarith,hp,by linarith⟩
  have m : atom (log 2) ≠ 0 := by
    rw [show atom (log 2) = M by simpa [M,floorSignal] using dyadic 0]
    unfold M floorSignal
    positivity
  have z : Hit (log 2) h 0 := by rw [← support]; simpa using m
  have u : Hit y h 2 := by
    rw [← support,show y+(↑(2 : Fin 18).val : ℝ)*h = log 2 by unfold y; norm_num]
    exact m
  have miss : ¬Hit y h 0 := by
    intro hit
    have e := onlyTwo y h B w cap 0 hit
    norm_num [y] at e
    linarith
  have mp : 0 < M := by unfold M floorSignal; positivity
  have close : ‖readings (log 2) h - readings y h‖ ≤ M/9 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M/9)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    unfold readings
    rw [shape _ _ _ v cap 0 z,shape _ _ _ w cap 2 u]
    norm_num [alt]
    have l := Nat.cast_nonneg (α := ℝ) i.val
    rw [abs_le]
    rcases le_total (i.val:ℝ) 2 with j|j
    · rw [abs_of_nonneg (sub_nonneg.mpr j)]
      constructor <;> nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr j)]
    constructor <;> nlinarith
  have sep : 4*r ≤ ‖readings (log 2) h - readings y h‖ := by
    apply ge_of_tendsto (((limit rh _ _ pos hp).sub (limit rh _ _ w.1 hp)).norm)
    filter_upwards [realize B r D g _ _ v q,realize B r D g _ _ w q] with t l j
    let x := probe (log 2) h t
    let s := probe y h t
    change 4*r ≤ ‖x-s‖
    by_contra! small
    let c := (1/2:ℝ) • (x+s)
    have i : ‖c-x‖ ≤ 2*r := by
      rw [show c-x = (1/2:ℝ) • (s-x) by unfold c; module,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),norm_sub_rev]
      linarith
    have k : ‖c-s‖ ≤ 2*r := by
      rw [show c-s = (1/2:ℝ) • (x-s) by unfold c; module,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
      linarith
    exact miss ((j c k 0).mp ((l c i 0).mpr z))
  linarith

theorem lower (rh : RiemannHypothesis) (B r : ℝ) (cap : B < log 3)
    (q : 0 ≤ r) (m : r < M/36) : ∃ D, Good B r D :=
  ⟨fun _ x => NativeSlotJointContrast.decode (x 0) (x 17),
    fun y h v => NativeSlotJointContrast.recover rh B y h r v cap q m⟩

#print axioms upper
#print axioms lower
end
end NativeSlotJointOpt
