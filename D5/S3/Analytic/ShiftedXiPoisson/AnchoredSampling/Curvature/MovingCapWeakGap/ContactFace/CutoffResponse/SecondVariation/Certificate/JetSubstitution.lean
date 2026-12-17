/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetSubstitution
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Substitution for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetRounding

open Finset Finsupp MvPowerSeries
namespace NymanTaylor

private def exponentEmbedding {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (ι → ℕ) ↪ (ι →₀ ℕ) where
  toFun := ofCoordinates
  inj' := by
    intro f g h
    funext i
    simpa using DFunLike.congr_fun h i

def exponentWindow {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Finset (ι →₀ ℕ) :=
  ((Fintype.piFinset fun _ : ι => range n).map exponentEmbedding).filter fun m =>
    ∑ i, m i < n

theorem mem_exponentWindow {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {m : ι →₀ ℕ} :
    m ∈ exponentWindow n ↔ m.degree < n := by
  rw [exponentWindow, mem_filter, Finsupp.degree_eq_sum]
  constructor
  · exact And.right
  · intro hm
    refine ⟨mem_map.mpr ⟨fun i => m i, ?_, ?_⟩, hm⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact mem_range.mpr ((single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)).trans_lt hm)
    · ext i
      rfl

-- Interval multiplication need not preserve associations, so a certified product
-- fixes the same left-to-right enumeration for its approximations and proof.
def JetBounds.listProd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : List κ) (J : κ → JetBounds ι) : JetBounds ι :=
  (s.map J).foldr JetBounds.mul (.constant (constantBounds 1))

theorem JetBounds.listProd_sound {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (s : List κ) {J : κ → JetBounds ι} {p : κ → MvPowerSeries ι ℝ}
    {n : ℕ} (h : ∀ i ∈ s, (J i).Encloses (p i) n) :
    (JetBounds.listProd s J).Encloses ((s.map p).prod) n := by
  induction s with
  | nil =>
    simpa [JetBounds.listProd] using JetBounds.constant_sound (ι := ι) (constantBounds_sound 1) n
  | cons i s ih =>
    exact JetBounds.mul_sound (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

def JetBounds.substitute {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (coordinates : List ι)
    (p : JetBounds ι) (q : ι → JetBounds κ) (n : ℕ) : JetBounds κ :=
  JetBounds.sum (exponentWindow n) fun m =>
    (JetBounds.listProd coordinates (fun i => (q i).pow (m i))).scale (p m)

theorem JetBounds.substitute_sound {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {coordinates : List ι}
    (hDistinct : coordinates.Nodup) (hComplete : coordinates.toFinset = univ)
    {p : MvPowerSeries ι ℝ} {q : ι → MvPowerSeries κ ℝ}
    {P : JetBounds ι} {Q : ι → JetBounds κ} {n : ℕ}
    (hp : P.Encloses p n) (hq : ∀ i, (Q i).Encloses (q i) n)
    (hz : ∀ i, (q i).constantCoeff = 0) :
    (JetBounds.substitute coordinates P Q n).Encloses (p.subst q) n := by
  have hPoly : p.truncTotal n = ∑ m ∈ exponentWindow n, MvPolynomial.monomial m (p.coeff m) := by
    have hWin : (finite_of_degree_lt n).toFinset = exponentWindow (ι := ι) n := by
      ext m
      simp [mem_exponentWindow]
    simp [truncTotal, hWin, truncFinset]
  have hProd (m : ι →₀ ℕ) :
      (coordinates.map (fun i => q i ^ m i)).prod = m.prod (fun i e => q i ^ e) := by
    rw [← List.prod_toFinset _ hDistinct, hComplete, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hSum := JetBounds.sum_sound (s := exponentWindow n) fun m hm =>
    JetBounds.scale_sound (hp m (mem_exponentWindow.mp hm)) <|
      JetBounds.listProd_sound coordinates (fun i _ => JetBounds.pow_sound (hq i) (m i))
  intro z hzDegree
  have hTrunc := truncTotal_subst_eq_truncTotal_truncTotal_subst (k := n) (f := p) hz
  have hCoeff := congrArg (fun g : MvPolynomial κ ℝ => g.coeff z) hTrunc
  simp only [coeff_truncTotal _ hzDegree] at hCoeff
  rw [hCoeff, subst_coe (a := q) (p.truncTotal n), hPoly, map_sum]
  simp only [MvPolynomial.aeval_monomial, MvPowerSeries.algebraMap_apply]
  simpa [JetBounds.substitute, hProd] using hSum z hzDegree

end NymanTaylor
