/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48CasimirVacuumProjection
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Virasoro action and the exact weight-twelve Casimir vacuum projection at c=48. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirTrace
import D5.S3.VertexAlgebra.StateField.C48VacuumWordTrace

/-! Positive modes reduce the ordinary Casimir to its normalized vacuum
pairing. The exact rational Gram system identifies its weight-twelve vacuum
projection. Source: lexa-ms, c=48 research checkpoint
`d4bd775d9401ff077706315ede318025a6cf04b7`, C48CasimirTrace.lean,
C48MixedPrimaryTrace.lean, and C48VacuumWordTrace.lean. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirVacuumProjection

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary mem_primary_iff)
open C48CasimirTrace (casimir casimir_mem_grade)
open C48VacuumWard (descendantLevel positiveWord wardFactor vacuumGram vacuumWord)
open BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open LinearMap (BilinForm)
open scoped BigOperators

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
  (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V)
  (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)

section Ward

/-- Translation and the primary Virasoro identities give the mode commutator. -/
private theorem primary_commutator {ω a : V} {h : ℤ}
    (translate : ∀ n : ℤ, ∀ v x : V, μ n (F.translation v) x = -(n : ℂ) • μ (n - 1) v x)
    (LminusOne : μ 0 ω a = F.translation a)
    (weight_eq : μ 1 ω a = (h : ℂ) • a)
    (highest : ∀ r > (0 : ℤ), μ (r + 1) ω a = 0)
    (m j : ℤ) (x : V) :
    μ (m + 1) ω (μ j a x) - μ j a (μ (m + 1) ω x) =
      (((m + 1) * (h - 1) - j : ℤ) : ℂ) • μ (m + j) a x := by
  classical
  have raw := (F.borcherds ω a x (m + 1) j 0).2.2.2
  change (∑ᶠ i : ℕ, integerBinomial (m + 1) i • μ (m + 1 + j - i) (μ (0 + i) ω a) x) =
    ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial 0 i) •
      (μ (m + 1 + 0 - i) ω (μ (j + i) a x) -
        epsilon 0 • μ (j + 0 - i) a (μ (m + 1 + i) ω x)) at raw
  let term (i : ℕ) := integerBinomial (m + 1) i • μ (m + 1 + j - i) (μ (0 + i) ω a) x
  have support : Function.support term ⊆ Finset.range 2 := by
    intro i hi
    by_contra hout
    have hi₂ : 2 ≤ i := Nat.le_of_not_gt (fun hp => hout (Finset.mem_range.mpr hp))
    have hz : μ (0 + (i : ℤ)) ω a = 0 := by
      simpa only [show (i : ℤ) - 1 + 1 = 0 + i by omega] using
        highest ((i : ℤ) - 1) (by omega)
    exact hi (by simp only [term, hz, map_zero, LinearMap.zero_apply, smul_zero])
  change (∑ᶠ i, term i) = _ at raw
  rw [finsum_eq_sum_of_support_subset _ support, finsum_eq_single _ 0] at raw
  · calc
      _ = (-((m + 1 + j : ℤ) : ℂ) + ((m + 1 : ℤ) : ℂ) * (h : ℂ)) • μ (m + j) a x := by
        rw [add_smul, mul_smul]
        simpa [term, Finset.sum_range_succ, integerBinomial, epsilon, LminusOne, weight_eq,
          translate, show m + 1 + j - 1 = m + j by omega] using raw.symm
      _ = _ := by
        congr 1
        push_cast
        ring
  · intro i hi
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]

/-- Borcherds and translation covariance identify the modes of a translated state. -/
private theorem translation_mode_of_conformal {ω : V} (translate : F.translation = μ 0 ω)
    (n : ℤ) (a x : V) : μ n (F.translation a) x = -(n : ℂ) • μ (n - 1) a x := by
  have raw := (F.borcherds ω a x 0 n 0).2.2.2
  change (∑ᶠ i : ℕ, integerBinomial 0 i • μ (0 + n - i) (μ (0 + i) ω a) x) =
    ∑ᶠ i : ℕ, ((-1 : ℂ) ^ i * integerBinomial 0 i) •
      (μ (0 + 0 - i) ω (μ (n + i) a x) -
        epsilon 0 • μ (n + 0 - i) a (μ (0 + i) ω x)) at raw
  rw [finsum_eq_single _ 0, finsum_eq_single _ 0] at raw
  · have cov := congrArg (fun t : Module.End ℂ V => t x) (F.covariance a n)
    change F.translation (μ n a x) - μ n a (F.translation x) =
      -(n : ℂ) • μ (n - 1) a x at cov
    simpa [integerBinomial, epsilon, ← translate, cov] using raw
  · intro i hi
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]
  · intro i hi
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]

include vir grades gradeOne primaryRange in
private theorem primary_highest (p : P) (r : ℤ) (hr : 0 < r) :
    μ (r + 1) ω (iP p) = 0 := by
  obtain ⟨x, hx, hval⟩ := Submodule.mem_map.mp (primaryRange ▸ LinearMap.mem_range_self iP p)
  rw [← hval]
  exact (mem_primary_iff vir grades gradeOne x).mp hx r hr

variable (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)

variable (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)

include vir grades gradeOne primaryRange translate weightThree in
/-- A positive Virasoro mode lowers the ordinary Casimir with its Ward coefficient. -/
theorem virasoro_casimir (n m : ℤ) (hm : 0 < m) :
    μ (m + 1) ω (casimir F n iP b hs) =
      ((n + 2 * m - 3 : ℤ) : ℂ) • casimir F (n - m) iP b hs := by
  unfold casimir
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have step := primary_commutator (translation_mode_of_conformal translate)
    (show μ 0 ω (iP (b i)) = F.translation (iP (b i)) by rw [translate])
    (h := 3) (weightThree (b i))
    (primary_highest vir grades gradeOne iP primaryRange (b i)) m (5 - n)
    (iP (s.dualBasis hs b i))
  rw [primary_highest vir grades gradeOne iP primaryRange _ m hm, map_zero, sub_zero,
    show (m + 1) * (3 - 1) - (5 - n) = n + 2 * m - 3 by omega,
    show m + (5 - n) = 5 - (n - m) by omega] at step
  exact step

variable (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
  (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
    form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (2 * 3 - 2 - j) (iP p) y))

include grades primaryRange pairing adjP in
/-- The odd primary adjoint and creation fix the sign of the vacuum Casimir. -/
theorem casimir_zero :
    casimir F 0 iP b hs = -(Fintype.card ι : ℂ) • F.vacuum := by
  have h := casimir_mem_grade iP primaryRange b hs 0
  rw [grades.vacuum_span] at h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have creation (p : P) : μ (-1) (iP p) F.vacuum = iP p := F.creation _
  have top : form (casimir F 0 iP b hs) F.vacuum = -(Fintype.card ι : ℂ) := by
    rw [casimir, BilinForm.sum_left]
    simp only [adjP, show (2 * 3 - 2 - (5 - 0) : ℤ) = -1 by decide, creation, pairing,
      BilinForm.apply_dualBasis_left, ite_true, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← ha, form.map_smul₂, smul_eq_mul, grades.vacuum_norm, mul_one] at top
  rw [← ha, top]

include virAdj in
private theorem vacuumWord_adjoint (rs : List ℤ) (v : V) :
    form (vacuumWord F ω rs) v = form F.vacuum (positiveWord F ω rs v) := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => rw [vacuumWord, virAdj, ih, positiveWord, LinearMap.comp_apply]

include vir grades gradeOne primaryRange translate weightThree in
private theorem positiveWord_casimir (rs : List ℤ) (valid : ∀ r ∈ rs, 0 < r) (n : ℤ) :
    positiveWord F ω rs (casimir F n iP b hs) =
      (wardFactor 3 (5 - n) rs : ℂ) • casimir F (n - rs.sum) iP b hs := by
  induction rs generalizing n with
  | nil => simp [positiveWord, wardFactor]
  | cons r rs ih =>
    rw [positiveWord, LinearMap.comp_apply,
      virasoro_casimir vir grades gradeOne iP primaryRange b hs translate weightThree
        n r (valid r (by simp)),
      map_smul, ih (fun t ht => valid t (by simp [ht])), wardFactor, List.sum_cons,
      Int.cast_mul, smul_smul]
    rw [show 5 - (n - r) = r + (5 - n) by omega,
      show n - r - rs.sum = n - (r + rs.sum) by omega,
      show (r + 1) * (3 - 1) - (5 - n) = n + 2 * r - 3 by omega]

include vir grades gradeOne primaryRange translate weightThree pairing virAdj adjP in
/-- The Gram right-hand side is the actual pairing with an adjoint vacuum word. -/
theorem vacuumWord_pair_casimir (rs : List ℤ) (valid : ∀ r ∈ rs, 0 < r) :
    form (vacuumWord F ω rs) (casimir F rs.sum iP b hs) =
      -(Fintype.card ι : ℂ) * (wardFactor 3 (5 - rs.sum) rs : ℂ) := by
  rw [vacuumWord_adjoint virAdj,
    positiveWord_casimir vir grades gradeOne iP primaryRange b hs translate weightThree rs valid,
    sub_self, casimir_zero grades iP primaryRange b hs pairing adjP, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, grades.vacuum_norm, mul_one, mul_comm]

end Ward

section Projection

/-- The ordered weight-twelve vacuum words, indexed by descending partitions
with parts at least two. -/
def vacuumWordTwelve (i : Fin 21) : List ℤ :=
  ![[12], [10, 2], [9, 3], [8, 4], [8, 2, 2], [7, 5], [7, 3, 2],
    [6, 6], [6, 4, 2], [6, 3, 3], [6, 2, 2, 2], [5, 5, 2], [5, 4, 3],
    [5, 3, 2, 2], [4, 4, 4], [4, 4, 2, 2], [4, 3, 3, 2], [4, 2, 2, 2, 2],
    [3, 3, 3, 3], [3, 3, 2, 2, 2], [2, 2, 2, 2, 2, 2]] i

/-- Rational coordinates of the vacuum component of the ordinary Casimir. -/
def vacuumCoeffTwelve (i : Fin 21) : ℚ :=
  ![-3379349881324 / 22679103, -53104744751083 / 1995761064,
    -401430148423331 / 23949132768, -29799374953967 / 2661014752,
    -5092659362315 / 1995761064, -75433169521 / 7559701, -13600617500425 / 3991522128,
    -2170806179479 / 498940266, -199979602430 / 83156711, -4535279999113 / 3991522128,
    -267609986495 / 1496820798, -813679879731 / 665253688, -305236407493 / 166313422,
    -101925877684 / 249470133, -1292483490081 / 5322029504, -432573460675 / 2661014752,
    -815894967213 / 2661014752, -51635152757 / 4354387776, -577003615237 / 23949132768,
    -534724767395 / 23949132768, -30575327857 / 179618495760] i

private def wardTwelve (i : Fin 21) : ℤ :=
  -42987519 * wardFactor 3 (-7) (vacuumWordTwelve i)

private theorem word_twelve_weight : ∀ i : Fin 21, (vacuumWordTwelve i).sum = 12 := by
  decide +kernel

private theorem word_twelve_valid (i : Fin 21) : ∀ r ∈ vacuumWordTwelve i, 1 < r := by
  have check : ∀ j : Fin 21, (vacuumWordTwelve j).all (fun r => decide (1 < r)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using check i

/-- Words of a given weight with parts at least two and bounded length. -/
private def vacuumCompositions : ℕ → ℕ → List (List ℤ)
  | 0, d => if d = 0 then [[]] else []
  | k + 1, d => if d = 0 then [[]] else
      (List.range (d - 1)).flatMap fun j =>
        (vacuumCompositions k (d - (j + 2))).map fun rs => ((j + 2 : ℕ) : ℤ) :: rs

private theorem mem_vacuumCompositions (k : ℕ) (rs : List ℤ) (hlen : rs.length ≤ k)
    (hp : ∀ r ∈ rs, 1 < r) : rs ∈ vacuumCompositions k rs.sum.toNat := by
  induction k generalizing rs with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simp [hnil, vacuumCompositions]
  | succ k ih =>
    cases rs with
    | nil => simp [vacuumCompositions]
    | cons r rs =>
      have hr := hp r (by simp)
      have htail (t : ℤ) (ht : t ∈ rs) := hp t (List.mem_cons_of_mem _ ht)
      have hsum : 0 ≤ rs.sum := List.sum_nonneg fun t ht => le_trans (by decide) (htail t ht).le
      have hk : rs.length ≤ k := Nat.le_of_succ_le_succ hlen
      let j := r.toNat - 2
      have hcast : ((j + 2 : ℕ) : ℤ) = r := by dsimp [j]; omega
      have hsub : (r + rs.sum).toNat - (j + 2) = rs.sum.toNat := by dsimp [j]; omega
      have hlt : j < (r + rs.sum).toNat - 1 := by dsimp [j]; omega
      rw [List.sum_cons, vacuumCompositions, ite_eq_right (by omega)]
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hlt,
        List.mem_map.mpr ⟨rs, hsub ▸ ih rs hk htail, by rw [hcast]⟩⟩

/-- A weight strictly below twice the next length bound guarantees that the
composition enumeration contains the word. -/
private theorem mem_vacuumCompositions_of_sum (k : ℕ) (rs : List ℤ) (hp : ∀ r ∈ rs, 1 < r)
    (bound : rs.sum < 2 * ((k : ℤ) + 1)) : rs ∈ vacuumCompositions k rs.sum.toNat := by
  have hlen : (2 : ℤ) * rs.length ≤ rs.sum := by
    clear bound
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have hr := hp r (by simp)
      have ht := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht))
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  exact mem_vacuumCompositions k rs (by omega) hp

include vir in
/-- The twenty-one listed words span the full Virasoro vacuum level at weight twelve. -/
theorem descendantLevel_twelve_eq_word_span :
    descendantLevel F ω F.vacuum 12 = Submodule.span ℂ
      (Set.range fun i => vacuumWord F ω (vacuumWordTwelve i)) := by
  apply C48VacuumWard.descendantLevel_eq_span_word_family vir vacuumWordTwelve
    word_twelve_valid word_twelve_weight
  intro rs hp ho hs
  have mem := mem_vacuumCompositions_of_sum 6 rs hp (by omega)
  rw [hs] at mem
  have cert : (vacuumCompositions 6 12).all
      (fun ts => !decide (ts.Pairwise (· ≥ ·)) ||
        (List.ofFn vacuumWordTwelve).contains ts) = true := by
    decide +kernel
  have covered := List.all_eq_true.mp cert rs mem
  simpa only [ho, decide_true, Bool.not_true, Bool.false_or, List.contains_iff_mem,
    List.mem_ofFn'] using covered

private def gramSchur {n : ℕ} (a : Vector (Vector ℚ (n + 1)) (n + 1)) :
    Vector (Vector ℚ n) n :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (a.get i.succ).get j.succ - (a.get i.succ).get 0 / (a.get 0).get 0 *
      (a.get 0).get j.succ

private theorem vector_get_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  exact Vector.getElem_ofFn i.isLt

private def gramPivotsNonzero : {n : ℕ} → Vector (Vector ℚ n) n → Bool
  | 0, _ => true
  | _ + 1, a =>
    decide ((a.get 0).get 0 ≠ 0) && gramPivotsNonzero (gramSchur a)

/-- Nonzero rational pivots certify that the matrix has trivial kernel over ℂ. -/
private theorem gramPivotsNonzero_sound {n : ℕ} (a : Vector (Vector ℚ n) n)
    (pivots : gramPivotsNonzero a = true) (x : Fin n → ℂ)
    (hx : ∀ i, (∑ j, ((a.get i).get j : ℂ) * x j) = 0) : x = 0 := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    have h := Bool.and_eq_true_iff.mp pivots
    have hp : ((a.get 0).get 0 : ℂ) ≠ 0 := by
      exact_mod_cast (of_decide_eq_true h.1 : (a.get 0).get 0 ≠ 0)
    have head := hx 0
    rw [Fin.sum_univ_succ] at head
    have tail : (fun j : Fin n => x j.succ) = 0 := by
      apply ih (gramSchur a) h.2
      intro i
      have row := hx i.succ
      rw [Fin.sum_univ_succ] at row
      simp only [gramSchur, vector_get_ofFn, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      let factor : ℂ := ((a.get i.succ).get 0 : ℂ) / ((a.get 0).get 0 : ℂ)
      have cancel : factor * ((a.get 0).get 0 : ℂ) = ((a.get i.succ).get 0 : ℂ) :=
        div_mul_cancel₀ _ hp
      linear_combination row - factor * head + x 0 * cancel
    have htail (j : Fin n) : x j.succ = 0 := congrFun tail j
    simp only [htail, mul_zero, Finset.sum_const_zero, add_zero] at head
    funext j
    exact Fin.cases ((mul_eq_zero.mp head).resolve_left hp) htail j

private def vacuumGramTwelve : Vector (Vector ℚ 21) 21 :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (vacuumGram (vacuumWordTwelve i) (vacuumWordTwelve j) : ℚ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction computes the 21 rational pivots from the Ward entries.
private theorem vacuum_gram_pivots_twelve : gramPivotsNonzero vacuumGramTwelve = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel reduction evaluates all 441 entries of the Virasoro Gram matrix.
private theorem gram_twelve_certificate :
    ∀ i : Fin 21, (∑ j : Fin 21,
      (vacuumGram (vacuumWordTwelve i) (vacuumWordTwelve j) : ℚ) * vacuumCoeffTwelve j) =
      (wardTwelve i : ℚ) := by
  decide +kernel

private theorem square_twelve_certificate :
    (∑ i : Fin 21, vacuumCoeffTwelve i * (wardTwelve i : ℚ)) =
      4863602296470227101155 / 3685616 := by
  decide +kernel

variable (F ω) in
/-- The actual vacuum component represented by the checked Gram coordinates. -/
def vacuumProjectionTwelve : V :=
  ∑ i : Fin 21, (vacuumCoeffTwelve i : ℂ) • vacuumWord F ω (vacuumWordTwelve i)

variable (F ω) in
/-- The component of the weight-twelve Casimir orthogonal to the vacuum words. -/
def casimirResidualTwelve (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
    (iP : P →ₗ[ℂ] V) : V :=
  casimir F 12 iP b hs - vacuumProjectionTwelve F ω

private theorem vacuumProjectionTwelve_mem_span :
    vacuumProjectionTwelve F ω ∈
      Submodule.span ℂ (Set.range fun i => vacuumWord F ω (vacuumWordTwelve i)) := by
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate)
  (dim : Fintype.card ι = 42987519)
  (translate : F.translation = modesOfStateField F.stateField 0 ω)
  (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
  (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
  (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
    form x (modesOfStateField F.stateField (r + 1) ω y))
  (adjP : ∀ (p : P) (j : ℤ) (x y : V),
    form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (2 * 3 - 2 - j) (iP p) y))

include vir grades virAdj in
private theorem vacuumWordTwelve_pair_word (i j : Fin 21) :
    form (vacuumWord F ω (vacuumWordTwelve i)) (vacuumWord F ω (vacuumWordTwelve j)) =
      (vacuumGram (vacuumWordTwelve i) (vacuumWordTwelve j) : ℂ) := by
  have adj (r : ℤ) (x : V) :
      form F.vacuum (μ (1 - r) ω x) = form (μ (r + 1) ω F.vacuum) x := by
    rw [grades.symmetric.eq F.vacuum, virAdj, grades.symmetric.eq x]
  rw [vacuumWord_adjoint virAdj, C48VacuumWard.vacuumGram_eq_pairing
    grades.vacuum_norm adj vir _ _ (word_twelve_valid j)]

include vir grades virAdj in
/-- Nonzero exact Gram pivots give nondegeneracy on the full vacuum level at weight twelve. -/
theorem vacuumLevel_twelve_nondegenerate :
    (form.restrict (descendantLevel F ω F.vacuum 12)).Nondegenerate := by
  rw [descendantLevel_twelve_eq_word_span vir]
  let v (i : Fin 21) := vacuumWord F ω (vacuumWordTwelve i)
  let S := Submodule.span ℂ (Set.range v)
  have trivial (x : S) (orth : ∀ y : S, form (y : V) x = 0) : x = 0 := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp x.property
    have row (i : Fin 21) : (∑ j, ((vacuumGramTwelve.get i).get j : ℂ) * c j) = 0 := by
      have h := orth ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
      change form (v i) (x : V) = 0 at h
      rw [← hc, map_sum] at h
      simp only [map_smul, smul_eq_mul, v, vacuumWordTwelve_pair_word vir grades virAdj] at h
      simpa only [vacuumGramTwelve, vector_get_ofFn, Rat.cast_intCast, mul_comm] using h
    have hz := gramPivotsNonzero_sound _ vacuum_gram_pivots_twelve c row
    apply Subtype.ext
    simpa [hz] using hc.symm
  change (form.restrict S).Nondegenerate
  exact ⟨fun x h => trivial x (fun y => (grades.symmetric.eq (y : V) x).trans (h y)),
    trivial⟩

include vir grades virAdj in
private theorem vacuumWord_pair_projectionTwelve (i : Fin 21) :
    form (vacuumWord F ω (vacuumWordTwelve i)) (vacuumProjectionTwelve F ω) =
      (wardTwelve i : ℂ) := by
  rw [vacuumProjectionTwelve, map_sum]
  simp_rw [map_smul, smul_eq_mul, vacuumWordTwelve_pair_word vir grades virAdj,
    mul_comm (vacuumCoeffTwelve _ : ℂ)]
  exact_mod_cast gram_twelve_certificate i

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- The checked coordinates give a vacuum vector whose difference from the
actual Casimir is orthogonal to the full weight-twelve vacuum level. -/
theorem casimirTwelve_vacuumProjection :
    vacuumProjectionTwelve F ω ∈ descendantLevel F ω F.vacuum 12 ∧
    ∀ w ∈ descendantLevel F ω F.vacuum 12, form w (casimirResidualTwelve F ω b hs iP) = 0 := by
  rw [descendantLevel_twelve_eq_word_span vir]
  refine ⟨vacuumProjectionTwelve_mem_span, ?_⟩
  change _ ≤ LinearMap.ker (form.flip (casimirResidualTwelve F ω b hs iP))
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  change form (vacuumWord F ω (vacuumWordTwelve i)) (casimirResidualTwelve F ω b hs iP) = 0
  have hc := vacuumWord_pair_casimir vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing virAdj adjP (vacuumWordTwelve i) (fun r hr => by
      have := word_twelve_valid i r hr
      omega)
  rw [word_twelve_weight i, dim] at hc
  rw [casimirResidualTwelve, map_sub, hc, vacuumWord_pair_projectionTwelve vir grades virAdj]
  norm_num [wardTwelve, Int.cast_mul]

include vir grades virAdj in
/-- The invariant bilinear square of the actual vacuum component of the Casimir. -/
theorem vacuumProjectionTwelve_square :
    form (vacuumProjectionTwelve F ω) (vacuumProjectionTwelve F ω) =
      4863602296470227101155 / 3685616 := by
  conv_lhs => arg 1; rw [vacuumProjectionTwelve]
  rw [BilinForm.sum_left]
  simp_rw [form.map_smul₂, smul_eq_mul, vacuumWord_pair_projectionTwelve vir grades virAdj]
  have cast := congrArg (fun x : ℚ => (x : ℂ)) square_twelve_certificate
  push_cast at cast
  exact cast

end Projection

end

end D5.S3.VertexAlgebra.StateField.C48CasimirVacuumProjection
