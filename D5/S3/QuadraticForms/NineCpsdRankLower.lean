/- GID: D5/S3/QuadraticForms/NineCpsdRankLower
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/NineCpsdRankLower
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact real CPSD width 2q for every reduced rational parameter p/q of the actual order-nine construction, including the even-numerator spectral sector obstruction. -/
import D5.S3.QuadraticForms.NineCpsdRecovery
import D5.S3.QuadraticForms.NineCpsdAssembly
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped BigOperators Matrix MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option linter.unusedSectionVars false
namespace D5.S3.QuadraticForms.NineCpsdRankLower
open NineCpsdRecovery NineCpsdWeightedPair NineCpsdAssembly
variable {n : Type*} [Fintype n] [DecidableEq n]

def sector (s : n→ℝ) (ell : ℝ) : Finset n := Finset.univ.filter fun i => s i=ell

def mask (s : n→ℝ) (ell : ℝ) : Matrix n n ℝ := diagonal fun i => if s i=ell then 1 else 0

theorem maskTrace (s : n→ℝ) (ell : ℝ) : (mask s ell).trace=((sector s ell).card:ℝ) := by
  rw [mask,Matrix.trace_diagonal]
  simp [sector,Finset.sum_boole]

theorem maskIdem (s : n→ℝ) (ell : ℝ) : mask s ell*mask s ell=mask s ell := by
  unfold mask
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h:s i=ell <;> simp [h]

theorem diagonalEntryZero (s : n→ℝ) (B : Matrix n n ℝ)
    (h : diagonal s*B=B*diagonal s) (i j : n) (hne : s i≠s j) : B i j=0 := by
  have hh := congrFun (congrFun h i) j
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at hh
  exact (mul_eq_zero.mp (show (s i-s j)*B i j=0 by linear_combination hh)).resolve_left (sub_ne_zero.mpr hne)

theorem maskComm (s : n→ℝ) (ell : ℝ) (B : Matrix n n ℝ)
    (h : diagonal s*B=B*diagonal s) : mask s ell*B=B*mask s ell := by
  ext i j
  simp only [mask,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hEq : s i=s j
  · rw [hEq,mul_comm]
  · simp [diagonalEntryZero s B h i j hEq]

theorem diagonalSupportMask (s : n→ℝ) (ell : ℝ) (hell : ell≠0) :
    mask s ell*supportDiagonal s=mask s ell := by
  rw [mask,supportDiagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : s i=ell <;> simp [h,hell]

theorem sectorIdem (s : n→ℝ) (ell : ℝ) (Q : Matrix n n ℝ)
    (h : diagonal s*Q=Q*diagonal s) (hi : Q*Q=Q) :
    (mask s ell*Q)*(mask s ell*Q)=mask s ell*Q := by
  have hc := maskComm s ell Q h
  calc (mask s ell*Q)*(mask s ell*Q)=mask s ell*(Q*mask s ell)*Q := by noncomm_ring
       _=mask s ell*(mask s ell*Q)*Q := by rw [hc]
       _=(mask s ell*mask s ell)*(Q*Q) := by noncomm_ring
       _=mask s ell*Q := by rw [maskIdem,hi]

theorem inverseDiagPreservesComm (s : n→ℝ) (B : Matrix n n ℝ)
    (h : diagonal s*B=B*diagonal s) :
    diagonal s*(inverseDiagonal s*B)=(inverseDiagonal s*B)*diagonal s := by
  have hc : diagonal s*inverseDiagonal s=inverseDiagonal s*diagonal s := by
    rw [inverseDiagonal,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  calc diagonal s*(inverseDiagonal s*B)=(diagonal s*inverseDiagonal s)*B := by noncomm_ring
       _=(inverseDiagonal s*diagonal s)*B := by rw [hc]
       _=inverseDiagonal s*(diagonal s*B) := by noncomm_ring
       _=inverseDiagonal s*(B*diagonal s) := by rw [h]
       _=(inverseDiagonal s*B)*diagonal s := by noncomm_ring

/-- Integer trace forces the denominator divisibility in any spectral sector. -/
theorem weightedSectorDivisibility (A B C D E H : Matrix n n ℝ) (p q k : ℕ)
    (hq : 0<q) (ha : A*A=A) (hb : B*B=B) (hc : C*C=C) (hd : D*D=D) (he : E*E=E)
    (htr : H.trace=(k:ℝ))
    (hw : (4:ℝ) • (A+B+C+D)+(5:ℝ) • E=(8+(p:ℝ)/q/2) • H) : (2*q) ∣ p*k := by
  obtain ⟨a,ha'⟩ := integerTraceOfIdempotent A ha
  obtain ⟨b,hb'⟩ := integerTraceOfIdempotent B hb
  obtain ⟨c,hc'⟩ := integerTraceOfIdempotent C hc
  obtain ⟨d,hd'⟩ := integerTraceOfIdempotent D hd
  obtain ⟨e,he'⟩ := integerTraceOfIdempotent E he
  have hh := congrArg Matrix.trace hw
  simp only [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,ha',hb',hc',hd',he',htr] at hh
  have hq' : (q:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hq)
  field_simp [hq'] at hh
  have hh' : (2*q)*(4*(a+b+c+d)+5*e)= (2*q)*(8*k)+p*k := by
    exact_mod_cast (show (2*(q:ℝ))*(4*(a+b+c+d)+5*e)=(2*q)*(8*k)+p*k by
      nlinarith [hh])
  have hD : 2*q ∣ (2*q)*(8*k)+p*k := hh' ▸ dvd_mul_right (2*q) (4*(a+b+c+d)+5*e)
  exact (Nat.dvd_add_iff_right (dvd_mul_right (2*q) (8*k))).mpr hD

theorem sectorDenominator (s : n→ℝ) (Q : Fin 5→Matrix n n ℝ) (p q : ℕ) (hq : 0<q)
    (hQ : ∀ i,Q i*Q i=Q i) (hC : ∀ i,diagonal s*Q i=Q i*diagonal s)
    (hw : (4:ℝ) • (Q 0+Q 1+Q 2+Q 3)+(5:ℝ) • Q 4=(8+(p:ℝ)/q/2) • supportDiagonal s)
    (ell : ℝ) (hell : ell≠0) : 2*q ∣ p*(sector s ell).card := by
  let E := fun i => mask s ell*Q i
  have hE (i : Fin 5) : E i*E i=E i := sectorIdem s ell (Q i) (hC i) (hQ i)
  have hW : (4:ℝ) • (E 0+E 1+E 2+E 3)+(5:ℝ) • E 4=(8+(p:ℝ)/q/2) • mask s ell := by
    have hh := congrArg (fun M => mask s ell*M) hw
    simpa only [Matrix.mul_add,Matrix.mul_smul,diagonalSupportMask s ell hell,E] using hh
  exact weightedSectorDivisibility _ _ _ _ _ _ p q _ hq (hE 0) (hE 1) (hE 2) (hE 3) (hE 4) (maskTrace s ell) hW


theorem sectorCardEqual (p q k N : ℕ) (_hq : 0<q) (hc : q.Coprime p)
    (hk : 0<k) (hkn : k≤N) (hn : N<2*q) (hd : 2*q∣p*k) : k=q := by
  have hqdiv : q∣p*k := dvd_trans (dvd_mul_left q 2) hd
  have hqk : q∣k := hc.dvd_of_dvd_mul_right (by simpa [Nat.mul_comm] using hqdiv)
  obtain ⟨z,hz⟩ := hqk
  have hz0 : 0<z := by
    by_contra! hz0
    have hz' : z=0 := by omega
    rw [hz',Nat.mul_zero] at hz
    omega
  have hz2 : z<2 := by nlinarith
  have : z=1 := by omega
  simpa [this] using hz

theorem sectorDisjoint (s : n→ℝ) (a b : ℝ) (h : a≠b) : Disjoint (sector s a) (sector s b) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  rw [sector,Finset.mem_filter] at hi hj
  exact h (hi.2.symm.trans hj.2)

theorem sectorCardSumBound (s : n→ℝ) (a b : ℝ) (h : a≠b) :
    (sector s a).card+(sector s b).card≤Fintype.card n := by
  rw [← Finset.card_union_of_disjoint (sectorDisjoint s a b h)]
  exact Finset.card_le_univ _

theorem diagonalWidthLower (s : n→ℝ) (B : Fin 5→Matrix n n ℝ) (p q : ℕ)
    (hp : 0<p) (hpq : p<q) (hc : q.Coprime p) (hs : s≠0)
    (hBs : ∀ i,(B i)ᵀ=B i)
    (hB1 : ∀ i,diagonal s*B i=B i*B i) (hB2 : ∀ i,B i*diagonal s=B i*B i)
    (hw : (4:ℝ) • (B 0+B 1+B 2+B 3)+(5:ℝ) • B 4=(8+(p:ℝ)/q/2) • diagonal s)
    (hhalf : 2*(B 0*B 0).trace=(diagonal s*diagonal s).trace) : 2*q≤Fintype.card n := by
  by_contra! hn
  have hq : 0<q := hp.trans hpq
  let Q := fun i => inverseDiagonal s*B i
  have hQ (i : Fin 5) : Q i*Q i=Q i := diagonalIdempotent s (B i) (hBs i) (hB1 i) (hB2 i)
  have hC (i : Fin 5) : diagonal s*Q i=Q i*diagonal s := inverseDiagPreservesComm s (B i) ((hB1 i).trans (hB2 i).symm)
  have hQw : (4:ℝ) • (Q 0+Q 1+Q 2+Q 3)+(5:ℝ) • Q 4=(8+(p:ℝ)/q/2) • supportDiagonal s := by
    have hh := congrArg (fun M => inverseDiagonal s*M) hw
    simpa only [Matrix.mul_add,Matrix.mul_smul,inverseDiagonal_mul,Q] using hh
  have hdiv (ell : ℝ) (hell : ell≠0) : 2*q ∣ p*(sector s ell).card := sectorDenominator s Q p q hq hQ hC hQw ell hell
  have hcard (i : n) (hi : s i≠0) : (sector s (s i)).card=q := by
    have hmem : i∈sector s (s i) := by simp [sector]
    exact sectorCardEqual p q _ _ hq hc (Finset.card_pos.mpr ⟨i,hmem⟩) (Finset.card_le_univ _) hn (hdiv (s i) hi)
  obtain ⟨i,hi⟩ : ∃ i,s i≠0 := by
    by_contra! hh
    exact hs (funext hh)
  let ell := s i
  have hell : ell≠0 := hi
  have hE : (sector s ell).card=q := hcard i hi
  have hall (j : n) (hj : s j≠0) : s j=ell := by
    by_contra hj'
    have hh := sectorCardSumBound s (s j) ell hj'
    rw [hcard j hj,hE] at hh
    omega
  have hpEven : 2∣p := by
    have h := hdiv ell hell
    rw [hE] at h
    obtain ⟨z,hz⟩ := h
    refine ⟨z,?_⟩
    have he : p*q=(2*z)*q := by nlinarith [hz]
    exact Nat.eq_of_mul_eq_mul_right hq he
  have hdiag : diagonal s=ell • mask s ell := by
    ext j k
    by_cases h : j=k
    · subst k
      by_cases hj : s j=0
      · have hne : s j≠ell := by rw [hj]; exact Ne.symm hell
        simp [mask,hj]
      · simp [mask,hall j hj]
    · simp [mask,h]
  have hB : B 0=ell • Q 0 := by
    ext j k
    by_cases hj : s j=0
    · have hz := zeroRowOfSquare s (B 0) (hBs 0) (hB1 0) j k hj
      simp [Q,inverseDiagonal,Matrix.diagonal_mul,hj,hz]
    · have hj' := hall j hj
      simp only [Q,inverseDiagonal,Matrix.smul_apply,Matrix.diagonal_mul,smul_eq_mul,hj']
      field_simp [hell]
  have htrMask : (mask s ell).trace=(q:ℝ) := by rw [maskTrace,hE]
  obtain ⟨r,hr⟩ := integerTraceOfIdempotent (Q 0) (hQ 0)
  rw [hB,hdiag,Matrix.smul_mul,Matrix.mul_smul,hQ 0,Matrix.smul_mul,Matrix.mul_smul,maskIdem,
    Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,hr,htrMask] at hhalf
  simp only [smul_eq_mul] at hhalf
  have hEq : (2:ℝ)*r=q := by
    have ht : ell*ell*(2*(r:ℝ)-q)=0 := by linear_combination hhalf
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (mul_ne_zero hell hell))
  have hqEven : 2∣q := ⟨r,by exact_mod_cast hEq.symm⟩
  have hd : 2∣Nat.gcd q p := Nat.dvd_gcd hqEven hpEven
  have hcop : Nat.gcd q p=1 := hc
  rw [hcop] at hd
  norm_num at hd


theorem commonSupportWidthLower (S : Matrix n n ℝ) (F : Fin 5→Matrix n n ℝ) (p q : ℕ)
    (hp : 0<p) (hpq : p<q) (hc : q.Coprime p)
    (hS : S.IsHermitian) (hSn : S≠0) (hs : ∀ i,(F i).IsHermitian)
    (h1 : ∀ i,S*F i=F i*F i) (h2 : ∀ i,F i*S=F i*F i)
    (hw : (4:ℝ) • (F 0+F 1+F 2+F 3)+(5:ℝ) • F 4=(8+(p:ℝ)/q/2) • S)
    (hhalf : 2*(F 0*F 0).trace=(S*S).trace) : 2*q≤Fintype.card n := by
  let f := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hS.eigenvectorUnitary)
  let s := hS.eigenvalues
  have hdiag : f S=diagonal s := hS.conjStarAlgAut_star_eigenvectorUnitary
  have hn : s≠0 := by
    intro h
    apply hSn
    apply f.injective
    change f S=f 0
    rw [hdiag,h,map_zero]
    simp
  let B := fun i => f (F i)
  have hBs (i : Fin 5) : (B i)ᵀ=B i := by
    have hh := congrArg f (hs i).eq
    rw [← Matrix.star_eq_conjTranspose,map_star,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    exact hh
  have hB1 (i : Fin 5) : diagonal s*B i=B i*B i := by
    have hh := congrArg f (h1 i)
    simpa only [map_mul,hdiag,B] using hh
  have hB2 (i : Fin 5) : B i*diagonal s=B i*B i := by
    have hh := congrArg f (h2 i)
    simpa only [map_mul,hdiag,B] using hh
  have hBw : (4:ℝ) • (B 0+B 1+B 2+B 3)+(5:ℝ) • B 4=(8+(p:ℝ)/q/2) • diagonal s := by
    have hh := congrArg f hw
    simpa only [map_add,map_smul,hdiag,B] using hh
  have htrace (X : Matrix n n ℝ) : (f X).trace=X.trace := by
    dsimp [f]
    rw [Matrix.trace_mul_cycle,star_star]
    change (((hS.eigenvectorUnitary : Matrix n n ℝ) * (star hS.eigenvectorUnitary : Matrix n n ℝ))*X).trace=X.trace
    have hh := Unitary.coe_mul_star_self hS.eigenvectorUnitary
    simp only [Unitary.coe_star] at hh
    rw [hh,one_mul]
  have hBhalf : 2*(B 0*B 0).trace=(diagonal s*diagonal s).trace := by
    change 2*(f (F 0)*f (F 0)).trace=(diagonal s*diagonal s).trace
    rw [← hdiag,← map_mul,← map_mul,htrace,htrace]
    exact hhalf
  exact diagonalWidthLower s B p q hp hpq hc hn hBs hB1 hB2 hBw hBhalf

theorem gramWidthLower (A : Fin 9→Matrix n n ℝ) (p q : ℕ)
    (hp : 0<p) (hpq : p<q) (hc : q.Coprime p)
    (hA : ∀ i,(A i).PosSemidef) (hG : NineGramConditions (traceGram A) ((p:ℝ)/q))
    (hhalf : traceGram A 0 0=1/2) : 2*q≤Fintype.card n := by
  let t : ℝ := (p:ℝ)/q
  obtain ⟨h0,h1,h2,h3,hw,ho⟩ := hG
  let S := A 0+A 1
  have hAs (i : Fin 9) : (A i)ᵀ=A i := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hA i).isHermitian.eq
  have hSn : S≠0 := by
    intro hz
    rw [← comb_trace_square,part0_comb] at h0
    change (S*S).trace=1 at h0
    rw [hz,mul_zero,Matrix.trace_zero] at h0
    norm_num at h0
  have hS : S.IsHermitian := ((hA 0).add (hA 1)).isHermitian
  have hrel (c : Fin 9→ℝ) (h : gramQuad (traceGram A) c=0) : comb A c=0 :=
    gramZeroRelation A c hAs h
  have hS1 : A 2+A 3=S := by
    have h := hrel part1 h1
    rw [part1_comb,sub_eq_zero] at h
    exact h.symm
  have hS2 : A 4+A 5=S := by
    have h := hrel part2 h2
    rw [part2_comb,sub_eq_zero] at h
    exact h.symm
  have hS3 : A 6+A 7+A 8=S := by
    have h := hrel part3 h3
    rw [part3_comb,sub_eq_zero] at h
    exact h.symm
  have horth (i j : Fin 9) (hij : i≠j) (hq : question i=question j) : A i*A j=0 :=
    zeroTracePsd _ _ (hA i) (hA j) (ho i j hij hq)
  have h01 := horth 0 1 (by decide) rfl
  have h10 := horth 1 0 (by decide) rfl
  have h23 := horth 2 3 (by decide) rfl
  have h32 := horth 3 2 (by decide) rfl
  have h45 := horth 4 5 (by decide) rfl
  have h54 := horth 5 4 (by decide) rfl
  have h67 := horth 6 7 (by decide) rfl
  have h76 := horth 7 6 (by decide) rfl
  have h68 := horth 6 8 (by decide) rfl
  have h86 := horth 8 6 (by decide) rfl
  have h78 := horth 7 8 (by decide) rfl
  have h87 := horth 8 7 (by decide) rfl
  let F : Fin 5→Matrix n n ℝ := ![A 0,A 2,A 4,A 7,A 8]
  have hF1 (i : Fin 5) : S*F i=F i*F i := by
    fin_cases i
    · simp [F,S,add_mul,h10]
    · simp [F,← hS1,add_mul,h32]
    · simp [F,← hS2,add_mul,h54]
    · simp [F,← hS3,add_mul,h67,h87]
    · simp [F,← hS3,add_mul,h68,h78]
  have hF2 (i : Fin 5) : F i*S=F i*F i := by
    fin_cases i
    · simp [F,S,mul_add,h01]
    · simp [F,← hS1,mul_add,h23]
    · simp [F,← hS2,mul_add,h45]
    · simp [F,← hS3,mul_add,h76,h78]
    · simp [F,← hS3,mul_add,h86,h87]
  have hFw : (4:ℝ) • (F 0+F 1+F 2+F 3)+(5:ℝ) • F 4=(8+t/2) • S := by
    have h := hrel (weighted t) hw
    rw [weighted_comb,sub_eq_zero] at h
    simpa [F,S] using h
  have hSsq : (S*S).trace=1 := by
    rw [← comb_trace_square,part0_comb] at h0
    exact h0
  have hFhalf : 2*(F 0*F 0).trace=(S*S).trace := by
    rw [hSsq]
    change (A 0*A 0).trace=1/2 at hhalf
    change 2*(A 0*A 0).trace=1
    linarith
  exact commonSupportWidthLower S F p q hp hpq hc hS hSn
    (by intro i; fin_cases i <;> exact (hA _).isHermitian) hF1 hF2 hFw hFhalf


theorem normalizedRankWitness (p q : ℕ) (hp : 0<p) (hpq : p<q) (hc : q.Coprime p) :
    ∃ A : Fin 9→Matrix (Vert q) (Vert q) ℝ,
      (∀ i,(A i).PosSemidef) ∧ NineGramConditions (traceGram A) ((p:ℝ)/q) ∧ traceGram A 0 0=1/2 := by
  obtain ⟨F,hF,h0,h1,h2,h3,horth,hw,htr⟩ := fullNineOutcomes p q hp hpq hc
  let s : ℝ := (Real.sqrt (2*(q:ℝ)))⁻¹
  let A := fun i => s • F i
  let G := traceGram A
  have hq : (0:ℝ)<q := by exact_mod_cast (hp.trans hpq)
  have hs : 0≤s := by dsimp [s]; positivity
  have hs2 : s*s*(2*(q:ℝ))=1 := by
    have hr : (0:ℝ)<2*q := by positivity
    have hr' := Real.sq_sqrt hr.le
    have hn := ne_of_gt (Real.sqrt_pos.2 hr)
    dsimp [s]
    field_simp [hn]
    nlinarith
  have hcard : (Fintype.card (Vert q):ℝ)=2*(q:ℝ) := by rw [vertCard]; push_cast; ring
  have hAP (i : Fin 9) : (A i).PosSemidef := (hF i).2.smul hs
  have hA0 : A 0+A 1=s • (1:Matrix (Vert q) (Vert q) ℝ) := by simpa [A,← smul_add] using congrArg (fun M => s • M) h0
  have hA1 : A 2+A 3=s • (1:Matrix (Vert q) (Vert q) ℝ) := by simpa [A,← smul_add] using congrArg (fun M => s • M) h1
  have hA2 : A 4+A 5=s • (1:Matrix (Vert q) (Vert q) ℝ) := by simpa [A,← smul_add] using congrArg (fun M => s • M) h2
  have hA3 : A 6+A 7+A 8=s • (1:Matrix (Vert q) (Vert q) ℝ) := by simpa [A,← smul_add] using congrArg (fun M => s • M) h3
  have hweighted : (4:ℝ) • (A 0+A 2+A 4+A 7)+(5:ℝ) • A 8=(8+(p:ℝ)/q/2) • (s • (1:Matrix (Vert q) (Vert q) ℝ)) := by
    ext i j
    have hh := congrFun (congrFun hw i) j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,NineCpsdRotation.drift] at hh
    simp only [A,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linear_combination (4*s)*hh
  refine ⟨A,hAP,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [← comb_trace_square,part0_comb,hA0,Matrix.smul_mul,Matrix.mul_smul,one_mul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_one,hcard,smul_eq_mul,smul_eq_mul]
      nlinarith [hs2]
    · rw [← comb_trace_square,part1_comb,hA0,hA1,sub_self,mul_zero,Matrix.trace_zero]
    · rw [← comb_trace_square,part2_comb,hA0,hA2,sub_self,mul_zero,Matrix.trace_zero]
    · rw [← comb_trace_square,part3_comb,hA0,hA3,sub_self,mul_zero,Matrix.trace_zero]
    · rw [← comb_trace_square,weighted_comb,hA0,hweighted,sub_self,mul_zero,Matrix.trace_zero]
    · intro i j hij hq'
      change (A i*A j).trace=0
      dsimp only [A]
      rw [Matrix.smul_mul,Matrix.mul_smul,horth i j hij hq',smul_zero,smul_zero,Matrix.trace_zero]
  · change (A 0*A 0).trace=1/2
    dsimp only [A]
    rw [Matrix.smul_mul,Matrix.mul_smul,(hF 0).1.2,Matrix.trace_smul,Matrix.trace_smul]
    have ht := htr 0
    change (F 0).trace=(q:ℝ) at ht
    rw [ht,smul_eq_mul,smul_eq_mul]
    nlinarith [hs2]

/-- Actual rank exactly 2q: a finite Gram realization in dimension 2q and every alternative finite real PSD realization has dimension at least 2q. -/
theorem exactRealCpsdWidth (p q : ℕ) (hp : 0<p) (hpq : p<q) (hc : q.Coprime p) :
    ∃ A : Fin 9→Matrix (Vert q) (Vert q) ℝ, (∀ i,(A i).PosSemidef) ∧
      Fintype.card (Vert q)=2*q ∧
      (∀ d : ℕ,∀ B : Fin 9→Matrix (Fin d) (Fin d) ℝ,
      (∀ i,(B i).PosSemidef)→traceGram B=traceGram A→2*q≤d) := by
  obtain ⟨A,hA,hG,hhalf⟩ := normalizedRankWitness p q hp hpq hc
  refine ⟨A,hA,vertCard q,?_⟩
  intro d B hB hEq
  rw [← hEq] at hG hhalf
  simpa using gramWidthLower B p q hp hpq hc hB hG hhalf

end D5.S3.QuadraticForms.NineCpsdRankLower
