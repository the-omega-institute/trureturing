using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class NearHadamardBellDocument : IScribeDocumentDefinition
{
    private const string OriginalCommutingLean = "https://github.com/the-omega-institute/trureturing/blob/dc6db97d217237f9e14a16fa72901fb0dc3adc56/D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.lean";
    private const string OriginalCommutingScribe = "https://github.com/the-omega-institute/trureturing/blob/dc6db97d217237f9e14a16fa72901fb0dc3adc56/Blueprint/D5/S3/Quantum/FourierCircuit/HadamardCommutingObstruction.scribe.cs";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Noncommuting Bloch marginals near the physical Hadamard kernel frame",
        H("Noncommuting Bloch marginals near the physical Hadamard kernel frame"), Blocks(
            Describe.Lean(DescribeId.Create("mub-sharp-coordinate-heron"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.sharp_Heron"),
                H("The two signed Heron constraints give the sharp coordinate bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three zero-sum physical site dots, the signed Heron inequalities force (x squared plus three) squared at most twelve. The sharp absolute radius is √(2√3−3), attained by opposite dots and a zero. The strict rational upper bound of eleven sixteenths leaves room for error in the scalar frame readouts."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-shared-pair-adapter"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.modeGram_twoModeCap"),
                H("The two shared columns retain the signed shear correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two explicit real symmetric two-by-two matrices carry the actual signed shears. Assume positive diagonals and nonnegative determinants, and assume that the trace of the product plus twice the square root of its determinant is at most four. The resulting scalar cap uses the same signed shears."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-near-hadamard-robust-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/NearHadamardBell.near_hadamard_readout_obstruction"),
                H("At least one sheared two-mode Bell cap must fail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The comparison parameter is at most one eight-hundredth. Nine visible-weight readings supply paired Heron, the errors bounded by eight and sixteen times the comparison parameter, and a proxy equal to either sign of one minus half the weight. The three fourth-mode weights r, s and t sum to three. The pairings are (x,s,t), (y,t,r) and (z,r,s). For each shear the absolute half-sum and half-difference with its companion are bounded by eight times the comparison parameter. Each pair also supplies nonnegative block determinants and the cap on the two-mode product. The observations bound the normalized shears by one twenty-fourth and force one pair to violate its cap. The theorem takes the scalar comparison readouts as input."))), DescribeRole.Theorem),
            KernelChart(), WalshReadouts(), SharedFactors(), Scope(), CommutingHadamard())));

    private static DocumentBlock KernelChart() => new DocumentBlock.Section(
        H("Conditional chart in the actual orthogonal kernel frame"), Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the near-Hadamard obstruction in original #42103, registered in #39201 comment 7546840161. " +
                "The scalar core is integrated in #45640. [Original Lean](https://github.com/the-omega-institute/trureturing/blob/c1e37e54c23dd82206c4f86bc486f711587429d1/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean) · " +
                "[Original exposition](https://github.com/the-omega-institute/trureturing/blob/c1e37e54c23dd82206c4f86bc486f711587429d1/Blueprint/D5/S3/Quantum/FourierCircuit/NearHadamardBell.scribe.cs) · " +
                "[Original registration](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7546840161).")),
            Paragraph(Text("Let Bₘ ∈ ℝ³ˣ⁴ for m = 0,1,2 be rank-three Bloch factors on the same four ordered sites, with unit columns, " +
                "and Gₘ = BₘᵀBₘ. Supply mutually orthogonal unit kernel generators q₀,q₁,q₂, where ker Bₘ = span(qₘ), " +
                "and complete them to a signed, ordered orthogonal matrix Q = [q₀ q₁ q₂ q₃]. Supply the actual rank-two physical Bell cap " +
                "on each BₘBₙᵀ for m ≠ n, as specified below. On each unordered site edge (i,j), require PairHeron on the literal triple " +
                "(G₀ᵢⱼ,G₁ᵢⱼ,G₂ᵢⱼ). In full, if its entries are a,b,c and E = a²+b²+c², require a+b+c = 0 " +
                "and both 12−12E−E²−48abc ≥ 0 and 12−12E−E²+48abc ≥ 0. " +
                "[Paired Heron definition](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.lean#L23-L26).")),
            Paragraph(Text("Use the normalized real Walsh matrix H = ½[[1,1,1,1],[1,1,−1,−1],[1,−1,1,−1],[1,−1,−1,1]]. " +
                "Assume 0 ≤ δ ≤ 1/800 and ‖Q(i,·)−H(i,·)‖₂ ≤ δ for every site row i, with this consistent ordering and choice of signs. " +
                "Unit diagonals and the zero sums give G₀+G₁+G₂ = 3I₄ entrywise. Set Mₘ = QᵀGₘQ. Each Mₘ is positive semidefinite of rank three, " +
                "has trace 4, and annihilates eₘ. In particular its m-th row and column vanish. The Mₘ sum to 3I₄. " +
                "For any two distinct low indices i,j ∈ {0,1,2}, Mᵢ and Mⱼ both have zero (i,j) entry, and " +
                "the sum forces the third to have zero there too. This leaves only shears from the two live low modes to mode 3.")),
            Paragraph(Text("Define x = M₁(0,0), y = M₂(1,1), z = M₀(2,2), and r = M₀(3,3), s = M₁(3,3), t = M₂(3,3). " +
                "The ordered diagonals are (0,3−y,z,r), (x,0,3−z,s), (3−x,y,0,t), respectively, with r+s+t = 3. " +
                "In each sector write its two live low indices as j < k and its signed shears as U = Mₘⱼ₃, V = Mₘₖ₃. " +
                "Let Dₘ be the diagonal part of Mₘ. Its trace is 4. Since Mₘ is PSD, its Euclidean operator norm is its largest eigenvalue " +
                "and is at most the trace 4."))));

    private static DocumentBlock WalshReadouts() => new DocumentBlock.Section(
        H("Raw diagonals and nine signed visible weights"), Blocks(
            Paragraph(Text("Write Q and H rows as q(i) and h(i). All rows are unit vectors. Define the full Walsh comparison Lₘ = HMₘHᵀ. " +
                "The difference Gₘᵢⱼ−Lₘᵢⱼ equals (q(i)−h(i))Mₘq(j)ᵀ + h(i)Mₘ(q(j)−h(j))ᵀ. " +
                "Cauchy–Schwarz and ‖Mₘ‖ ≤ 4 give |Gₘᵢⱼ−Lₘᵢⱼ| ≤ 8δ, also for i = j. " +
                "The diagonal contribution of HDₘHᵀ is tr(Mₘ)/4 = 1. Let εᵢⱼ = 2Hᵢⱼ ∈ {−1,1}. " +
                "Thus Lₘᵢᵢ−1 = (εᵢⱼεᵢ₃ U + εᵢₖεᵢ₃ V)/2.")),
            Paragraph(Text("In site order 0,1,2,3 the sign pairs multiplying (U,V) are (+,+),(−,+),(+,−),(−,−) for m = 0, " +
                "(+,+),(−,+),(−,−),(+,−) for m = 1, and (+,+),(−,−),(−,+),(+,−) for m = 2. " +
                "In every case site 0 supplies |(U+V)/2| ≤ 8δ, and the (+,−) site (2,3,3 respectively) supplies |(U−V)/2| ≤ 8δ. " +
                "Changing which shear is first preserves both absolute inequalities. By paired_raw_cap they imply |U|+|V| ≤ 16δ, " +
                "hence each shear is at most 16δ in absolute value. This is the original shear_from_raw_diagonals inversion. " +
                "[Paired cap](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.lean#L139-L159).")),
            Paragraph(Text("The diagonal proxy is Nₘ = HDₘHᵀ. The removed shear contributions to any (i,j) entry each have absolute coefficient at most 1/2, " +
                "so |Nₘᵢⱼ−Lₘᵢⱼ| ≤ (|U|+|V|)/2 ≤ 8δ, in particular ≤ 16δ as required by the original bound. " +
                "Consequently |Nₘᵢⱼ−Gₘᵢⱼ| ≤ 24δ using proxy_dot_bound. For a live weight a = Mₘⱼⱼ, choose the nonzero Walsh site i " +
                "whose sign in mode j is opposite its two other live signs. If these other signs equal η, trace 4 gives Nₘ₀ᵢ = η(1−a/2). " +
                "This identifies a real site-zero edge for every visible weight.")),
            Paragraph(Text("In each sector the following entries list (mode j, weight a, site i, sign η) in increasing live mode order. " +
                "For sector 0 they are (1,3−y,1,−), (2,z,2,−), (3,r,3,−). " +
                "For sector 1 they are (0,x,1,−), (2,3−z,3,+), (3,s,2,+). " +
                "For sector 2 they are (0,3−x,2,−), (1,y,3,+), (3,t,1,+). " +
                "For each row of this list the VisibleWeight δ a fields are actual = Gₘ₀ᵢ, other₁ = G₍ₘ₊₁ mod 3₎₀ᵢ, " +
                "other₂ = G₍ₘ₊₂ mod 3₎₀ᵢ, rotated = Lₘ₀ᵢ, proxy = Nₘ₀ᵢ. " +
                "PairHeron on this edge, cyclically rotated when needed, gives heron. The comparisons give rawError and shearError, and " +
                "the signed formula gives signedReadout. The same three actual Grams supply all the entries. " +
                "[Rotation of PairHeron](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.lean#L117-L118).")),
            Paragraph(Text("The sharp paired coordinate inequality gives |actual| < 11/16. Therefore |1−a/2| ≤ |actual|+24δ " +
                "< 11/16+24/800 = 287/400, so a > 113/200 > 9/16. This holds for all nine weights, including both x and 3−x, " +
                "both y and 3−y, both z and 3−z, and r,s,t. " +
                "[VisibleWeight and its bounds](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L93-L121) · " +
                "[Raw-to-proxy and scalar structure](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L227-L252)."))));

    private static DocumentBlock SharedFactors() => new DocumentBlock.Section(
        H("Shared modes and the physical Bell cap"), Blocks(
            Paragraph(Text("For distinct sectors m,n let ℓ be the remaining low mode, and E = [qℓ q₃] the actual shared input frame. " +
                "Then EEᵀ = I₄−qₘqₘᵀ−qₙqₙᵀ, EᵀE = I₂ and Eᵀqₘ = Eᵀqₙ = 0. Hence the actual coefficient matrix " +
                "C = BₘBₙᵀ equals (BₘE)(BₙE)ᵀ because Bₘqₘ = Bₙqₙ = 0. Both restricted maps F = BₘE and J = BₙE " +
                "are injective: E is an isometry into the perpendicular complement of both kernel lines. " +
                "Thus Jᵀ is onto and C = FJᵀ has rank exactly two.")),
            Paragraph(Text("The Gram blocks A = FᵀF and D = JᵀJ are the principal (ℓ,3) blocks of Mₘ and Mₙ, both positive definite. " +
                "In general write A = sym(a,c,u), D = sym(d,f,w). Cycling the rectangular products gives tr(CCᵀ) = tr(AD) " +
                "and tr((CCᵀ)²) = tr((AD)²). If α,β are the two nonnegative singular values of the actual C, then " +
                "α²+β² = tr(AD) = ad+cf+2uw and α²β² = ((tr(AD))²−tr((AD)²))/2 = det(AD) = (ac−u²)(df−w²). " +
                "In particular (α+β)² = tr(AD)+2√det(AD). This uses the same input plane on both factors. " +
                "[Common input plane and trace/determinant exposition](https://github.com/the-omega-institute/trureturing/blob/1d94349a4759eda2f318265ad56e9a76852f7bce/Blueprint/D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.scribe.cs#L94-L137) · " +
                "[Block invariants and spectral cap](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.lean#L171-L193).")),
            Paragraph(Text("For a physical application supply four pairs of normalized qubit spinors whose Bloch columns are the same two B factors, " +
                "with the literal Pauli tensor equal to that built from their coefficient matrix C. Require positive semidefiniteness of their actual crossed complement Qphys. " +
                "The signed planar decomposition in LiteralSectorBellCap gives orthonormal support axes independently on the left and right, " +
                "with coefficients whose absolute values are α and β. The identity 6Qphys = 2I + tensor and actual_complement_two_mode_cap " +
                "give α+β ≤ 2 (indeed an iff for Qphys PSD with these normalized inputs and exact tensor modes). " +
                "This supplies the trace-plus-root cap ≤ 4 for the same A,D. The conditional real-factor chart can also take the spectral cap as an explicit premise. " +
                "[Literal complement and cap](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.lean#L317-L355) · " +
                "[Signed planar and physical correspondence](https://github.com/the-omega-institute/trureturing/blob/1d94349a4759eda2f318265ad56e9a76852f7bce/Blueprint/D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.scribe.cs#L48-L87) · " +
                "[Physical supply](https://github.com/the-omega-institute/trureturing/blob/1d94349a4759eda2f318265ad56e9a76852f7bce/Blueprint/D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.scribe.cs#L145-L155).")),
            Paragraph(Text("The three PairReadouts are ordered as follows. P : PairReadouts δ x s t uses (m,n,ℓ) = (1,2,0) and " +
                "(u,otherU,w,otherW) = (M₁(0,3),M₁(2,3),M₂(0,3),M₂(1,3)). Qread : PairReadouts δ y t r uses (2,0,1) and " +
                "(M₂(1,3),M₂(0,3),M₀(1,3),M₀(2,3)). T : PairReadouts δ z r s uses (0,1,2) and (M₀(2,3),M₀(1,3),M₁(2,3),M₁(0,3)). " +
                "In each case the first low weight and its complement sum to 3, and the fourth weights are exactly the two named sector diagonals. " +
                "The four plus/minus fields come from the two diagonal readings in each sector, detLeft and detRight from the two PSD principal blocks, " +
                "and cap from the actual spectral cap just derived. These are all fields of PairReadouts. " +
                "[Current scalar consumer](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L318-L373).")),
            Paragraph(Text("In the shared blocks take signed correlations ρ = u/√(ac), σ = w/√(df), diagonal amplitudes A₀ = √(ad), B₀ = √(cf), " +
                "and W = √((1−ρ²)(1−σ²)). Positivity gives the required square roots and W ≥ 0. The original shared_pair_adapter " +
                "and current modeGram_twoModeCap yield the exact squared nuclear norm A₀²+B₀²+2A₀B₀(ρσ+W). " +
                "The signs of the two correlations are retained in their product. Since both weights in each denominator exceed 9/16 and |u|,|w| ≤ 16/800, " +
                "both absolute correlations are at most 1/24. Thus ρσ ≥ −1/576, W ≥ 575/576 and ρσ+W ≥ 574/576. " +
                "Among r,s,t, each greater than 1/2 and with sum 3, choose one value v ≥ 1. Then v < 2 and the sum of its two pair products " +
                "is v(3−v) ≥ 2, so at least one product is ≥ 1. For that pair B₀ ≥ 1 and A₀² = a(3−a) > (9/16)(39/16) > (9/8)², " +
                "using a,3−a > 9/16. Hence A₀ > 9/8. The corrected expression is at least (575/576)(A₀+B₀)² > " +
                "(575/576)(17/8)² > 4, by 4A₀B₀ ≤ (A₀+B₀)². This contradicts the supplied physical cap. " +
                "The nine visible readings, r+s+t = 3, and these three PairReadouts are precisely the input of near_hadamard_readout_obstruction. " +
                "[Scalar margin and adapter](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L124-L225) · " +
                "[Gram adapter](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L258-L316)."))));

    private static DocumentBlock Scope() => new DocumentBlock.Section(
        H("Exact frame and scope of the obstruction"), Blocks(
            Paragraph(Text("At δ = 0, Q = H, the two absolute half-combination bounds are zero, and paired_raw_cap gives U = V = 0 " +
                "in every sector. Thus the original exact_frame_kills_shear specialization follows from actual unit diagonals, " +
                "with zero comparison and proxy errors. The Grams are diagonal in H as a consequence of the unit diagonals and the three kernel equations. " +
                "The same pairing argument then has squared nuclear norm (A₀+B₀)² > 4. This establishes the exact-frame specialization " +
                "of the conditional chart.")),
            Paragraph(Text("The raw Gram PSD condition alone is compatible with the exact frame and paired Heron. For example take Mₘ diagonal " +
                "with its m-th entry zero, its other two low entries 3/2, and fourth entry 1, and set Gₘ = HMₘHᵀ. " +
                "Each is realized by a rank-three real factor with unit columns, and every edge triple is a permutation of (−1/4,−1/4,1/2) " +
                "or its negative. Its E = 3/8 and |48abc| = 3/2 satisfy both Heron tests. Yet every shared pair has singular values 3/2 and 1, " +
                "so the sum is 5/2 and violates the actual spectral cap. PSD of the individual Grams cannot supply positivity of Qphys.")),
            Paragraph(Text("Zhang's shear_from_raw_diagonals and exact_frame_kills_shear are native Lean declarations in the frozen source at " +
                "the pinned original #42103 head. The current Lean scalar obstruction uses paired_raw_cap at radius 8δ. The written chart " +
                "uses paired_raw_cap at radii 8δ and 0 to recover the original separate shear bounds and exact-frame vanishing, respectively. " +
                "[Original shear bounds](https://github.com/the-omega-institute/trureturing/blob/c1e37e54c23dd82206c4f86bc486f711587429d1/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L88-L93) · " +
                "[Original zero-shear theorem](https://github.com/the-omega-institute/trureturing/blob/c1e37e54c23dd82206c4f86bc486f711587429d1/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L233-L237).")),
            Paragraph(Text("The frame comparison, signed site correspondence and shared-factor physical assembly above are written mathematics. " +
                "The native result consumes the scalar inputs. The end-to-end formal bridge from the actual Bloch factors and row closeness " +
                "to all VisibleWeight and PairReadouts fields remains open. Zhang reported exact replays of 40,401 rational Heron inputs and " +
                "1,215 determinant panels eligible for nonzero shear, including zero-shear controls. The historical replay coordinates and code " +
                "are unavailable in the original four files. General physical common-C3 input supply, all-sector complement positivity, " +
                "and frame extraction for arbitrary physical MUB data remain open, as does unrestricted MUB6. " +
                "The prior transient exact Lean check at `5370dd96` covered all eleven original #42074 theorem signatures and fourteen " +
                "definitions with the standard three axioms. Under §3.2 the bind-only applications are preserved in the exposition below, " +
                "with zero new Lean declarations, Reg registrations or freeze entries.")),
            Paragraph(Text("The existing #45640 Reg disclosure remains open for sharp_Heron, visible_dot_lt, paired_heron_abs_lt, nonkernel_weight, " +
                "normalized_shear, bell_shears, proxy_dot_bound, shared_pair_adapter, robust_kernel_chart, modeGram_twoModeCap and " +
                "near_hadamard_readout_obstruction, and for the related actual_kernel_equations and rotate_Heron. " +
                "There is no corresponding validated Reg registration for this chart. [Registration advisories](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7860015318)."))));

    private static DocumentBlock CommutingHadamard() => new DocumentBlock.Section(
        H("The exact commuting Hadamard branch from #42074"), Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the exclusion for a fixed real Walsh site frame with distinct kernel axes " +
                "and arbitrary trace-normalized spectra in the chart below. " +
                $"[Original Lean]({OriginalCommutingLean}) · [Original Scribe]({OriginalCommutingScribe}) · " +
                "[Original registration](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7544506475) · " +
                "[Preservation scope](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7981069708).")),
            Paragraph(Text("For real p,q,v let `energy(p,q,v)` = p²+q²+v² and `core(p,q,v)` = 12−12E−E² with E = energy(p,q,v). " +
                "The original `PairedHeron(p,q,v)` is the conjunction 0 ≤ core(p,q,v)+48pqv and 0 ≤ core(p,q,v)−48pqv. " +
                "The original `paired_coordinate_cap` takes these two inequalities and a separate p+q+v = 0 and concludes |p| < 3/4. " +
                "Together the hypotheses give the current `PairHeron(p,q,v)`, which includes the zero sum. The frozen `paired_heron_abs_lt` " +
                "gives |p| < 11/16 < 3/4. Cyclic rotation gives the same bound on each individual dot. " +
                $"[Original definitions and cap]({OriginalCommutingLean}#L20-L60) · [Original coordinate exposition]({OriginalCommutingScribe}#L10-L14) · " +
                "[Current PairHeron](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.lean#L23-L26) · " +
                "[Frozen coordinate bound](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L93-L96).")),
            Paragraph(Text("The fixed `H` is the symmetric normalized Walsh matrix ½[[1,1,1,1],[1,1,−1,−1],[1,−1,1,−1],[1,−1,−1,1]]. " +
                "Its rows have unit length and distinct rows have dot product zero, giving `hadamard_orthogonal`, HHᵀ = I₄. Symmetry also gives HᵀH = I₄. " +
                "For a : Fin 4 → ℝ define `gram(a)` = H diag(a) Hᵀ. `Bloch4` is the type of real matrices on Fin 3 × Fin 4, " +
                "and `transformed(U)` = UH for every U : Bloch4. " +
                $"[Original Walsh and Gram definitions]({OriginalCommutingLean}#L62-L66) · [Original orthogonality and factor definitions]({OriginalCommutingLean}#L233-L244).")),
            Paragraph(Text("In `visible_eigenvalue_floor` take arbitrary a : Fin 4 → ℝ with gram(a)₀₀ = 1 and |gram(a)₀ₖ| < 3/4 for k = 1,2,3. " +
                "For arbitrary i,j ∈ Fin 4 with i ≠ j and aᵢ = 0, the conclusion is aⱼ > 1/2. The first diagonal entry is (a₀+a₁+a₂+a₃)/4. " +
                "The three first-row dots are one quarter of the differences of the complementary sums for the partitions " +
                "01|23, 02|13 and 03|12, respectively. In the partition containing {i,j}, its pair sum is aⱼ and the complementary sum is 4−aⱼ. " +
                "The corresponding dot has magnitude |(2aⱼ−4)/4| < 3/4, which yields aⱼ > 1/2. " +
                "For a = (0,17/32,111/64,111/64) the first row is (1,−47/64,−17/128,−17/128). All three bounds hold, " +
                "and a₁ = 17/32 < 9/16, so the stronger Heron-based weight bound needs additional information. " +
                $"[Original Walsh readouts and floor]({OriginalCommutingLean}#L68-L116).")),
            Paragraph(Text("For arbitrary real x,y,z the original definitions are `eig0(y,z)` = (0,3−y,z,r), `eig1(x,z)` = (x,0,3−z,s), " +
                "and `eig2(x,y)` = (3−x,y,0,t), where r = 1+y−z, s = 1+z−x, t = 1+x−y. Define `G0(y,z)` = gram(eig0(y,z)), " +
                "`G1(x,z)` = gram(eig1(x,z)), and `G2(x,y)` = gram(eig2(x,y)). Each spectrum sums to 4, so each Gram has trace 4 " +
                "and diagonal 1. The spectra sum coordinatewise to (3,3,3,3), in particular r+s+t = 3. Consequently G0+G1+G2 = 3I₄ " +
                "and each raw edge triple sums to zero. " +
                $"[Original spectra and Grams]({OriginalCommutingLean}#L120-L126) · [Original diagonal and zero-sum readouts]({OriginalCommutingLean}#L128-L157).")),
            Paragraph(Text("The original `BellTwo(P,Q)` means there exist real α,β ≥ 0 with α² = P, β² = Q and α+β ≤ 2. " +
                "For the three arbitrary real parameters above, the entire premise list of `commuting_Hadamard_exclusion` is " +
                "`PairedHeron(G0₀ₖ,G1₀ₖ,G2₀ₖ)` for exactly k = 1,2,3, and the three caps `BellTwo(x(3−x),st)`, " +
                "`BellTwo(y(3−y),tr)` and `BellTwo(z(3−z),rs)`. These six tests imply False. " +
                $"[Original cap definition]({OriginalCommutingLean}#L185-L188) · [Original scalar exclusion]({OriginalCommutingLean}#L206-L231) · " +
                $"[Original exclusion exposition]({OriginalCommutingScribe}#L25-L29).")),
            Paragraph(Text("To use the current scalar obstruction set δ = 0. The mode matrices are diagonal, all shears are zero, " +
                "and the raw, rotated and proxy dots coincide. In the signed site correspondence above, the readings (weight, site, sign) are " +
                "(3−y,1,−), (z,2,−), (r,3,−) for sector 0, (x,1,−), (3−z,3,+), (s,2,+) for sector 1, and " +
                "(3−x,2,−), (y,3,+), (t,1,+) for sector 2. Each uses the actual dot and the two dots at the same site from the other sectors. " +
                "The raw zero sums and two signed inequalities give current `PairHeron`, rotated cyclically to put that sector first. " +
                "The signed formula ±(1−weight/2) and the two zero errors complete all nine `VisibleWeight` inputs and imply each weight exceeds 9/16. " +
                "[Rotation](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.lean#L117-L118) · " +
                "[Frozen weight floor](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L98-L104) · " +
                "[Frozen visible readings](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L227-L252).")),
            Paragraph(Text("In pair order (1,2), (2,0), (0,1), the shared blocks are diag(ℓ,f) and diag(3−ℓ,g), with (ℓ,f,g) equal to " +
                "(x,s,t), (y,t,r) and (z,r,s), respectively. Their positive weights give positive blocks and nonnegative determinants. " +
                "For P = ℓ(3−ℓ) and Q = fg, `odd_overlap_invariants` gives product trace P+Q and determinant PQ. The `BellTwo` witnesses give " +
                "α²+β² = P+Q and (αβ)² = PQ, so `cross_two_sq` gives the required trace-plus-root cap ≤ 4. " +
                "The zero shears and companions give all four half-combination bounds for each `PairReadouts`. Those three readouts, the nine " +
                "weights, r+s+t = 3 and 0 ≤ 1/800 instantiate the frozen `near_hadamard_readout_obstruction`. " +
                "[Frozen invariants and cap transfer](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction.lean#L171-L193) · " +
                "[Frozen pair inputs and scalar obstruction](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L338-L373).")),
            Paragraph(Text("Zhang's direct argument uses the original weaker bound > 1/2 on all nine weights. Among r,s,t choose v ≥ 1. " +
                "Since the other two weights exceed 1/2, v < 2 and the sum of the two products involving v is v(3−v) ≥ 2. " +
                "At least one fourth-mode pair product is ≥ 1. The corresponding low weights ℓ and 3−ℓ both exceed 1/2, so " +
                "ℓ(3−ℓ) = 5/4+(ℓ−1/2)(5/2−ℓ) > 1. Its two nonnegative amplitudes thus sum to more than 2, contradicting that pair's cap. " +
                $"[Original product argument]({OriginalCommutingLean}#L164-L231).")),
            Paragraph(Text("For arbitrary U : Bloch4 and a : Fin 4 → ℝ, `actual_mode_gram` assumes UᵀU = gram(a) and gives " +
                "(UH)ᵀ(UH) = Hᵀ(UᵀU)H = diag(a). With that same premise `actual_mode_column` gives, for every i,j ∈ Fin 4, " +
                "∑ₖ (UH)ₖᵢ(UH)ₖⱼ = δᵢⱼaᵢ, with k ranging over Fin 3. Under the same premise, if aᵢ = 0, " +
                "`actual_kernel_column_zero` gives (UH)ₖᵢ = 0 for every k ∈ Fin 3 by the sum of squares. " +
                "For arbitrary U,V : Bloch4, `actual_cross_modes` gives UVᵀ = (UH)(VH)ᵀ directly from HHᵀ = I₄. " +
                $"[Original mode and cross Grams]({OriginalCommutingLean}#L248-L266) · [Original column identities]({OriginalCommutingLean}#L268-L285) · " +
                $"[Original mode Gram exposition]({OriginalCommutingScribe}#L15-L19).")),
            Paragraph(Text("In each entry formula U,V : Bloch4, x,y,z are real, and i,j ∈ Fin 3. For pair (1,2), `actual_cross_12` assumes " +
                "UᵀU = G1(x,z) and VᵀV = G2(x,y), and gives (UVᵀ)ᵢⱼ = (UH)ᵢ₀(VH)ⱼ₀+(UH)ᵢ₃(VH)ⱼ₃. " +
                "For pair (2,0), `actual_cross_20` assumes UᵀU = G2(x,y) and VᵀV = G0(y,z), and gives " +
                "(UVᵀ)ᵢⱼ = (UH)ᵢ₁(VH)ⱼ₁+(UH)ᵢ₃(VH)ⱼ₃. For pair (0,1), `actual_cross_01` assumes UᵀU = G0(y,z) and " +
                "VᵀV = G1(x,z), and gives (UVᵀ)ᵢⱼ = (UH)ᵢ₂(VH)ⱼ₂+(UH)ᵢ₃(VH)ⱼ₃. In these literal products the zero-weight " +
                "columns remove the two unshared modes. If both shared columns are live on each side, normalizing the two orthogonal columns " +
                "on each side gives the singular axes of UVᵀ, with squared amplitudes x(3−x), st for (1,2), y(3−y), tr for (2,0), " +
                "and z(3−z), rs for (0,1). " +
                $"[Original (1,2) identity]({OriginalCommutingLean}#L287-L295) · [Original (2,0) identity]({OriginalCommutingLean}#L297-L305) · " +
                $"[Original (0,1) identity]({OriginalCommutingLean}#L307-L315) · [Original cross-mode exposition]({OriginalCommutingScribe}#L20-L24).")),
            Paragraph(Text("A physical use of the scalar and actual-factor identities requires normalized spinors on the same four ordered sites, " +
                "with those Bloch factors and the paired Born readouts for the site-zero edges. Zhang's #42009 supplies the local passage " +
                "from both Fourier-flat overlap arrays with squared moduli (1±dot)/2 to the two signed Heron inequalities, using the zero sum. " +
                "For each sector pair require the actual Pauli tensor of those same spinors to match the two orthonormal modes from the cross " +
                "factor and require the actual crossed complement to be positive semidefinite. Zhang's #41616 adapter `actual_complement_two_mode_cap` " +
                "then supplies α+β ≤ 2 for the two nonnegative singular amplitudes, hence the corresponding `BellTwo` premise. " +
                "[Fourier overlap supplier](https://github.com/the-omega-institute/trureturing/blob/d1eaff579398b368e55bd8f8f66e836bdcb74715/D5/S3/Quantum/FourierCircuit/ArrowheadEnergyExclusion.lean#L213-L253) · " +
                "[Signed Heron polynomial](https://github.com/the-omega-institute/trureturing/blob/d1eaff579398b368e55bd8f8f66e836bdcb74715/D5/S3/Quantum/FourierCircuit/ArrowheadEnergyExclusion.lean#L107-L130) · " +
                "[Frozen physical complement and cap](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.lean#L317-L355).")),
            Paragraph(Text("Zhang's original report listed seven endpoints. The original frozen module records eleven public theorem declarations. " +
                "Zhang also reported an exact replay of 5,027 spectra, 30,162 site-pair Heron checks, 15,081 cap checks, 216 Bell-only controls, " +
                "304 Heron-only controls and three exact physical projector fixtures, including nonsymmetric data. The original four files contain " +
                "neither the replay data nor its code, so these counts and fixtures remain author-reported."))));
}
