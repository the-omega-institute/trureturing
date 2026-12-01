using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class HiddenExcursionDissipationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact dissipation range for a stationary excursion observer and a fixed jump activity.",
        H("Hidden dissipation at fixed observed dynamics"),
        Blocks(
            Paragraph(Text(
                "Short-time cross-correlations constrain stationary entropy production even when "
                    + "the observation identifies microscopic states. For an oscillatory eigenfunction, "
                    + "stationary flux aggregation also preserves the eigenfunction equation. At fixed "
                    + "support size and positive coherence, any sequence approaching the Ma, Zhang "
                    + "and Gu bound has a regular-ring limit and disk factor one. A fixed disk "
                    + "factor below one therefore gives a positive gap above the published bound.")),
            Describe.Lean(
            DescribeId.Create("fixed-observer-activity-dissipation"),
            DeclarationHandle.Create(
                "D5/S3/StatisticalMechanics/HiddenExcursionDissipation.fixed_observer_and_activity"),
            H("Exact entropy-production range"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Entropy/fiusa2026excursions")),
            Blocks(Paragraph(Text(
                "A stationary three-state cycle admits a five-state lift that replaces one state by a hidden triangle. "
                + "The stationary distribution projects to the original law, the matrix exponential intertwines "
                + "the observation for every time, and microscopic jump activity stays fixed. At total hidden "
                + "exit rate κ, tuning the logarithmic forward-to-reverse rate ratio changes the hidden-cycle "
                + "affinity and attains every finite entropy-production rate at or above the coarse rate. "
                + "The finite-state jump-process interpretation identifies the projected excursion paths. "
                + "An observer that assigns counts to the coarse edges has the same count and duration law "
                + "throughout the family."))),
            DescribeRole.Theorem),
            new DocumentBlock.Section(H("Sharp dissipation from two finite-lag correlations on a triangle"), Blocks(
            Paragraph(Text(
                "Fix τ > 0, an irreducible continuous-time Markov chain on exactly three states, and "
                    + "the uniform stationary law. Its readout values are the vertices of an equilateral "
                    + "triangle of circumradius ρ. With the losses and asymmetry of Ma, Zhang and Gu, "
                    + "put z = 1 − (Δₐ(τ) + Δᵦ(τ))/ρ² + iχₐᵦ(τ)/ρ². Among chains of finite "
                    + "entropy production, the feasible data are precisely 0 < |z| < 1 and "
                    + "A₀ = −log|z| > √3 θ₀, where θ₀ = |Arg z|. The minimum entropy production "
                    + "rate is 4θ₀ artanh(√3 θ₀/A₀)/(√3 τ). The homogeneous rates "
                    + "(A₀ ± √3 Arg z)/(3τ) attain it. At θ₀ > 0 the minimizers are exactly "
                    + "the homogeneous generators with smallest compatible absolute phase, with "
                    + "two orientations at Arg z = π. At θ₀ = 0 all compatible reversible "
                    + "chains minimize.")),
            Paragraph(Text(
                "Multiply rates by τ. Stationarity makes the signed half-current j "
                    + "constant across cyclic edges, so the oriented rates are aᵢ ± j. Reflect "
                    + "the triangle to take b = √3 j ≥ 0 and write A = Σᵢ aᵢ, "
                    + "s² = A² − 3Σᵢ<ⱼ aᵢaⱼ. On the mean-zero plane the generator is "
                    + "−AI + T + bJ, with T symmetric traceless and J the oriented quarter-turn. "
                    + "The symmetric Laplacian has trace 2A and product of nonzero eigenvalues "
                    + "3Σᵢ<ⱼ aᵢaⱼ. Thus T² = s²I, while J² = −I and TJ + JT = 0.")),
            Paragraph(Text(
                "The centered readout coordinates have squared norm ρ²/2 each in the stationary "
                    + "inner product and are orthogonal. The measured real and imaginary coordinates "
                    + "are the scalar and skew coefficients of the propagator on this basis. "
                    + "Define u = s² − b² and real functions C and S by C′ = uS, S′ = C, "
                    + "C(0) = 1 and S(0) = 0. Exponentiating the block gives "
                    + "e^(−At)(CI + S(T + bJ)), so z is e^(−A)(C(1) + ibS(1)). "
                    + "Averaging the propagator over cyclic relabelings removes its traceless "
                    + "symmetric part and retains precisely this pair of coefficients.")),
            Paragraph(Text(
                "The ODE gives C² − uS² = 1, so D = |C + ibS|² = 1 + s²S². "
                    + "The continuous argument θ starting at zero satisfies θ′ = b/D. "
                    + "For L = log|C + ibS|, differentiation gives DL′ = s²SC. "
                    + "Put v = sS. Since C² ≤ 1 + v², "
                    + "D(A − L′) ≥ A(1 + v²) − s|v|√(1 + v²). "
                    + "Writing |v| = sinh h in the latter expression gives the lower "
                    + "bound (A + √(A² − s²))/2, since A cosh(2h) − s sinh(2h) "
                    + "is at least √(A² − s²). Irreducibility ensures A > s.")),
            Paragraph(Text(
                "For b > 0, finite entropy production gives αᵢ = 3aᵢ > √3 b. "
                    + "Let H be their harmonic mean. Their mean is A and the deviations "
                    + "lie on the zero-sum circle with squared length 6s², so they have the form "
                    + "2s cos(φ + 2πi/3). Their deviation product is 2s³ cos(3φ). "
                    + "Using Σᵢ<ⱼ αᵢαⱼ = 3(A² − s²) in the harmonic mean yields "
                    + "H ≤ A − 2s²/(A + s) ≤ (A + √(A² − s²))/2. "
                    + "Consequently A − L′ ≥ Hθ′/b. Integrating over the unit interval "
                    + "gives A₀ ≥ Hθ(1)/b, with θ₀ ≤ θ(1) ≤ b. In particular "
                    + "A₀ > √3 θ₀, including phase aliases.")),
            Paragraph(Text(
                "The dimensionless entropy production is 4b/√3 times the mean of "
                    + "artanh(√3 b/αᵢ). Jensen bounds this below by "
                    + "4b artanh(√3 b/H)/√3, which in turn bounds "
                    + "4θ₀ artanh(√3 θ₀/A₀)/√3 by the integrated estimates. "
                    + "Jensen is strict for unequal rates at nonzero current. For homogeneous "
                    + "rates the entropy increases strictly with absolute phase at fixed A₀. "
                    + "If b = 0, the chain is reversible and z = e^(−A) cosh s is in (0,1). "
                    + "The stated positive homogeneous rates have scalar and skew coordinates "
                    + "given by exp(−A₀ + i Arg z), proving feasibility and attainment.")),
            Paragraph(Text(
                "In the homogeneous minimizer the clockwise and counterclockwise counts "
                    + "are independent Poisson variables. Their difference W is sufficient "
                    + "for the forward versus reversed path likelihood ratio, which is "
                    + "exp(W log(q₊/q₋)) for the physical oriented rates q₊ and q₋. "
                    + "The two endpoints retain W modulo three. By the relative-entropy "
                    + "chain rule, the missing time-reversal information is the mean "
                    + "conditional relative entropy between the winding laws given the residue. "
                    + "For nonzero phase it is positive because W = 0 and W = 3 have "
                    + "different likelihood ratios on the same residue. The endpoint auxiliary "
                    + "generator is homogeneous, so its entropy production equals the paper's "
                    + "Eq. (24). A negative real z therefore certifies positive minimal "
                    + "dissipation even when the measured asymmetry is zero.")),
            Paragraph(Text(
                "In a diagonal quantum jump model with jump operators √q± |i±1⟩⟨i|, "
                    + "recording the jump directions supplies W, and an endpoint readout retains "
                    + "the residue. Its loss measures conditional relative entropy for the "
                    + "reversal test. The AURIC record budget concerns the Shannon entropy "
                    + "of retained outcomes. Both depend on what the apparatus records, "
                    + "as in Wheeler's description of apparatus-elicited answers. "
                    + "The rates and monitoring protocol are dynamical inputs. Assigning heat "
                    + "to a jump also needs an energetic model. The finite-lag minimum here "
                    + "applies to the stated three-state dynamics. See the Ma, Zhang and Gu "
                    + "Library entry for source comparisons and the Lean target.")))),
            new DocumentBlock.Section(H("Arbitrary hidden states at a fixed observation lag"), Blocks(
                Paragraph(Text(
                    "For a finite irreducible chain with the unit equilateral readout, the feasible "
                    + "correlations z form the open triangle with vertices 1, ω and ω², where "
                    + "ω = exp(2πi/3). Each of the three readout increments occurs with positive "
                    + "probability, since all three levels occur and the positive-time transition "
                    + "matrix of an irreducible chain is strictly positive.")),
                Paragraph(Text(
                    "For sufficiency at unit lag, use rings of size 3n with successive sectors "
                    + "of n sites assigned the three readout values. Clockwise and counterclockwise "
                    + "rates n and 1 give a net displacement with mean n−1 and variance n+1. "
                    + "Its expected absolute deviation from n is at most √(n+2). If the displacement "
                    + "is n+e, the fraction of initial sites whose readout shift differs from one "
                    + "sector is at most min(1,|e|/n). Thus the data tend to ω. Reversing the rates "
                    + "gives the other vertex, and slowing a symmetric ring approaches 1.")),
                Paragraph(Text(
                    "For an interior target z, take a small δ > 0 so exp(δ)z remains interior. "
                    + "Choose three such blocks whose observations surround exp(δ)z, and weight "
                    + "their stationary laws by its barycentric coordinates. Add the reset generator "
                    + "δ(Π−I), where Π takes the resulting stationary average. It commutes with "
                    + "the block generator and acts by −δ on the readout, which has mean zero in "
                    + "each block. The reset makes the chain irreducible and multiplies the mixed "
                    + "correlation by exp(−δ). Multiplying all rates by the inverse lag gives "
                    + "the construction at arbitrary positive lag.")),
                Paragraph(Text(
                    "A six-state witness uses two opposite three-rings with attenuation rate 4, "
                    + "phases ±2π/3 per unit time and symmetric hidden-mode switches at rate 1/100. "
                    + "Each mode has positive oriented rates 4/3 ± (2π/3)/√3, and the stationary "
                    + "law on all six states is uniform. Conditional on the mode path, the first "
                    + "Fourier coefficient equals exp(−4) times the exponential of its integrated "
                    + "signed phase. Reflection makes the averaged correlation real. With no switches "
                    + "the average phase factor is cos(2π/3) = −1/2. Switches change the expectation "
                    + "by at most twice their probability, at most 2/100. Thus "
                    + "z ≤ −(12/25) exp(−4) < −exp(−√3π), outside the three-state range.")),
                Paragraph(Text(
                    "Entropy production σ is constrained by a geometric mean of path laws. "
                    + "Let B have off-diagonal entries √(qᵢⱼq*ᵢⱼ) for the stationary reversed generator q*, "
                    + "and diagonal entries qᵢᵢ. The holding rates agree under reversal. The geometric "
                    + "mean of the stationary forward and reverse path densities keeps these holding "
                    + "terms and replaces each jump rate by the corresponding B entry. Its endpoint "
                    + "operator is exp(τB), and its total mass is H = ⟨1,exp(τB)1⟩. Detailed balance "
                    + "makes B self-adjoint in the stationary inner product. Spectral Jensen and "
                    + "(a−b) log(a/b) ≥ 4(√a−√b)² for each flux pair give H ≥ exp(−τσ/4).")),
                Paragraph(Text(
                    "At half lag write P for the transition matrix, u = Pf and v = P*f for the "
                    + "unit readout f. Then z = ⟨v,u⟩ and 2(|z|−Re z) ≤ ‖u−v‖². "
                    + "If tᵢ is the variation distance between the two conditional endpoint rows, "
                    + "cancellation of the common mass gives ‖u−v‖² ≤ 3 E tᵢ² by the readout diameter. "
                    + "Let aᵢ be the conditional forward and reversed half-path affinity at state i. "
                    + "Cauchy–Schwarz gives tᵢ² ≤ 1−aᵢ². Self-adjointness and the semigroup property "
                    + "give H = E aᵢ². Consequently H ≤ 1−2(|z|−Re z)/3.")),
                Paragraph(Text(
                    "The arithmetic mean of the full path laws dominates their geometric mean "
                    + "and retains Re z. The contribution from the geometric mean to Re z is "
                    + "⟨f,exp(τB)f⟩ ≥ 0. The remaining mass contributes at least −(1−H)/2, so "
                    + "H ≤ 1+2 Re z. Projecting paths to the three readout increments also "
                    + "bounds H above by p₀+2√(p₊p₋), where p₀=(1+2 Re z)/3 and "
                    + "p±=(1−Re z ± √3 Im z)/3. Thus τσ is at least minus four times "
                    + "the logarithm of the least of these three upper bounds. For negative real "
                    + "z this gives positive dissipation even though the full-lag asymmetry vanishes. "
                    + "The exact unrestricted entropy minimum at fixed z remains open.")))))));
}
