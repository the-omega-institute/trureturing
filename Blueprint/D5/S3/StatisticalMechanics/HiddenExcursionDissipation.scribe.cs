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
                    + "The exact unrestricted entropy minimum at fixed z remains open.")))),
            new DocumentBlock.Section(H("Timing information in stationary semi-Markov event order"), Blocks(
                Paragraph(Text(
                    "Zheng and Lu ask how stochastic event order can encode timing information. "
                    + "Consider a finite irreducible marked semi-Markov chain in its stationary law. "
                    + "At each renewal, the conditional dwell for outgoing edge e has a strictly "
                    + "positive continuous density kₑ and finite mean μₑ. The next edge is drawn "
                    + "with probability pₑ given the current state, and successive marked dwells "
                    + "are sampled by the Markov renewal rule. The record retains both endpoints "
                    + "and each marked edge count. Adding the first edge to that record retains "
                    + "all the timing information in the untimed sequence.")),
                Paragraph(Text(
                    "For an observation started at a stationary instant in state x, let mₓ = Σₑpₑμₑ "
                    + "over its outgoing edges. Length weighting the visit and averaging over "
                    + "the observation offset gives the first residual density pₑ Pr(Wₑ > t)/mₓ "
                    + "for edge e and dwell Wₑ. A word's probability is the stationary initial mass "
                    + "times the convolution of this residual density, the ordinary marked "
                    + "densities pₑkₑ of all later edges and the ordinary survival at the terminal "
                    + "state. Convolution commutes, so words with the same counts, endpoints "
                    + "and first edge have equal probability at every duration. At a renewal "
                    + "start, every marked density is ordinary and the counts with endpoints suffice.")),
                Paragraph(Text(
                    "Let Lₑ(s) = E exp(−sWₑ). The likelihood transform is the product of ordinary "
                    + "edge transforms with multiplicities from the counts, times the initial "
                    + "mass, the terminal survival transform and the first-edge factor "
                    + "(1/Lₑ(s)−1)/(s mₓ). The quotient hₑ(s) = (1/Lₑ(s)−1)/μₑ therefore "
                    + "determines whether the ratio of the first-edge factors can be constant. "
                    + "When hₑ is common to the outgoing edges at each state, Laplace uniqueness "
                    + "makes the word likelihoods proportional inside every count class, with "
                    + "weights proportional to the first dwell's mean.")),
                Paragraph(Text(
                    "Conversely, the difference of the sequence and count Fisher informations "
                    + "is the conditional variance of the timing score averaged over count "
                    + "classes. Under time dilation the score of a word of probability P(t) "
                    + "is t P′(t)/P(t). With finite Fisher information, equality at every "
                    + "positive duration makes word likelihoods proportional inside each count "
                    + "class. For any two outgoing edges from x, extend each to a return cycle. "
                    + "Concatenating the cycles in opposite orders gives the same count record. "
                    + "The two first-edge factors must be proportional. Since hₑ(s)/s tends "
                    + "to one at zero, their mean-normalized functions hₑ coincide.")),
                Paragraph(Text(
                    "Equivalently, at each state choose an outgoing dwell of smallest mean μ₀. "
                    + "Every outgoing dwell with mean μₑ must have the law of a geometric sum "
                    + "of independent copies of that dwell, with success probability μ₀/μₑ. "
                    + "Indeed the transform is p L₀/(1−(1−p)L₀) for p = μ₀/μₑ. "
                    + "This includes edge-dependent exponential rates. Reversible stationary "
                    + "semi-Markov records satisfy the criterion because time reversal exchanges "
                    + "the previous and next marks. At a renewal visit the previous mark is "
                    + "independent of the current dwell and next mark given the current state, "
                    + "so reversibility gives independence of the dwell and the next mark as well.")),
                Paragraph(Text(
                    "A three-state star gives a strict witness at every positive duration. The "
                    + "center chooses either leaf with equal probability, with conditional dwells "
                    + "Exp(1) and Erlang(2,1). Both leaves return after Exp(1). The stationary "
                    + "center mass is three fifths. The only two words that start and end at "
                    + "the center and visit each leaf once have respective probabilities "
                    + "e^(−t)(t⁵/5!+t⁶/(2·6!))/10 and "
                    + "e^(−t)(t⁴/4!+3t⁵/(2·5!)+t⁶/(2·6!))/10. These follow by convolving "
                    + "the marked densities and survival, which are polynomials times e^(−t). "
                    + "Their ratio t(t+12)/(t²+18t+60) is strictly increasing for t > 0. "
                    + "Their timing scores therefore differ. A five-state hidden Markov chain "
                    + "with two internal Erlang phases realizes this record.")),
                Paragraph(Text(
                    "For any prior on duration, conditional mutual information between duration "
                    + "and order given the counts equals that between duration and the first mark "
                    + "given those counts. This is at most log₂ of the largest outgoing mark count. "
                    + "Thus a clock using stationary semi-Markov events can retain all untimed "
                    + "timing information by recording the count summary and a finite first mark. "
                    + "The time-dilation experiment supplies the dynamics used in the Fisher "
                    + "comparison. Associating the record with an energetic erasure cost requires "
                    + "a physical memory and reset protocol.")))),
            new DocumentBlock.Section(H("Long-time precision for phase-type and hidden clocks"), Blocks(
                Paragraph(Text(
                    "For fixed positive phase-type dwell laws, the order Fisher information minus "
                    + "the count Fisher information stays bounded as t grows. Both information "
                    + "rates equal 1/V, where V = Σₑ rₑ Var(Wₑ) and rₑ is the stationary marked edge "
                    + "rate. Realize the phase-type laws as finite absorbing chains, drawing the "
                    + "next edge and entrance phase at each arrival. A Poisson uniformization of the "
                    + "finite chain gives a complete centered tick-count score of fourth moment "
                    + "O(t²). Every untimed score is its conditional expectation.")),
                Paragraph(Text(
                    "The edge counts have exponentially small probability outside a sufficiently "
                    + "small fixed relative neighborhood of their means rₑt, and their centered "
                    + "fourth moments are O(t²). To see both estimates, weight the tick matrix "
                    + "by the exponential of each marked increment. The principal eigenvalue of "
                    + "the resulting generator is analytic near zero with gradient r. Its "
                    + "positive spectral amplitude is bounded on a small real neighborhood. "
                    + "Chernoff bounds with tilt of order deviation divided by t, capped at a "
                    + "fixed small tilt, give the claims. Renewal reward gives Σₑ rₑμₑ = 1.")),
                Paragraph(Text(
                    "In that count region, a word likelihood is a duration-independent multiple "
                    + "of the convolution density f of its ordinary dwells and two normalized "
                    + "boundary densities. Let L be the sum of their log moment generating "
                    + "functions. There is a real tilt s near zero with L′(s)=t, since "
                    + "L′(0) is close to t and L″ is bounded below by a positive multiple of t. "
                    + "With the tilt held fixed at the evaluation point, f′(t)/f(t)=−s+O(1/t). "
                    + "Indeed the centered tilted Fourier product differs from its quadratic "
                    + "Gaussian by O(n|u|³ exp(−a n u²)) near zero for n dwells. The quadratic "
                    + "term is odd in the derivative integral. The tilted density at its mean "
                    + "is of order n⁻¹ᐟ² and its derivative is O(n⁻³ᐟ²). Away from zero the "
                    + "ordinary factors have modulus bounded below one, and three rational "
                    + "phase-type factors supply integrable decay after multiplication by |u|.")),
                Paragraph(Text(
                    "Two words in one count class differ in only a bounded number of factors, "
                    + "so their L′ values differ by O(1) and their tilts by O(1/t). Their "
                    + "log-speed scores differ by O(1). The excluded count region contributes "
                    + "at most a constant times t times the square root of its probability "
                    + "by the complete-score fourth moment. This proves the bounded loss. "
                    + "Expanding the tilt at zero and using fourth moments gives the word "
                    + "score (Σₑ μₑNₑ−t)/V up to bounded error in L². The centered dwell "
                    + "increments Wₑ−μₑ form a renewal martingale. Stopping at the first event "
                    + "after t gives second moment tV+O(1) by the expected bracket, and the "
                    + "initial and final residual corrections have bounded second moments. "
                    + "Hence the score has the asserted information rate.")),
                Paragraph(Text(
                    "Coarse-graining a finite equilibrium chain can give a positive long-time "
                    + "gap. Take endpoints A and B, a common interior state F, and private "
                    + "interiors L_A and L_B. Each endpoint departs at rate one to F or "
                    + "its private interior. The common state returns to each endpoint at "
                    + "rate two, and each private interior returns at rate one. The stationary "
                    + "weights (2,2,1,2,2)/9 satisfy detailed balance. Observe both endpoints "
                    + "and merge the three interior states into a single label.")),
                Paragraph(Text(
                    "The ordered record distinguishes excursions that return to the same "
                    + "endpoint from those that switch. Each excursion lasts an Exp(2) "
                    + "dwell plus Exp(4) with probability one half or Exp(1) otherwise. "
                    + "The first route switches with probability one half, and the second "
                    + "always returns to its source. The mean excursion duration is 9/8, "
                    + "its variance is 59/64, and the mean conditional variance given the "
                    + "excursion type is 7/8. The preceding convolution argument applies to "
                    + "the ordered observed record because its partial excursions are two "
                    + "boundary factors from a finite phase-type list. This gives information "
                    + "rate (9/8)/(7/8)=9/7.")),
                Paragraph(Text(
                    "With both endpoints known, the raw unordered counts are equivalent to "
                    + "the two endpoint-departure counts. Their mean vector per time is "
                    + "j=(4,4)/9 and their covariance rate is the matrix with diagonal "
                    + "604/729 and off-diagonal −368/729. These are the gradient and Hessian "
                    + "of the tilted generator's principal eigenvalue at zero. Tilted Fourier "
                    + "inversion gives the count score jᵀD⁻¹(C−tj)+O(1+‖C−tj‖²/t) on "
                    + "central counts, where D is that Hessian. The two private backtrack "
                    + "cycles generate the two count directions separately, so the Fourier "
                    + "spectrum has a strict gap off zero. The linear term in the derivative "
                    + "integral vanishes by oddness. The same exponential tail estimates "
                    + "then give count information rate jᵀD⁻¹j=72/59. The resulting gap "
                    + "per unit time is 27/413. The excursion switch count is invariant "
                    + "under reversing the observation.")))))));
}
