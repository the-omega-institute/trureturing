using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class EnvironmentRecordsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Zurek =
        LibraryNoteRef.Create("D5/L/zurek2003decoherence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tracing controlled qubit records gives phase damping under the stated Gram condition, and unit overlaps characterize the record-channel fixed points.",
        H("Environment Records and Selected Fixed Entries"),
        Blocks(
            Paragraph(Text(
                "Let r be a function from Fin(2) to Fin(2) to the complex numbers, "
                + "and let rho be an arbitrary complex two-by-two matrix. The "
                + "record overlap G is the sum of r(i,a) times the complex conjugate "
                + "of r(j,a), over the two environment indices a. The controlled "
                + "joint matrix has entry r(i,a) times the conjugate of r(j,b) "
                + "times rho(i,j) at indices (i,a),(j,b). The environment trace "
                + "sums the entries at (i,a),(j,a).")),
            Paragraph(Text(
                "In the odd-prime Hadamard-convolution coupling of Luo and Xiong, "
                + "a paper result characterizes when the second output can simulate the first. "
                + "For a pure environment, a completely positive trace-preserving simulator "
                + "exists exactly when the environment is a Weyl translate of a parity eigenstate. "
                + "Weyl averaging and equality of the two output multipliers' moduli force a "
                + "single displacement to implement the simulation. The same test applies to "
                + "the weak complementary output of a mixed environment.")),
            Paragraph(Text(
                "When the observer also retains a purification of the environment, the mixed "
                + "criterion is the convex hull of the pure displaced-parity states. A symmetric "
                + "Choi extension decomposes into positive blocks that each commute with a "
                + "displaced parity. For a qutrit environment diagonal with three distinct "
                + "weights, the coupling output and the purification label together determine "
                + "the input basis label and permit exact simulation. The second output alone "
                + "fails the displaced-parity test. This result assumes the specified coupling "
                + "and is documented with its proof in the Luo and Xiong Library entry.")),
            Paragraph(Text(
                "A two-interval Gaussian interaction gives an operational test for memory across "
                + "a system reset. Assume a fixed Gaussian environment initially in product with "
                + "the system. Let C transfer the initial system into the environment in the first "
                + "interval and F transfer the environment back in the second. The final state "
                + "after an outcome-discarded reset depends on the initial preparation exactly "
                + "when FC is nonzero. Even when FC vanishes, the covariance between a pre-reset "
                + "system quadrature and the accessible environment quadrature can preserve "
                + "dependence on a retained measurement outcome.")),
            Paragraph(Text(
                "The paper proof gives both matrix tests and shows that for one environment mode "
                + "the process factors across the cut precisely when one interval has zero "
                + "environment-to-system block. Two smooth quadratic models have identical "
                + "CP-divisible one-time channels and different reset responses. The result uses "
                + "interventions and full symplectic propagators as in the Banerjee et al. Library "
                + "entry.")),
            Paragraph(Text(
                "A finite environment can select one unitary that preserves the reset state "
                + "and use it at every link. Independent resampling from the same ensemble "
                + "gives the same joint probabilities when intermediate operations measure "
                + "and prepare that reset state. The phase-flip example has a two-state "
                + "environment and a relative-entropy gap of n minus one bits from the "
                + "nearest Markov product on n qubit links.")),
            Paragraph(Text(
                "For mixtures of reset-preserving unitary links, the joint commutant of a "
                + "reset menu gives the sharp rate of this gap. A finite Fourier ensemble "
                + "attains the rate and gives every finite-horizon Choi spectrum by circular "
                + "convolution. The Kaur et al. Library entry states the proof and specifies "
                + "the records needed for a conditional erasure comparison.")),
            Paragraph(Text(
                "For a pure qubit reset, allowing nonunitary conditional channels raises "
                + "the sharp hidden rate to one half of log base two of five bits per link. "
                + "A three-state environment selects identity, phase flip or the pure "
                + "replacement channel. The Kaur et al. Library entry gives the "
                + "arbitrary-dimensional bound for latent mixtures of product channels.")),
            Describe.Lean(
                DescribeId.Create("controlled-record-trace-is-phase-damping"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/EnvironmentRecords.trace_environment_controlled_record_eq_phase_damping"),
                H("A prescribed record Gram matrix yields phase damping"),
                StatementSource.FromAuthor(TraceFormula()),
                AssessedProvenance.FromRepo(Zurek),
                Blocks(
                    Paragraph(Text(
                        "Let c be a DampingCoefficient, so its real value lies in "
                        + "[0,1]. Suppose, for every i and j in Fin(2), that G(i,j) "
                        + "equals one when i = j and the complex cast of c otherwise. "
                        + "Then tracing the environment out of controlledRecordJointState(r,rho) "
                        + "equals phaseDamping(c,rho). The Gram premise includes unit "
                        + "norm for each record. No positivity, Hermiticity, or "
                        + "trace-one condition is imposed on rho.")),
                    Paragraph(Text(
                        "Entrywise, the finite environment sum factors as "
                        + "G(i,j) times rho(i,j). Substitution of the Gram premise "
                        + "preserves diagonal entries and multiplies every "
                        + "off-diagonal entry by c. Zurek's review supplies the "
                        + "environment-overlap interpretation; this identity "
                        + "is derived from the explicitly defined finite record "
                        + "interaction and assumes the stated overlaps."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-record-channel-selected-entries"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/EnvironmentRecords.record_channel_fixed_iff_selected_blocks"),
                H("Unit record overlaps select the fixed entries"),
                StatementSource.FromAuthor(FixedFormula()),
                AssessedProvenance.FromRepo(Zurek),
                Blocks(
                    Paragraph(Text(
                        "For every record r and every qubit matrix rho, "
                        + "recordChannel(r,rho) = rho if and only if, for all i "
                        + "and j, G(i,j) different from one implies rho(i,j) = 0. "
                        + "Here recordChannel acts entrywise by multiplication "
                        + "by G. This theorem does not assume the preceding Gram "
                        + "condition or normalized records; the condition also "
                        + "applies to diagonal entries when G(i,i) is not one.")),
                    Paragraph(Text(
                        "The fixed-point equation at an entry is "
                        + "(G(i,j) - 1) times rho(i,j) = 0. Since the complex "
                        + "numbers have no zero divisors, an overlap different from one "
                        + "forces that entry to vanish. Conversely, the "
                        + "vanishing condition makes multiplication by G fix "
                        + "every entry. An interpretation as blocks of identical "
                        + "normalized records requires the corresponding "
                        + "normalization assumptions separately."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Finite-horizon spectral certification for Gaussian dephasing"), Blocks(
                Paragraph(Text(
                    "Li's spectral criterion reduces uniform boundedness of optimal terminal "
                    + "mitigation overhead to the inverse-square moment of the dephasing spectrum. "
                    + "Here a qubit couples through κZ, with κ ≠ 0, to a real, centered stationary "
                    + "Gaussian field ξ. Its covariance is C(t) = ∫ cos(ωt) f(ω) dω for an even, "
                    + "smooth nonnegative density f. The field is exogenous. A tester can apply "
                    + "finite system and ancilla instruments with feedforward within a horizon T > 0. "
                    + "The target is M(f) = ∫ f(ω)/ω² dω, which determines bounded overhead for "
                    + "future uncontrolled storage under the same stationary law.")),
                new DocumentBlock.Section(H("Exact identification and its sharp tail threshold"), Blocks(
                    Paragraph(Text(
                        "The complete process data on [0,T] determine exactly the restriction "
                        + "of C to [−T,T]. For the forward implication, finite second spectral "
                        + "moment gives a continuous version of the field by the Gaussian fourth "
                        + "moment estimate on increments. Centering and stationarity make its "
                        + "finite-dimensional laws on the window functions of the restricted "
                        + "covariance. Equality of the laws at rational times then gives equality "
                        + "of the continuous path laws. For a fixed path each tester uses the "
                        + "same conditioned dynamics and instrument probabilities in both models. "
                        + "For the converse, the Ramsey coherence at each t ∈ [0,T] is "
                        + "exp(−2κ² V(t)), with V(t) = 2∫₀ᵗ(t−u) C(u) du. Its log determines "
                        + "V(t), and V″ = 2C on the open interval. Evenness and continuity "
                        + "determine C on the closed lag window.")),
                    Paragraph(Text(
                        "For densities with f(ω) ≤ A exp(−c|ω|ᵃ), with positive A and c, "
                        + "the critical exponent for exact spectral identification is a = 1. "
                        + "If a ≥ 1, each C extends holomorphically to a strip containing the "
                        + "whole real axis. For a = 1 take any strip of half-width below c, "
                        + "and for a > 1 every finite strip is allowed. The identity theorem "
                        + "and uniqueness of the Fourier transform give equality of spectra "
                        + "from identical finite-horizon data.")),
                    Paragraph(Text(
                        "For 0 < a < 1, let β be the law of the sum of independent uniforms "
                        + "on [−n^(−1/a),n^(−1/a)] for n ≥ 1. Its support is contained in "
                        + "[−R,R], where R = Σₙ n^(−1/a) is finite. Its Fourier transform is "
                        + "the limit of the finite products of sinc factors. For any ω, the "
                        + "first floor((|ω|/2)ᵃ) factors have modulus at most 1/2. Hence the "
                        + "transform has a stretched-exponential bound with exponent a. "
                        + "Fourier inversion and integrability after multiplication by any "
                        + "polynomial show that β has a smooth compactly supported density b.")),
                    Paragraph(Text(
                        "Choose L > T+R. Put g(t) = [b(t−L)+b(t+L)]/2 and "
                        + "h(ω) = (2π)⁻¹∫ exp(iωt)g(t) dt. The signed, even smooth h "
                        + "satisfies |h(ω)| ≤ E(ω), where E(ω) = A′ exp(−c′(1+ω²)^(a/2)) "
                        + "for suitable positive constants. Also h(0) = 1/(2π), so "
                        + "h is positive on some interval [−r,r]. Choose a smooth even "
                        + "cutoff χ in [0,1] that vanishes on [−r/2,r/2] and is one "
                        + "outside [−r,r]. The spectra f₀ = χE and f₁ = χE+h are "
                        + "nonnegative, satisfy a common stretched-exponential bound, and "
                        + "have covariance difference g. They have exactly the same "
                        + "process data on [0,T]. Every polynomial spectral moment also "
                        + "agrees because g vanishes on a neighborhood of zero and all "
                        + "derivatives at zero are given by integrating powers against h. "
                        + "The gap in f₀ gives M(f₀) < ∞. Positivity of f₁ at zero gives "
                        + "M(f₁) = ∞.")))),
                new DocumentBlock.Section(H("Finite-shot minimax error with a compact spectral prior"), Blocks(
                    Paragraph(Text(
                        "Fix any finite moment order 2k and a common frequency bound W > 0. "
                        + "There are smooth nonnegative spectra supported inside [−W,W] "
                        + "with fixed mass and fixed moments through order 2k for which every "
                        + "test with m independent runs of duration at most T has worst-case "
                        + "error at least 1/2 in deciding finiteness of M. Independence means "
                        + "a fresh field in each run. The tester may retain quantum memory and "
                        + "condition later actions on earlier outcomes.")),
                    Paragraph(Text(
                        "Choose an even smooth nonnegative unit-mass density ψ supported "
                        + "strictly inside a high-frequency band and its reflection, positive "
                        + "on an open interval. Choose an even smooth unit-mass density u "
                        + "supported in a disjoint low-frequency band with u(0)>0. On the "
                        + "polynomials in ω² of degree at most k the Gram form "
                        + "∫ ψ p q is positive definite. Solve its moment equations for the "
                        + "polynomial p such that h = u−ψp has zero moments through order 2k. "
                        + "Then f₀ = ψ and fε = ψ+εh are nonnegative for sufficiently "
                        + "small ε > 0 because 1−εp is nonnegative on the support of ψ. "
                        + "The fixed gap in f₀ and fε(0) = εu(0)>0 give opposite decisions. "
                        + "Their L¹ distance is ε‖h‖₁, while the cutoff, mass and prescribed "
                        + "moments agree for all ε.")),
                    Paragraph(Text(
                        "The transcript bound below is at most mκ²T² ε‖h‖₁ for "
                        + "this pair. Hence its equal-prior binary risk is at least "
                        + "(1−mκ²T² ε‖h‖₁)/2. Sending ε to zero and using a fair guess "
                        + "gives minimax error exactly 1/2.")))),
                new DocumentBlock.Section(H("Operational continuity in the observed covariance"), Blocks(
                    Paragraph(Text(
                        "Write ΔC(t)=C_f(t)−C_g(t). The sharper transcript bound is "
                        + "mκ²∫₀ᵀ∫₀ᵀ |ΔC(t−s)| ds dt. Partition a run at all possible "
                        + "instrument times and approximate the continuous field by constant "
                        + "samples ξ(tᵢ) on intervals of lengths δᵢ. For any fixed transcript "
                        + "event its conditional probability F(x) is a smooth bounded function "
                        + "of these real samples. First and second derivatives insert the "
                        + "commutator of κZ once and twice into the controlled evolution. "
                        + "The trace-norm bound for the mixed derivative of the outcome state "
                        + "is 4κ²δᵢδⱼ, including i=j by time ordering. Each derivative is "
                        + "traceless because the total evolution preserves trace. Therefore "
                        + "|∂ᵢ∂ⱼ F| ≤ 2κ²δᵢδⱼ by the effect bound on a traceless Hermitian matrix.")),
                    Paragraph(Text(
                        "Interpolate linearly between the two Gaussian sample covariance "
                        + "matrices. Price's identity differentiates the mean of F as "
                        + "one half of Σᵢⱼ ΔC(tᵢ−tⱼ) times the corresponding expected mixed "
                        + "derivatives. To see it, for a positive definite covariance the "
                        + "Gaussian characteristic function shows that its density derivative "
                        + "is one half the same covariance increment contracted with its "
                        + "spatial Hessian. Integration by parts twice gives the identity. "
                        + "Adding the same ηI to both covariances and taking η to zero "
                        + "extends the bound to singular cases. Integrate the bound in "
                        + "the interpolation parameter, then refine the partition. The "
                        + "approximating outcome probabilities converge by the single-insertion "
                        + "Duhamel bound and expected L¹ convergence of the sampled fields, "
                        + "which follows from continuity of C at zero. The covariance sums "
                        + "converge by continuity. The bound holds for every later event "
                        + "including a measurement of retained quantum memory, so it extends "
                        + "by a fresh-run hybrid.")),
                    Paragraph(Text(
                        "For the compactly supported pair sharing moments through order "
                        + "2k, Taylor's theorem for the cosine gives "
                        + "|ΔC(t)| ≤ ‖f−g‖₁(W|t|)^(2k+2)/(2k+2)!. "
                        + "Integrating this estimate over the two run times gives "
                        + "2mκ²T² ‖f−g‖₁(WT)^(2k+2)/(2k+4)!. "
                        + "Thus moment calibration suppresses every finite adaptive "
                        + "tester at short times while the all-duration decision still differs.")))),
                new DocumentBlock.Section(H("Model assumptions"), Blocks(
                    Paragraph(Text(
                        "The observer record is the experiment transcript and the hidden "
                        + "variable is the field law beyond the observed lag window. "
                        + "The Hamiltonian, clock interval, stationarity and Gaussian law "
                        + "are inputs to the process. The boundedness test concerns future "
                        + "sampling overhead. Relating that overhead to work or heat requires "
                        + "a physical apparatus and an energy or reset model.")))))),
            Paragraph(Text(
                "In this model the Ramsey coherence is the off-diagonal multiplier "
                + "of the one-time phase-damping channel above. Recovering the temporal "
                + "covariance uses the physical coupling and a continuum of storage durations.")))));

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);

    private static Formula RecordQuantifiers() => Seq(
        Forall, Sp, F.Id("r"), Colon, Call("Fin", D(2)), To,
        Call("Fin", D(2)), To, Mathbb, Grp(F.Id("C")), Comma, Esc,
        Forall, Sp, Rho, Sp, InMacro, Sp, Call("Matrix", Call("Fin", D(2)),
            Call("Fin", D(2)), Seq(Mathbb, Grp(F.Id("C")))), Comma, Esc);

    private static Formula EntryQuantifiers() => Seq(
        Forall, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro, Sp,
        Call("Fin", D(2)), Comma, Esc);

    private static Formula Overlap() =>
        Call("recordOverlap", F.Id("r"), F.Id("i"), F.Id("j"));

    private static Formula TraceFormula() => Disp(Seq(
        RecordQuantifiers(),
        Forall, Sp, F.Id("c"), Sp, InMacro, Sp,
        OpenBracket, D(0), Comma, D(1), CloseBracket, Comma, Esc,
        Parenthesized(Seq(EntryQuantifiers(), Overlap(), Sp, Eq, Sp,
            Call("if", Equal(F.Id("i"), F.Id("j")), D(1), F.Id("c")))),
        Sp, Rightarrow, Sp,
        Equal(Call("traceEnvironment", Call("controlledRecordJointState", F.Id("r"), Rho)),
            Call("phaseDamping", F.Id("c"), Rho))));

    private static Formula FixedFormula() => Disp(Seq(
        RecordQuantifiers(),
        Equal(Call("recordChannel", F.Id("r"), Rho), Rho),
        Sp, Iff, Sp,
        Parenthesized(Seq(EntryQuantifiers(), NotEqual(Overlap(), D(1)),
            Sp, Rightarrow, Sp,
            Equal(Seq(Rho, Underscore, Grp(F.Id("i"), F.Id("j"))), D(0))))));
}
