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
                + "covariance uses the physical coupling and a continuum of storage durations.")),
            new DocumentBlock.Section(H("Finite-horizon reconstruction of a thermal bath spectrum"), Blocks(
                Paragraph(Text(
                    "In a centered quasifree boson reservoir the coupled field B(t) "
                    + "has ordered correlation C(t)=∫exp(−iωt)J(ω)dω and scalar "
                    + "commutator [B(t),B(u)]=2i Im C(t−u)I. Assume a fresh equilibrium "
                    + "bath and calibrated qubit coupling κZ with κ≠0. For an "
                    + "interval I write B_I for the smeared field. Conditional on a "
                    + "Z eigenvalue s=±1 the propagator is exp(−iκsB_I) times a "
                    + "common scalar phase. Weyl multiplication gives this phase "
                    + "as −κ² times the time-ordered integral of Im C over I². "
                    + "Riemann sums converge in the field one-particle norm and the "
                    + "phase integral converges by continuity of C.")),
                Paragraph(Text(
                    "Free Ramsey visibility is k₀(t)=exp(−4κ²∫₀ᵗ(t−u)Re C(u)du). "
                    + "To read the imaginary correlation, hold the qubit at the "
                    + "eigenvalue s during [0,a], rotate it to the equator and "
                    + "read the complex coherence after [a,a+b]. Set "
                    + "A(a,b)=∫₀ᵃ∫₀ᵇ Im C(u+v) dv du. The two smeared fields "
                    + "have commutator −2i A(a,b)I in early-late order. "
                    + "Conjugating the late field by the early unitary shifts it "
                    + "by 2κs A(a,b). The observed coherence is therefore "
                    + "k_s(a,b)=k₀(b) exp(−4iκ²s A(a,b)). This is the rectangular "
                    + "window specialization of Wang and Clerk's quench response.")),
                Paragraph(Text(
                    "The exact phase has a continuous lift normalized to zero at "
                    + "a=0. Its mixed derivative gives Im C(a+b) up to the known "
                    + "factor −4κ²s. Equal durations a=b suffice. With "
                    + "H(t)=∫₀ᵗ(t−u)Im C(u)du, the phase gives "
                    + "A(t/2,t/2)=H(t)−2H(t/2). Iteration reconstructs H(t) because "
                    + "2^j H(t/2^j) tends to zero by H(t)=O(t²). Differentiating "
                    + "twice gives Im C. The visibility on the equal-duration "
                    + "line gives Re C on [0,T/2], so the two components are known "
                    + "on a common open interval for any horizon T>0.")),
                Paragraph(Text(
                    "At positive inverse temperature β, detailed balance reads "
                    + "J(−ω)=e^(−βω)J(ω) for ω>0. Split the correlation integral "
                    + "over positive frequencies. It defines a holomorphic function "
                    + "on −β<Im z<0, continuous on the closed strip by the finite "
                    + "spectral mass. For any two candidate temperatures use the "
                    + "common strip. If the two complex boundary correlations agree "
                    + "on a real open interval, their difference extends across the "
                    + "interval by Schwarz reflection and vanishes identically. "
                    + "Fourier injectivity gives the full coupled spectrum. A nonzero "
                    + "ordered density also determines β by the detailed-balance ratio.")),
                Paragraph(Text(
                    "At any common positive β an even nonnegative spectrum f "
                    + "is the symmetrized spectrum of the thermal model with "
                    + "J(ω)=2f(ω)/(1+exp(−βω)). The bare positive-frequency "
                    + "coupling weight is 2f(ω)tanh(βω/2). The two thermal "
                    + "occupation weights then give J(ω) and J(−ω). Applying this "
                    + "to the equal-covariance pair above gives identical Ramsey "
                    + "data up to T and opposite finite inverse-square tests at the "
                    + "same bath temperature. The controlled response experiment "
                    + "distinguishes the two coupled spectra. The observable change "
                    + "comes from the early qubit-induced bath displacement.")))),
            new DocumentBlock.Section(H("Exact ambiguity on a finite thermal observation grid"), Blocks(
                Paragraph(Text(
                    "Fix finitely many intervention times with free dephasing "
                    + "between them and an initially independent bath. Let Fⱼ(ω)=∫ exp(−iωt)dt over interval j. "
                    + "The entire boundary process depends only on the matrix "
                    + "Mᵢⱼ=∫ J Fᵢ conj(Fⱼ). To see this, expand a tester into "
                    + "forward and backward Z paths. In each interval the same "
                    + "scalar time-ordering phase cancels between paths. Weyl "
                    + "multiplication gives the remaining phases from Im M, "
                    + "and the quasifree expectation gives the real damping "
                    + "from Re M. The claim includes finite adaptive trees "
                    + "using the union of their possible event times.")),
                Paragraph(Text(
                    "For the one-sided symmetrized density s=2f at ω>0, "
                    + "the real and imaginary entries of M are moments of s "
                    + "against Re(Fᵢ conj(Fⱼ)) and "
                    + "tanh(βω/2) Im(Fᵢ conj(Fⱼ)), respectively. "
                    + "Put any prescribed finite list of even spectral powers "
                    + "alongside the real kernels. Choose bases A and B of the "
                    + "real kernel span and the unweighted imaginary kernel span. "
                    + "At every β>0 the joint basis kβ=(A,tanh(βω/2)B) is "
                    + "independent on every positive-frequency interval.")),
                Paragraph(Text(
                    "Indeed all the kernels are real analytic. If a relation "
                    + "held on an interval, multiply its extension by ω². "
                    + "It then reads a(ω)+tanh(βω/2)b(ω)=0, where a is a "
                    + "polynomial plus a finite cosine sum and b is a finite "
                    + "sine sum in endpoint differences. Consequently a+b "
                    + "tends to zero at infinity. The nonconstant polynomial "
                    + "terms vanish because the trigonometric terms are bounded. "
                    + "A finite trigonometric polynomial tending to zero has "
                    + "all coefficients zero, as follows by taking its mean "
                    + "square over growing intervals. Thus a+b=0, and the "
                    + "strict inequality tanh(βω/2)<1 gives b=0 and a=0.")),
                Paragraph(Text(
                    "Choose a smooth gapped reference density ψ on the positive "
                    + "axis at β₀, supported inside a fixed compact frequency band. "
                    + "Let d=∫ψ kβ₀ and let u be a smooth low-frequency density "
                    + "whose even extension is positive at zero. The matrix "
                    + "Gβ=∫ψ kβ kβᵀ is positive definite by independence on an "
                    + "interval where ψ>0. Solve "
                    + "Gβ c=d−∫ψ kβ−ε∫u kβ. For all β close to β₀ and "
                    + "sufficiently small ε≥0, continuity gives "
                    + "sup on the support of ψ of |c·kβ|<1/2. Therefore "
                    + "ψ(1+c·kβ)+εu is nonnegative and matches every target "
                    + "moment, including the full grid process. At ε=0 it "
                    + "has a gap, while ε>0 makes it positive at zero. "
                    + "Even extension and the thermal spectral lift give a "
                    + "continuum of nearby temperatures with both overhead labels "
                    + "at each temperature. The bare oscillator coupling density "
                    + "varies across these realizations. With fixed nonzero bare "
                    + "density, the thermal coth factor makes an interval's "
                    + "integrated variance strictly decreasing in β because the "
                    + "filter is positive except at isolated frequencies. "
                    + "With a compact cutoff the ordered correlation is entire, "
                    + "so exact complex correlation values on a lag set with a "
                    + "finite accumulation point suffice for uniqueness.")))),
            new DocumentBlock.Section(H("Exact finite records for fixed dephasing intervals"), Blocks(
                Paragraph(Text(
                    "For n fixed consecutive intervals with unit phase multipliers "
                    + "z₁,…,zₙ, put v(z)=⊗ⱼ(1,zⱼ)/√2 and G=E[v(z)v(z)†]. "
                    + "Every sequence of boundary instruments sees only G because "
                    + "its outcome state is linear in the tensor of interval Choi "
                    + "operators. Conversely, send and retain one half of a fresh "
                    + "maximally entangled pair for each interval using boundary "
                    + "swaps. The joint output reconstructs G on the diagonal "
                    + "Choi subspace. A finite classical record of deterministic "
                    + "paths is a positive decomposition of G into such v(z) "
                    + "projectors. It needs at least rank(G) paths. The 3ⁿ real "
                    + "coordinate products of 1, cos and sin give the general "
                    + "Carathéodory upper bound 3ⁿ.")),
                Paragraph(Text(
                    "In two intervals the rank lower bound is attained for every "
                    + "joint phase law. Rotate the equatorial rays by fixed local "
                    + "unitaries into real qubit rays and factor the resulting "
                    + "real matrix as HHᵀ with H of full column rank. The symmetric "
                    + "matrix Hᵀ(Y⊗Y)H has trace zero because real product "
                    + "projectors have zero Y⊗Y expectation. It has an orthonormal "
                    + "basis with all quadratic values zero. Choose one zero "
                    + "quadratic unit vector between eigenvectors of opposite "
                    + "signs and induct on the traceless orthogonal compression. "
                    + "Each resulting nonzero H column has determinant zero as a "
                    + "two-by-two amplitude matrix, hence is a real product. Their "
                    + "squared norms are the record probabilities. This uses the "
                    + "zero-concurrence construction of Caves, Fuchs and Rungta.")),
                Paragraph(Text(
                    "A centered Gaussian with positive definite integrated "
                    + "phase covariance Σ has strictly positive wrapped density "
                    + "on the torus. Independence of the 2ⁿ Fourier monomials "
                    + "then gives rank(G)=2ⁿ. For three intervals eight paths "
                    + "suffice on an open neighborhood of every diagonal Σ>0. "
                    + "Write aⱼ=exp(−Σⱼⱼ/2), αⱼ=arccos(aⱼ), and "
                    + "p±=(1±a₁)/2. Use the four phase representatives "
                    + "A₊=(0,0,α₃), A₋=(0,π,α₃), B₊=(π,α₂,0), "
                    + "B₋=(π,α₂,π), each paired with its negative. "
                    + "The total pair weights are u±=p₊(1±a₂)/2 and "
                    + "v±=p₋(1±a₃)/2. The A branch fixes the moment of "
                    + "coordinate two by two weights and of coordinate three "
                    + "by reflection. The B branch reverses those roles. "
                    + "The independent phase moments follow by averaging the branches.")),
                Paragraph(Text(
                    "Write Cⱼ=cos θⱼ, Sⱼ=sin θⱼ, P±=(1±C₁)/2. "
                    + "Use the even moment blocks (P₊,P₊C₂), "
                    + "(P₊C₃,P₊C₂C₃), (P₋,P₋C₃), (P₋C₂,P₋C₂C₃), "
                    + "(S₁S₃,S₁S₃C₂), (S₁S₂,S₁S₂C₃), P₊S₂S₃ and P₋S₂S₃. "
                    + "Vary in order the two A weights, two A third angles, "
                    + "two B weights, two B second angles, two A first angles, "
                    + "two B first angles, the A₊ second angle and the B₊ "
                    + "third angle. The derivative is lower triangular in these "
                    + "blocks. With M=[[1,1],[1,−1]], D_A=diag(u₊,u₋), "
                    + "D_B=diag(v₊,v₋) and sⱼ=sin αⱼ, its blocks are M, "
                    + "−s₃ M D_A, M, −s₂ M D_B, s₃ M D_A, −s₂ M D_B, "
                    + "s₃u₊ and s₂v₊. Each is invertible. The inverse function "
                    + "theorem preserves positive weights nearby. Reflection "
                    + "matches the odd moments and the selected rows include mass.")),
                Paragraph(Text(
                    "At the Haar moment vector use aⱼ=0. Then the derivative "
                    + "is block diagonal with inverse infinity norm four. "
                    + "In a coordinate ball of radius at most 1/4, weights "
                    + "are nonnegative and have total at most two. Each row "
                    + "function has angle derivatives through order two bounded "
                    + "by one. Summing at most nine angle-angle terms per node "
                    + "and twice three mixed terms per node bounds the second "
                    + "derivative in the infinity norm by 42. With radius "
                    + "1/336, the map that applies the inverse central "
                    + "derivative to the moment residual and subtracts it is "
                    + "a contraction with constant at most one half. Target rows "
                    + "within 1/2688 of the Haar rows give a self-map. The sum "
                    + "of absolute Fourier coefficients in each row is at most "
                    + "one. Thus any positive definite Σ with "
                    + "minₖ kᵀΣk ≥ 2 log(2688), over nonzero k∈{−1,0,1}³, "
                    + "has an eight-path record.")),
                Paragraph(Text(
                    "Four intervals admit full-rank classical phase laws "
                    + "whose exact records require more than sixteen paths. "
                    + "The normalized moment body has affine dimension 80 by "
                    + "the independent real trigonometric products. Sixteen "
                    + "weighted paths give a smooth parameterization with at "
                    + "most 16·5−1=79 dimensions, so their image has measure "
                    + "zero in this body. Positive definiteness holds on an "
                    + "open part of the body. The universal rank-eight question "
                    + "for three correlated Gaussian increments remains open. "
                    + "These support counts concern a fixed observation schedule "
                    + "and do not assign an energetic cost to the record.")))),
            new DocumentBlock.Section(H("Eight phase paths near a low-dispersion Gaussian plane"), Blocks(
                Paragraph(Text(
                    "Take independent standard real Gaussians x,y,N. "
                    + "Let X₁,X₂ be linearly independent forms of x,y "
                    + "and take X₃=αX₁+βX₂+δN with αβ≠0 and δ≥0. "
                    + "For each fixed planar model and slopes, the phase "
                    + "vector tX has a positive eight-path record for "
                    + "all sufficiently small t>0 and δ≥0, independently. "
                    + "Eight is minimal if δ>0 or at least one slope "
                    + "has modulus different from one. In the remaining "
                    + "planar case the observed rank is seven.")),
                Paragraph(Text(
                    "Write q=X₁X₂(αX₁+βX₂). Rotate the two standard "
                    + "Gaussian coordinates so the coefficient A of x³ "
                    + "in q is nonzero and small. Use four off-axis "
                    + "nodes (±1,±√3), each of weight 1/12. Use four "
                    + "axis nodes at abscissae ±√s, ±√v of total "
                    + "weight 2/3. The conditional squared abscissa "
                    + "has mean 1 and second moment 4 when "
                    + "v=1+3/(1−s) and its lower weight is "
                    + "(v−1)/(v−s). The signs and moments give exactness "
                    + "through planar degree five. If q has coefficients "
                    + "A,B,C,D in descending x-degree, the Gaussian "
                    + "excess of q² at s=0 is 4A²+2(B²+2AC)+6D². "
                    + "The three distinct root directions of q allow a "
                    + "rotation near a simple root with this excess "
                    + "positive and A≠0. The conditional cubic moment "
                    + "of the squared abscissa is "
                    + "10−3(1−s)+9/(1−s). It tends to infinity "
                    + "as s approaches one. Only the A² term varies, "
                    + "so an interior s matches q² as well.")),
                Paragraph(Text(
                    "Write Aᵢ=(2/t)sin(tXᵢ/2), Bᵢ=cos(tXᵢ/2) "
                    + "and h_e=∏ᵢ Aᵢ^eᵢ Bᵢ^(1−eᵢ). Lift a monomial "
                    + "X^p to ∏ᵢ Aᵢ^pᵢ Bᵢ^(2−pᵢ) for each pᵢ≤2. "
                    + "These products have frequencies in the measured "
                    + "cube. Reflection pairs handle the odd functions. "
                    + "Choose ten even lifted rows for the constant, "
                    + "three binary quadratics, five binary quartics and "
                    + "q² on the plane. For the quartics use powers "
                    + "(2,2,0),(2,1,1),(1,2,1),(2,0,2),(0,2,2), "
                    + "whose restrictions span because αβ≠0.")),
                Paragraph(Text(
                    "A linear relation among their derivatives with "
                    + "respect to pair weights and positions would give "
                    + "a polynomial in the ten-row span whose value and "
                    + "gradient vanish at all four representatives. "
                    + "On the axis it is cubic in x² with two nonzero "
                    + "double roots. This kills the q² coefficient since "
                    + "A≠0. The axis y derivatives kill xy and x³y. "
                    + "The polynomial left is y² times a combination "
                    + "of 1,x²,xy,y². At (1,±√3), the x derivatives "
                    + "kill the x² and xy coefficients, the y "
                    + "derivatives kill the y² term, and the values "
                    + "kill the constant. The ten-row derivative "
                    + "therefore has full rank.")),
                Paragraph(Text(
                    "Let L=X₃−αX₁−βX₂ and G=h_(0,0,1)−αh_(1,0,0) "
                    + "−βh_(0,1,0). The function R_t=(G−L)/t² "
                    + "extends smoothly to zero by the even Taylor "
                    + "remainder. On the plane its limit is "
                    + "R=(X₃³−αX₁³−βX₂³)/12. Set κ=√(δ²+t⁴), "
                    + "η=δ/κ and ζ=t²/κ. Give each representative "
                    + "a normal variable s with L=κs. Append four "
                    + "even rows formed by multiplying G/κ by h_(1,0,0), "
                    + "h_(0,1,0), and h_(1,1,1), and by squaring G/κ. "
                    + "All four are measured because the half-integer "
                    + "frequencies add within the integer cube. "
                    + "The chart expression is s+ζR_t and the "
                    + "Gaussian expression is ηN+ζR_t. Both extend to "
                    + "t=κ=0 using parameters η,ζ independently. "
                    + "The sine integral and even Taylor remainder "
                    + "give polynomial bounds for the needed derivatives "
                    + "under Gaussian expectation.")),
                Paragraph(Text(
                    "At zero, weighted node evaluation embeds "
                    + "W=span(X₁,X₂,q) isometrically in real dimension "
                    + "four. Choose a normal value vector with the "
                    + "same three inner products as ηN+ζR and its same "
                    + "norm. Its projection onto the evaluated W is "
                    + "the evaluation of ζ times the Gaussian projection "
                    + "of R. In the orthogonal direction take length "
                    + "√(η²+ζ²‖R−P_W R‖²). The norm row is independent "
                    + "of the other normal rows when this length is "
                    + "positive. In X₁,X₂ coordinates q has no pure "
                    + "cubic powers, while R has one whenever either "
                    + "slope has modulus different from one. Compactness "
                    + "of η²+ζ²=1 in the first quadrant gives uniform "
                    + "strict positivity. The ten tangential rows have "
                    + "zero normal derivative at κ=0. The implicit "
                    + "function theorem and compactness now give "
                    + "positive four-pair solutions for small t and δ. "
                    + "At the solution the fourteen independent rows "
                    + "span the whole even observation space.")),
                Paragraph(Text(
                    "If both slope moduli equal one and δ>0, replace "
                    + "G/κ by (2/(tδ))sin(tL/2) and use L=δs. "
                    + "The normal feature has the same allowed "
                    + "frequencies and limits to s at nodes and N for "
                    + "the Gaussian. The normal derivative remains "
                    + "invertible. At δ=0 the exact phase relation leaves "
                    + "nineteen measured characters, ten even. The ten "
                    + "tangential rows and reflection suffice there. "
                    + "For each covariance the Choi Gram rank equals the "
                    + "number of distinct linear frequencies indexed by "
                    + "{0,1}³ on its support. Restriction to a generic "
                    + "line and Vandermonde independence prove this. "
                    + "Only the rank-two equal-modulus relations identify "
                    + "a pair of these frequencies. This sampling result "
                    + "concerns a fixed schedule and needs no memory "
                    + "Hamiltonian or energy convention.")))),
            new DocumentBlock.Section(H("Seven optimal paths for equal-variance zero-sum phases"), Blocks(
                Paragraph(Text(
                    "Take centered Gaussian phases with covariance v>0 "
                    + "times the matrix with diagonal 1 and off-diagonal "
                    + "−1/2. Their sum is zero. The measured cube frequencies "
                    + "on the support are identified modulo (1,1,1). "
                    + "Besides zero there are three orbits of size six "
                    + "under cyclic permutations and simultaneous negation. "
                    + "Represent them by e₁, e₁−e₂ and 2e₁, with "
                    + "(1,−1,−1) a cube representative of 2e₁. "
                    + "For a=exp(−v/2) the three moments are a,a³,a⁴. "
                    + "In the Gram index box {0,1}³ only 000 and 111 "
                    + "coincide on the plane. Exponential independence "
                    + "gives rank seven and a seven-path lower bound.")),
                Paragraph(Text(
                    "Use an atom at (1,1,1) of weight 1−w and the "
                    + "six-point cyclic and conjugation orbit of a unit "
                    + "phase triple z of product one with total weight w. "
                    + "Write its trace as p+iq. The orbit moments are "
                    + "A=p/3, B=(p²+q²−3)/6, C=(p²−q²−2p)/3. "
                    + "For B expand the squared trace modulus. For C "
                    + "the sum of the squared roots is the squared trace "
                    + "minus twice its conjugate. Hence "
                    + "C=6A²−2A−2B−1. Matching the three target moments "
                    + "gives w=6/(a²+4a+7), p=((a+1)³−2)/2 and "
                    + "q²=(1−a)³(a+1)(a²+4a+7)/4. The weights are "
                    + "positive for every 0<a<1.")),
                Paragraph(Text(
                    "The monic cubic with coefficients 1, −(p+iq), "
                    + "p−iq and −1 is self-inversive. Its discriminant "
                    + "is (p²+q²)²+18(p²+q²)−8(p³−3pq²)−27, "
                    + "which factors as "
                    + "−(1−a)³(a+1)(a²+a+1)²(a²+4a+7). "
                    + "A nonunit root would give roots r u, r⁻¹ u,u⁻² "
                    + "for r>1 and |u|=1. Taking the product of "
                    + "the three squared root differences then gives "
                    + "(r−r⁻¹)²(u³+u⁻³−r−r⁻¹)²>0. "
                    + "The negative discriminant therefore places all "
                    + "three distinct roots on the unit circle. "
                    + "Their product is one by the constant coefficient. "
                    + "Their orbit and the central atom reproduce all "
                    + "nineteen measured characters. The rank lower "
                    + "bound makes the seven paths optimal for every "
                    + "positive variance on this covariance ray.")))),
            new DocumentBlock.Section(H("Seven paths at unequal covariance and near Haar moments"), Blocks(
                Paragraph(Text(
                    "For zero-sum phases put cᵢ=cos θᵢ. The even "
                    + "observation space is exactly the ten quadratic "
                    + "monomials in c. In fact cos(θᵢ−θⱼ)=2cᵢcⱼ−cₖ "
                    + "and cos(2θᵢ)=2cᵢ²−1. The image lies on "
                    + "F(c)=Σcᵢ²−2c₁c₂c₃−1=0. At the equal-variance "
                    + "rule the three conjugate pairs give three cyclic "
                    + "rotations of one cosine vector u=(x,y,z). Its "
                    + "coordinates are distinct. Equal cosines would "
                    + "give repeated roots or a conjugate pair, and a "
                    + "conjugate pair forces a real trace. The unit "
                    + "triple has no root 1 by the same trace test. "
                    + "A root −1 would force trace real part −1, "
                    + "whereas the formula gives p>−1. Thus the sine "
                    + "factors are nonzero and varying the two angles "
                    + "spans the tangent plane ker dF at each point. "
                    + "The gradient is nonzero since cᵢ=cⱼcₖ for all i "
                    + "with |cᵢ|<1 would force c=0.")),
                Paragraph(Text(
                    "The three distinct cyclic rotations form a triangle "
                    + "in the plane of coordinate sum p. The center "
                    + "c₀=(1,1,1) is outside it. Use tetrahedron "
                    + "barycentric coordinates ℓ₀,ℓ₁,ℓ₂,ℓ₃. A relation "
                    + "among derivative rows of the ten-moment map would "
                    + "give a quadratic P whose four values and three "
                    + "tangential derivatives vanish, by varying the "
                    + "four weights and the two angles in each pair. "
                    + "Write P=Σᵢ<ⱼ dᵢⱼℓᵢℓⱼ with dᵢⱼ=dⱼᵢ. For "
                    + "i=1,2,3 one has dᵢⱼ=λᵢ dF(cᵢ)(cⱼ−cᵢ), by "
                    + "applying both derivatives to the edge vector. "
                    + "For the three cyclic edges, symmetry gives "
                    + "Aλᵢ=Bλᵢ₊₁. Here A=dF(u)(v−u) and "
                    + "B=dF(u)(w−u) for the forward and backward "
                    + "rotations v,w. The determinant is, up to sign, "
                    + "A³−B³. Expanding A−B gives the nonzero "
                    + "alternating product ±2(x−y)(y−z)(z−x). "
                    + "Thus the coefficients with any off-center endpoint "
                    + "vanish, so P=0.")),
                Paragraph(Text(
                    "The derivative is invertible at every positive "
                    + "equal variance. The inverse function theorem "
                    + "therefore gives a local analytic seven-path rule "
                    + "for nearby inversion-symmetric even moments. "
                    + "The weights stay positive and the odd moments "
                    + "vanish by conjugation. In particular each point "
                    + "of the equal-variance Gaussian ray has an open "
                    + "neighborhood among the covariances supported on "
                    + "the zero-sum plane. Rank seven gives optimality "
                    + "throughout those neighborhoods.")),
                Paragraph(Text(
                    "An explicit neighborhood of the Haar moments "
                    + "also admits optimal seven-path records. Write "
                    + "d=(k₁−k₃,k₂−k₃) for a measured frequency, "
                    + "using θ₃=−θ₁−θ₂. Use the seven grid points "
                    + "(θ₁,θ₂)=(2πj/7,4πj/7), j=0,±1,±2,±3, "
                    + "each with weight 1/7. All nonzero frequencies "
                    + "have nonzero residue d₁+2d₂ modulo seven. "
                    + "Up to negation the frequencies of residues "
                    + "1, 2 and 3 are respectively "
                    + "{(−2,−2),(−1,1),(1,0)}, "
                    + "{(−1,−2),(0,1),(2,0)} and "
                    + "{(−2,−1),(0,−2),(1,1)}. Their moments vanish "
                    + "at the grid.")),
                Paragraph(Text(
                    "To invert the Jacobian at the grid for an output "
                    + "increment of infinity norm at most one, subtract "
                    + "the first row of each residue from the other "
                    + "two. Weight derivatives cancel. The angular "
                    + "equations factor through two copies of the sine "
                    + "matrix Sᵣⱼ=sin(2πrj/7) with r,j=1,2,3. "
                    + "In residue r the difference equations multiply "
                    + "the two sine-transformed angle increments by "
                    + "−(2/7)Dᵣ, where Dᵣ is the two-row frequency "
                    + "difference matrix. The three inverses of Dᵣ "
                    + "have infinity norm at most 5/7. Thus the two "
                    + "increments after the sine transform are bounded "
                    + "by five. Since SSᵀ=(7/4)I and |Sᵣⱼ|≤1, "
                    + "the angle increments are bounded by 60/7. "
                    + "Removing the angle term from the first row in "
                    + "each residue leaves weight outputs of modulus "
                    + "at most 1+(2/7)·4·5=47/7. Invert the even "
                    + "discrete Fourier transform including the mass row. "
                    + "For a pair weight the modulus is bounded by "
                    + "(2/7)(1+6·47/7)<13. The center has half this "
                    + "bound, giving inverse Jacobian norm at most 13.")),
                Paragraph(Text(
                    "Use a radius 1/1600 in the ten variables "
                    + "consisting of the center weight, three pair "
                    + "weights and six angles. The weights stay "
                    + "positive with total less than two. Each "
                    + "nonconstant row is a sum of a center weight "
                    + "and three terms pⱼcos(d·θⱼ) with ‖d‖₁≤4. "
                    + "The sum of absolute Hessian entries is at most "
                    + "2·3·4+2·4²=56. The map that subtracts the "
                    + "inverse central Jacobian times the moment "
                    + "residual contracts with constant less than "
                    + "one half. For nonconstant moments bounded by "
                    + "1/41600 in modulus, its central displacement "
                    + "is at most half the radius. It yields a positive "
                    + "exact rule. The seven distinct Gram features "
                    + "have diagonal one and each off-diagonal entry "
                    + "of modulus at most 1/41600, so the observed "
                    + "rank is seven. For centered Gaussian phases "
                    + "the explicit condition is Var(k·Θ)≥2 log(41600) "
                    + "for each nonzero restricted measured frequency.")))),
            new DocumentBlock.Section(H("Seven paths at low dispersion for every zero-sum shape"), Blocks(
                Paragraph(Text(
                    "Let Xᵢ=ℓᵢ(x,y) be rank-two zero-sum phases built "
                    + "from independent standard normal x,y. For every "
                    + "fixed shape the exact minimum for tX is seven "
                    + "at all sufficiently small positive t. The "
                    + "rule uses three conjugate pairs with phases "
                    + "of order t and a single fixed phase of mass "
                    + "of order t⁴. Choose an index k with both "
                    + "incident covariances nonzero. Two zero pair "
                    + "covariances would make their common variance "
                    + "zero by the zero-sum relation. Rotate Gaussian "
                    + "coordinates so that ℓₖ is a multiple of y. "
                    + "Then ℓᵢ(1,0)=s=−ℓⱼ(1,0)≠0 for the other "
                    + "two indices. Write q=ℓᵢℓⱼℓₖ=a x²y+b xy²+c y³. "
                    + "The two nonzero incident covariances ensure c≠0.")),
                Paragraph(Text(
                    "Take the spectral measure at the first basis "
                    + "vector of the real symmetric tridiagonal "
                    + "Jacobi matrix with diagonal (0,0,A) and "
                    + "off-diagonal (1,√2). Its three nodes yⱼ "
                    + "are distinct and its weights pⱼ are positive "
                    + "because any eigenvector with first coordinate "
                    + "zero vanishes. The first five moments, from "
                    + "mass through order four, are 1,0,1,0,3. "
                    + "The characteristic relation y³=3y+A(y²−1) "
                    + "gives the fifth and sixth moments 2A and "
                    + "9+2A². The pairs ±(1,yⱼ) with total masses pⱼ "
                    + "match all quadratics and quartics of the "
                    + "standard Gaussian except x⁴, whose deficit is "
                    + "two. They match q² exactly when "
                    + "c²A²+2bcA−a²−3c²=0. Indeed their q² mean "
                    + "is a²+6ac+3b²+4bcA+c²(9+2A²), and the "
                    + "Gaussian mean is 3a²+6ac+3b²+15c². Both roots "
                    + "are real and simple since c≠0.")),
                Paragraph(Text(
                    "Use the literal mass row and lift all polynomial "
                    + "rows with the half-angle products. The three "
                    + "squares ℓᵢ²,ℓⱼ²,ℓₖ² span the quadratics, and "
                    + "exponents (2,2,0),(2,1,1),(1,2,1),(2,0,2),"
                    + "(0,2,2) on (ℓᵢ,ℓⱼ,ℓₖ) span the quartics by "
                    + "ℓₖ=−ℓᵢ−ℓⱼ. The product of all three squares "
                    + "supplies q². Add a fixed torus point with phases "
                    + "(π,−π,0) in that order and mass t⁴W. "
                    + "It contributes zero to the quadratics and q², "
                    + "and 16W to the quartic ℓᵢ²ℓⱼ² with zero "
                    + "in the other four quartic basis rows. On "
                    + "quartics its contribution is evaluation at "
                    + "(1,0) times 16W/s⁴. Thus W=s⁴/8 fills the "
                    + "missing x⁴ moment at t=0. All ten target "
                    + "and rule rows extend smoothly to t=0, using "
                    + "the sine integral and Gaussian polynomial "
                    + "domination for the finite pairs.")),
                Paragraph(Text(
                    "Vary both coordinates and the mass of each "
                    + "planar pair and the scalar W. At the limiting "
                    + "solution the rows x²−1, x³y−xy and x²y²−y² "
                    + "give the three weighted Vandermonde equations "
                    + "in the x variations. They force all of them "
                    + "to vanish. The next five rows 1,xy,y²,xy³,y⁴ "
                    + "then give the five univariate moments through "
                    + "order four. Their derivative has rank five, "
                    + "since a polynomial of degree at most four "
                    + "with vanishing values and derivatives at three "
                    + "distinct nodes is zero. The remaining tangent "
                    + "is the Jacobi parameter variation, nonzero "
                    + "because the fifth moment is 2A. The q² row "
                    + "detects it by the simple-root condition. "
                    + "Finally the x⁴ row has derivative 16/s⁴ in W. "
                    + "The resulting ten by ten derivative is invertible.")),
                Paragraph(Text(
                    "The implicit function theorem preserves positive "
                    + "pair masses and W for small t>0, with local "
                    + "uniformity in the covariance shape. The ten "
                    + "lifted rows span the even measured space by "
                    + "invertibility, while conjugation makes the odd "
                    + "moments zero. Thus every measured character "
                    + "matches exactly. Seven distinct Gram features "
                    + "have full rank for a positive planar Gaussian, "
                    + "so the seven paths are minimal. The torus "
                    + "phase with weight t⁴W may stay far from the "
                    + "origin even as the Gaussian concentrates. "
                    + "The conclusion concerns a fixed schedule and "
                    + "depends only on its observed moments.")))),
            new DocumentBlock.Section(H("Seven paths at low dispersion with negative pair covariances"), Blocks(
                Paragraph(Text(
                    "Write Xᵢ=ℓᵢ(x,y) for linear forms of independent "
                    + "standard Gaussians with ΣXᵢ=0 and rank two. Assume "
                    + "every pair covariance is strictly negative. A "
                    + "center of weight 1/2 and a regular hexagon at "
                    + "radius two with weight 1/12 per node match all "
                    + "planar polynomials through degree five. The radial "
                    + "second and fourth moments are two and eight, and "
                    + "all harmonics of orders one through five vanish. "
                    + "To match the squared cubic q² with q=ℓ₁ℓ₂ℓ₃, "
                    + "rotate the hexagon.")),
                Paragraph(Text(
                    "Let h₁,h₃ be the amplitudes of harmonics one and "
                    + "three of q on the unit circle. Write each linear "
                    + "form there as Re(ξᵢ exp(iθ)). Expanding the triple "
                    + "product gives h₃=|ξ₁ξ₂ξ₃|/4 and "
                    + "h₁/h₃=|Σ conjugate(ξᵢ)/ξᵢ|. If cᵢⱼ are the "
                    + "cosines between the coefficient vectors, the "
                    + "squared ratio is 4Σᵢ<ⱼ cᵢⱼ²−3 by the double-angle "
                    + "identity. The zero determinant of the planar "
                    + "three-vector Gram matrix makes this "
                    + "1+8 c₁₂c₁₃c₂₃. Thus h₁<h₃. For "
                    + "m=(h₁²+h₃²)/2, the Gaussian mean of q² is 48m. "
                    + "The hexagon mean is "
                    + "32[m+(h₃²/2)cos(6θ+φ)], where φ is the phase "
                    + "of the sixth harmonic of q². Set the cosine "
                    + "to m/h₃², which is in [1/2,1). Its angular "
                    + "derivative is nonzero.")),
                Paragraph(Text(
                    "Vary one center weight and the three weights, "
                    + "three radii and three angles of the opposite "
                    + "pairs. For the ten rows consisting of mass, "
                    + "all quadratics, all quartics and q², write the "
                    + "first nine in angular modes. With pair mass "
                    + "w=1/6 and radius two, let uⱼ,vⱼ,hⱼ be the "
                    + "weight, fractional radius and angular variations. "
                    + "An order-n, mode-k moment has derivative "
                    + "Σ exp(ikθⱼ)(uⱼ+nw vⱼ+ikw hⱼ) after dividing by "
                    + "the radius to power n. The two zero-mode rows "
                    + "at orders two and four force Σu=Σv=0. The "
                    + "difference of the two mode-two rows also gives "
                    + "Σ exp(2iθⱼ)vⱼ=0, hence v=0. Since "
                    + "exp(4iθⱼ)=exp(6iθ)conjugate(exp(2iθⱼ)), the "
                    + "mode-two and mode-four rows force the mode-two "
                    + "sums of u and h both to vanish. Thus u=0 "
                    + "and all angular variations are equal. Mass "
                    + "fixes the center weight, and q² detects the "
                    + "common angle by its nonzero derivative.")),
                Paragraph(Text(
                    "For phases tX lift the ten polynomial rows by "
                    + "the previously described half-angle products. "
                    + "Use exponent patterns (2,2,0),(2,1,1),(1,2,1),"
                    + "(2,0,2),(0,2,2) for the quartic span. "
                    + "They are measured even rows. The lifted rows "
                    + "and Gaussian expectation are smooth at t=0 "
                    + "by sine-integral bounds. Invertibility gives "
                    + "a positive exact rule for small t>0, locally "
                    + "uniformly in the Gaussian shape. Full row "
                    + "rank makes the ten rows span the even "
                    + "observation space. The opposite pairs give "
                    + "odd sine moments equal to zero, and rank seven forces optimality.")))),
            new DocumentBlock.Section(H("One-bit min-entropy limit for zero-sum phase records"), Blocks(
                Paragraph(Text(
                    "Fix a rank-two zero-sum Gaussian shape ℓ on standard "
                    + "independent coordinates x,y and scale the phases by t. "
                    + "Write w(t) for the largest atom probability of an "
                    + "exact deterministic three-window record. For t→0 "
                    + "one has w(t)→1/2. The maximum atom probability of an "
                    + "exact record for N independent target blocks is w(t)^N "
                    + "even when the simulator correlates its labels.")),
                Paragraph(Text(
                    "Use features 1, sin(θ₁)/t, sin(θ₂)/t and "
                    + "2(1−cos θᵢ)/t² for i=1,2,3. Every product of "
                    + "two features is measured. Their moment Gram matrix "
                    + "M_t converges by Gaussian domination to the Gram "
                    + "matrix of 1,ℓ₁,ℓ₂,ℓ₁²,ℓ₂²,ℓ₃². This is a basis "
                    + "of all bivariate polynomials through degree two "
                    + "since any two forms are independent and their "
                    + "sum with the third is zero. For evaluation vector "
                    + "f_t at any phase, a positive atom satisfies "
                    + "w f_t f_tᵀ≤M_t, hence w≤1/(f_tᵀM_t⁻¹f_t). "
                    + "This uses the Christoffel variational principle in "),
                    Ref("D5/L/Estimation/simon2008christoffel"), Text(".")),
                Paragraph(Text(
                    "Using orthonormal Gaussian Hermite polynomials, the "
                    + "limiting evaluation denominator is "
                    + "1+x²+y²+(x²−1)²/2+x²y²+(y²−1)²/2 "
                    + "=2+(x²+y²)²/2. To pass to a bound uniform over the "
                    + "torus, any bounded sequence of denominators forces "
                    + "bounded feature evaluations because λ_max(M_t) "
                    + "stays bounded. The cosine differences force each "
                    + "principal angle to be O(t) by the sine chord bound. "
                    + "These principal angles add to zero for small t. "
                    + "Their scaled whitened coordinates have a convergent "
                    + "subsequence, and the limiting denominator is at "
                    + "least two. Evaluation at the origin tends to two, "
                    + "so the minimum denominator tends to two.")),
                Paragraph(Text(
                    "For attainment in the limit, take the center of mass "
                    + "1/2 and radius-two hexagon of mass 1/12 per point "
                    + "from the lower-moment construction above. For "
                    + "q=ℓ₁ℓ₂ℓ₃ let m>0 be the circle mean of q². The "
                    + "hexagon's angular average is 32m, whereas the "
                    + "Gaussian expectation is 48m. Select an orientation "
                    + "at or below the average. Lift the ten even rows by "
                    + "the existing half-angle products and use literal "
                    + "mass. Add the conjugate pair with all three phases "
                    + "equal to ±2π/3 modulo 2π, of total mass t⁶W. "
                    + "The contribution to every lower-degree row vanishes "
                    + "smoothly at t=0. In the squared cubic row the "
                    + "contribution is exactly 27W. Set W at t=0 to the "
                    + "positive squared-cubic deficit divided by 27.")),
                Paragraph(Text(
                    "With the first pair angle fixed, vary the center "
                    + "mass, three pair masses, three radii and two angles. "
                    + "The hexagon derivative for the nine lower rows is "
                    + "invertible because the kernel before fixing that "
                    + "angle consists exactly of common rotation. The "
                    + "additional W column has entry 27 in the squared "
                    + "cubic row and zero in the other rows at t=0. "
                    + "The implicit function theorem gives a positive "
                    + "nine-path rule for all small t>0. It matches the "
                    + "measured span by the same even-row independence "
                    + "and reflection argument. Its center mass tends "
                    + "to 1/2, attaining the limiting upper bound.")),
                Paragraph(Text(
                    "For tensorization let A(z) be the real measured "
                    + "moment vector of the phase atom z, including its "
                    + "constant-one coordinate. Its positive cone is "
                    + "closed since the mass-one slice is compact. Write "
                    + "m_t for the target and w_z for the largest α such "
                    + "that m_t−αA(z) belongs to the cone. For any β>w_z, "
                    + "strict cone separation supplies a linear functional "
                    + "L nonnegative on the cone with L(A(z))=1 and "
                    + "L(m_t)<β after normalization. Products of these "
                    + "nonnegative single-block tests are measured by "
                    + "the joint process and equal one at the selected "
                    + "word of atoms. Thus any word weight is bounded "
                    + "by the product of its single-atom bounds, after "
                    + "sending each β down to w_z. The maximum w(t) is "
                    + "attained by compactness. Its independent copies "
                    + "attain w(t)^N.")),
                Paragraph(Text(
                    "Consequently the optimal min-entropy per block "
                    + "converges to one bit uniformly in N, while the "
                    + "Choi state converges to a pure state and its "
                    + "von Neumann entropy tends to zero. Shannon "
                    + "entropy is bounded below by min-entropy for "
                    + "every classical law. For resetting a degenerate "
                    + "classical memory with no side information at "
                    + "bath temperature T, Landauer accounting yields "
                    + "a limiting work lower bound of k_B T log 2 per "
                    + "exactly simulated block.")))),
            new DocumentBlock.Section(H("Entropy rate of exact deterministic phase records"), Blocks(
                Paragraph(Text(
                    "Let ρ be one normalized retained Choi state of the "
                    + "fixed-interval classical phase process. In N repetitions "
                    + "of the independent target, an exact deterministic "
                    + "record decomposes ρ^⊗N into projectors of product "
                    + "trajectory vectors ψ=⊗ⱼψⱼ. The ψⱼ are admissible "
                    + "pure block vectors, with one phase for each interval. "
                    + "The record probabilities may correlate all blocks. Independent "
                    + "concatenation gives subadditivity of the minimal entropy "
                    + "and hence a well-defined asymptotic rate. "
                    + "For any positive weight p, positivity gives "
                    + "p|ψ⟩⟨ψ| ≤ ρ^⊗N. Conjugation by the inverse square root "
                    + "on the support shows "
                    + "−log p ≥ Σⱼ log ⟨ψⱼ|ρ⁻¹|ψⱼ⟩. Each block marginal "
                    + "is an admissible pure decomposition of ρ.")),
                Paragraph(Text(
                    "Write Δ(v)=log ⟨v|ρ⁻¹|v⟩+⟨v|log ρ|v⟩, with "
                    + "both operators evaluated on the support. The record "
                    + "entropy in nats is at least N[S(ρ)+g(ρ)], where "
                    + "g is the minimum average of Δ over admissible pure "
                    + "one-block decompositions of ρ. The graph of a projector "
                    + "together with its value of Δ is compact on the "
                    + "admissible support rays. Its finite-dimensional convex "
                    + "hull is compact, so the minimum is attained. "
                    + "Concavity of the logarithm gives Δ≥0, with equality "
                    + "when the vector lies in a single positive eigenspace.")),
                Paragraph(Text(
                    "For two intervals, rotate the local equatorial rays to "
                    + "real qubit rays as above and set Q=Y⊗Y. The contribution "
                    + "from any positive eigenspace at g=0 must sum to its "
                    + "spectral projection times its eigenvalue. Each product "
                    + "ray has zero Q quadratic form. Thus the compression "
                    + "of Q to each positive eigenspace is traceless. "
                    + "Conversely, the zero-diagonal construction for a real "
                    + "symmetric traceless matrix furnishes a product "
                    + "orthonormal basis inside each eigenspace. The spectral "
                    + "weights then attain N S(ρ) for every N. If any "
                    + "compression has nonzero trace, the positive gap g "
                    + "persists per block at every N.")),
                Paragraph(Text(
                    "For a spectral random variable Λ of a pure ray v, let "
                    + "m=(E[1/Λ])⁻¹ and M be the largest eigenvalue of ρ. "
                    + "Then Δ(v) is the mean of log(Λ/m)+m/Λ−1. "
                    + "For any x,m in (0,M], log(x/m)+m/x−1 equals the "
                    + "integral of (t−m)/t² from m to x and is at least "
                    + "(x−m)²/(2M²). Hence Δ(v)≥Var_v(Λ)/(2M²). "
                    + "For sorted positive eigenvalues λᵢ and projections Pᵢ "
                    + "write αᵢ=λᵢ Tr(PᵢQ). They sum to zero. For a "
                    + "one-Lipschitz function f on the spectrum, zero Q "
                    + "expectation and Cauchy–Schwarz give "
                    + "|⟨v|Q f(ρ)|v⟩|≤√Var_v(f(Λ))≤√Var_v(Λ). "
                    + "Averaging and then maximizing over f bounds g below "
                    + "by W²/(2M²), where summation by parts gives "
                    + "W=Σₖ |Σᵢ≤ₖ αᵢ|(λₖ₊₁−λₖ). "
                    + "This vanishes exactly when each positive spectral "
                    + "compression of Q is traceless.")),
                Paragraph(Text(
                    "In dimension four the same equality test is the "
                    + "vanishing of Tr(Qρ²) and Tr(Qρ³). The moments "
                    + "of orders zero and one vanish from tracelessness "
                    + "and product admissibility. Vandermonde inversion "
                    + "on the at most four distinct eigenvalues, including "
                    + "zero if present, gives the criterion. "
                    + "Taking f(λ)=λ shows W≥|Tr(Qρ²)|. For centered "
                    + "Gaussian increments, write a=exp(−v₁/2), "
                    + "b=exp(−v₂/2), C=ab cosh c and D=ab sinh c for "
                    + "cross covariance c. The real matrix is "
                    + "(I+a Z⊗I+b I⊗Z+C Z⊗Z+D X⊗X)/4, so "
                    + "Tr(Qρ²)=−CD/2. Every c≠0 then gives per-block "
                    + "entropy excess at least C²D²/(8M²). At c=0 "
                    + "a product spectral basis attains the lower rate.")),
                Paragraph(Text(
                    "The weak-correlation order is sharp at fixed positive "
                    + "marginal variances. Write D₀ for the diagonal part of ρ "
                    + "in the local Z basis. A real product ray has local "
                    + "Bloch pairs (xᵢ,zᵢ), and the two Z outcomes are "
                    + "independent on that ray. Expanding their centered signs "
                    + "gives 16 Var(D₀)≥(a+Cz₂)²x₁²+(b+Cz₁)²x₂². "
                    + "For |c| sufficiently small, C<min(a,b). The right "
                    + "side is at least 2(a−C)(b−C)|x₁x₂|. Every ensemble "
                    + "has E[x₁x₂]=D and therefore average diagonal variance "
                    + "at least (a−C)(b−C)|D|/8. In the square-integrable "
                    + "space of centered vectors, the term D X⊗X/4 has "
                    + "norm at most |D|/4 after centering. The reverse "
                    + "triangle inequality gives a lower bound "
                    + "[max(0,√((a−C)(b−C)|D|/8)−|D|/4)]² on the average "
                    + "variance of ρ. The Jensen estimate therefore gives "
                    + "an entropy premium of order at least |c|.")),
                Paragraph(Text(
                    "An explicit four-ray construction gives the matching "
                    + "upper order. Let r_st=(1+as+bt+Cst)/4 be the diagonal "
                    + "entries for s,t=±1. Put u=√(r_++ r_--), "
                    + "v=√(r_+- r_-+), A=(u−v)/(u+v), F=|D|/(2(u+v)), "
                    + "q=(1+A/(1+F))/2. These expressions are defined near "
                    + "c=0, where the diagonals are positive. Positivity of "
                    + "the two parity blocks gives F≤1−|A|. Give each pair "
                    + "with st=+1 weight q/2 and each with st=−1 weight "
                    + "(1−q)/2. Use x_+=√(F(1−q)/q) and "
                    + "x_−=−√(Fq/(1−q)). The local Bloch pairs in atom (s,t) "
                    + "are (x_st,s√(1−x_st²)) and "
                    + "(sign(D)x_st,t√(1−x_st²)), with sign + at D=0. "
                    + "The bound on F puts both x values in [−1,1]. "
                    + "Simultaneous sign reversal cancels terms with one Z. "
                    + "The weighted moments give E x=0, E x²=F and "
                    + "E[st(1−x²)]=(2q−1)(1+F)=A. The result is "
                    + "(I+A Z⊗Z+sign(D)F X⊗X)/4.")),
                Paragraph(Text(
                    "Apply the positive diagonal filter with entries "
                    + "L_st=√(4r_st/(1+Ast)). It is a product filter "
                    + "because L_++ L_--=L_+- L_-+=2(u+v). Congruence "
                    + "reproduces the diagonal entries r_st and the "
                    + "two parity off-diagonals D/4, giving ρ. Normalize "
                    + "each filtered ray and multiply its weight by its "
                    + "squared norm. At zero covariance the weights are "
                    + "the four positive product eigenvalues. Each weight "
                    + "changes by O(|c|) since the filter is diagonal, "
                    + "F=O(|c|) and the squared local amplitudes change "
                    + "by O(|c|). Shannon entropy is smooth at these "
                    + "positive weights, and S(ρ) is smooth and even in c "
                    + "by conjugation by Z⊗I. Independent repetition "
                    + "of the four-ray construction gives an upper "
                    + "premium of order |c|. The optimal rate premium "
                    + "is therefore Θ(|c|), including across correlated "
                    + "simulator records. The two-window mutual information "
                    + "is O(c²) because the marginals stay fixed.")),
                Paragraph(Text(
                    "In rank two the exact rate can be computed. Choose "
                    + "two independent product rays spanning the support. "
                    + "If they share a local factor, the support's spectral "
                    + "basis is admissible. Otherwise use invertible local "
                    + "coordinates taking the rays to the two equal-index "
                    + "basis vectors. The two-by-two determinant vanishes "
                    + "in their span only on the two rays. The target "
                    + "fixes their weights p and 1−p. On N blocks the "
                    + "product projectors are linearly independent because "
                    + "the original two projectors are independent. Exact "
                    + "simulation fixes the whole word law to the product "
                    + "law, so after merging repeated labels the minimum "
                    + "Shannon entropy is N h(p). Nonorthogonal rays "
                    + "with both weights positive give h(p)>S(ρ). "
                    + "If the two different-factor rays are the only support "
                    + "rays, allowing each label to choose a mixed product "
                    + "of local phase states still forces pure branches. "
                    + "A mixed local factor would give two independent "
                    + "support rays that share the other factor.")),
                Paragraph(Text(
                    "For any m intervals sharing one uniform phase, the "
                    + "one-block retained state is diagonal on the symmetric "
                    + "Dicke basis with eigenvalues binomial(m,j)/2^m. "
                    + "Indeed the equal-phase trajectory amplitudes have "
                    + "these squared magnitudes and phase factors exp(ijθ). "
                    + "Every admissible product ray in the symmetric support "
                    + "has the same local phase at all intervals, as follows "
                    + "by invariance under each transposition. Its inverse "
                    + "expectation is therefore m+1. Equally spaced m+1 "
                    + "common phases match every Fourier difference of "
                    + "orders −m through m. Their independent repetition "
                    + "attains N log(m+1), which is the exact entropy lower "
                    + "bound for N blocks even with correlated simulator "
                    + "labels. The quantum output entropy per block is "
                    + "that of a fair binomial variable. It grows as "
                    + "(1/2) log m+O(1), by the central binomial mass bound "
                    + "and the Gaussian entropy upper bound after adding "
                    + "independent uniform noise of width one. Thus the "
                    + "conditional rate premium grows as (1/2) log m+O(1). "
                    + "For m≥2 this exact rate also allows mixed local phase "
                    + "states independently conditioned on the label. A "
                    + "product of local supports contained in the symmetric "
                    + "space must consist of one common ray per factor, "
                    + "since any two factors in any product vector are "
                    + "proportional. Thus local mixing gives only pure "
                    + "branches in this case.")),
                Paragraph(Text(
                    "With the complete retained Choi output Q as side "
                    + "information, the record and Q are in a classical–quantum "
                    + "state with pure branches. The conditional entropy is "
                    + "H(record|Q)=H(p)−N S(ρ)≥N g(ρ). For an isothermal "
                    + "average-work reset of a degenerate classical memory, "
                    + "preserve the marginal and Hamiltonian of Q and take "
                    + "the interaction energy to vanish at the two endpoints. "
                    + "The free-energy increase then gives a work lower bound "
                    + "k_B T times this conditional entropy. With independent "
                    + "erasure the corresponding bound uses H(p). The AURIC "
                    + "measured class law supplies an instance of a specified "
                    + "physical record and its Shannon weights. Here the "
                    + "optimization ranges over exact deterministic simulators "
                    + "of the fixed process.")))),
            new DocumentBlock.Section(H("Approximate phase records under adaptive observation"), Blocks(
                Paragraph(Text(
                    "Fix m windows per block and K distinct equally spaced "
                    + "phases with 2 ≤ K ≤ m+1. In each of N independent "
                    + "target blocks a common phase is sampled from the grid "
                    + "with law q. The simulated deterministic record may "
                    + "use arbitrary phases in individual windows and "
                    + "correlate all its labels across blocks. Error ε is "
                    + "the supremum of half the trace norm of the output "
                    + "difference over testers with coherent retained memory. "
                    + "Write Q for "
                    + "the sorted word probabilities of q^⊗N. The minimum "
                    + "Shannon entropy at error at most ε is H(Q↑), where "
                    + "Q↑ moves min(ε, 1−Q₁) mass from the smallest entries "
                    + "to the largest, exhausting entries in order.")),
                Paragraph(Text(
                    "For a lower bound prepare an equal coherent "
                    + "superposition of K computational strings with "
                    + "Hamming weights 0 through K−1 in each block. Pass "
                    + "each slot qubit through its window using swaps and "
                    + "retain the output. A common grid phase z gives "
                    + "amplitudes z^s at weight s, so the K target outputs "
                    + "are a Fourier basis. The N-block target state has "
                    + "spectrum Q. Every simulated deterministic phase path "
                    + "also gives a pure output in the same path subspace. "
                    + "If r is the sorted simulated spectrum, its top k "
                    + "eigenprojector has expectation at most Σᵢ≤ₖ Qᵢ+ε "
                    + "by Ky Fan's principle and the error bound. The "
                    + "partial sums of Q↑ equal min(1, Σᵢ≤ₖ Qᵢ+ε), so "
                    + "H(r)≥H(Q↑). Pure-ensemble entropy bounds H(r) by "
                    + "the record entropy. For attainment sample grid "
                    + "words with law Q↑. Every tester's output is affine "
                    + "in this law, hence its change is bounded by total "
                    + "variation. The Fourier tester achieves that distance. "
                    + "This finite argument also applies to a joint grid-word "
                    + "law Q. The same minimizer uses the fewest labels, "
                    + "namely the least k≥1 with Σᵢ≤ₖ Qᵢ≥1−ε, because "
                    + "a k-label simulator has output rank at most k.")),
                Paragraph(Text(
                    "A fixed m-window common-phase schedule tests exactly "
                    + "the Fourier moments of orders −m through m. Expanding "
                    + "each slot channel in the two computational projections "
                    + "gives a factor exp(ijθ) with j∈{−1,0,1} per slot, "
                    + "also for subnormalized branches of adaptive tests. "
                    + "Conversely, a superposition of weights 0 and |j| "
                    + "reads both quadratures of the j-th moment. Thus Haar "
                    + "phases and the uniform (m+1)-point grid agree in every "
                    + "m-window test. For m≥2, the positive Haar density "
                    + "1+2a(cos θ+cos mθ), with 0<|a|<1/4, agrees in all "
                    + "such tests with the grid weights "
                    + "(1+2a cos(2πj/(m+1)))/(m+1). In both laws the "
                    + "only nonconstant moments through order m have "
                    + "orders ±1 and ±m and equal a.")),
                Paragraph(Text(
                    "The optimal per-block rate for fixed ε in [0,1) "
                    + "is (1−ε)H(q). For any nontrivial finite law a, use "
                    + "the typical words of a^⊗N. Their original probability "
                    + "tends to one and their information per block tends "
                    + "uniformly to H(a) on shrinking typical windows "
                    + "chosen sufficiently slowly. The unchanged typical "
                    + "weights after the steepest approximation total "
                    + "1−ε+o(1). The largest original atom tends to zero "
                    + "and only the largest and at most one partially "
                    + "cut atom are changed without vanishing. Those two "
                    + "new weights contribute bounded entropy. Unchanged "
                    + "atypical weights have total mass o(1) and uniformly "
                    + "bounded information per block. The same argument "
                    + "gives H(q) along every vanishing error sequence.")),
                Paragraph(Text(
                    "Let ρ be the one-block normalized retained Choi "
                    + "state. With half trace distance on its N-block "
                    + "tensor power as the only error criterion, the "
                    + "optimal rate for each fixed 0<ε<1 is (1−ε)S(ρ). "
                    + "The spectral argument above gives the lower bound "
                    + "using the eigenvalues of ρ. For the upper bound "
                    + "draw M independent target words, with M of order "
                    + "exp(N(S(ρ)+2δ)), and average their pure Choi "
                    + "outputs. On the spectral typical projection P of "
                    + "rank at most exp(N(S(ρ)+δ)), the expected squared "
                    + "Hilbert–Schmidt deviation is at most 1/M. "
                    + "Cauchy–Schwarz bounds the expected trace deviation "
                    + "there by √(rank(P)/M). Removing the projection "
                    + "adds at most 4√Tr[(1−P)ρ^⊗N] to the expected trace "
                    + "deviation, by the pure-projector difference bound. "
                    + "This tends to zero, so a deterministic codebook "
                    + "exists. Put additional mass ε−o(1) on one fixed "
                    + "admissible word, reserving enough error for the "
                    + "codebook. The extra binary entropy is bounded "
                    + "and δ can be arbitrarily small.")),
                Paragraph(Text(
                    "The rates differ whenever two positive-weight grid "
                    + "phases are nonantipodal. The weighted Choi Gram "
                    + "matrix has diagonal q and spectrum equal to that "
                    + "of ρ with zeros. Its off-diagonal entries vanish "
                    + "exactly for antipodal pairs, and diagonal pinching "
                    + "raises entropy strictly when any entry survives. "
                    + "For uniform q with K=m+1 the Choi spectrum is fair "
                    + "binomial and the adaptive rate exceeds the Choi "
                    + "rate by (1−ε)((1/2)log m+O(1)). With vanishing "
                    + "error for all testers, entropy continuity at fixed "
                    + "m gives S(simulated Choi)/N→S(ρ). The pure branches "
                    + "therefore give H(q)−S(ρ) as the sharp rate of "
                    + "record entropy conditional on the retained Choi "
                    + "output. An appropriate sequence of Choi-only "
                    + "codebooks makes this conditional rate vanish. "
                    + "The isothermal reset interpretation requires the "
                    + "degenerate-memory and side-information assumptions "
                    + "stated for exact records. The simulation proof "
                    + "uses deterministic phase labels and supplies "
                    + "no assertion about unobserved heat dynamics.")))))));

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
