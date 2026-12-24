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
            Paragraph(Text(
                "For a faithful qubit reset with eigenvalues p>q and r=q/p, stationarity "
                + "forces the two population transition probabilities to be rt and t. "
                + "The normalized Choi input marginal bounds the top eigenvalue by "
                + "one minus half the output bias. Diagonal pinching and the resulting "
                + "branch entropy bound give the sharp rate max_t [log 2 + (h(rt)+h(t))/2 "
                + "− t h((1−r)/2)] in nats, with h the binary entropy and t in [0,1]. "
                + "The unique maximizing t is interior. Identity, phase flip and two "
                + "opposite-phase channels at t=1 attain the rate.")),
            Paragraph(Text(
                "Every attaining ensemble requires at least four positive labels. "
                + "Equality forces endpoint transition probabilities and cancellation "
                + "of unit phases separately at each endpoint. The smallest Shannon "
                + "entropy of the label is log 2 plus h at the maximizing t. When the "
                + "branch choices are explicitly stored and erasure uses only the "
                + "accessible outcomes, independent resampling adds n−1 copies of "
                + "that label entropy relative to a persistent choice. Request #1174 "
                + "gives the finite-horizon Choi spectrum and the erasure assumptions.")),
            Paragraph(Text(
                "For the chiral Dirac vacuum and a positive integer charge q primary on a half-circle, the relative entropy from the vacuum to a mixture of primary weight t is of order t² times the logarithm of 1/t to the power 2q²−1. A finite projective measurement reads many coherent modular-energy shells simultaneously. A quadratic relative-entropy estimate in the vacuum occupation basis controls the off-diagonal terms by decay in modular-energy differences. The cutoff-uniform proof and the choice of observable algebra are given in the Lashkari et al. Library entry. A uniform two-sided sum also describes the crossover when the interval fraction and primary weight vary together.")),
            Paragraph(Text(
                "In the half-circle logarithmic window, the exact loss coefficient is "
                + "the integral of u^(2d−2) exp(2θu) over [0,2], divided by "
                + "2 π^(2d−2) Γ(d)^2. Here d=q² for a single species of integer charge q "
                + "and d=m for a product of m independent unit-charge species. "
                + "The upper estimate keeps the dominant weighted exterior measure while "
                + "the lower estimate retains coherence in a finite fixed-particle block. "
                + "For charge one the exact resolvent integral gives the next term.")),
            Paragraph(Text(
                "For an interval approaching the full circle, let a be the limit of the "
                + "missing fraction times the logarithm of the inverse primary weight t. "
                + "For positive integer charge q, the reverse relative entropy divided by t "
                + "tends to the unit-rate Gamma tail of shape q² at a. The squared Vandermonde "
                + "in the added fermion wedge determines the shape. A finite binary test of "
                + "total occupied modular energy attains the limit. The same law governs the "
                + "optimized testing divergence, and finite charge mixtures average these "
                + "tails. The proof extends to the even and gauge-invariant interval algebras.")),
            Paragraph(Text(
                "The Ising vacuum and spin-primary mixture divergences agree after "
                + "exchanging the source and alternative at the same source weight on "
                + "every proper connected interval. Spin-flip averaging preserves both "
                + "states and reduces the experiment to the neutral Majorana algebra. "
                + "Folding the two chiral fields gives number covariances related by a "
                + "half-unit Fourier shift. Composing the shift with particle–hole "
                + "conjugation exchanges the covariances and preserves the even algebra. "
                + "The same transformation exchanges the local testing problems.")),
            Paragraph(Text(
                "The near-full interval Gamma law extends to every nonzero real charge "
                + "b of the level-one current. If the missing fraction times log(1/t) "
                + "tends to a, the reverse mixture entropy divided by t and the optimal "
                + "testing divergence at a threshold proportional to 1/t converge to "
                + "the unit-rate Gamma tail of shape b² at a. The charge displacement "
                + "gives a thermal-current modular spectrum, and tests on either side "
                + "of the rescaled spectral threshold give matching limits. A single "
                + "binary measurement attains the entropy limit. In the Ising vacuum and "
                + "spin experiment the folded half-unit shift gives shape 1/4.")),
            Paragraph(Text(
                "At squared charge b² = 1/2, the chiral level-one current has reverse "
                + "mixture entropy asymptotic to (t²/2) log log(1/t), uniformly when the "
                + "interval fraction is 1/2 + θ/log(1/t) for bounded θ. The cutoff "
                + "Bogoliubov–Kubo–Mori form grows as log M. A moving sandwiched Rényi "
                + "order controls the integrated testing tail and gives the matching "
                + "nonlinear lower bound. The full-field vertex application requires "
                + "a normal current-subnet expectation that preserves both states. "
                + "At fixed interval fraction x above one half, a single occupation "
                + "test and vacuum-preserving attenuation give the power 1/x for every "
                + "nonzero real charge. The sharp logarithmic factor for general "
                + "noninteger charge remains open. The Lashkari et al. Library entry "
                + "links the analytic proofs and Lean targets.")),
            Paragraph(Text(
                "For a conformal primary of total dimension Δ in the common vacuum "
                + "Hilbert space, the near-full testing limit has Gamma shape 2Δ under "
                + "geometric vacuum modular flow and scalar intersection of the shrinking "
                + "complementary algebras. The relative modular comparison is controlled "
                + "by the predual distance of the complement restrictions. The vacuum "
                + "modular group then rescales to a parabolic subgroup. For hyperfinite "
                + "interval algebras a binary test attains the leading mixture entropy. "
                + "Möbius descendants have the parabolic spectral density given by a "
                + "squared Laguerre polynomial times a Gamma weight.")),
            Paragraph(Text(
                "A coherent unitary-tomography batch can retain a quantum register through "
                + "several prescribed forward-query words. If a subset of words uses q "
                + "forward queries in total, its contribution to the reference readout "
                + "bound is at most the logarithm of the number of degree-q monomials in "
                + "the d² matrix entries. The same polynomial carrier applies to all "
                + "control descriptions in that subset. The remaining words need a "
                + "relative-character mixing bound, and their moment error is weighted "
                + "by the polynomial carrier's overlap. A separate estimate for each "
                + "subset uses only the register dimensions in that subset. Two slots "
                + "that reuse the same random control word can each mix and still retain "
                + "a nonvanishing joint moment error. Joint design twirls at selected "
                + "control positions can bound this error even when complete words "
                + "share a continuous random prefix. When a whole word is reused, one Haar "
                + "unitary per group preserves sharing in the reference experiment. The "
                + "Schur–Weyl covariance then controls its finite-record information. "
                + "Different representations of one word also admit a common reference. "
                + "Its covariance is flat on the distinct matrix coefficient spaces. "
                + "The unitary-tomography Library "
                + "entry gives the bounds and links the paper proof and formalization "
                + "request. The resource estimate uses query counts and accessible "
                + "records. An erasure-work estimate requires a specified physical model.")),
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
            new DocumentBlock.Section(H("Finite reconstruction of exchange and charge noise"), Blocks(
                Paragraph(Text(
                    "Aditya, Chahine and Buchhold ask in Section VIII how charge-violating noise changes the"
                    + " crossover of a monitored measurement record and whether the record identifies the noise. A"
                    + " finite connected graph with homogeneous exchange and refresh gives an exact case. The graph"
                    + " has known symmetric conductances and positive Laplacian L. Swap occupations ηⱼ∈{0,1} across"
                    + " each edge at D times its conductance and independently replace each site by a fresh"
                    + " Bernoulli(ρ) bit at rate Γ. Use D,Γ≥0, 0<ρ<1 and the product preparation. Both generators"
                    + " preserve this product law. Random SWAPs and local trace-and-prepare channels give a quantum"
                    + " realization on diagonal qubit states. Projective occupation readout preserves each basis"
                    + " state. The exchange dynamics, refresh channel and sampling clock are model inputs.")),
                Paragraph(Text(
                    "Write qⱼ=2ηⱼ−1, μ=2ρ−1 and χ=1−μ². On these centered coordinate functions the backward"
                    + " generator acts as −(DL+ΓI). An exchange at j contributes the difference qₖ−qⱼ and a refresh"
                    + " contributes μ−qⱼ. Thus the conditional mean propagates as exp(−t(DL+ΓI)) and the stationary"
                    + " product covariance is χ times that matrix. At time mδ record Zₘ=Σⱼ fⱼ Mⱼₘ qⱼ(mδ) for a real"
                    + " spatial weight f and independent Bernoulli(p) masks, with p>0 and δ>0 known. For"
                    + " H(s)=⟨f,exp(−sL)f⟩, the positive lag covariance Cᵣ is A exp(−rδΓ)H(rδD), where A=p²χ. The"
                    + " masks factor at distinct times. At equal time C₀=p(1−p)||f||²+A||f||², by conditioning on the"
                    + " occupations and using qⱼ²=1.")),
                Paragraph(Text(
                    "Let Vₘ be the variance of the cumulative record over m samples. Pair counting gives"
                    + " Vₘ=mC₀+2Σ_{r=1}^{m−1}(m−r)Cᵣ. Thus V₁ calibrates A, and the second differences of"
                    + " V₀=0,V₁,V₂,V₃ give C₁,C₂ after division by two. Put s=Dδ. The ratio A C₂/C₁²=H(2s)/H(s)²"
                    + " determines s whenever f has positive spectral weight at two distinct eigenvalues. In fact the"
                    + " spectral weights are aᵢ=||Pᵢ f||², with Pᵢ the Laplacian spectral projections. Under the"
                    + " probability weights proportional to aᵢ exp(−sλᵢ), the mean eigenvalue has derivative minus its"
                    + " variance. Hence the derivative of the log ratio is twice the positive difference of the tilted"
                    + " means at s and 2s for s>0. The ratio is strictly increasing on the closed positive half-line."
                    + " Recover Γ from log(AH(s)/C₁)/δ. Any nonempty proper indicator window on a connected graph sees"
                    + " the zero eigenvalue and a positive eigenvalue.")),
                Paragraph(Text(
                    "For a single visible eigenvalue λ the positive lag covariances depend only on Γ+Dλ. For"
                    + " several eigenvalues, one lag still leaves a curve of compatible rate pairs near any point with"
                    + " Γ>0, since a change in D can be absorbed by Γ while C₁ stays fixed. On the three-vertex path,"
                    + " a single endpoint has H(s)=1/3+exp(−s)/2+exp(−3s)/6. The pairs (exp(−Dδ),exp(−Γδ))=(1/2,1/2)"
                    + " and (1/4,116/177) both give C₁/A=29/96. Their second lags divided by A are 59/512 and"
                    + " 2512067/16040448. Near D=0, the log of the ratio divided by its zero-dispersion value is"
                    + " Var(λ)(Dδ)²+O((Dδ)³), with variance under the untilted normalized spectral weights. The"
                    + " inverse has sharp square-root behavior there, including along the curve with fixed C₁ through"
                    + " a point with Γ>0. An uncalibrated δ leaves only Dδ and Γδ identified because reciprocal"
                    + " rescaling of rates and interval preserves the sampled process.")),
                Paragraph(Text(
                    "On the unweighted reflecting path of even length N≥4, take f equal to +1/2 on the left half"
                    + " and −1/2 on the right. The constant mode vanishes. For j=1,…,N, the normalized eigenvector at"
                    + " mode m≥1 is √(2/N) cos(mπ(j−1/2)/N), with λₘ=4 sin²(mπ/(2N)). The geometric sum over the first"
                    + " half gives normalized weight ωₘ,N=2 sin²(mπ/2)/(N² sin²(mπ/(2N))). Modes one and three both"
                    + " occur. Set T=Mδ for M samples, u=DT/N² and v=ΓT. The unequal-time part of V_M divided by"
                    + " A||f||²M² is Σₘ ωₘ,N g_M(uN²λₘ+v), with g_M(x)=2M⁻²Σ_{r=1}^{M−1}(M−r)exp(−xr/M). We have"
                    + " 0≤g_M≤1 and ωₘ,N≤2/m². As N,M→∞ with u,v finite and convergent, the temporal sum tends to"
                    + " g(x)=2(x−1+exp(−x))/x², continuously extended by g(0)=1. The spatial weights tend to 8/(mπ)²"
                    + " on odd modes and zero on even modes. Dominated convergence gives Σ_{m odd} 8 g(uπ²m²+v)/(mπ)²."
                    + " At v=0 this is the conserving diffusive formula. For fixed u and v→∞ it is asymptotic to 2/v"
                    + " by dominated convergence applied after multiplying by v.")),
                Paragraph(Text(
                    "Homogeneous birth and death rates α,β give Γ=α+β and ρ*=α/Γ when Γ>0. Starting from product"
                    + " Bernoulli(ρ₀), the law remains product with density ρ(t)=ρ*+(ρ₀−ρ*)exp(−Γt). Exchanges"
                    + " annihilate each instantaneous uniform product law. The independent birth and death term"
                    + " differentiates that law along the scalar density equation, so uniqueness of the finite-state"
                    + " evolution gives the claim. For a nonempty proper window, three signed record means recapture"
                    + " ρ₀,ρ₁,ρ₂. When ρ₁≠ρ₀, their difference ratio is exp(−Γδ), which yields Γ, ρ* and both rates."
                    + " The lag-one covariance uses the same exp(−Γδ)H(Dδ) with initial amplitude 4p²ρ₀(1−ρ₀). H is"
                    + " strictly decreasing for the indicated window because it has a positive eigenvalue. With"
                    + " nondegenerate initial density this one covariance recovers D. For known pure loss the first"
                    + " two means suffice for its rate, since ρ*=0. The stationary vacuum has zero centered"
                    + " covariance. The generic crossover with coherent dynamics or unknown spatially varying"
                    + " charge-violating noise motivate separate models.")),
                Paragraph(Text(
                    "On a known n-site path with positive edge-specific exchange and site-specific refresh to "
                    + "the same stationary Bernoulli density, a single boundary readout determines all "
                    + "rates from 2n−1 distinct positive lag covariances. The boundary vector is cyclic for "
                    + "the weighted Laplacian with the diagonal refresh term. Exponential interpolation "
                    + "recovers its scalar measure, and monic Jacobi polynomials recover the rates. With "
                    + "bounded rates and every edge at least η, the inverse Lipschitz constant has sharp order "
                    + "η^(−2(n−1)). Independent stationary binary pairs need order "
                    + "η^(−4(n−1))ε^(−2) samples for accuracy ε and fixed confidence. "
                    + "Request #2006 gives the proof and sampling protocol.")),
                Paragraph(Text(
                    "With all refresh rates bounded away from zero, a single stationary boundary trajectory "
                    + "has the same sharp order η^(−4(n−1))ε^(−2) in observation time. "
                    + "The lower bound uses the full flip record. The adaptive sample count has the same "
                    + "order even when each gap is chosen from the prior samples with no bounds on gap lengths. "
                    + "A regular clock attains both rates. The conditional hidden moments and their sensitivity "
                    + "to the far refresh rate account for the information lost across the weak exchange edges. "
                    + "Every model in this family has the same stationary one-time law.")))),
            new DocumentBlock.Section(H("Size-independent margin for coherent records"), Blocks(
                Paragraph(Text(
                    "Liang asks whether more general record-preserving circuits have a positive size-independent"
                    + " normalized margin for the fixed four-copy topological readout. Use the source's periodic 12L"
                    + " by 12L physical lattice, six half-open regions, Walsh-matched collar, and trivial and Type-III"
                    + " sources. An added circuit has at most D layers of disjoint supports and periodic Manhattan"
                    + " diameter at most R per gate. Each gate acts on second bits, commutes with onsite symmetry on"
                    + " its support and preserves each record Z individually. With T=DR+9 and"
                    + " K=180(8T+7)², the normalized sign-corrected readout r satisfies 2^(−K(D+1))≤r≤1 in both"
                    + " phases whenever 4L+1>2DR+20.")),
                Paragraph(Text(
                    "Put x=(e₁,e₂,e₃), y=(e₁,0,e₃), H=U^B₁_e₂ and B=B₁∪B₂. The source's record identities give"
                    + " (−1)^p Ω(x)=Ω(0,e₂,0) and Ω(y)=Ω(0,0,0)=s for phase p∈{0,1}. The Gram bound gives r≤1. The"
                    + " phase-changing diagonal operator W commutes with the added gates since it depends on the"
                    + " second bits only through the record Z operators. Every onsite W_v is assigned to the region of"
                    + " the physical vertex v, which contains all four bulk registers there. The sum of the"
                    + " coefficients of its three record second bits is zero modulo two. Thus W commutes with H and W"
                    + " on four copies commutes with the regional permutations. The two reduced amplitudes for each"
                    + " circuit agree in both phases. It suffices to construct the norm bound for p=0.")),
                Paragraph(Text(
                    "In that phase, the raw second-bit state is a product over GHZ plaquettes and Bell collar rungs"
                    + " of diameter at most two. Prepend the disjoint second-bit Walsh matching as one more circuit"
                    + " layer. Its single-bit kernel is unchanged by simultaneous complementation of the two"
                    + " registers, so the layer has the same support symmetry. Its diameter bound is nine. Write the"
                    + " resulting circuit U=G_m⋯G₁, let r_j bound the range of layer G_j and note Σ_j r_j≤T. Mark an"
                    + " entire input factor if its site support meets the T-neighborhood of B₁. The product S of X"
                    + " over marked second bits fixes the input. Its marked sites have distance at most T+2 from B₁."
                    + " Since dist(B₁,B₂)=4L+1>2T+2, its B factor is H.")),
                Paragraph(Text(
                    "The conjugate V=USU† fixes the output. Telescoping expresses VS as the ordered product over"
                    + " layers of G_j S G_j† S conjugated by the later layers. Disjointness within a layer expresses"
                    + " each term as a product of g S_g g† S_g for its original gates, with S_g the restriction of S."
                    + " A gate containing only marked or only unmarked bits gives identity by symmetry. For a mixed"
                    + " gate choose one marked and one unmarked bit in its original support. Its conjugated correction"
                    + " has support in the original sites enlarged by the periodic Manhattan radius t_j=Σ_{l>j}r_l, by"
                    + " induction on the later layers. Each enlarged site is within r_j+t_j≤T of both chosen bits."
                    + " Unmarked sites have distance greater than T from B₁, while marked sites have distance at most"
                    + " T+2. Hence each enlarged support lies in the shell 0<dist(·,B₁)≤2T+2 and avoids B. Its"
                    + " diameter is at most r_j+2t_j≤2T. Thus V=H⊗V_AC, with V_AC a unitary product of corrections on"
                    + " AC followed by the restriction of S.")),
                Paragraph(Text(
                    "Count the enlarged supports meeting both A and C. The half-open grid of mesh 2L has 36 cells,"
                    + " each of constant coarse party. Put w=2T+2. Choose an A site in a crossing support. The"
                    + " periodic coordinate square of radius w+1 around it also contains a C site by the diameter"
                    + " bound and a B₁ site by the shell bound. If L>w+1, its side is less than 2L, so it crosses at"
                    + " most one grid line in each coordinate. Three distinct parties force a line in both"
                    + " coordinates. The full support is then within coordinate radius w+1+2T=4T+3 of their grid"
                    + " vertex. There are 36 such grid vertices, so their squares have at most 36(8T+7)² sites in"
                    + " total. If L≤w+1, the whole lattice has at most 144(w+1)²≤36(8T+7)² sites. Each site has at"
                    + " most five second bits, so the union of crossing supports uses at most K second bits."
                    + " In each original layer, the conjugated corrections commute because the same suffix"
                    + " conjugates corrections on disjoint original supports. Group the crossing corrections"
                    + " into one unitary W_j, after the factors confined to one party.")),
                Paragraph(Text(
                    "To evaluate the literal readout let ρ be the output state and set Q_h=Tr_B(Hρ), Q₀=Tr_B(ρ). In"
                    + " the original four-copy contraction multiply the permutation by global (13)(24), which fixes"
                    + " the replicated ket and commutes with the four equal twists. Relabel the replicas by (13). The"
                    + " resulting permutations on A,B,C are (13)(24), identity, (12)(34). Tracing B then inserts Q_h"
                    + " in each copy. In complete Hermitian Hilbert–Schmidt orthonormal bases on A and C let M(Q) be"
                    + " the coefficient matrix. The two transpositions pair the first and third A indices, the second"
                    + " and fourth A indices, and the first and second C indices and third and fourth C indices."
                    + " Summing gives Tr[(M Mᵀ)²]=||M||₄⁴. Thus Ω(0,e₂,0)=||M(Q_h)||₄⁴ and s=||M(Q₀)||₄⁴>0 using H=I"
                    + " for the latter. The stabilizing relation (H⊗V_AC)ρ=ρ gives V_AC Q_h=Q₀ on tracing B.")),
                Paragraph(Text(
                    "Vectorize Q across the doubled parties (A,A′) and (C,C′), so the coefficient matrix in matrix"
                    + " units is M(Q) up to unitary basis changes. Left multiplication by W_j acts on the unprimed"
                    + " factors, with identities on the primed factors and spectators. Its operator-Schmidt"
                    + " decomposition with χ_j terms extends by local identities and so has at most χ_j terms on the"
                    + " doubled parties. Kian and Moslehian's Theorem 3.1 bounds fourth-power Schatten distortion by"
                    + " χ_j in both directions. Factors confined to one party preserve singular values. On the active"
                    + " support of W_j let a_j and c_j be the counts of second bits in A and C. Matrix units on the"
                    + " smaller active side give χ_j≤2^(2 min(a_j,c_j)). Therefore r≥∏_j χ_j⁻¹≥2^(−2 Σ_j"
                    + " min(a_j,c_j)). Since a_j+c_j≤K and there are at most D+1 layers, this yields the stated lower"
                    + " bound. If R is real, apply the argument with its integer part and use monotonicity.")),
                Paragraph(Text(
                    "For Clifford circuits the Walsh layer is Clifford as well. Under the size condition the"
                    + " conjugate USU† is a Pauli string, so its AC factor is a product of local Pauli unitaries and"
                    + " preserves the singular values of M. Thus r=1. At any size the p=0 output is a stabilizer"
                    + " state. Its Pauli projector expansion yields Q_h=0 unless a signed stabilizer has B factor H up"
                    + " to sign. Such a stabilizer again acts on AC by local Pauli factors and gives r=1. The phase"
                    + " comparison transfers this dichotomy to p=1.")),
                Paragraph(Text(
                    "At L=2 the plaquette with SE at (8,16) has NE at (9,16), both in B₁. Swap that NE second bit"
                    + " with the NE second bit at (9,7) in B₂. This single diameter-nine gate acts on active bits and"
                    + " preserves all records and the onsite symmetry on the pair. After the swap the original Z"
                    + " correlation between SE and NE becomes a stabilizer supported in B and anticommutes with H,"
                    + " since the two bits lie in different B subregions. Conjugation inside the B trace gives"
                    + " Q_h=−Q_h, so the normalized margin is zero in both phases. This fits the same fixed depth and"
                    + " range budgets at small size. The positive bound concerns the ratio for separated cones. The"
                    + " raw control size and the calibration limit for general gates are separate from this bound.")))),
            new DocumentBlock.Section(H("Finite cosmology cap measurements"), Blocks(
                Paragraph(Text(
                    "Freivogel, Fumagalli and Pierratos ask how the choice of positive operator-valued measure"
                    + " changes cosmological probabilities. In the finite no-handle model with identity cylinder Gram,"
                    + " remove the common scalar from the Gram and write G=I+cc*, where c is the cap amplitude vector."
                    + " Priors proportional to the original squared ket norms make the source's square-root effects"
                    + " the usual pretty-good measurement for the weighted ensemble. Let X=√G/√(m+||c||²). In its"
                    + " measurement basis the weighted signal vectors are the columns of X. The minimum-error"
                    + " detection dual requires X diag(X_ii) to be Hermitian. On each connected block of nonzero"
                    + " off-diagonal entries this forces a common value d of the diagonal. Conversely, a block with"
                    + " diagonal d has dual dX. Conjugating its difference from the i-th signal projector by X⁻¹/²"
                    + " gives dI−X¹/²|i⟩⟨i|X¹/², which is positive because the subtracted rank-one operator has"
                    + " eigenvalue d.")),
                Paragraph(Text(
                    "For G=I+cc*, the square root is I+cc*/(1+√(1+||c||²)). All nonzero cap labels form one"
                    + " connected block. The source measurement maximizes average correct label decoding exactly when"
                    + " their moduli coincide. If two nonzero moduli differ, align their phases and write b=X_ii,"
                    + " h=X_jj and x=X_ij>0. Rotate the two measurement rays by θ while fixing all other outcomes. The"
                    + " affected score is (b cos θ+x sin θ)²+(h cos θ−x sin θ)², with derivative 2x(b−h) at zero. The"
                    + " conditional no-boundary state in this basis has coordinates c/||c||. The same rotation changes"
                    + " the i-th probability with derivative 2|c_i c_j|/||c||². A suitably signed small rotation"
                    + " increases the score and changes the normalized no-boundary law. For c=(1,√2,0), tan θ=−√2/20"
                    + " gives score gain 1/3618 and changes probability i from 1/3 to 18/67. The normalization uses"
                    + " the projected state, with the finite projection probability ||c||²/(1+||c||²) in the original"
                    + " no-handle model.")),
                Paragraph(Text(
                    "For equal priors on individually normalized kets, set z_i=c_i/√(1+|c_i|²) and u_i=|z_i|². The"
                    + " normalized Gram is C=diag(1−u_i)+zz*. The Schur complement of C+tI on a selected pair is"
                    + " diag(1−u_i+t,1−u_j+t) plus λ z_pair z_pair*, where λ=(1+Σ_(k≠i,j) u_k/(1−u_k+t))⁻¹. Inverting"
                    + " this two-by-two matrix gives resolvent diagonal difference (1−λ)(u_i−u_j)/det and, after phase"
                    + " alignment, a negative off-diagonal entry. In the spectral integral for √C, off-diagonal"
                    + " entries therefore become positive on the nonzero cap support and diagonal differences have the"
                    + " opposite sign, with strictness exactly when a third cap entry is nonzero and the selected"
                    + " moduli differ. The same detection dual says this ensemble's own square-root measurement is"
                    + " optimal exactly for cap support of size at most two or equal nonzero cap moduli. The two"
                    + " statements distinguish how the prior changes a finite operational criterion. Cosmological"
                    + " dynamics and higher-genus measurement selection require additional hypotheses.")))),
            new DocumentBlock.Section(H("Local realizability of cosmology measurements"), Blocks(
                Paragraph(Text(
                    "The projection in the no-boundary calculation fixes a single-universe subspace. The"
                    + " corresponding one-component restriction in the multi-component question requires an"
                    + " observation channel. For a finite code with spanning frame V having columns v_i and Gram"
                    + " G=V*V, its entire operator kernel is K_ij=N(|v_i⟩⟨v_j|). Its block matrix is positive"
                    + " semidefinite and Tr K_ij=G_ji. Conversely, factor a block matrix satisfying those constraints"
                    + " as K_ij=W_i W_j*. The vectors obtained by vectorizing W_i have complete Gram G by the trace"
                    + " conditions. The map taking v_i to these vectors is an isometry on their span, including for a"
                    + " redundant frame. Tracing out the column carrier gives the prescribed channel. Every pure"
                    + " dilation factors the block matrix in this way, so the minimum dimension of that carrier is the"
                    + " block rank.")),
                Paragraph(Text(
                    "The global square-root effect for label j has frame matrix √G |j⟩⟨j| √G. A local effect F_j"
                    + " has frame matrix X_j=[Tr(F_j K_ba)]_ab. Thus the original probabilities on every code density"
                    + " are locally realizable exactly when effects F_j≥0 that sum to I satisfy X_j=√G |j⟩⟨j| √G for"
                    + " every j. The smallest worst individual-outcome error is the minimum ε under −εG≼X_j−√G |j⟩⟨j|"
                    + " √G≼εG and the same effect constraints. The bounds follow by testing normalized frame images"
                    + " and continue to hold for singular G. This distinguishes matching the original global"
                    + " measurement from constructing a new square-root measurement using only the reduced signals.")),
                Paragraph(Text(
                    "For a thermal witness, compare the equally likely pairs √3|00⟩/2 ± |11⟩/2 and (√3|0⟩/2 ±"
                    + " |1⟩/2)⊗|0⟩. Both have global Gram overlap 1/2 and the same mean observed state diag(3/4,1/4),"
                    + " Gibbs at βΔ=log 3 for H_A=Δ|1⟩⟨1| and trivial Hamiltonian on B. The first pair has identical"
                    + " reduced states and local success 1/2. Its code channel removes off-diagonal entries and its"
                    + " global square-root effects have off-diagonal magnitude 1/2, giving minimal worst effect error"
                    + " 1/2. In the second encoding the square-root measurement on A has success 1/2+√3/4 and realizes"
                    + " the global probabilities on the entire code. Controlled NOT with A as control preserves H_A⊗I"
                    + " and maps the first pair to the second. Its physical implementation would require specifying"
                    + " the interaction. The difference in local information persists with fixed global entropy,"
                    + " energy distribution and mean Gibbs state. Scalar overlaps and that thermal data therefore"
                    + " leave the observable kernel undetermined.")))),
            new DocumentBlock.Section(H("Square-root readout with a partial number record"), Blocks(
                Paragraph(Text(
                    "For m≥2 equal positive caps with squared sum R, let the raw code be spanned by"
                    + " v_j=sqrt(R/m)|vac⟩+|j⟩. The one-particle vectors |j⟩ are orthonormal. Put h=sum_j |j⟩/sqrt(m),"
                    + " W=h⊥ within the one-particle sector, and f=(sqrt(R)|vac⟩+h)/sqrt(1+R). Then the code is"
                    + " span{f}⊕W. If w_j=(|j⟩−h/sqrt(m))/sqrt((m−1)/m), polar orthogonalization gives the original"
                    + " square-root PVM on the vectors f/sqrt(m)+sqrt((m−1)/m)w_j.")),
                Paragraph(Text(
                    "Let a Stinespring isometry transmit each system sector and attach unit environment states b₀"
                    + " and b₁ on vacuum and the one-particle space respectively. Upon tracing the environment, the"
                    + " vacuum-to-particle coherence is multiplied by γ=⟨b₁,b₀⟩. Minimize over all output POVMs the"
                    + " largest absolute deviation from an ideal outcome probability, with the maximum over all code"
                    + " density states and labels. The optimum is sqrt(m−1)/m times (1−λ), where"
                    + " λ=sqrt((1+R|γ|²)/(1+R)).")),
                Paragraph(Text(
                    "To prove the lower bound average a candidate POVM over simultaneous permutations of the labels"
                    + " and outcomes. The objective is a maximum of operator norms of Hermitian effect differences on"
                    + " the code, so this average cannot increase it. With T=span{|vac⟩,h}, covariance and"
                    + " normalization give P_T F_j P_T=I_T/m and Tr(P_W F_j P_W)=(m−1)/m. Define v_γ=(γ"
                    + " sqrt(R)|vac⟩+h)/sqrt(1+R). The f-to-w_j entry after pulling back through the channel is"
                    + " ⟨v_γ,F_j w_j⟩. Positivity and the block constraints give an absolute value at most λ"
                    + " sqrt(m−1)/m, while the ideal entry is sqrt(m−1)/m.")),
                Paragraph(Text(
                    "For attainment set z=v_γ/λ and choose F_j as the projector onto z/sqrt(m)+sqrt((m−1)/m)w_j"
                    + " plus (I_T−|z⟩⟨z|)/m. The identities sum_j w_j=0 and sum_j |w_j⟩⟨w_j|=m I_W/(m−1) give"
                    + " normalization. The pulled-back and ideal effects have the same diagonal blocks on span{f}⊕W."
                    + " Their difference has eigenvalues ±(1−λ)sqrt(m−1)/m on span{f,w_j} and vanishes on its"
                    + " orthogonal complement.")),
                Paragraph(Text(
                    "If the allowed effects commute with particle number the best error equals the γ=0 value for"
                    + " every overlap, attained by F_j=|j⟩⟨j|+|vac⟩⟨vac|/m. The environment tags have trace distance"
                    + " d=sqrt(1−|γ|²). For a number label with vacuum probability p, the mean environment state has"
                    + " trace-one eigenvalue pair with product p(1−p)d². As the conditional tags are pure, its Holevo"
                    + " information is the binary entropy of (1−sqrt(1−4p(1−p)d²))/2. The same d determines the error."
                    + " These calculations assume the stated finite channel and readout algebra. A work or heat cost"
                    + " also depends on the Hamiltonian, the reset protocol and available side information.")))),
            new DocumentBlock.Section(H("Sharp finite number-reference error"), Blocks(
                Paragraph(Text(
                    "Use the free Fock marking isometry that sends an n-particle symmetric state to one marked "
                    + "particle and its symmetric residual. For n>0 this is the sum of marked basis vectors "
                    + "tensored with their annihilation images, divided by sqrt(n). Vacuum and one particle "
                    + "have the same residual vacuum, so their code survives intact. Exact deterministic "
                    + "one-particle marking with nonnegative residual number removes coherence between "
                    + "distinct positive-number sectors when the residual is traced.")),
                Paragraph(Text(
                    "In the binary equal-cap model write b=(1+R)^(−1/2), c=1−b². Attach a fixed uncorrelated "
                    + "reference σ on number levels 0 through J. Let p_r=σ_rr and z_r=σ_(r+1),r with z_J=0. "
                    + "Admit all binary effects invariant under total number. The best error over all input "
                    + "density states is (1−Λ)/2, where Λ=Σ_r sqrt(b²p_r²+c|z_r|²). "
                    + "The twirled difference D of the two ideal label states has eigenvalues "
                    + "±sqrt(b²p_r²+c|z_r|²) in the corresponding charge block. "
                    + "Its sign effect (I+sign D)/2 compresses on the entire code to (I+ΛX)/2, "
                    + "where the ideal effect is (I+X)/2.")),
                Paragraph(Text(
                    "Optimize by taking a pure reference with amplitudes sqrt(p_r), which simultaneously "
                    + "maximizes all neighboring coherences for the given probabilities. With p_(J+1)=0, the "
                    + "objective is Φ(p)=Σ_r p_r sqrt(b²+c p_(r+1)/p_r), extended continuously at p_r=0. "
                    + "The summands are concave perspectives. Adding a small mass before a positive level "
                    + "gains at order sqrt(mass), and adding it after the final positive level has net positive "
                    + "derivative since b+c/(2b)>1. The optimum is positive, and strict ratio concavity gives "
                    + "uniqueness. Put s_r=sqrt(b²+c p_(r+1)/p_r) and λ=Φ(p). Stationarity gives "
                    + "2λ=s_r+b²/s_r+c/s_(r−1), omitting the last term for r=0. Take the quadratic root "
                    + "above b before the endpoint and impose s_J=b. The ratios determine the probabilities.")),
                Paragraph(Text(
                    "Write x_r=sqrt(p_r), x_(J+1)=0 and y_r=sqrt(b²x_r²+c x_(r+1)²). The exact loss is "
                    + "2(1−Φ)=c x₀²+Σ_r(y_r−x_r)². The differences control the discrete Dirichlet energy. "
                    + "For fixed R and increasing J, interpolate sqrt(J+2)x with zero endpoints. "
                    + "A sine trial supplies the limsup. On compact intervals where a limit profile is positive, "
                    + "the ratio of y_r−x_r to x_(r+1)−x_r extends continuously and tends to c. "
                    + "Weak lower semicontinuity and sharp Dirichlet Poincaré give the matching liminf. "
                    + "Thus (J+2)² times the optimal error tends to c²π²/4 and the rescaled optimizer tends "
                    + "uniformly to the normalized sine. Request #1276 includes the proof and source comparison. "
                    + "Number cutoff, physical dynamics and energy accounting require their respective assumptions.")))),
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
            new DocumentBlock.Section(H("Seven paths at large maximum variance with a measured variance floor"), Blocks(
                Paragraph(Text(
                    "For every δ>0 there is a finite R_δ such that "
                    + "any positive rank-two covariance C on the zero-sum "
                    + "plane with λ_max(C)≥R_δ and every nonzero measured "
                    + "variance at least δ has an exact optimal seven-path "
                    + "rule. The maximum can diverge while some measured "
                    + "variances stay near δ. Use the matrix M of "
                    + "second moments of (1,x,y,z) with x,y,z the three "
                    + "phase cosines. It captures all even observations "
                    + "by the quadratic identities above.")),
                Paragraph(Text(
                    "Along any sequence with λ_max→∞ take a convergent "
                    + "subsequence of unit maximal eigenvectors u_n→u. "
                    + "The Gaussian moment of d tends to zero whenever "
                    + "d·u≠0. Only one frequency line can survive. Up to "
                    + "coordinate permutation, that line either contains "
                    + "θ₁−θ₂ alone with moment m, or contains θ₃ and "
                    + "2θ₃ with moments m,m⁴. Haar is m=0 in either "
                    + "family. The measured-variance floor gives "
                    + "0≤m≤exp(−δ/2)<1. In both families x,y have "
                    + "zero means, second moments 1/2 and cross moment "
                    + "m/2. The mixed moments xz and yz vanish. In "
                    + "the first family z has mean zero and second "
                    + "moment 1/2, while in the second these are m "
                    + "and (1+m⁴)/2. Each M is positive definite.")),
                Paragraph(Text(
                    "Fix the corner v₀=(1,1,1,1)ᵀ. For M' near either "
                    + "limit with mass one, put w=1/(v₀ᵀM'⁻¹v₀). "
                    + "Then N=(M'−w v₀v₀ᵀ)/(1−w) has rank three and "
                    + "is positive semidefinite by rank-one projection. "
                    + "Its kernel forces P=x+y affine in z and Q=x−y. "
                    + "For the limits this affine relation is P=p+qz. "
                    + "For nearby data define μ=E_N z, ν=E_N Q and "
                    + "γ=Cov_N(z,Q)/Var_N z. The basis (1,z−μ,Q̃), "
                    + "where Q̃=Q−ν−γ(z−μ), gives the residual Gram "
                    + "matrix G=diag(1,v,W) with v=Var_N z>0 and W>0.")),
                Paragraph(Text(
                    "Use four unknowns A,B,D,E. In this ordered basis "
                    + "let J have rows (μ,v,0), (1,A,BW/v), (0,B,D). "
                    + "Let K have rows (0,0,W), (0,BW/v,W(D−μ)/v), "
                    + "(1,D−μ,E). Both are G-self-adjoint, and "
                    + "[J,K] annihilates the first basis vector e₀. "
                    + "Commutation therefore requires only its entry "
                    + "(2,1), with zero-based indices, to vanish. "
                    + "Represent Q by Q_op=νI+γ(J−μI)+K and represent P "
                    + "by P_op from the affine kernel relation. Set the "
                    + "three coordinates of [(I+J)Q_op²−(I−J)"
                    + "(2(I+J)−P_op²)]e₀ to zero. For B≠0, the "
                    + "symmetric tridiagonal conjugate of J has "
                    + "two nonzero off-diagonals, so e₀ is cyclic and "
                    + "the spectrum simple. With commutation, the three "
                    + "coordinates imply the full operator equation. "
                    + "Its joint eigenpoints satisfy "
                    + "(1+z)Q²=(1−z)[2(1+z)−P²], equivalent to "
                    + "x²+y²+z²−2xyz=1. Their positive weights are the "
                    + "squared e₀ coefficients in the common eigenbasis. "
                    + "J e₀=μe₀+e₁ and K e₀=e₂ give exactly the "
                    + "prescribed first and second moments.")),
                Paragraph(Text(
                    "For the θ₁−θ₂ family the residual parameters "
                    + "(w,μ,v,W,p,q) are ((m+1)/(3m+7), "
                    + "−(m+1)/(2(m+3)), (3m+7)/(2(m+3)²), "
                    + "(1−m)(3m+7)/(2(m+3)), −(m+1)/2, −(m+1)). "
                    + "Take (A,B,D,E)=(−(m+1)²/(4(m+3)), "
                    + "1/4,(m−1)/4,(m−3)(m+1)/4). "
                    + "The leading minors of I+J are (m+5)/(2(m+3)), "
                    + "(3−m)/8,(m+1)/8. Those of I−J are "
                    + "(3m+7)/(2(m+3)),(3m+7)/8,(3m+7)/8. "
                    + "The derivative determinant in (A,B,D,E), with "
                    + "the commutator entry last, is "
                    + "(m−1)(m+1)(3m+7)²/(2(m+3)).")),
                Paragraph(Text(
                    "For the θ₃ family put h=m²+6m+7. The residual "
                    + "parameters (w,μ,v,W,p,q) are ((m+1)²/h, "
                    + "(m³+5m²+5m−1)/(2(2m+3)), "
                    + "(1−m)²(m+1)³h/(2(2m+3)²), "
                    + "(1−m)h/(2(2m+3)), −(1+m)/2+m/(1−m²), "
                    + "−1/(1−m²)). Take A=(4m⁷+8m⁶+5m⁵+11m⁴"
                    + "+6m³−10m²−3m−1)/(4(2m+3)), "
                    + "B=(1−m)²(m+1)³(m²+1)/4, "
                    + "D=−(m⁵+m⁴−2m³−2m²−3m+1)/4 and "
                    + "E=(m−1)(m²+2m+3)/4. The leading minors of I+J "
                    + "are (m+1)(m²+4m+5)/(2(2m+3)), "
                    + "(m+1)²(m²+1)(m⁴+2m³−2m+3)/8, "
                    + "(m+1)³(m²+1)³/8. Those of I−J are "
                    + "(1−m)h/(2(2m+3)), (1−m)²(m²+1)²h/8, "
                    + "(1−m)³(m²+1)²h/8. The derivative determinant is "
                    + "−(m²+1)h²/(2(m+1)(2m+3)).")),
                Paragraph(Text(
                    "Substitution gives zero in all four equations. "
                    + "The minors are positive and the determinants are "
                    + "nonzero for 0≤m<1. In particular every J eigenvalue "
                    + "lies in (−1,1) by the G-symmetric conjugate. "
                    + "Each spectral point lifts to a pair of phases. "
                    + "Choose θ₃ with cosine z and positive sine. "
                    + "Then θ₂ has cosine y and sine (zy−x)/sin θ₃, "
                    + "which has the required squared norm by the "
                    + "surface equation, and θ₁=−θ₂−θ₃. The three "
                    + "distinct z values give six distinct nodes and "
                    + "the corner gives the seventh. The implicit "
                    + "function theorem preserves the rule for all even "
                    + "moment data near either family. A sequence of "
                    + "counterexamples with λ_max→∞ and the fixed floor "
                    + "would converge along a subsequence to one of these "
                    + "interior points, a contradiction. Rank seven "
                    + "gives optimality for the stated Gaussian data.")))),
            new DocumentBlock.Section(H("Seven paths with a vanishing measured variance floor"), Blocks(
                Paragraph(Text(
                    "There exist constants γ>0 and L<∞ such that "
                    + "rank-sharp seven-path cubature holds whenever "
                    + "λ=λ_max(C)≥L and the minimum nonzero measured "
                    + "variance is at least exp(−γλ). In particular "
                    + "the preceding exterior result allows measured "
                    + "variances approaching zero polynomially in λ.")),
                Paragraph(Text(
                    "In the nine real even moment coordinates, the set "
                    + "of rules with the identity corner and three "
                    + "conjugate pairs is semialgebraic. Use real cosine "
                    + "coordinates on the cubic surface, require "
                    + "−1<z<1 and distinct z values, impose positive "
                    + "weights, and express the moments as their weighted "
                    + "quadratics. Project these polynomial constraints "
                    + "to the moment coordinates by Tarski–Seidenberg. "
                    + "The specified set contains each of the two "
                    + "limit curves in its interior for 0≤m<1.")),
                Paragraph(Text(
                    "Along either polynomial curve, the distance to "
                    + "the closed complement of that interior, truncated "
                    + "at one, is a positive semialgebraic function of "
                    + "s=1−m. The graph is semialgebraic by real "
                    + "quantifier elimination applied to the distance. "
                    + "A semialgebraic graph of empty interior satisfies "
                    + "a nonzero polynomial equation, obtained by taking "
                    + "the product of the nonzero polynomials in a sign "
                    + "description. At every graph point at least one "
                    + "factor must vanish, or an open sign cell would "
                    + "belong to the graph. Cancel all powers of the "
                    + "distance variable from this equation. The constant "
                    + "coefficient is now a nonzero polynomial of s, "
                    + "bounded below in modulus by c sᵏ near zero. "
                    + "The other terms are bounded by a constant times "
                    + "the distance because it is at most one. Hence "
                    + "the interior radius is at least c' sᵏ. Extend the "
                    + "bound to 0≤m<1 by compactness away from one. "
                    + "Use common constants for the finite permutations "
                    + "of both curves.")),
                Paragraph(Text(
                    "Let η be the smallest measured variance and "
                    + "take a frequency attaining it. If η/λ is "
                    + "larger than a fixed positive threshold, all "
                    + "nonzero moments tend to zero exponentially in λ "
                    + "and lie in the Haar neighborhood. Otherwise "
                    + "the maximal unit eigenvector is close to the "
                    + "perpendicular line of the minimizing frequency. "
                    + "The finite angular separation of measured "
                    + "frequency lines gives a uniform lower bound "
                    + "on its scalar product in modulus with every "
                    + "nonparallel frequency. Those moments are "
                    + "O(exp(−aλ)) for a uniform a>0. The remaining "
                    + "moments are exactly on their single-line curve "
                    + "with m=exp(−η/2), including m⁴ when the double "
                    + "frequency occurs. Its radius is at least a "
                    + "constant times min(η,1)ᵏ. Choosing "
                    + "0<γ<a/k for a positive integer k makes that "
                    + "radius dominate the off-line perturbation for "
                    + "large λ. The seven-node construction and the "
                    + "rank lower bound then apply.")))),
            new DocumentBlock.Section(H("Seven paths without a measured variance floor"), Blocks(
                Paragraph(Text(
                    "There is a universal R<∞ such that any centered Gaussian covariance C"
                    + " positive definite on the zero-sum plane and zero on its normal has an"
                    + " exact seven-path cubature for λ_max(C)≥R. The probabilities are positive"
                    + " and the nodes lie on the product-one phase torus. All nineteen measured"
                    + " characters are matched. The Gram matrix of the fixed schedule has rank"
                    + " seven by independence of the distinct characters on the plane and"
                    + " positivity of the Gaussian density. A deterministic path contributes one"
                    + " rank-one matrix, so seven is minimal.")),
                Paragraph(Text(
                    "Write Y=t y with h=t²=Var(Y)>0, V=Var(X), and β=Cov(X,y) for the"
                    + " standard normal y. In both coordinate choices (X,Y) below, |β|≤√V and"
                    + " λ_max(C)≤tr(C). The trace is 6V+h/2 in the long coordinates and 2V+3h/2"
                    + " in the short coordinates, since the two inverse-coordinate columns are"
                    + " orthogonal. For k≠0, E[yʳ exp(ikX)] is exp(−k²V/2) times a polynomial in"
                    + " kβ of degree at most r. Differentiate exp(−(k²V+2kβs+s²)/2) in s at zero"
                    + " to see this. The expectation tends to zero uniformly in β as V→∞,"
                    + " including after shifting X by π. Hence canceled trigonometric rows with"
                    + " polynomial coefficients in y tend to their expectations under"
                    + " independent uniform phase X and standard normal y. The measured even"
                    + " rows span the quadratic moments of (1,cos θ₁,cos θ₂,cos θ₃), by the"
                    + " identities for doubled phases and phase differences. Inversion pairs and"
                    + " an inversion-fixed node supply zero sine moments.")),
                Paragraph(Text(
                    "For the long measured frequency Y=θ₁−θ₂ let Θ=(X+Y/2,X−Y/2,−2X). Besides"
                    + " mass, use rows A_k=cos(kX)cos(Y/2), B_k=2 sin(kX)sin(Y/2)/t for k=1,3,"
                    + " A₂=cos(2X), B₂=sin(2X)sin(Y)/t, A₄=cos(4X), D₀=2(1−cos Y)/h, and"
                    + " D₂=cos(2X)D₀. The measured cosines have frequency clusters"
                    + " (k,b)=(0,1),(1,±1/2),(2,0),(2,±1),(3,±1/2),(4,0) in cos(kX+bY). Sums and"
                    + " differences within these clusters give the listed rows and can be"
                    + " inverted for t>0. At pairs ±(xⱼ,t yⱼ) the limiting rows are 1, cos(kx)"
                    + " for k=1,2,3,4, y sin(kx) for k=1,2,3, and (y²,y²cos(2x)). Use pair"
                    + " masses wⱼ and a node Θ=(π,0,−π) of mass hρ, which contributes (4ρ,−4ρ)"
                    + " in the last two rows and vanishes in the others at t=0. Its"
                    + " contributions to (B₁,B₂,B₃) are (2tρ,0,−2tρ), so it extends smoothly"
                    + " through signed t=0. The target converges uniformly in the joint limit"
                    + " t→0 and V→∞ to mass one and D₀=1 with other rows zero. Taylor remainders"
                    + " for the canceled sine and cosine factors are bounded by h times a"
                    + " polynomial in |y|, whose Gaussian moments are fixed.")),
                Paragraph(Text(
                    "At t=0 take x₀=0, x₁=2π/5, x₂=4π/5 and w₀=1/5, w₁=w₂=2/5, with"
                    + " y₀=√(5/2), y₁=y₂=0 and ρ=1/8. The cosines average to zero by the uniform"
                    + " five-point rule. The sine rows vanish and the quadratic rows are"
                    + " (1/2,1/2)+(1/2,−1/2). The derivative is lower triangular by blocks in"
                    + " the variable order (w₀,w₁,w₂,x₁,x₂),(y₁,y₂,x₀),(y₀,ρ). The first block"
                    + " is invertible because a polynomial of degree at most four with zeros at"
                    + " the three distinct cosines and derivative zero at cos x₁,cos x₂ has five"
                    + " zeros with multiplicity. The middle block reduces by nonzero column"
                    + " scalars to evaluations of 1,2s,4s²−1 at the three distinct cosines. The"
                    + " last block has columns 2w₀y₀(1,1) and (4,−4). The implicit function"
                    + " theorem gives exact positive rules for all sufficiently small t and"
                    + " large V independently.")),
                Paragraph(Text(
                    "For the short frequency Y=θ₃ let Θ=(X−Y/2,−X−Y/2,Y). Shift the target X"
                    + " by π and undo this shift on the final rule. This order-two shift"
                    + " preserves inversion symmetry. Use P_h=2cos X cos(t y/2), Q_h=2sin X"
                    + " sin(t y/2)/t, and Z_h=(1−cos(t y))/h. They are the invertible affine"
                    + " rescalings (cos θ₁+cos θ₂,(cos θ₁−cos θ₂)/t,(1−cos θ₃)/h) and have"
                    + " limits P=2cos X, Q=y sin X, Z=y²/2. Write f=(1,P,Q,Z,P²,PQ,PZ,Q²,QZ,Z²),"
                    + " with f_h defined using the rescaled variables at h>0. Let F_h give its"
                    + " moments for a fixed phase at (0,0) and three inversion pairs ±(xⱼ,t yⱼ)."
                    + " In the original coordinates the fixed phase is (π,−π,0). Number the"
                    + " parameters as (w_c,w₁,w₂,w₃,x₁,y₁,x₂,y₂,x₃,y₃). The finite-node"
                    + " evaluations are real analytic in h through zero.")),
                Paragraph(Text(
                    "The limiting rule p_* has weights (2/7,1/3,1/3,1/21) and pair parameters"
                    + " (2π/3,1),(−2π/3,1),(0,√7). The coordinate triples at these nodes are"
                    + " (2,0,0),(−1,√3/2,1/2),(−1,−√3/2,1/2),(2,0,7/2). They give"
                    + " M_*=(1,0,0,1/2,2,0,0,1/2,0,3/4), the independent uniform-normal moment"
                    + " vector. The derivative J of F₀ is annihilated by the functional L given"
                    + " by P²+2PZ−P+4Q²−4Z−2. Deleting the mass row and x₃ column gives a minor"
                    + " of absolute value 7√21/8. Its kernel is spanned by"
                    + " k=(0,√21/21,−√21/21,0,√7/7,−√21/7,√7/7,√21/7,1,0). Indeed L(f) has value"
                    + " and gradient zero at the three pair nodes and value zero at the corner."
                    + " Its pair Hessians in (x,y) have off-diagonal entries −6√3 and 6√3 and"
                    + " zero diagonal at the first two nodes, and diagonal (36,0) at the last."
                    + " Each contributes 12/7 to the weighted second derivative in direction k,"
                    + " giving L F₀″[k,k]=36/7.")),
                Paragraph(Text(
                    "Let Π omit the mass row and solve ΠF_h(p_*+u+b k)=ΠM by the implicit"
                    + " function theorem for u with x₃ increment zero. The remaining scalar"
                    + " equation is g(h,M,b)=L(F_h(p_*+u+b k)−M)=0. At the base u_b=0, g_b=0 and"
                    + " g_bb=36/7. The unique nearby minimizer b_*(h,ΠM) is smooth and"
                    + " D(h,M)=−g(h,M,b_*) is the local signed height. When D≥0, strict"
                    + " convexity and positivity of g at the endpoints of a small fixed interval"
                    + " around b=0 give a root by continuity. All weights stay positive. The"
                    + " missing mass equation follows because the mass coefficient of L is −2."
                    + " At the base D_M=L and D_h=−L(∂_h F_h(p_*)|₀). Reflection x→−x, with"
                    + " interchange of the first two pairs, fixes p_*, sends k to −k and acts as"
                    + " Q→−Q on the rows. Uniqueness of the projected solution and critical"
                    + " point implies that D is even under this reflection, with b_*=0 for"
                    + " symmetric targets.")),
                Paragraph(Text(
                    "At h=0 put a=exp(−V/2) and s=−a for the shifted Gaussian target. Its"
                    + " moment vector is"
                    + " (1,2s,sβ,1/2,2+2s⁴,2βs⁴,(1−β²)s,[1−(1−4β²)s⁴]/2,s(3β−β³)/2,3/4). The β=0"
                    + " vector has a symmetric exact rule near p_*. Put A=2(1−s²)², d=2−2s,"
                    + " B=A/d, c=3/2+d²/A, and p=2s−B=s³+s²+s−1. Give the corner mass 1/c. Use"
                    + " the two pairs (±arccos(p/2),1) with equal masses totaling u=2/(s²+2s+3),"
                    + " and the pair (0,√(2c)) with mass v=1/[2c(c−1/2)]. Then u+v+1/c=1, E"
                    + " Z=1/2 and E Z²=3/4. On the nodes P=2s+B(Z−3/2+c I_c), where I_c is the"
                    + " corner indicator. This gives E P=2s, Cov(P,Z)=0 and Var(P)=A. The odd"
                    + " rows cancel and E Q²=u(1−p²/4)=(1−s⁴)/2. Symmetry places this rule at"
                    + " the critical point, so D(0,M(0,V,0))=0.")),
                Paragraph(Text(
                    "The even offset in M(0,V,β) from the β=0 vector changes only PZ and Q²"
                    + " by −sβ² and 2s⁴β². Its L-value is (2a+8a⁴)β² and its norm is O(aβ²). The"
                    + " odd offset has norm O(a|β|(1+β²)). At any symmetric point the first"
                    + " derivative of D in an odd direction vanishes. The β=0 vector is O(a)"
                    + " from M_*. Smoothness and D_M=L at the base now give"
                    + " D(0,M(0,V,β))=(2a+8a⁴)β²+O(a²β²(1+β²)²). This is nonnegative uniformly"
                    + " for |β|≤√V and all large V since a(1+V)²→0.")),
                Paragraph(Text(
                    "For the h derivative, the pointwise first derivatives of (P_h,Q_h,Z_h)"
                    + " at zero are (−P y²/8,−Q y²/24,−y⁴/24). Thus ∂_h L(f_h) at zero equals"
                    + " −y⁴sin²x/3−5y⁴cos x/12+y⁴/6−y²cos²x+y²cos x/4. Its mean at p_* is −1 and"
                    + " its independent uniform-normal mean is −1/2. Taylor remainders for all"
                    + " target rows are bounded in mean by O(h²) uniformly in β, using fixed"
                    + " standard normal moments of y. The first derivatives converge uniformly"
                    + " to their independent values by the Fourier-polynomial estimate."
                    + " Smoothness of D gives D(h,M(h,V,β))−D(0,M(0,V,β))=h(1/2+o(1)) jointly as"
                    + " h→0 and V→∞. This gives D>0 for all sufficiently small positive h and"
                    + " sufficiently large V with no relation between the rates. The root gives"
                    + " the required short-frequency rule.")),
                Paragraph(Text(
                    "To cover all large covariances, take a common small h₀>0 and large V₀"
                    + " for both constructions. When the minimum measured variance is less than"
                    + " h₀, a minimizing frequency is primitive because doubling multiplies its"
                    + " positive variance by four. Permutations and sign put it into one of the"
                    + " two charts. The trace formulas then give V≥V₀ once λ_max(C) is at least"
                    + " max(6V₀+h₀/2,2V₀+3h₀/2). For minimum measured variance at least h₀,"
                    + " apply the fixed-floor seven-path result above. The theorem leaves the"
                    + " general bounded intermediate-dispersion region open.")),
                Paragraph(Text(
                    "The exterior result also gives the sharp count on the rank-one boundary."
                    + " Let C be rank one on the zero-sum plane and let C_ε=C+εΠ_H, where Π_H is"
                    + " the orthogonal projection onto that plane. For λ_max(C)≥R, each C_ε has"
                    + " a seven-path positive rule. The product of the seven-node torus and the"
                    + " closed weight simplex is compact. All measured Gaussian moments and all"
                    + " finite-rule evaluations are continuous, so a convergent subsequence"
                    + " gives a rule of length at most seven for C. Discard zero weights and"
                    + " combine coinciding nodes. Writing Θ=Y v for a nondegenerate scalar"
                    + " Gaussian Y, the binary box frequencies reduce to the distinct elements"
                    + " of 0,±v₁,±v₂,±v₃. Their exponential functions are linearly independent,"
                    + " by differentiation of a vanishing linear combination or the Vandermonde"
                    + " determinant. If these seven frequencies are distinct the same rank bound"
                    + " forces exactly seven paths.")),
                Paragraph(Text(
                    "A collision for a nonzero rank-one shape occurs only when two"
                    + " coordinates of v coincide or one is zero. Indeed opposite equal moduli"
                    + " force the third coordinate to vanish because Σvᵢ=0. Up to scaling and"
                    + " permutation the two types are (1,1,−2) and (1,−1,0). Their restricted"
                    + " binary box frequencies are consecutive integer intervals of lengths r=5"
                    + " and r=3 respectively. Both types have exact length r at every positive"
                    + " variance. Use an abstract basis e₀,…,e_(r−1) with inner product"
                    + " ⟨eᵢ,eⱼ⟩=E[exp(i(j−i)Y)], taking the inner product linear in its second"
                    + " argument. This Toeplitz Gram matrix is positive definite by exponential"
                    + " independence and positive density. The shift eⱼ↦e_(j+1) for j<r−1 is"
                    + " isometric by Toeplitz symmetry and extends to a unitary U on the"
                    + " r-dimensional space by choosing a unitary between the one-dimensional"
                    + " complements. Since Uʲe₀=eⱼ for j<r, the spectral measure of U at e₀"
                    + " matches the moments of Y at every integer frequency between −(r−1) and"
                    + " r−1. The vector e₀ is cyclic, so the spectral measure has exactly r"
                    + " positive masses. Lift its angles along the integer zero-sum direction."
                    + " This matches every observed character, and the Gram matrix forces"
                    + " minimality.")))),
            new DocumentBlock.Section(H("Seven optimal paths with two equal marginal variances"), Blocks(
                Paragraph(Text(
                    "Let Θ be a centered Gaussian on the zero-sum plane with marginal variances (v₀,v₀,h). Its pair"
                    + " covariances in the order (12,13,23) are h/2−v₀,−h/2,−h/2. The eigenvalues on the plane are"
                    + " 2v₀−h/2 and 3h/2. For v₀>0 and 0<h<4v₀, the fixed three-window process has a deterministic"
                    + " record with exactly seven paths, the minimum. Coordinate permutations cover every positive"
                    + " planar covariance with two equal marginal variances. The rank-one endpoints h=0 and h=4v₀ have"
                    + " minima three and five respectively by the earlier result.")),
                Paragraph(Text(
                    "Write a=exp(−v₀/2) and b=exp(−h/2), so 0<a<1 and a⁴<b<1. Put (x,y,z)=(cos Θ₁,cos Θ₂,cos Θ₃),"
                    + " P=x+y and Q=x−y. The interchange of Θ₁ and Θ₂ makes Q orthogonal to 1,z,P. Their moment matrix"
                    + " M has rows (1,b,2a), (b,(1+b⁴)/2,a(1+b²)), (2a,a(1+b²),1+a⁴+b+a⁴/b). The remaining diagonal is"
                    + " E Q²=1+a⁴−b−a⁴/b. These formulas follow from cos(2Θᵢ)=2cos²Θᵢ−1 and cos(Θᵢ−Θⱼ)=2cosΘᵢ"
                    + " cosΘⱼ−cosΘₖ. The quadratic cosine moments and inversion symmetry therefore determine all"
                    + " nineteen observed characters. The functions 1,x,y,z are independent by Fourier independence on"
                    + " the zero-sum plane and positivity of the Gaussian density, so their Gram matrix is positive"
                    + " definite.")),
                Paragraph(Text(
                    "Take the fixed corner (x,y,z)=(−1,−1,1) with vector c=(1,1,−2)ᵀ in the basis (1,z,P) and Q=0."
                    + " Subtract its weight w=1/(cᵀM⁻¹c)>0. Cauchy–Schwarz in the M inner product gives w≤1, with"
                    + " equality only if c=M(1,0,0)ᵀ. The latter would give b=1, so w<1. The normalized residual"
                    + " N=(M−wccᵀ)/(1−w) is positive semidefinite of rank two, as follows by conjugating the"
                    + " subtraction by M^(−1/2). With indices starting at zero put u=N₀₁, v=N₁₁−u²,"
                    + " W=(1+a⁴−b−a⁴/b)/(1−w). The sign certificate below gives v,W>0. Thus the residual relation is"
                    + " P=p+qz where q=(N₁₂−uN₀₂)/v and p=N₀₂−qu. In the basis (1,z−u,Q) the residual Gram matrix G is"
                    + " diag(1,v,W).")),
                Paragraph(Text(
                    "Put d=W/v. Use multiplication matrices J for z and K for Q with rows"
                    + " J=((u,v,0),(1,A,dB),(0,B,D)) and K=((0,0,W),(0,dB,d(D−u)),(1,D−u,E)). Both are G-self-adjoint"
                    + " and their commutator kills the first basis vector e₀. A G-skew-adjoint matrix killing e₀"
                    + " vanishes if its (2,1) entry vanishes. That entry is e+dB²−BE where e=(D−A)(D−u)−v. For B>0 set"
                    + " E=e/B+dB.")),
                Paragraph(Text(
                    "The torus equation is (1+z)Q²=g(z) with g(z)=(1−z)(2(1+z)−(p+qz)²)=g₀+g₁z+g₂z²+ℓz³. Put"
                    + " T=g₀+g₁u+g₂(u²+v)+ℓ(u³+2uv) and U=g₁+g₂(u+A)+ℓ(u²+uA+A²+v). Substitution into [(I+J)K²−g(J)]e₀"
                    + " gives successively D=(T+ℓAv)/W−1, n=B²=[U−W−d(1+A)(D−u)−de]/[d(d−ℓ)], and"
                    + " F(A)=n[d(1+2D−u)−ℓ(u+A+D)−g₂]+(1+D)e=0. Expanding after the substitutions for D and n shows F"
                    + " is affine in A. Set A=−F(0)/(F(1)−F(0)) on the parameter set where the elimination has nonzero"
                    + " denominators.")),
                Paragraph(Text(
                    "The rational sign calculation uses the following explicit coefficient test. Reduce the"
                    + " rational functions 1−w,v,W,A,D,n and the two determinants Δ±=(1±D)[(1±u)(1±A)−v]−(1±u)dn in"
                    + " Q(a,b). Factor their numerators and denominators over Q. For each factor f, substitute"
                    + " a=st,b=t⁴ and write the result as Σcᵢⱼsⁱtʲ of coordinate degrees m and n₀. The coefficients"
                    + " after s=X/(1+X), t=Y/(1+Y) and clearing denominators are Σ_{i≤k,j≤l} cᵢⱼ binom(m−i,k−i)"
                    + " binom(n₀−j,l−j) in position (k,l). A nonzero array of one weak sign has strict sign on"
                    + " 0<s,t<1. Each denominator factor passes this test, as does each numerator factor for"
                    + " 1−w,v,W,n,Δ−. For Δ+ one irreducible degree-seven numerator factor occurs squared, and all"
                    + " other factors pass. As a check, the numbers of nonzero coefficients across the denominator"
                    + " factors of 1−w,v,W,A,D,n,Δ+,Δ− are, respectively, 65,55,56,249,194,194,194,194. Across the"
                    + " required numerator factors of 1−w,v,W,n,Δ+,Δ− they are 55,90,73,213,30,140, omitting the"
                    + " squared factor of Δ+. Signs of the products can be checked at a=b=1/2. The first, second and"
                    + " third leading minors of I+J at that point are 4637/3152, 31743/68864 and 9/137728. For I−J"
                    + " they are 1667/3152, 35007/68864 and 35007/137728. In particular 1−w,v,W,n and Δ− are positive,"
                    + " Δ+ is nonnegative, and A,D,n extend regularly throughout the parameter domain.")),
                Paragraph(Text(
                    "The same base point has d−ℓ=850/841 and F(1)−F(0)=−4035807/1339600. The parameter set where"
                    + " both are nonzero and Δ+>0 is therefore dense. In the whole connected domain the symmetric"
                    + " conjugate of J is an irreducible tridiagonal matrix since v,W,n>0 and B=√n. Its spectrum is"
                    + " simple and e₀ is cyclic. Continuity and Δ−>0 give I−J positive definite everywhere. The locus"
                    + " I+J positive semidefinite is closed. At a point of that locus at most one eigenvalue vanishes,"
                    + " and Δ+≥0 keeps it nonnegative when the other two stay positive nearby. The locus is therefore"
                    + " also open. It contains the base point, so it is the whole domain. On the dense set the two"
                    + " matrices commute, and cyclicity extends the equation on e₀ to (I+J)K²=g(J).")),
                Paragraph(Text(
                    "On that set the common spectral pairs (zᵢ,Qᵢ) have distinct zᵢ in (−1,1). Their masses are the"
                    + " squared coefficients of e₀ in a G-orthonormal common eigenbasis. Cyclicity makes the masses"
                    + " positive and they sum to one. The identities Je₀=ue₀+e₁ and Ke₀=e₂ reproduce the first and"
                    + " second moments of z,Q and hence of P=p+qz. Set xᵢ=(p+qzᵢ+Qᵢ)/2, yᵢ=(p+qzᵢ−Qᵢ)/2. The"
                    + " polynomial equation implies yᵢ²+(zᵢyᵢ−xᵢ)²/(1−zᵢ²)=1. Choose θ₃ with cosine zᵢ and positive"
                    + " sine and θ₂ with cosine yᵢ and sine (zᵢyᵢ−xᵢ)/sin θ₃. Then θ₁=−θ₂−θ₃ has cosine xᵢ. Use each"
                    + " of these three phases and its conjugate with half the corresponding residual mass times 1−w,"
                    + " plus the original corner with weight w. Distinct zᵢ and the interior sine give seven distinct"
                    + " paths.")),
                Paragraph(Text(
                    "Compactness of the product of seven tori and the closed weight simplex gives a limiting rule"
                    + " at each exceptional parameter. Its phases and masses match all of the observed characters by"
                    + " continuity. The seven distinct binary-box frequencies on the plane give a rank-seven Gram"
                    + " matrix by independence of characters and Gaussian positivity. Each path contributes rank one."
                    + " The rank forces seven distinct positive paths even in the limit.")),
                Paragraph(Text(
                    "For a neighborhood at a parameter of the dense set, start with nearby normalized even moment"
                    + " data and subtract the corner with its full inverse Gram weight. The residual is positive of"
                    + " rank three and its Gram matrix in (1,z,Q) remains positive definite. Center z and"
                    + " orthogonalize Q, writing Q=Q̃+ν+γ(z−u), so G=diag(1,v,W) in the new basis. Express P as a"
                    + " linear combination of 1,z−u,Q̃ using the residual relation. Keep the same J,K forms for z,Q̃"
                    + " and substitute their affine combinations Q_op,P_op in the Cayley equation. The unknowns"
                    + " (D,E,B,A) are fixed by the three coordinates of [(I+J)Q_op²−(I−J)(2(I+J)−P_op²)]e₀ and the"
                    + " (2,1) commutator entry. At the symmetric solution eliminating D,E and B² gives the successive"
                    + " pivots W,−B,d(d−ℓ),F(1)−F(0) after the invertible substitution B↦B² and multiplying the last"
                    + " reduced equation by B. All are nonzero. The implicit function theorem preserves the positive"
                    + " Gram matrix, simple interior spectrum and positive masses in an open neighborhood. It"
                    + " therefore gives seven paths for every nearby positive planar Gaussian covariance. The"
                    + " three-distinct-variance region outside the established neighborhoods and dispersion regimes"
                    + " remains open.")))),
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
            new DocumentBlock.Section(H("Seven optimal paths on the independent-pair covariance boundary"), Blocks(
                Paragraph(Text(
                    "Let Θ₁ and Θ₂ be independent centered Gaussians with attenuations A,B∈(0,1), "
                    + "and let Θ₃=−Θ₁−Θ₂. There is an exact seven-path rule for the nineteen fixed-schedule "
                    + "characters. The zero phase carries its maximal inverse-Gram mass "
                    + "1/[1+2/(1+A)²+2/(1+B)²+2(1−A)(1−B)/((1+A)(1+B)(1+A²B²))]. "
                    + "The remaining nodes form three conjugate pairs. A positive definite seven-feature Gram "
                    + "forces at least seven paths. Permuting coordinates covers every zero pair covariance.")),
                Paragraph(Text(
                    "In the even Gram use coordinates 1, x−A, y−B, z−Bx−Ay+AB for x,y,z the three cosines. "
                    + "Independence gives a diagonal Gram. Substitute the zero-anchor orthogonality plane "
                    + "into the Cayley cubic x²+y²+z²−2xyz−1 and the equality of even and odd inverse-kernel "
                    + "diagonals. The resultant factors into two cubics over Q(A,B). For one factor, "
                    + "positive-discriminant and endpoint sign certificates keep all three roots in (−1,1), "
                    + "using the exact seed A=3/4 and B=2/3. The seed also has a nonsingular even-moment "
                    + "Jacobian and therefore a local continuation off the independent boundary.")),
                Paragraph(Text(
                    "On a dense regular parameter set, the reduced elimination relation gives rational "
                    + "lifts y,z from each cubic root. Exact polynomial remainders verify the Cayley identity "
                    + "and pairwise even inverse-Gram orthogonality. Since |x|<1, the identity "
                    + "(z−xy)²=(1−x²)(1−y²) supplies a real product-one phase lift. Whitening the four "
                    + "orthogonal even vectors matches the even Gram with their reciprocal squared norms "
                    + "as masses. The sine-product identities and reflection then match the whole Gram.")),
                Paragraph(Text(
                    "Compactness of the torus and weight simplex extends these rules across the excluded "
                    + "algebraic parameters. Positivity of the limiting seven-feature Gram rules out collisions "
                    + "and vanishing masses. Request #1205 contains the full coefficient data and exact verifier.")),
                Paragraph(Text(
                    "For symmetric continuation with zero fixed, the ten even directions are invertible "
                    + "at every independent-pair covariance. On the regular chart let P be the selected "
                    + "cubic factor of the plane resultant and let S be the complementary cubic. The "
                    + "product of the three intrinsic intersection Jacobians is a nonzero scalar times "
                    + "disc(P)·Res(P,S)/Res(P,L₁), where L₁ is the lifting denominator modulo P. "
                    + "The common vanishing factor in the resultants cancels. The quotient has no zeros "
                    + "or poles at positive finite variances. The product remains nonzero along a "
                    + "convergent subsequence of nodes through each exceptional parameter.")),
                Paragraph(Text(
                    "A first-order variation preserving the even moments preserves the full Gram by "
                    + "conjugation symmetry. Its whitened square matrix of node vectors therefore "
                    + "preserves inverse-Gram column orthogonality to first order. For each pair the "
                    + "zero-anchor plane and the orthogonality to its conjugate confine the variation "
                    + "to two curves on the cosine surface meeting transversely. The angles are fixed "
                    + "to first order, and the outer products of the four independent even vectors "
                    + "then force the mass variations to vanish. The analytic inverse function theorem "
                    + "gives positive seven-path rules on both sides of the entire independent-pair "
                    + "locus. Compact positive variance windows have a uniform open band. "
                    + "Request #1205 gives the exact resultant identity and proof.")),
                Paragraph(Text(
                    "On a dense open portion of the independent-pair locus, the nineteen-moment Jacobian "
                    + "with the central location fixed is invertible. The seven masses and twelve outer "
                    + "angles split into ten even and nine odd directions under conjugation. Rational "
                    + "seed determinants certify both ranks, and the same derivative tests are rational "
                    + "functions of A and B on the cubic and lifting chart. The implicit function theorem "
                    + "permits every sufficiently near target moment vector and any sufficiently near "
                    + "prescribed location for the central node. In particular this gives rules on both "
                    + "signs of the transverse covariance, and choices with no conjugation-fixed node. "
                    + "The existence question for every positive planar covariance remains open.")))),
            new DocumentBlock.Section(H("Seven optimal paths near the rank-one direction (1,2,−3)"), Blocks(
                Paragraph(Text(
                    "Take the rank-one covariance s vvᵀ for v=(1,2,−3) and s>0. "
                    + "The seven feature frequencies restrict along the Gaussian line to "
                    + "the consecutive integers −3 through 3. Put u=cos Y for Y of variance s. "
                    + "The four-node left Gauss–Radau rule at −1 integrates through degree six "
                    + "for the law of u. Lift −1 to the fixed phase (π,0,−π) and the "
                    + "three interior nodes to conjugate pairs. The resulting positive "
                    + "seven-path rule matches the nineteen scheduled moments.")),
                Paragraph(Text(
                    "For the interior Radau roots u₁,u₂,u₃, let a=exp(−s/2). Their sum is "
                    + "(a²−a+1)(a²+a+1)(a⁷−a²+a+1)/2, which is strictly positive at every "
                    + "positive scale. The exact coefficient follows from orthogonality for "
                    + "the law of u weighted by 1+u.")),
                Paragraph(Text(
                    "An annihilator of the ten even derivative rows would restrict along "
                    + "the line to a degree-six polynomial with a simple zero at −1 and "
                    + "three double zeros at the interior nodes. Its restriction therefore "
                    + "vanishes. The three remaining transverse derivative equations have "
                    + "determinant proportional to the Vandermonde product times "
                    + "u₁+u₂+u₃. The determinant is nonzero, so the analytic inverse "
                    + "function theorem yields positive seven-path rules for every "
                    + "sufficiently nearby positive planar covariance. Compact positive "
                    + "scale intervals have a uniform neighborhood width, and coordinate "
                    + "permutations preserve the conclusion. Rank seven gives optimality. "
                    + "The exact certificate is in request #1205.")))),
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
            new DocumentBlock.Section(H("Spectral limit of the prescribed non-Markovian SYK ladder"), Blocks(
                Paragraph(Text(
                    "Zheng, Liu and García-García use a damped sech envelope with rapid cosine "
                    + "oscillation in the Lorentz-bath strong-coupling calculation. Substitute the "
                    + "prescribed two-point functions in their Eq. (17). Two frequency windows "
                    + "around the opposite resonances retain an even and an odd block. The causal "
                    + "Fourier transform decays inversely in frequency, and the transform of the "
                    + "squared sech envelope has exponentially small tails. These estimates give "
                    + "operator-norm convergence of the two-window representation.")),
                Paragraph(Text(
                    "For a=√(3/2)πJ/16 and ℓ=λ/a, the limiting top eigenvalue is the norm of the "
                    + "kernel (24/π²)A_ℓ(t−s) on the measure sech²(t)dt. Here A_ℓ is the "
                    + "autocorrelation of the causal function exp(−ℓt/2)sech(t). The factor "
                    + "24/π² comes from the larger eigenvalue 3/4 of the two-window coupling "
                    + "matrix with diagonal entries 1/2 and off-diagonal entries 1/4. "
                    + "Pointwise strict decrease of the autocorrelation implies strict decrease "
                    + "of the top eigenvalue by its positive Rayleigh maximizer.")),
                Paragraph(Text(
                    "The verified crossing lies in 1.45<ℓ<1.465, giving "
                    + "0.34869<λ/J<0.35231. Expand the autocorrelation integral after the "
                    + "substitution y=exp(−2u), using two positive geometric series in 1−y "
                    + "with explicit tails. Monotonicity in |t−s| sandwiches the kernel by "
                    + "step kernels on intervals of length 1/640 in [−10,10]. A Rayleigh "
                    + "bound gives the lower endpoint and the symmetric Schur test plus a "
                    + "Hilbert–Schmidt tail bound gives the upper endpoint. The verified "
                    + "interval lies below the peak-matched value near 0.3565J.")),
                Paragraph(Text(
                    "At finite carrier ratio B=b/a, the two window multipliers have opposite "
                    + "first-order corrections. The leading correction to the rail vector is odd, "
                    + "so its mixed term with the even limiting top eigenfunction vanishes. "
                    + "The squared norm of the limiting eigenfunction outside the windows "
                    + "is of order B⁻², so the window cutoff contributes at that order. A uniform spectral gap "
                    + "then bounds the effect of the order B⁻¹ operator perturbation on the top "
                    + "eigenvalue by order B⁻² after the cancellation, uniformly on compact "
                    + "intervals of nonnegative ℓ. Derivative convergence gives strict decrease "
                    + "near the limiting crossing. A uniform large-ℓ bound and compact convergence "
                    + "exclude other crossings. Thus the prescribed ladder has a unique nonnegative "
                    + "crossing for sufficiently large B, within order B⁻² of the limiting one.")),
                Paragraph(Text(
                    "An exact even eigenfunction with envelope sech^p would force its causal "
                    + "autocorrelation to be a single exponential by the gamma recurrence. "
                    + "Its exponential decay rate at infinity and right derivative at zero "
                    + "are incompatible with that identity. The spectral proofs and executable "
                    + "crossing certificate for the prescribed functions are in request #1312.")))),
            new DocumentBlock.Section(H("The self-consistent Lorentz-bath SYK crossing"), Blocks(
                Paragraph(Text(
                    "At infinite temperature, fix J, Λ>0 and set b²=μΛ/π. The normalized retarded "
                    + "amplitude f_b obeys the causal Dyson equation f_b′=−(b²d+J²f_b³/4)∗f_b, "
                    + "where d(t)=1/(1+Λ²t²). Each linear resolvent in the nonlinear iteration is "
                    + "a compression of a selfadjoint dilation. This preserves a normalized "
                    + "nonnegative spectral measure. A Volterra estimate makes the iteration "
                    + "converge uniformly on finite intervals to the unique physical solution.")),
                Paragraph(Text(
                    "On each fixed finite time interval, f_b(t)=q(t)cos(bt)+O(b⁻¹). "
                    + "Averaging the causal convolution retains the common carrier frequency "
                    + "in all three factors and gives the coefficient 3/16. The slow amplitude "
                    + "satisfies q′=−(3J²/64)(q³∗q) and q(0)=1, the isolated infinite-temperature "
                    + "equation at coupling √3J/4. Its second and fourth initial derivatives "
                    + "exclude a single sech envelope at every scale.")),
                Paragraph(Text(
                    "Modulated test vectors give a lower limit for the physical ladder norm "
                    + "by the corresponding isolated ladder. Writing c=3J²/64 and η=λ/2, "
                    + "the isolated Dyson equation gives the Rayleigh lower bound "
                    + "3cI/(η+cI), where I is the integral of e^(−2ηt)q(t)⁴ over nonnegative t. "
                    + "This is strictly above one at λ=5√3J/32. At each finite bath coupling "
                    + "the bath spectral density implies absolute continuity of the physical "
                    + "spectral measure, so the damped ladder has a compact Gram representative.")),
                Paragraph(Text(
                    "Increasing the growth rate averages the previous damped causal operator "
                    + "over Cauchy-distributed frequency shifts. Compactness makes the norm "
                    + "decrease strictly. Thus the principal physical eigenvalue crosses one "
                    + "exactly once at a positive growth rate for sufficiently large b, with "
                    + "λ>5√3J/32.")),
                Paragraph(Text(
                    "For an upper spectral bound, take absolute values of the frequency tests "
                    + "because the squared record amplitude has a nonnegative spectral measure. "
                    + "A local root-mean-square average increases their translation correlations "
                    + "by Cauchy–Schwarz. The damped rail multipliers vary uniformly little on "
                    + "short frequency intervals, and the averaged tests give uniformly "
                    + "equicontinuous correlation functions on each bounded window. Vague "
                    + "convergence of the shifted rung measures then gives the upper bound "
                    + "matching the isolated-ladder lower bound. The three-lines theorem "
                    + "gives strict decrease of the isolated spectral norm with damping. "
                    + "Consequently λ/J tends to √3/4 times the isolated quartic crossing "
                    + "at unit coupling. The proofs are in request #1334.")))),
            new DocumentBlock.Section(H("Hidden phases in pure unitary Choi states"), Blocks(
                Paragraph(Text(
                    "On at least three paired sites of local dimensions d_i≥2, let D=∏ᵢd_i. "
                    + "Start with the product of cyclic basis shifts and transpose the all-zero output "
                    + "with its image under those shifts. The resulting permutation unitary fixes the "
                    + "all-zero input. Form the second unitary by reversing the phase of that input. "
                    + "Every other input-output word is orthogonal to the zero branch on each paired "
                    + "site. Tracing out any paired site removes the cross terms. An equal superposition "
                    + "of the zero word and another word gives orthogonal outputs, attaining diamond "
                    + "distance two.")),
                Paragraph(Text(
                    "Each normalized Choi vector differs from the product shift vector by four "
                    + "computational product terms. Every regional marginal has rank at most five "
                    + "and an eigenvalue at least (1−2/D)². Its entropy is at most 4(1+log D)/D, "
                    + "which bounds the Choi conditional mutual information by 8(1+log D)/D. "
                    + "This implies uniform exponential decay in the buffer length and still forces "
                    + "worst-case diamond error at least one from the exact proper paired data.")),
                Paragraph(Text(
                    "Conversely, two pure Choi states with the same proper marginals can differ by "
                    + "phases on branches that are orthogonal at each paired site, by the generalized "
                    + "Schmidt decomposition of Feng, Duan and Ying. On any full nonempty tripartition "
                    + "the conditional mutual information is at least the Shannon entropy of the "
                    + "branch masses. For unitary channels at diamond distance Δ, the numerical range "
                    + "bounds the largest branch mass by 1−(1−√(1−Δ²/4))/D. Thus the conditional "
                    + "mutual information is at least h((1−√(1−Δ²/4))/D), with h the binary entropy "
                    + "in nats. At maximal distance this makes the order (log D)/D necessary. "
                    + "The proof and formalization target are in request #1340.")))),
            new DocumentBlock.Section(H("Fixed-order realizability of finite spacetime records"), Blocks(
                Paragraph(Text(
                    "The complex correlators of a trace-one event tensor admit a specified order "
                    + "exactly when the ordered shared-ancilla amplification is contractive. A finite "
                    + "test size follows by compressing the shorter coefficient span at each cut. "
                    + "An equivalent history Gram test constructs compatible channels and hidden memory.")),
                Paragraph(Text(
                    "A three-event example passes all scalar interferometric tests and has maximally "
                    + "mixed product pair marginals. A shared qubit detects incompatibility even with "
                    + "mixtures of definite orders. The criterion uses the event order and finite "
                    + "correlators. A calibrated clock or energy model enters through additional "
                    + "physical assumptions. Request #2025 gives the proof and Lean targets.")))),
            new DocumentBlock.Section(H("Input memory witnessed by two-event records"), Blocks(
                Paragraph(Text(
                    "With input memory dimension r and event dimension d, the largest singlet score is "
                    + "the maximum of [x/r+(r−1/r)sqrt(x)+sqrt(r(d−r)(1−x))]/d over 0≤x≤1. "
                    + "Allowing an extra free classical label yields the exact isotropic threshold. "
                    + "For a specified record the minimum total input dimension is an exact "
                    + "rank minimization over compatible extended combs.")),
                Paragraph(Text(
                    "A protected copy of the input reduces the memory of a diagonal auxiliary record "
                    + "to the complex positive semidefinite rank of its probability matrix. The trine "
                    + "record requires a qubit or three orthogonal classical labels. This measures "
                    + "hidden state dimension. A physical reset requires a specified register and "
                    + "side information. Request #2027 gives the proofs and Lean targets.")))),
            new DocumentBlock.Section(H("Completeness bounds for a two-qubit spacetime family"), Blocks(
                Paragraph(Text(
                    "For Lie's one-coherence family a rational trace sum of squares certifies completeness "
                    + "through 0.9026213794. A witness with fourteen local ancillary levels gives the strict "
                    + "upper bound 0.902622827954. With only two distinct Schmidt values, the least threshold "
                    + "is 0.9026796533.")),
                Paragraph(Text(
                    "The unrestricted test reduces exactly to bipartite contractions with one isometric block. "
                    + "The comparison preserves the input contraction defect and uses twice the local ancillary "
                    + "dimension. Request #2026 gives the proof, certificates and Lean targets.")))),
            new DocumentBlock.Section(H("Hidden process differences under two local observations"), Blocks(
                Paragraph(Text(
                    "A channel family with common output dimension d can hide at most d²−d independent Hermitian "
                    + "output differences under a bipartite isometric encoding. The differences are evaluated at the "
                    + "same input and spanned over all input operators. A maximal matrix-rank code vector gives "
                    + "an injective map into the joint range of the two local observations.")),
                Paragraph(Text(
                    "At equality the code admits an orthonormal basis with pairwise orthogonal supports on each "
                    + "share. The channel family can attain this capacity exactly when its output populations "
                    + "agree in some common orthonormal basis. The criterion applies to families of nonunital "
                    + "channels. A qutrit example at the dimension bound fails the criterion even though it "
                    + "contains no fully hidden logical qubit.")),
                Paragraph(Text(
                    "For qutrit outputs encoded into two qubits, the two local observations can hide the channel "
                    + "family exactly when the whole difference space is real symmetric in one orthonormal qutrit "
                    + "basis. A maximally entangled excluded line gives a five-dimensional hidden space. Every "
                    + "other excluded line gives a two-dimensional hidden space. Request #1975 records the "
                    + "proofs for these two encoding regimes.")),
                Paragraph(Text(
                    "For a five-dimensional hidden space with qutrit output, an arbitrary "
                    + "finite bipartite encoding exists exactly in three cases. The visible "
                    + "orthogonal complement can contain a full diagonal algebra or be "
                    + "spanned by a rank-one POVM of four effects. The third case is the "
                    + "traceless real symmetric hidden space in an orthonormal basis. "
                    + "The minimum required dimension on each share is two for the real "
                    + "symmetric case, three for the diagonal algebra, and four for the "
                    + "remaining rank-one POVM case.")),
                Paragraph(Text(
                    "Maximal-rank cross terms produce two simultaneously diagonal code "
                    + "matrices. Their diagonal ratios either force a diagonal encoding, "
                    + "or split the supports into two sectors. In the latter case the "
                    + "third matrix is diagonal by blocks or swaps them. The swap gives "
                    + "the two-qubit symmetric subspace with a fixed spectator state. "
                    + "A five-dimensional family with prescribed coherence phases is "
                    + "maskable only at two cycle phases. Its rational counterexample "
                    + "passes the embedded-qubit obstruction. Request #1975 and the "
                    + "Mondal et al. Library entry give the classification and certificates.")))),
            new DocumentBlock.Section(H("Limits of three-party purity tests for four-party records"), Blocks(
                Paragraph(Text(
                    "Two-copy swap measurements give marginal purities. After including a purifier, the "
                    + "four-party purity hull is strictly contained in the polytope given by every three-party "
                    + "coarsening and the full five-party shadow inequalities. An explicit rational point "
                    + "passes all ten coarsenings and the shadow inequalities. Audenaert's two-norm inequality "
                    + "excludes a neighborhood of the point, and fifteen active constraints give a linear "
                    + "inequality with a certified gap of at least 1/25.")),
                Paragraph(Text(
                    "For every point in the linear entropy hull, τ_A + τ_ACD − τ_AC − τ_AD ≤ τ_AB. "
                    + "The coefficient 1 is optimal. For finite states the optimal coefficient at fixed ranks "
                    + "b of the B marginal and r of the global state is 1−1/(br). "
                    + "The proof bounds overlaps between pairs of pure states using partial traces and exterior squares. "
                    + "A rational point passes the grouped and shadow tests with τ_AB=0 and a left-hand side of 2/5.")),
                Paragraph(Text(
                    "For five pure parties with all one-party purities tending to zero, the possible "
                    + "limits of the ten pair purities p_ij satisfy exactly Σ_{i<j} √p_ij ≤ 1. "
                    + "Spectral projections of different pair marginals become orthogonal on the state. "
                    + "Locally labelled superpositions of GHZ partition states realize every allowed limit. "
                    + "The corresponding face of the closed convex hull is the simplex Σ_{i<j} p_ij ≤ 1.")),
                Paragraph(Text(
                    "The five-party partition polytope has 52 vertices and 1,463 facets in 43 permutation orbits. "
                    + "Two independent exact enumerations agree on the facet rows. The symmetric facet "
                    + "Σ_i p_i − Σ_{i<j} p_ij ≤ 1 holds in every finite dimension by measuring local eigenbases "
                    + "and bounding the single and double collision probabilities.")),
                Paragraph(Text(
                    "For every five-party pure state in finite local dimensions, Σ_i p_i plus the sum of off-cycle "
                    + "pair purities minus three times the sum of on-cycle pair purities is at most three. "
                    + "Refining each local two-copy swap by equality in its marginal eigenbasis gives three outcomes. "
                    + "Squared matrix entries and an integer inequality on the 122 even outcomes give the proof. "
                    + "The symmetric and cycle inequalities define 13 facets of the closed quantum purity hull.")),
                Paragraph(Text(
                    "Seven further permutation orbits, comprising 310 facets, follow from conditioning local "
                    + "swaps. A symmetric swap outcome lifts a four-party pure-state inequality by replacing "
                    + "each purity p_S with p_S+p_{SB}, where B is the measured site. Separable two-copy effects "
                    + "also transfer polarized three-party inequalities. Exact certificates give the supporting "
                    + "hyperplanes and the ranks of their tight partition signatures.")),
                Paragraph(Text(
                    "The distinguished-party inequality Σ_{i<j} p_ij ≤ 1 + Σ_i p_i + 4p_D holds when the "
                    + "reduction obtained by tracing out D is a convex mixture of states separable across "
                    + "any two-against-two cut and states with positive partial transpose across at least "
                    + "two distinct bipartitions. In the polarized two-copy expression, separate partial "
                    + "transposes of the two inputs give nonnegative terms for pairs supported on different "
                    + "cuts. Request #1977 gives the exact identities and the proof for pairs on a common "
                    + "separable cut.")),
                Paragraph(Text(
                    "Five-party pure states with at most five nonzero amplitudes in an orthonormal product basis "
                    + "have purity vectors in the partition polytope. For six parties a four-amplitude state "
                    + "violates a partition facet by 1/4. Request #1977 gives the constructions, proof scopes "
                    + "and exact certificates.")),
                Paragraph(Text(
                    "On a face where one cut has purity one, the hull is the convex hull of products of "
                    + "the smaller purity vectors on its two blocks. A purity defect at most δ implies "
                    + "distance at most 2√δ in the supremum norm to that face. The binary purity vectors "
                    + "in every party count are exactly the partition signatures obtained by products of "
                    + "generalized GHZ states in the large local dimension limit. Request #1977 gives "
                    + "the proofs and the exact arithmetic certificate.")))),
            new DocumentBlock.Section(H("Conditional information cost of hidden channel separation"), Blocks(
                Paragraph(Text(
                    "For arbitrary channels of input dimension D sharing the normalized paired Choi "
                    + "marginals AB and BC, the maximum of the two conditional mutual informations "
                    + "is at least (log 2 − h(1/2 + Δ/4))/D. Here h is binary entropy in nats and Δ "
                    + "is the unhalved diamond distance. The CMI of the mean Choi state and the Holevo "
                    + "information of the channel label sum to the average conditional mutual information. "
                    + "A filter on the Choi input reference runs the optimal channel test with probability "
                    + "1/D under either hypothesis.")),
                Paragraph(Text(
                    "A marked input with opposite parity biases attains the bound at every distance "
                    + "and preserves all proper paired marginals. On a chain of local input dimension d "
                    + "with CMI bounded by a fixed multiple of exp(−κ|B|), the largest diamond separation "
                    + "hidden from all exact proper paired marginals decays at rate (κ−log d)/2 for κ>log d. "
                    + "At κ=log d the separation stays constant in the chain length. For κ<log d the "
                    + "maximal distance two is attained on sufficiently long chains. "
                    + "Request #1932 gives the proof, the correction for unequal marginals and the Lean targets.")))),
            new DocumentBlock.Section(H("Global channel ambiguity from short Choi windows"), Blocks(
                Paragraph(Text(
                    "Suppose only the exact contiguous paired Choi windows of length k on n sites "
                    + "are observed. For a pair sharing these windows, the label information in "
                    + "the full Choi state is at most the sum of n−k conditional mutual informations "
                    + "across buffers of length k−1. Strong subadditivity bounds each increase "
                    + "of the prefix Holevo information. Filtering the Choi input reference converts "
                    + "the bound to one on the hidden diamond distance.")),
                Paragraph(Text(
                    "A matching exponential obstruction uses a prefix flag recording whether "
                    + "all preceding input marks matched. A fully marked input activates the "
                    + "parity bias of the final k+1 outputs. Every observed window omits a parity "
                    + "bit. A recorded prefix flag in the buffer screens its two sides, and a "
                    + "buffer wholly in the suffix has conditional mutual information bounded "
                    + "by the divergence from the unbiased channel. If k/n tends to α, the exact "
                    + "exponential rate above the threshold is (κα−log d)/2 for CMI decay "
                    + "exponent κ and local input dimension d. Below threshold a fixed positive "
                    + "distance persists. Request #1933 records the proof, the empty-buffer "
                    + "case and the logarithmic gap for binary outputs.")),
                Paragraph(Text(
                    "With local output dimension at least four the sharp order is "
                    + "min{1, sqrt((n−k)dⁿ exp(−κk))}. The two input flags at each site "
                    + "record a match from the left and a match from the right. On the "
                    + "active branch the remaining output bit participates in a matching "
                    + "of distance-k pairs. A buffer of size |B| can have at most "
                    + "max(k−|B|,0) pairs connecting its two sides. The marked input "
                    + "reveals order n−k independent parity samples. The logarithmic "
                    + "transition in window length is centered at (n log d+log n)/κ "
                    + "when (log d)/κ is strictly between zero and one. A rare-bit encoding "
                    + "uses four output symbols, and a code based on the order of the flags "
                    + "uses three when κ < 3 log d. Request #1934 gives the proof and the "
                    + "output-dimension boundary.")))),
            new DocumentBlock.Section(H("Trace-distance errors in local Choi windows"), Blocks(
                Paragraph(Text(
                    "Local trace-distance error enters the Holevo chain through the label "
                    + "information of each window. The telescopic relative-entropy bound "
                    + "keeps that term linear in the measured error, and the Choi filter "
                    + "keeps the input dimension inside the square root in the resulting "
                    + "quantum diamond estimate.")),
                Paragraph(Text(
                    "For classical channels with exact Markov Choi laws, the largest diamond "
                    + "distance hidden by half trace error ε on k-site windows has order "
                    + "min{1, dⁿ(n/k)ε} with five output symbols. Conditional stitching gives "
                    + "the upper bound. The recorded prefix and suffix flags allow independent "
                    + "rare output bits to distinguish the channels on the marked input. "
                    + "Positive CMI adds a separate Hellinger term to the classical estimate.")),
                Paragraph(Text(
                    "For quantum outputs, two weak entangled links and a controlled phase "
                    + "on the middle site give a three-site exact Markov pair. The two-site "
                    + "windows differ at order t³ and the replacer channels at order t². "
                    + "The exact noise exponent for arbitrary mixed pairs remains open. "
                    + "Request #1936 gives the proofs and Lean targets.")),
                Paragraph(Text(
                    "For pure exact Markov states with maximum marginal error ε in half trace "
                    + "distance, the global half trace distance is at most 9ε^(2/3) in all "
                    + "dimensions. The weak-link pair attains the exponent. The local errors "
                    + "control the marginal root fidelities of the component discarded by both "
                    + "link projections. Product domination and the relative entropy chain rule "
                    + "bound its amplitude. The result includes different reduced supports. "
                    + "Request #1937 records the proof.")),
                Paragraph(Text(
                    "Exact Markov states with the same B marginal have the sharp two-thirds inverse exponent. "
                    + "For fixed endpoint dimensions at least two, the constant is uniform in the middle dimension "
                    + "and shared spectrum. The two conditional links commute across modular frequencies inside "
                    + "each state's own decomposition. A cutoff on the total frequency bounds the global tail, "
                    + "and choosing the multiplication order in each band controls the retained difference. "
                    + "Local dephasing of the weak-link pair gives a mixed witness. "
                    + "Request #1939 records the proof.")),
                Paragraph(Text(
                    "When the middle marginal varies, let δ be its half trace distance and let h be the "
                    + "Hilbert–Schmidt distance between the square roots of the two middle marginals. "
                    + "With fixed endpoint dimensions, the global half trace distance has upper bounds of order "
                    + "ε^(2/3) + √δ and ε^(2/3) + h√(1+log₊(1/h)), uniformly in the middle dimension. "
                    + "The trace-distance bound compares reciprocal spectral products by a commutator on a direct sum. "
                    + "The root term is zero at h = 0. The bounds include singular and noncommuting "
                    + "middle marginals with different supports. For the root-distance bound, "
                    + "consecutive bands are grouped before comparing the two spectral bases. "
                    + "A Hilbert–Schmidt square estimate controls the sum of spectral switches. "
                    + "Grouping frequency triangles before taking the trace norm gives another root term "
                    + "h(1+log(2+log₊(1/h)))² in the upper bound. A nine-dimensional middle system shows "
                    + "that a term of smaller order than h cannot suffice alongside ε^(2/3). For rank-one "
                    + "middle reflections of a product sector, including independent direct sums, a term "
                    + "of order h suffices. A common Markov product eigenbasis also gives the two-thirds bound at fixed dimensions, "
                    + "even with different middle weights and tensor layouts. Request #1942 records the proofs.")),
                Paragraph(Text(
                    "If every Markov sector of both states has a one-dimensional tensor factor, "
                    + "the global half trace distance is at most 3 dim(B) times the maximum "
                    + "observed error. The sector decompositions and their left or right "
                    + "orientations may differ. This gives linear stability for all exact "
                    + "Markov states when dim(B) is at most three. With both endpoints "
                    + "nontrivial the mixed weak-link example rules out a linear bound "
                    + "starting at dim(B) equal to four. Request #1945 records the proof.")),
                Paragraph(Text(
                    "For dim(B) equal to four the sharp inverse exponent is two thirds "
                    + "for arbitrary exact Markov pairs with nontrivial endpoints. "
                    + "A lower bound on the second middle eigenvalue gives linear stability. "
                    + "Near rank one the centered link observations fix two directions, "
                    + "and either marginal can bound the remaining product-frame phase. "
                    + "The mixed weak-link pair attains the rate. "
                    + "Request #1946 records the proof.")),
                Paragraph(Text(
                    "At arbitrary middle dimension the inverse is linear if each positive-weight "
                    + "Markov sector of each state has a link that commutes with its own factor "
                    + "marginal. Both factors may be nontrivial. The two middle marginals may "
                    + "be singular or noncommuting, and the sectors and commuting sides may differ. "
                    + "The constant depends only on the middle dimension. "
                    + "Request #1948 records the proof.")),
                Paragraph(Text(
                    "At fixed middle dimension d, put n equal to the integer part of √d. "
                    + "The sharp inverse exponent for exact Markov pairs with endpoint "
                    + "dimensions at least two is n/(2n−1). The estimate allows unrelated "
                    + "tensor layouts and differing singular or noncommuting middle marginals. "
                    + "Two filtered ordered products recover the rate, and a reflection "
                    + "across two adjacent anti-diagonals makes it sharp. In particular "
                    + "two thirds holds from dimension four through eight and fails at nine. "
                    + "Request #1951 records the proof.")),
                Paragraph(Text(
                    "Fix both endpoint dimensions at two or larger and start with one Markov product sector on AL and RC. "
                    + "Conjugate the middle by a reflection in any unit vector. Over this class, the sharp "
                    + "dimension-uniform inverse modulus has order √ε/log(1/ε)^(3/2). The upper bound "
                    + "allows arbitrary quantum link states, singular middle marginals and reflected vectors. "
                    + "A logarithmic spectral cutoff uses the small column mass near the cutoff and controls "
                    + "both observable links. The geometric two-antidiagonal example attains the order "
                    + "with binary endpoints. The general dimension-uniform modulus remains open. "
                    + "Request #1951 records the analytic proof and Lean targets.")))),
            new DocumentBlock.Section(H("Lindblad noise and accepted environmental records"), Blocks(
                Paragraph(Text(
                    "The Quantum Nature Import circuit uses a natural unitary, a mirror decoder "
                    + "and Bell postselection. Let n be the natural dimension, δ the diamond "
                    + "distance of the perturbed channel, and pMax the larger acceptance "
                    + "probability. Mirror noise changes the conditional fidelity at most by "
                    + "(1 + 1/n)√n δ/√pMax. Natural-channel noise with the mirror fixed "
                    + "admits the bound δ/(2 pMax).")),
                Paragraph(Text(
                    "A single unitary-jump Lindblad layer after the ideal unitary witnesses "
                    + "the sharp dimension factor in the mirror bound and the sharp inverse "
                    + "acceptance power in the natural-channel bound. When the environment "
                    + "counter misses one jump with probability η, conditioning on no click "
                    + "gives limiting fidelity 2/(2 + η) in both examples. The accepted error "
                    + "depends on the recorded false accepted weight. Request #1940 gives "
                    + "the analytic proofs and Lean targets.")))),
            new DocumentBlock.Section(H("Qubit bare heat from jump records and elapsed time"), Blocks(
                Paragraph(Text(
                    "A qubit with bare energy gap ω has two jump-mode vectors for emission and "
                    + "absorption. Let A and B be their squared norms and c their normalized overlap. "
                    + "All-state unbiased heat scoring fixes the two conditional means when no "
                    + "click has score zero. The detector effect moments reduce optimization "
                    + "over POVMs to optimization over Hermitian score operators on the two-mode span. "
                    + "A projective readout attains the exact minimax infinitesimal variance.")),
                Paragraph(Text(
                    "An available deterministic increment per unit time replaces the two score "
                    + "constraints by their difference. A Sylvester equation for a least favourable "
                    + "mixture of the two jump-mode states gives an attaining score. For a squeezed "
                    + "thermal qubit with fixed positive squeezing, the variance grows as inverse "
                    + "bath occupation with a zero no-click score and has a finite vacuum limit "
                    + "with time compensation. A bound on the allowed increment gives an explicit "
                    + "threshold between these regimes. The inference uses the specified jump "
                    + "generator, bare Hamiltonian and elapsed time. Request #1957 gives the "
                    + "proof, sources and Lean targets.")))),
            new DocumentBlock.Section(H("Timestamped qubit jumps and the retained energy record"), Blocks(
                Paragraph(Text(
                    "Prepare an undriven qubit in an energy eigenstate with equal prior probabilities. "
                    + "An unresolved jump flips the level, with positive known rates A and B. "
                    + "For the net bare-energy change at a known duration, every odd total count "
                    + "gives the same initial-level odds A/B. The optimum squared error based on "
                    + "the count tends to 2ω²AB/(A+B)².")),
                Paragraph(Text(
                    "Complete time stamps determine end parity and the difference between the dwell "
                    + "times in the two parity states. These two statistics determine the posterior "
                    + "net energy. When A differs from B, the optimum squared error decays as "
                    + "t^(−1/2) times an exponential with rate (A+B)/2−√(AB). "
                    + "The elapsed time and the jump rates enter this observation model.")),
                Paragraph(Text(
                    "An encoder that can process the time stamps needs at least three final symbols "
                    + "for vanishing squared error. Three suffice by reporting the nearest of −ω, 0 "
                    + "and +ω to the posterior mean. The optimal three-symbol risk has asymptotic "
                    + "ratio 2√3/π to the full-record risk. The bound counts the final retained "
                    + "symbols and allows working storage during encoding. Request #1959 gives "
                    + "the analytic proofs and Lean targets.")),
                Paragraph(Text(
                    "For every fixed alphabet size k at least three, let f(j)=j tan(π/(2j)). "
                    + "The optimal risk divided by full-record risk tends to 2f(k)/π for odd "
                    + "k and to (f(k−1)+f(k+1))/π for even k. The posterior mean has compulsory "
                    + "limiting decoder levels −ω, 0 and ω. In arcsine coordinates each nonzero "
                    + "quantization cell has a cost determined by its angular width. Convexity "
                    + "gives equal full cell widths on each side and balances the two level "
                    + "counts. The excess ratio is π²/(12k²) to leading order as k grows.")),
                Paragraph(Text(
                    "When clicks are delivered only through time t−d, a known target "
                    + "time t still leaves transition uncertainty in the blind suffix. "
                    + "With shrinking d the optimal k-symbol risk is the ideal k-symbol "
                    + "leading term plus 2ω²ABd/(A+B). At fixed positive finite lag, "
                    + "four symbols attain the limiting transition-noise floor. Three "
                    + "symbols have a positive excess from quantizing four posterior "
                    + "mean atoms.")),
                Paragraph(Text(
                    "With immediate clicks, an exact external window schedule gives "
                    + "a five-state streaming processor with vanishing error. A fixed "
                    + "autonomous finite-state continuous-time processor with common "
                    + "positive transition support has a positive error floor when an "
                    + "odd state is accessible recurrently. The calibrated schedule "
                    + "and the data states are separate resources. Request #1959 "
                    + "gives the observation contracts and proofs.")))),
            new DocumentBlock.Section(H("Bound-energy work on a block-mass observation fibre"), Blocks(
                Paragraph(Text(
                    "Prepare the system independently of the environment. Use the fixed controlled-phase "
                    + "interaction with uniform control populations, a diagonal system Hamiltonian, and "
                    + "environment blocks resolving the identity. The environment output is its block pinching. "
                    + "The interaction commutes with the bare system Hamiltonian. Between uses the protocol "
                    + "allows system-side operations. Products of the environment action along the "
                    + "system record histories lie in the span of the block projections, so the record "
                    + "depends on the initial environment through the block masses p. Uniform superposition "
                    + "on a full set of control labels gives orthogonal Fourier output states and reads out p. "
                    + "The bound-energy work is B(S(Pρ))−B(S(ρ)), where B is the minimum energy at the given entropy "
                    + "over all states of the specified environment Hamiltonian. Zero-mass blocks are omitted "
                    + "from the spectral arrays while the bound-energy curve retains the full Hamiltonian.")),
                Paragraph(Text(
                    "For a fixed pinched output write z_bi for its descending block spectra, padded "
                    + "with zeros, and s_i=Σ_b z_bi. Ky Fan inequalities give λ(ρ)≺s by applying them "
                    + "to the sum of √ρ P_b √ρ. The matching Gram construction puts the i-th "
                    + "eigenvectors of the blocks in one common column, with amplitudes √z_bi. "
                    + "It realizes the prescribed blocks and spectrum s. Thus the minimum input "
                    + "entropy is H(s). The full work interval is [0,M], where M is the compact "
                    + "maximum over the sorted block arrays of B(H(z))−B(H(s)). Interpolating "
                    + "a maximizing lift with its pinched state attains every value.")),
                Paragraph(Text(
                    "For a finite-dimensional trace-preserving conditional expectation E onto a unital *-subalgebra, write "
                    + "the Wedderburn form H=⊕_j(A_j⊗B_j), A=⊕_j(I_(A_j)⊗End(B_j)), with a_j=dim A_j. Using ordinary matrix "
                    + "trace, the observed density state is σ=⊕_j(I_(A_j)/a_j)⊗σ_j with Σ_j Tr σ_j=1. Sort each subnormalized "
                    + "block spectrum λ_i^(j) in descending order and pad with zeros. Group the eigenvalues by multiplicity "
                    + "to obtain g_k=Σ_j Σ_((k−1)a_j<i≤ka_j) λ_i^(j). Every compatible state satisfies λ(ρ)≺g, and one "
                    + "compatible lift attains g. Hence min_(ρ:E(ρ)=σ) S(ρ)=H(g) and max_(ρ:E(ρ)=σ) Tr(ρ²)=Σ_k g_k². The case "
                    + "a_j=1 recovers the fixed-output pinching comparison above.")),
                Paragraph(Text(
                    "Over all density-state estimates t, the exact minimax Hilbert–Schmidt radius is inf_t sup_(ρ:E(ρ)=σ) "
                    + "||ρ−t||_HS=√(Σ_k g_k²−Tr(σ²)), where Tr(σ²)=Σ_j Tr(σ_j²)/a_j. The exact forward relative-entropy loss "
                    + "is inf_t sup_(ρ:E(ρ)=σ) D(ρ||t)=S(σ)−H(g), with D(ρ||t)=Tr ρ(log ρ−log t) on compatible supports and "
                    + "+∞ otherwise. Both have the unique center t=σ. Every compatible ρ satisfies supp ρ⊆supp σ, including "
                    + "singular observed blocks. Use one common log base for S, H and D. A thermodynamic work interpretation "
                    + "requires a specified protocol and side-information model.")),
                Paragraph(Text(
                    "The proof uses Rastegin's partial-trace Ky Fan inequality, an aligned purification attaining g, and "
                    + "the commutant twirl with mean σ for both minimax lower bounds. Massey's conditional-expectation "
                    + "Schur–Horn results give related spectral constraints. Section VII.2 of the recent tomography preprint "
                    + "studies the unobserved degrees of freedom using a two-copy purity relaxation. Publication priority for "
                    + "the combined formulas is unestablished. [Proof and Lean "
                    + "targets](https://github.com/the-omega-institute/trureturing-requests/issues/1790) · [Tomography "
                    + "preprint](https://arxiv.org/abs/2612.06411) · [Schur–Horn background](https://arxiv.org/abs/0712.2246)")),
                Paragraph(Text(
                    "B is constant at the ground energy up to log g, for ground multiplicity g. "
                    + "On the positive-temperature branch its derivative is the temperature and is "
                    + "strictly increasing for a nonconstant Hamiltonian. For equal active block ranks m, "
                    + "H(z)≤H(s)+H(p), H(s)≤log m, and convexity of B give the exact upper endpoint "
                    + "B(H(p)+log m)−B(log m). Uniform spectra within each block attain both entropy "
                    + "bounds. The same finite record can therefore leave a nontrivial interval of work.")),
                Paragraph(Text(
                    "All pure inputs give B(H(p)) minus the ground energy. For a nonconstant Hamiltonian, "
                    + "strict improvement over that value occurs exactly when at least two block masses "
                    + "are positive, some active rank exceeds one, and H(p)+Σ_b p_b log(rank P_b)>log g. "
                    + "When pure outputs lie on the ground plateau, the flat block output and its aligned "
                    + "lift give the improvement. Above the plateau, a small split of one rank-one block "
                    + "spectrum raises output bound energy at positive slope while the input starts at "
                    + "zero right derivative. For a rank-k projection and p_b=rank(P_b)/d, the absolute "
                    + "upper bound k/d is attained exactly when the aligned lift of I/d has entropy at "
                    + "most log(d−k).")),
                Paragraph(Text(
                    "For arbitrary active ranks the search reduces to a single scalar α in [0,1). "
                    + "For each α, let z(α) maximize H(z)−αH(s) over all tables with the prescribed "
                    + "row masses and cell supports. The objective is (1−α)H(z)+αH(block | column), "
                    + "so the maximizer is unique. A small transfer into a missing cell raises it "
                    + "by at least (1−α)ε log(1/ε)+O(ε), so every allowed cell is positive. "
                    + "Stationarity within rows gives z_bi=c_b s_i^α and "
                    + "s_i^(1−α)=Σ_(b:r_b≥i)c_b. The supports are nested, hence the rows are "
                    + "already decreasing. For an upper-endpoint table with positive work and "
                    + "H(z)<log d, take α=B′(H(s))/B′(H(z)), with zero right derivative at entropy "
                    + "zero. This ratio is below one. The directional derivative along every feasible "
                    + "segment in the sorted table domain is zero or negative. Dividing by the output "
                    + "derivative gives the same condition for the concave objective, so the table is "
                    + "its unique maximizer. An output with entropy log d uses α=0, and zero work "
                    + "is attained by every candidate when the range is a singleton. The scalar "
                    + "maximum is attained. For fixed α>0, the stationarity equations are constant "
                    + "on rank intervals and admit a recursion with a monotone initial value. "
                    + "The proof and recursion are in request #1259.")))),
            new DocumentBlock.Section(H("A binary record in an independent-source network"), Blocks(
                Paragraph(Text(
                    "In the Unrelated Confounders network, two independent sources connect Alice and Bob "
                    + "and Bob and Charlie. Bob broadcasts his binary outcome, which selects the outer "
                    + "measurements. Sihag, Patra and Pan ask whether both Bob effects can be separable "
                    + "across the source cut and still produce a nonclassical record.")),
                Paragraph(Text(
                    "Dilate each endpoint's two binary POVMs to two projections on a common space, and "
                    + "purify each source at its Bob leg. The endpoint's two projections decompose into "
                    + "blocks of dimension at most two. Conditional on a block, compress each Bob leg "
                    + "to the corresponding Schmidt support. Both compressed effects stay separable, "
                    + "and the flag weights multiply across the independent sources. For a fixed right "
                    + "mix, the eight-entry left behavior vectors have affine dimension at most seven. "
                    + "Carathéodory reduces the left flag law to eight points. Apply it again with "
                    + "that left law fixed to reduce the right flag law. The resulting local dimension "
                    + "is at most sixteen. The converse realizes the product flags directly. Two-qubit "
                    + "PPT is equivalent to separability, giving a fixed-size polynomial decision problem.")),
                Paragraph(Text(
                    "A one-way Bob measurement with at most two outcomes in its first local step "
                    + "always gives a classical record. For the two possible first-step values, couple "
                    + "the corresponding second-source laws on the broadcast and Charlie's outcome. "
                    + "The only forbidden pair uses the same broadcast and opposite Charlie outcomes. "
                    + "Normalization of Charlie's unconditional marginals bounds each incompatible "
                    + "singleton pair, which is exactly weighted Hall's condition for this graph. "
                    + "The coupling on the second source is independent of the first source. "
                    + "This uses the binary-input Instrumental construction.")),
                Paragraph(Text(
                    "Every unflagged binary projective separable measurement on two qubit legs has "
                    + "such a one-way implementation. A rank-two separable projector either has one "
                    + "fixed tensor factor or its range contains exactly two product rays. In the "
                    + "second case positivity and the projector identity force the two product rays "
                    + "to be orthogonal, so one leg supplies an orthogonal control basis.")),
                Paragraph(Text(
                    "Three first-leg outcomes suffice for nonclassicality. Use a shared classical "
                    + "qutrit flag on the left source with weights (5/66,5/66,28/33) and Alice's "
                    + "response tables (0,0),(1,0),(0,1). The independent right source is a Bell pair. "
                    + "Bob reads the flag, then uses zero-effects (I+X)/2, (I+Z)/2, or zero, "
                    + "announcing only the final bit. Both global effects are separable projections. "
                    + "Charlie's binary observables are 7(X−Z)/10 and −7(X+Z)/10. The resulting "
                    + "eight observed probabilities in lexicographic order are "
                    + "(17,3,34,6,3,17,224,224)/528. Theorem 1 of Sihag, Patra and Pan "
                    + "requires the observed witness to be nonnegative for every classical "
                    + "independent-source model. Here its square-root term is 206/528 and "
                    + "its exact value is −5/23232. Thus the minimum number of first outcomes "
                    + "for one-way nonclassicality is three. Request #1303 gives the full proof. "
                    + "For a direct classical contradiction, the independent response pairs give "
                    + "the off-diagonal rectangle A₁=0, C₁=1 mass at least 32/528. Its two "
                    + "opposite b=0 contributions are each at most 17/528 and total at least "
                    + "20/528. Cauchy–Schwarz requires the squared remaining mass to be at "
                    + "least 204/528² while the three remaining observed events give at most "
                    + "144/528². This uses only independent response-pair probabilities.")),
                Paragraph(Text(
                    "Two-dimensional Bob source legs already suffice with nonprojective effects. "
                    + "The independent source kets are (4|00⟩+23|11⟩)/√545 and "
                    + "(|00⟩+|11⟩)/√2. Bob's first qubit measurement has the two rank-one "
                    + "effects with diagonals 1/2 and 1/1058 and off-diagonals ±1/46, "
                    + "and the diagonal complement with entries 0 and 528/529. On the second "
                    + "qubit the zero-effects are the rank-one matrices with diagonals "
                    + "49/50 and 1/50 and off-diagonals ±7/50, and zero on the third branch. "
                    + "The two complete effects are sums of positive product terms. "
                    + "With endpoint Pauli pairs (X,Z) and (X,−Z), the recorded probabilities "
                    + "are (481,369,1568,32,369,481,52898,52802)/109000. In these units the "
                    + "independent off-diagonal rectangle must have mass greater than 1560. "
                    + "Its remaining mass after the two aligned contributions is at most 770, "
                    + "whose square is 592900. Cauchy–Schwarz gives a squared lower bound "
                    + "strictly greater than 594516. A one-dimensional Bob leg allows a "
                    + "classical simulation by taking the isolated endpoint's response table "
                    + "as an independent variable, so both leg dimensions are minimal. "
                    + "Request #1303 gives the complete certificate.")))),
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
            new DocumentBlock.Section(H("Capacity for deferred relational queries"), Blocks(
                Paragraph(Text(
                    "For 256 uniform independent binary labels and an independent uniform nonzero XOR mask, "
                    + "a decoder names a pair with that XOR and reports its parity after reading the stored record. "
                    + "Every eight-bit classical record has mean success strictly below 0.750551. "
                    + "The entropy argument also gives the bound if the record retains at most eight bits "
                    + "of mutual information with the labels.")),
                Paragraph(Text(
                    "At exp(λ)=53/50 the largest normalized ferromagnetic Ising partition function with "
                    + "255 edges is attained by a 23-clique and one vertex joined to two clique vertices. "
                    + "Kelmans compression gives nested clique neighborhoods. Convexity in their "
                    + "multiplicities bounds the partition function by short finite sums. "
                    + "Wang et al., arXiv:2612.16703v1, Section III leaves this finite case conditional. "
                    + "An XOR-realizable decoder cannot contain a 23-clique. The first compression that "
                    + "creates one gives a strict gap in the partition function. "
                    + "Request #1973 records the proofs and exact arithmetic certificate.")),
                Paragraph(Text(
                    "For observed success p, the same information inequality requires at least "
                    + "255λ(2p−1)−log Z in nats of mutual information between the classical record and the labels, "
                    + "using the partition-function upper bound Z. For isothermal reset of a degenerate memory "
                    + "without retained side information, the record entropy gives a work lower bound of "
                    + "k_B T times the positive part of this expression. The success bound concerns the "
                    + "specified delayed-query protocol, and the work bound uses the additional reset assumptions.")))),
            new DocumentBlock.Section(H("Exact restoration record rates for additive noise and erasure"), Blocks(
                Paragraph(Text("Let a finite group have order ℓ ≥ 2. The channel measures the logical input in its group basis, erases with"
                    + " probability q, and outputs xg with probability w_g, where q+Σ_g w_g=1. Allow finite collective measurements of"
                    + " a pure Stinespring environment and outcome-dependent CPTP recovery giving the identity on the entire"
                    + " ℓ^n-dimensional input. Measure record entropy in bits on the maximally mixed input. Write H_n for its infimum"
                    + " with one Kraus operator per reported outcome and G_n for the infimum allowing grouped Kraus branches. A"
                    + " correctable grouped outcome decomposes into scaled isometries with orthogonal output ranges.")),
                Paragraph(Text("For 0<q<1/ℓ, put H₀=H(q,(w_g)_g) and ν_g=w_g/(1−q). The exact rates are lim H_n/n=log₂ ℓ+H₀ and lim"
                    + " G_n/n=(1+q)log₂ ℓ+(1−q)H(ν). The resolved total excess H_n−n(log₂ ℓ+H₀) tends to zero. The grouped upper"
                    + " overhead is at most log₂(n+1)+o(1). Type-graph edge coloring, Fourier phases and an injection residual give"
                    + " exact correction at every block length. Choi entropy and the orthogonal-range identity S(Y_k)=n log₂ ℓ+S(J_k)"
                    + " give the converses.")),
                Paragraph(Text(
                    "At q=1/ℓ, with the finite collective environment measurements and conditional recovery on the retained "
                    + "quantum system described above, every correcting isometry contains the all-erasure vector in its "
                    + "range, since the averaged projection entry there is (ℓq)^n=1. Orthogonal-range grouping is impossible "
                    + "and G_n=H_n for every n. The full shared rate is lim H_n/n=lim G_n/n=log₂ ℓ+H₀ for every "
                    + "retained-noise law. For H₀<log₂ ℓ, coherent isometries on disjoint subcubes cover sparse columns, "
                    + "local list edge-coloring fills the other inputs, and residual injections give exact finite-block "
                    + "correction. The construction achieves entropy n(log₂ ℓ+H₀)+O(log n) in this regime. Keeping "
                    + "ν_g=w_g/(1−q) fixed, the grouped rate jumps upward by −(1−1/ℓ)log₂(1−1/ℓ) at q=1/ℓ relative to its "
                    + "limit from below. For binary noise with retained-law entropy h, the critical rate is 2+h/2 and the "
                    + "limit from below is 3/2+h/2, a half-bit jump. For q>1/ℓ the projection bound excludes exact "
                    + "restoration. [Full critical-rate "
                    + "proof](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7508745346)")),
                Paragraph(Text("At the five-dimensional orbit maximizer, discard the output multiplicity before specifying the dilation. The"
                    + " effective channel M_2 → M_3 has transition rows (a,b,q) and (b,a,q), with a+b+q=1. Quantum recovery requires"
                    + " the qutrit before irreversible classical readout, allowing coherent conditional outputs. The resolved rate is"
                    + " 1+H(a,b,q)≈2.451143571959 bits and the grouped rate is 1+q+(1−q)h₂(b/(1−q))≈1.949028664432 bits. The"
                    + " independently audited binary and critical proofs are paper results with Lean targets for correction, coloring"
                    + " and entropy bounds.")),
                Paragraph(Text("For the uncorrected reference–output side system A, normalized Choi state J and conditional Choi states J_k,"
                    + " H(K|A)=H(K)+Σ_k p_k S(J_k)−nS(J). Resolved branches have S(J_k)=0. In the strict region the constructed"
                    + " resolved and grouped records have H(K|A)→0. With only the perfectly corrected reference–logical pair as side"
                    + " information, H(K|side)=H(K). Separately, an isothermal average-work reset of degenerate memory, preserving the"
                    + " side marginal and Hamiltonian with vanishing endpoint interactions, gives W_reset≥k_B T ln(2)H(K|side). A heat"
                    + " interpretation additionally needs an energy balance with zero memory-energy change. [Proofs and Lean"
                    + " targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7507889517)")))),
            new DocumentBlock.Section(H("Three-use optimum for conjugate dephasing channels"), Blocks(
                Paragraph(Text(
                    "Take three independent queries to a qubit dephasing channel. The two equal-prior "
                    + "hypotheses multiply the upper coherence by z or its conjugate, with |z|≤1. "
                    + "In the causal path Gram, conjugation and simultaneous bit complement preserve "
                    + "the strategy constraints and the contrast objective. After averaging, the two "
                    + "potential off-diagonal entries in the two-query prefix Gram are equal and sum "
                    + "to zero. The prefix is therefore diagonal. A pure two-qubit input realizes "
                    + "its weights in parallel, and a common square-root isometry realizes the "
                    + "final query Gram using four-dimensional memory.")),
                Paragraph(Text(
                    "For z=3/4+5i/16, the swap of the two prefix bits reduces the contrast to a "
                    + "scalar block and a three-dimensional block. The scalar term is 435b/2048, "
                    + "where b is the common diagonal weight in the middle two prefix coordinates. "
                    + "The singular values of the other block determine a quartic equation for their "
                    + "sum. Existence of an interior stationary point follows by an exact rational "
                    + "contraction on a box of radius 10⁻¹⁷. Concavity makes this point a global "
                    + "maximum over the causal strategy class. The optimal trace distance lies "
                    + "between 0.540346671662962641 and 0.540346671662962661. The polynomial "
                    + "system, rational certificate and formalization target are in request #1342.")))),
            new DocumentBlock.Section(H("Optimal bin placement for relaxing-qubit readout"), Blocks(
                Paragraph(Text(
                    "In Bugu's continuous measurement model, a qubit changes its measured drift "
                    + "at an independent exponentially distributed relaxation time. A finite partition "
                    + "reports only measurement increments. Conditional on those increments, the "
                    + "discarded paths in the bins are independent Brownian bridges. When relaxation "
                    + "can go unobserved, the conditional likelihood crosses every positive threshold "
                    + "above its fixed survival contribution. This makes the optimal Bayes error "
                    + "strictly larger for every finite partition at a positive horizon.")),
                Paragraph(Text(
                    "Condition on the bridge from the initial time to the final measurement, "
                    + "leaving the terminal Gaussian increment random. The full and binned likelihoods "
                    + "are strictly increasing functions of that increment. The risk difference is "
                    + "an integral between their decision thresholds. Changing variables by the full "
                    + "likelihood makes its leading term a weighted conditional variance. The covariance "
                    + "integrated over one discarded bridge is h³/12 for bin width h, and the "
                    + "conditional fourth moment controls the remainder uniformly as the mesh vanishes.")),
                Paragraph(Text(
                    "The leading error has the form K Σⱼ hⱼ³g(aⱼ), with g a positive continuous "
                    + "profile of the likelihood at the full decision threshold and aⱼ the bin's left "
                    + "endpoint. Equal widths give loss of order n⁻². With n bins, placing the cuts at "
                    + "equal masses of the cube root of g minimizes the leading error. In a separate "
                    + "observation model with perfect independent emission flags, the terminal "
                    + "increment and the flag preserve the full Bayes error exactly. The coefficient "
                    + "and proofs are in request #1353.")))),
            new DocumentBlock.Section(H("Branch ranks in qubit teleportation"), Blocks(
                Paragraph(Text(
                    "In Sanders's four-message tetrahedral test, write p for the subnormalized Choi "
                    + "trace of a corrected branch, f for its overlap with the Bell projector, "
                    + "and s for its smallest linear singular value on the matrix space. For f≥p/2, "
                    + "a Pauli expansion of the Kraus operators gives s≥(√f−√(p−f))². "
                    + "The inequality applies to the subnormalized completely positive branches.")),
                Paragraph(Text(
                    "If all four branches satisfy s≤ηp, the largest deterministic score is "
                    + "(2+√(η(2−η)))/3. A partially entangled resource and four corrected Bell "
                    + "outcomes attain it. At η=0, allowing at most k invertible corrected "
                    + "branches gives the sharp score 2/3+k/12. Invertibility of a corrected "
                    + "map certifies full linear rank of both agents' maps on that same outcome.")),
                Paragraph(Text(
                    "Put c=√(η(2−η)). For 0<η<1 and at most k branches with s>ηp, the score "
                    + "is at most (2+c)/3+k(1−c)/12. When k≥1, equality requires an orthonormal "
                    + "two-qubit Choi basis with k maximally entangled vectors and concurrence c "
                    + "on every other vector. The bound is attained for k=2. For k=1 it is attained "
                    + "exactly at c≥1/3. For k=3 the bound is strict, since the fourth vector "
                    + "completing three maximally entangled vectors is itself maximally entangled. "
                    + "The exact score in the strict regimes remains open. The proof is in request #1354.")))),
            new DocumentBlock.Section(H("Finite calibration by maximally imaginary probes"), Blocks(
                Paragraph(Text(
                    "Tong, Zheng, Wu and Wu study freezing of unified conjugate divergence "
                    + "under real channels. At its maximum the output support is orthogonal "
                    + "to its complex conjugate. Preserving this property for every pure "
                    + "maximizer is equivalent to scalar symmetric Kraus cross-products. "
                    + "Diagonalizing their Kraus Gram matrix identifies the preserving "
                    + "channels with real orthogonal multiplications.")),
                Paragraph(Text(
                    "Two explicit pure probes certify this property for square qutrit "
                    + "channels and force an orthogonal conjugation. The probes leave a "
                    + "single traceless direction in the symmetric Kraus products. The "
                    + "determinant-square identity and trace preservation exclude that "
                    + "direction. Pinching onto one probe's real plane gives the one-probe "
                    + "counterexample.")),
                Paragraph(Text(
                    "For input dimension d and output dimension at least 2d−2, the "
                    + "sharp count is the ceiling of half the dimension of the traceless "
                    + "real symmetric d-by-d matrices. Pairs of test directions span that "
                    + "space, and a channel with two orthogonal output flags defeats any "
                    + "smaller test family. The Tong et al. Library entry gives both proofs "
                    + "and the classical Hurwitz–Radon attribution for Kraus rank. "
                    + "Request #1986 records the formalization target.")),
                Paragraph(Text(
                    "For the source's block-pure X-state tests, block pinching refutes "
                    + "the full-channel unitarity conclusion in dimensions with more "
                    + "than one block. The exact replacement is an orthogonal block "
                    + "permutation composed with multiplication of each off-block "
                    + "matrix entry by a real Gram correlation. The source tests "
                    + "determine the within-block action and leave these correlations "
                    + "undetermined.")))),
            new DocumentBlock.Section(H("Global optimality of recursive geometric erasure in nonrotating BTZ"), Blocks(
                Paragraph(Text(
                    "Chakraborty, Kibe, Mukhopadhyay and Pinochet conjectured that the "
                    + "recursive retained-length infimum gives the unrestricted geometric "
                    + "erasure supremum. At leading order in nonrotating continuum BTZ, "
                    + "the supremum with at most m gaps is C−Pₘ(C−L₁) for every positive "
                    + "circumference and temperature and every integer m at least one. "
                    + "Here L₁ is the one-gap threshold and Pₘ is the disk-rule infimum "
                    + "for m final intervals.")),
                Paragraph(Text(
                    "The compression theorem reduces the upper bound to a fully connected "
                    + "recovery wedge. Comparing its entropy to an enclosing arc for each "
                    + "consecutive block and individual geodesics for that block's internal "
                    + "gaps gives a comparison for each partition. Moving length from a "
                    + "smaller gap to a larger one preserves the comparison cutting all "
                    + "gaps by concavity. At the first tight intermediate partition its "
                    + "coarsenings give a smaller outer problem and its refinements give "
                    + "disk problems within individual blocks. A vanishing gap merges "
                    + "two retained intervals. A gap reaching L₁ reduces the circle to "
                    + "a disk. The induction preserves the relocated retained lengths, "
                    + "and uniform shrinking permits starting at L₁ without increasing "
                    + "the total retained length.")),
                Paragraph(Text(
                    "The Chakraborty et al. Library entry gives the proof of Conjecture "
                    + "4.8 and the analytic assumptions for the interval entropy. "
                    + "The optimal retained length at fixed geometry has order m^(1−1/d), "
                    + "where d=log(2)/log(1+√2). The small-length disk rule gives an additive "
                    + "lower bound on the sum of the d-th powers of the leaf lengths, and "
                    + "the symmetric construction attains the resulting exponent. "
                    + "Request #1984 records the formalization target.")))),
            new DocumentBlock.Section(H("Free-field limits of Cantor recovery"), Blocks(
                Paragraph(Text(
                    "For the time-zero massive scalar field on a line, a compact null set retains only "
                    + "field smearings in H^(−1/2). The Weyl algebra of these smearings is abelian, "
                    + "and positive Hausdorff dimension gives a nonconstant field observable. "
                    + "The vacuum chiral U(1) current on a circle has scalar outer algebra on a compact null set. "
                    + "At positive Hausdorff dimension its open-complement commutant contains a "
                    + "noncommuting pair of Weyl operators.")),
                Paragraph(Text(
                    "For a fixed normal encoding of a d-dimensional logical shell, the limiting "
                    + "optimal entanglement fidelity is at most 1/d for the massive scalar "
                    + "and equals 1/d² for the current. The limits use decreasing intersections "
                    + "of vacuum retained algebras. Request #2007 gives the free-field proofs "
                    + "and the formalization target.")))),
            new DocumentBlock.Section(H("Sharp coherent energy at a Cantor cutoff"), Blocks(
                Paragraph(Text(
                    "In the vacuum chiral current, fix the angular rotation generator and a Weyl "
                    + "commutator of principal phase θ. The infimum of the two coherent excitation "
                    + "energies is 2π|θ|/s when the smearing derivatives are supported in an open "
                    + "set of angular length s. Periodic Fourier analysis on the compressed circle "
                    + "gives the bound, and smooth circular paths approach it at the same phase. "
                    + "For ordinary smearing support in separated intervals, use the length of "
                    + "the longest interval. This increases the cost by 2ⁿ at binary Cantor stage n.")),
                Paragraph(Text(
                    "For prescribed limiting smearings, bounded energy times the stage length "
                    + "is possible exactly when both limiting derivatives have square-integrable "
                    + "densities against the equal-weight Cantor measure. The optimal normalized "
                    + "cost is proportional to the sum of the squared density norms. "
                    + "Request #2008 gives both optimizations and the formalization targets.")))),
            new DocumentBlock.Section(H("Sharp local entropy order for products of free fermion primaries"), Blocks(
                Paragraph(Text(
                    "Lashkari, Mohanty, Shi, Song and Wang conjecture the small-mixture entropy "
                    + "law for a vacuum and a primary on an interval of fraction x>1/2. For a "
                    + "tensor product of m independent single-fermion primaries, restrict each "
                    + "species to normalized bands of its added mode at modular frequencies "
                    + "in [j,j+1). At large j, the vacuum occupation is comparable to e^(−2πj) "
                    + "and the added mode weight is comparable to e^(−2π(1−x)j).")),
                Paragraph(Text(
                    "In each species, project to the sector with one particle "
                    + "in the selected bands. The rank-one covariance update gives a positive "
                    + "rank-one contribution to that sector's unnormalized density. On the tensor "
                    + "product sector, project onto its coherent component with total band index M. "
                    + "The vacuum probability is comparable to e^(−2πM). The primary probability "
                    + "is at least a constant times M^(m−1)e^(−2π(1−x)M), from the number of tuples "
                    + "with that total index. The projection is a bounded even observable in the "
                    + "same interval.")),
                Paragraph(Text(
                    "For mixture weight t, choose M so that t M^(m−1)e^(2πxM) has constant "
                    + "order. Binary measurement data processing then bounds the relative "
                    + "entropy below by a positive constant times "
                    + "t^(1/x)[log(1/t)]^((m−1)/x).")),
                Paragraph(Text(
                    "For the upper bound, exhaust the interval by finite CAR subalgebras "
                    + "compatible with the modular frequency bands. On each restriction the full "
                    + "primary Fock density is (1−ξ)R+ARA*, where R is the vacuum density, "
                    + "A is a creation operator and 0≤ξ≤1. For a product term with k creation "
                    + "insertions, split its vacuum-conjugated operator by total band index N, "
                    + "using bands of unit width for the modular energy 2πω. The output of one shell "
                    + "has trace at most a constant times (N+1)^(k−1)e^(−(1−x)N). Wick's "
                    + "four-point rule bounds its sandwiched Hilbert–Schmidt norm by a "
                    + "constant times (N+1)^(k−1)e^((x−1/2)N).")),
                Paragraph(Text(
                    "Weighted Cauchy–Schwarz controls cross terms among the low shells. "
                    + "Hilbert–Schmidt orthogonality gives the trace of the high shells. "
                    + "For finite primary density σ and tensor vacuum density ρ, balancing the two "
                    + "estimates bounds Tr(σ−λρ)₊ by order "
                    + "λ^(1−1/x)(1+log λ)^((m−1)/x) on every finite restriction. The "
                    + "hockey-stick integral gives the entropy upper bound, and Hiai's "
                    + "martingale convergence theorem passes it to the same interval. The "
                    + "bounds match for m independent single-fermion primaries at fixed "
                    + "1/2<x<1. The paper gives the m=1 exponent. Equation (148) for "
                    + "general primaries remains open. Both proofs are in request #1359.")),
                Paragraph(Text(
                    "For q≥1 added consecutive modes in one chiral Dirac species, the primary "
                    + "has integer charge q and dimension q²/2. In the interval modular "
                    + "representation its added vectors share the single-mode envelope. The "
                    + "remaining factors are polynomials of degrees 0 through q−1, by a beta "
                    + "integral for the Fourier transform of each circle mode.")),
                Paragraph(Text(
                    "The finite rank-q density expansion gives one positive term for each "
                    + "subset of added columns. A k-fold exterior coefficient uses distinct "
                    + "polynomial degrees. Its squared norm on a shell of total band index N "
                    + "is at most a constant times (N+1)^(k(2q−k)−1)e^(xN). The Wick expansion "
                    + "for antisymmetric coefficients bounds the fourth moment using the same "
                    + "weighted and unweighted coefficient norms as in the independent-species "
                    + "argument. The resulting upper bound has logarithmic power (q²−1)/x.")),
                Paragraph(Text(
                    "For the lower bound, project onto the coherent part of the full insertion "
                    + "with q occupied bands of total index M. In separated ordered bands, the "
                    + "wedge coefficients contain a Vandermonde determinant of degree q(q−1)/2. "
                    + "Its squared norm gains M^(q(q−1)), and there are order M^(q−1) eligible "
                    + "tuples. This gives the matching order t^(1/x)[log(1/t)]^((q²−1)/x) "
                    + "on the interval CAR algebra and its even observables. The proof is in "
                    + "request #1370.")))),
            new DocumentBlock.Section(H("Deterministic binary quantum incompressibility"), Blocks(
                Paragraph(Text(
                    "Song and Zong ask for explicit unitary generators with a uniform gap in "
                    + "their binary compression construction. In odd dimension n use U=ZF*, "
                    + "where Z is the unit boost and F the discrete Fourier transform. Use V "
                    + "with diagonal phases ω^(k²/2), with the half exponent computed modulo n. "
                    + "Their phase-space actions are a quarter turn followed by unit translation "
                    + "and a unit shear.")),
                Paragraph(Text(
                    "The commutator of the squared turn and the shear gives a unit translation. "
                    + "Conjugation gives the orthogonal translation, and removing the shift from "
                    + "the turn gives pure rotation. Consequently the four forward Margulis steps "
                    + "are even words of lengths at most 2, 8, 16 and 24. Telescoping the words "
                    + "compares the two signed Hilbert–Schmidt defects with the published Margulis "
                    + "gap, including the lower end of the spectrum.")),
                Paragraph(Text(
                    "In even dimension start with the pair in dimension n−1. Extend the turn "
                    + "by a phase separated from the fourth roots of unity, and couple the extra "
                    + "level to one basis vector after the shear. The separated phase controls "
                    + "off-diagonal blocks. The shear's principal block is DV with D positive "
                    + "and bounded below by one half. Comparing the defects of DV and its adjoint "
                    + "controls the commutator with D², then with D, and recovers the odd-dimensional "
                    + "shear bound. The coupling controls the extra diagonal entry.")),
                Paragraph(Text(
                    "The resulting pair can be inserted into the original four-block signals "
                    + "for every n≥3. The block commutator gap meets the weighted recovery "
                    + "criterion. If the encoding channel retains total memory dimension D≤4n, "
                    + "the direct dimension bound below applies. The Bourgain–Gamburd "
                    + "spectral-gap theorem on SU(2) also gives a qualitative construction "
                    + "in every n through irreducible representations.")),
                Paragraph(Text(
                    "Write d=4n. The optimal loss of Holevo information for these "
                    + "signals lies between c(1−D/d) and C(1−D/d) bits, with positive "
                    + "constants uniform in d and D. This fixes the order of the "
                    + "reduction-ratio dependence asked for in Section VI. The encoder "
                    + "receives only the quantum system and D counts all retained "
                    + "registers. The estimate uses the states and the channel alone.")),
                Paragraph(Text(
                    "Along the segment joining the two signal states, the entropy "
                    + "Hessian integrates left-right resolvents. The difference before "
                    + "and after encoding is a weighted sum of rectangular Kraus "
                    + "intertwiner defects. A self-adjoint dilation bounds each Kraus "
                    + "absolute-value commutator by that defect. The input resolvent "
                    + "inherits the four-block commutator gap on a fixed rectangle of "
                    + "segment and resolvent parameters.")),
                Paragraph(Text(
                    "A rank-D positive matrix has squared Hilbert–Schmidt distance "
                    + "from scalar matrices at least 1−D/d times its squared norm. "
                    + "The Kraus norms sum to d by trace preservation, giving the "
                    + "linear lower bound after integration. Keeping a subspace and "
                    + "erasing its complement to a single flag gives the upper bound "
                    + "by pinching and the binary chain rule.")),
                Paragraph(Text(
                    "For the recovery relaxation, average rank-D projections over unitary "
                    + "conjugation to get a depolarizing channel. Mixing with a replacement "
                    + "channel gives a map preserving the signal average σ with rank-D Kraus "
                    + "operators and quadratic fidelity error in the discarded fraction. "
                    + "The resulting linear map on matrices is invertible. An encoder followed "
                    + "by recovery through dimension D has linear rank at most D². Thus the "
                    + "quadratic order is sharp for fidelity in the rank-only recovery "
                    + "relaxation. The linear Holevo bound also applies to channels with "
                    + "rank-D Kraus operators and unrestricted output dimension. "
                    + "The proofs are in request #1371.")))),
            new DocumentBlock.Section(H("Collective fluctuation bound for repeated tetrahedral records"), Blocks(
                Paragraph(Text("A four-level system writes the same label into n pure-qubit tetrahedral records. The environment measurement has separable effects and the final system correction may depend on its outcome. Let F_sep(n) be the optimal corrected entanglement fidelity at maximally mixed system input, and put κ=(16/27)^(1/4). The upper limit of 4(F_sep(n)−3/4)/κ^n is at most (1+2c/3)^(−3/2), where c=3(log 3)^2/[8(2−log 3)^2]. The bound is approximately 0.622685.")),
                Paragraph(Text("Near-maximal product effects have nearly equal terminal likelihoods. The local tetrahedral expansion bounds their gain by a Gaussian function of the sum of their Bloch vectors. A positive square of an average of collective Pauli unitaries tests that penalty against the complete POVM identity. The product-state covariance is 2I/3 in the limit and the normalized-trace covariance is I. The sharp rate below determines the exponential base. The bound concerns static records and their recovery channel.")))),
            new DocumentBlock.Section(H("Sharp recovery rate for repeated tetrahedral records"), Blocks(
                Paragraph(Text("Let F_sep(n) be the optimum for the repeated-label experiment with separable measurements on the environment. The nth root of F_sep(n)−3/4 converges to κ=(16/27)^(1/4). For all sufficiently large n the excess is at least a positive constant times κ^n/n^(3/2). The upper and lower bounds apply to the same recorded-label preparation and allow conditional system correction.")),
                Paragraph(Text("Two positive polynomial identities assemble a complete separable measurement with a finite classical record. They reduce the boundary term to uniform triples and a dark remainder. Balanced falling factorials bound the coefficients of that remainder after a fixed eight-copy padding. A conditional readout on at most three remaining qubits covers every residue class of the length. Grouping the uniform-triple effects by excluded label and phase gives at most twelve outcomes. A tilted conditional readout gives at most sixteen more outcomes on the perfect branch. One dark outcome completes the measurement. Thus at most five classical bits store the reported outcome while attaining the same sharp exponent. The bound concerns the final record. Implementation memory and heat depend on the physical realization.")),
                Paragraph(Text("In the projector cone with uniform triples, dark products and one balanced perfect branch, the eight-copy optimum is 1747/2268. The exact primal identity and dual coefficient functional use all 48 degree-eight generators. The project proof also bounds the perfect coefficient at length 4m by the central binomial coefficient choose(4m,2m).")))),
            new DocumentBlock.Section(H("Sharp erasure comparison for symmetric pure records"), Blocks(
                Paragraph(Text("Let q ≥ 2 and suppose the q possible pure records at A have real distinct-label overlap z in [−1/(q−1),1]. An arbitrary prior selects the label X and a conditional joint state on B and D. The infimum of I(A:B|D)/I(X:B|D) over positive denominators is 1−η, where η=(q−1)z²/[1+(q−2)z]. This is the greatest full-label reveal probability of an erasure channel that is dominated by A in conditional mutual information for every such preparation.")),
                Paragraph(Text("A cyclic phase conjugation turns loss of conditional information into contraction by the q-symbol symmetric channel. Its transition weights are z times the identity plus (1−z) times the uniform kernel. The quadratic perspective decomposes into residuals summing to zero. Pinching bounds the block operator H by I−K/q, where K projects onto the kernel of the row coisometry. Resolvent order applies to both signs of z. A rare label compared with the span of the other q−1 records gives the matching entropy asymptotic.")),
                Paragraph(Text("Eriksson proves the complete symmetric-channel coefficient η. Gu and Polyanskiy give the unassisted classical coefficient qz²/[2+(q−2)z], which is strictly smaller for q ≥ 3 and z distinct from 0 and 1. The existing phase transfer in request #1444 identifies the conditional coefficient and the sharp erasure comparison. These bounds use finite preparations, observations and conditional density matrices.")),
                Paragraph(Text("For ordinary four-party Zhang–Yeung, suppose C is prepared by postprocessing the full-label erasure comparison. Then I(C:B|D) ≤ I(A:B|D), and the chain-rule expression for the gap is nonnegative by strong subadditivity. At q=3 and z=1/2 the sharp reveal rate is 2/3. Every tensor binary comparator with independent erasure at the universal coordinate rates has uniform unambiguous success at most 5/8. A noncommuting C record with unambiguous success 13/20 separates these two sufficient criteria. The unrestricted four-party question remains open. The proof and formalization target are recorded in request #1172.")),
                Paragraph(Text("For additive noise ν on a finite group of q symbols, the exact conditional and complete Umegaki coefficient is 1−q²/Σ_g ν(g)⁻¹. The coefficient is one if any noise probability vanishes. The proof evaluates the block perspective by a Schur complement and attains the bound using simplex effects. On a finite abelian group, the sharp pure-record erasure reveal rate is therefore the harmonic mean of the Gram eigenvalues qν(g). For ν=(1/2,1/3,1/6) the contraction coefficient is 2/11 and the reveal rate is 9/11. The proof is in request #1444.")))),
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
                    + "no assertion about unobserved heat dynamics.")))),
            new DocumentBlock.Section(H("Collective phase records for graph Schur channels"), Blocks(
                Paragraph(Text("A real frame with a coordinate row for each vertex and a normalized sum row for each edge defines a Schur channel. The channel is mixed-unitary exactly when the connected graph is bipartite. Edge rows restrict phase steps to plus or minus i. Rows that use two edges force the product of the four signs on each two-coordinate square to be one. Consequently every admissible tensor-power phase factors across blocks, even for collective environment measurements. The law of the resulting sign tuples is constrained by a tensor identity moment.")),
                Paragraph(Text("For a path on three vertices, the five-level channel has Choi rank 3^N and exact mixed-unitary rank 4^N on N copies. The merged law is uniquely uniform. Any perfectly correcting conditional instrument with only a classical environment outcome induces a scaled unitary branch, so this is also the exact record alphabet for full environment-assisted correction. With the uncorrected Choi output and its reference as side information, the minimum conditional entropy per copy is log 4 minus the entropy of (1/2, 3/10, 1/5). The isothermal reset interpretation uses a degenerate record memory and the prescribed preservation and endpoint conditions. The Library gives the general Hadamard bounds and proof.")),
                Paragraph(Text("For a connected bipartite graph on five vertices, the one-block record minimum is eight outcomes. The exact three-block alphabet is 256. Two pair characters in each block give 64 equally probable classes, and the atom bound forces four or more records in each class. A cyclic law constructed from two independent even-parity sign vectors attains the alphabet with eight bits of Shannon entropy. This is one bit below the entropy of independent optimal one-block records, with the same saving for conditional entropy given the uncorrected Choi output.")),
                Paragraph(Text("Every three-block correcting law with exactly 256 merged records is uniform and has eight bits of Shannon entropy. Every choice of triangle statistic in each block gives 64 equal-mass classes with exactly four support points each at this minimum. The uniform law on the same support therefore satisfies every measured moment, since the triangle characters cover them all. Two distinct feasible weightings on a minimum support would extend along their affine line until an atom vanished, contradicting minimality.")),
                Paragraph(Text("The exact two-block record alphabet lies between 49 and 64. A hypothetical 48-point support is uniform by the same equality argument, allowing integer-valued projections onto first-block words within each second-block triangle class. The moment and atom bounds force the projected counts to be 2 once, 1 ten times and 0 five times. Ten triangles with four classes give exactly 40 triangle coincidences. Yet 48 points in 16 first-block rows give at least 48 within-row pairs, each counted at least once. Independent optimal one-block records give the upper bound 64. The uniformity and alphabet proof is at https://github.com/the-omega-institute/trureturing-requests/issues/1779#issuecomment-7493746495 .")),
                Paragraph(Text("For two distinct records on N blocks that differ in k blocks, with 1≤k≤N and Hamming distance four in every differing block, the sharp combined probability is 6^(-(N-k)) times 2/(6^k+2^k). A sum of two products of nonnegative measured functions gives the upper bound. A polynomial identity gives a nonnegative law on the block sign counts and attains it. For three blocks with all blocks differing, the bound is 1/112 and both records have probability 1/224 in an attaining law. A single differing block at distance two also gives combined probability 6^(-(N-1))/4. With at least two differing blocks and at least one of distance two, both records can attain their atom cap 6^(-N) simultaneously. Two exact two-block laws supply the base cases, and conditioning the next block on the prefix preserves all measured moments. The pair bounds and a nonnegative Fourier coefficient certificate limit the number of atoms of mass above 1/224 to 176. Majorization within each of the 64 uniform classes then gives H3 > 7.91530895262757 bits, while the construction gives H3 ≤ 8 bits. Any entropy below eight bits requires more than 256 merged labels. The unrestricted exact H3 and regularized Shannon entropy remain open. The full proof and exact verifier are at https://github.com/the-omega-institute/trureturing-requests/issues/1779#issuecomment-7493860663 . The reset-model assumptions stated above still govern any work interpretation.")))))));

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
