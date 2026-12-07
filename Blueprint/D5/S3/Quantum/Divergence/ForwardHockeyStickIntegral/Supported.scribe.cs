using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral;

internal sealed class SupportedDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/ForwardHockeyStickIntegral/Supported";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The forward hockey-stick formula for supported positive pairs and its entropy-loss identity.",
        H("Forward hockey-stick integrals for supported references"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-forward-profile-eq-umegaki-of-support"),
                DeclarationHandle.Create(Module + ".integral_forwardProfile_eq_umegaki_of_support"),
                H("The supported trace-log pairing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Divergence/frenkel2023integral"),
                    LibraryNoteRef.Create("D5/L/Divergence/schmitt2026relative")),
                Blocks(
                    Paragraph(Text(
                        "Let A and B be finite positive semidefinite matrices of the same size. "
                        + "Assume every vector killed by B is killed by A. Write E(s) for the real "
                        + "trace of the positive part of A−sB. The functions (E(s)−Tr(A−sB))/s on "
                        + "(0,1) and E(s)/s on (1,∞) are integrable. Their integrals plus Tr(A−B) "
                        + "give the real trace of A(log A−log B).")),
                    Paragraph(Text(
                        "Add the orthogonal kernel projection K to B. This replaces the zero "
                        + "eigenvalues by one. The finite logarithm is preserved since the real "
                        + "logarithm evaluates to zero at both zero and one in this calculus. For s≥0, "
                        + "sK is orthogonal to the positive part of A−sB, so it changes only "
                        + "the negative part. The left integrand gains the constant Tr K. "
                        + "Its integral cancels the change in the trace correction."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-entropy-loss-eq-integral-helstrom-gap-density-of-support"),
                DeclarationHandle.Create(Module + ".relativeEntropyLoss_eq_integral_helstromGapDensity_of_support"),
                H("Entropy loss under a positive trace-preserving map"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let T be a positive trace-preserving complex-linear map between finite "
                    + "matrix spaces, and let A,B be positive semidefinite. Assume ker B lies "
                    + "in ker A and ker T(B) lies in ker T(A). The Helstrom gap density is "
                    + "the difference of the pencil trace norms divided by 2s. Trace preservation "
                    + "identifies it with the forward-profile difference divided by s. This "
                    + "density is integrable on (0,∞), and its integral "
                    + "equals the input trace-log pairing minus the output trace-log pairing. "
                    + "Trace preservation cancels both trace corrections."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("integral-forward-profile-loss-channel"),
                DeclarationHandle.Create(Module + ".integral_forwardProfile_loss_channel"),
                H("Support-aware relative entropy loss for quantum channels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take finite density states ρ and σ with the support of ρ contained in "
                    + "the support of σ. The channel preserves support inclusion. The finite "
                    + "relative entropy of the input pair minus that of the output pair equals "
                    + "the integral on (0,∞) of the input forward profile minus the output "
                    + "forward profile, divided by s. The integrand is integrable."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Sharp entropy loss from finite testing records"), Blocks(
                Paragraph(Text(
                    "Fix a common compact likelihood interval bounded away from zero and record "
                    + "the input and output forward profiles at finitely many thresholds. The two "
                    + "slope laws have mean one. Data processing orders their call curves and "
                    + "therefore gives a martingale coupling.")),
                Paragraph(Text(
                    "For the sharp lower bound, replace the output curve by its chord spline and "
                    + "the input by the pointwise maximum of the input and that spline. Both "
                    + "records are preserved and the pointwise gap decreases. Conditional means "
                    + "in each input cell and output row give a finite convex program. The sharp "
                    + "upper bound uses the input chord spline and the least compatible output "
                    + "entropy. Finite classical channels attain both endpoints. Separate entropy "
                    + "extrema can give a strictly weaker lower bound.")),
                Paragraph(Text(
                    "The Library gives the exact observation model, the finite sizes, and the "
                    + "strict example. The finite-record bounds are a theory continuation of "
                    + "the support-aware integral identity.")))),
            new DocumentBlock.Section(H("Relative entropy loss from balanced binary records"), Blocks(
                Paragraph(Text("On finite bipartite states with maximally mixed marginals, the complete labeled Shannon entropies of balanced binary product projective measurements determine the centered state up to reflection through the maximally mixed state. The support-curve slope law of a signed perturbation gives both relative entropies of its reflection pair. Positive trace-preserving maps order the input and output slope laws in convex order.")),
                Paragraph(Text("The sharp supremum of the difference in relative entropy loss is approximately 0.2363364626 nats over finite quantum channels. With equal input von Neumann entropy it is approximately 0.1792393906 nats. The output reference is the channel image of the maximally mixed input. Two scalar supporting lines give the upper bounds and finite local pinching constructions approach them.")),
                Paragraph(Text("The minimum projective record arity for approaching the first gap is five. For the equal-entropy gap it is three with only entropy equality, four with full spectral equality, and seven for pairs given by a traceless Hermitian involution. The lower bounds hold for global pinching. Local constructions can have equal-rank record sectors, giving identical uniform environment outputs for both states.")),
                Paragraph(Text("For two or more pairwise mutually unbiased bases on the measured site, the local pinching outputs share a second-moment budget. A scalar quadratic majorant bounds the sum of their loss ambiguities using the input purity. For two bases and equal input von Neumann entropy, the sharp supremum is 0.3241175689 nats. A conditional third-moment estimate and a cubic entropy majorant give the upper bound. Finite reflected involutions in complementary tensor product bases approach it.")),
                Paragraph(Text("For arbitrary input entropies the exact joint two-basis supremum is about 0.422696948974 nats. The proof uses a positive exponential series, Golden–Thompson, and a sharp scalar affine bound after conditional expectation. Finite commuting examples approach the supremum, which is unattained in finite dimensions. For input spectrum minus one and four fifths, the exact joint value is 0.4177708327 nats, attained in equal local dimension 18.")),
                Paragraph(Text("For three or more pairwise mutually unbiased local pinchings, the average absolute loss gap is at most half the sharp two-basis value minus 1/3500 nats. The Fenchel defect retained for each pair gives a trace strong convexity penalty across a triple. Orthogonality of the centered potentials and a rational scalar certificate give the dimension-independent improvement. A finite product-grid construction gives a three-basis gap above 0.61487078743058 nats. The three-basis supremum is at most about 0.633188280605 nats.")),
                Paragraph(Text("For two bases, classical product grids approach the joint optimum. The conditional row and column means give the measured spectra, and the concave envelope of the odd entropy gives the largest input contribution at each cell. A finite-dimensional construction realizes this envelope in the supremum. An additive dual kernel and certified saddle analysis give the exact commuting supremum of about 0.422696948974 nats. A symmetric two-by-two grid realizes this value in the classical optimization.")),
                Paragraph(Text("For three bases, every finite pairwise-independent grid has a realization in the limit with commuting pinching outputs. The row, column and symbol coordinates of a Latin square realize the grid law. Cyclic relabeling makes each fine line average equal its coarse conditional mean. Centering independent tensor copies gives both marginals exactly and keeps the outputs commuting. The entropy traces converge to the classical grid values. A correlated grid gives a finite-dimensional gap strictly above 0.6173784005 nats.")),
                Paragraph(Text("With many pairwise mutually unbiased local pinchings, the optimal joint loss gap is r times the single-record envelope intercept, up to a bounded correction. The intercept is about 0.179239390551 nats. An operator-valued variance bound controls the summed output tail and gives an additive upper bound tending to 0.132525437253 nats. Independent coordinates give a lower bound of about 0.077688473680 nats for the limit inferior of the correction. Thinning the dual lines of a finite maximal four-arc raises the lower bound along a subsequence to about 0.089986450488 nats.")),
                Paragraph(Text("If the high spectral projections commute, the limiting additive upper bound improves by at least 1/5900 nats. A conditional second-moment estimate controls both the unresolved variance and the rounded projection sum. The integer spectrum of the projection sum gives the strict improvement.")),
                Paragraph(Text("Odd-prime parity and a family of parabola tangents give noncommuting finite-dimensional examples. The new lower limit of the additive correction over all numbers of bases is at least 0.102282279786 nats. The construction uses the rank-one pinching of parity and the exact coverage count for any chosen number of tangents.")),
                Paragraph(Text("A four-factor permutation construction raises the lower limit of the additive correction above 0.122452006720 nats. The standard S3 sector on the retained site and the sign-twisted standard S4 sector of the joint system give two rare conditional eigenvalues. Their weights are each asymptotic to three halves divided by the number of bases. Independent flags give the required input spectrum and preserve both maximally mixed marginals.")),
                Paragraph(Text("Young branching extends the conditional spectrum calculation to arbitrary fixed tensor order. The duplicated-letter stabilizer and the branching rule determine the rare eigenvalues and their multiplicities. The diagram (147,2,1) and its one-box extension (147,2,1,1) raise the lower limit above 0.122753065153 nats with both marginals exactly maximally mixed. Interlacing bounds the additive correction from the single-branch flag construction below 0.125387041227 nats.")),
                Paragraph(Text("For an arbitrary selected set of Young branches, the interlacing variance identity fixes the second moment and a large positive amplitude forces concentration on one unit-gap branch. This bounds the fixed-shape additive coefficients below 0.129833165852 nats. A uniform estimate for the omitted multisets extends the bound to diagrams whose size is little-o of the cube root of the number of bases under the original flag prescriptions.")),
                Paragraph(Text("The proofs use the supported integral above and the finite coordinate pinching model. The Library gives the exact constants and the formalization targets.")))),
            new DocumentBlock.Section(H("Exact channel entropy gain from linear records"), Blocks(
                Paragraph(Text("For a finite unital trace-preserving completely positive map, a linear record determines the entropy gain exactly when its hidden directions lie in the largest input ideal contained in the multiplicative domain. The quadratic term at the tracial identity detects the Hilbert–Schmidt defect. A mixed quartic term tests directions preserved to second order. For local postprocessing on full matrix Choi operators the same obstruction holds with either one or both marginals fixed. The worst local separation orders are four and three, respectively. On a restricted state plane, successive products of the hidden direction with powers of the background can delay the quadratic curvature to arbitrarily high order. The Library links the proofs and formalization targets.")),
                Paragraph(Text("For a unital qubit channel, two copies and three outcomes determine the entropy gain through the two Bloch radii. When the squared Bloch contraction is nonscalar, a binary record on any fixed finite number of copies is insufficient. The entropy derivative has a logarithmic divergence along a generic ray, which rules out exact reconstruction from a single polynomial probability.")))))));
}
