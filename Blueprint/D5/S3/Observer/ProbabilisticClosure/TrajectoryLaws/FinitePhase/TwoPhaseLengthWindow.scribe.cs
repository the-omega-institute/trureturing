using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase;

internal sealed class TwoPhaseLengthWindowDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite two-phase length probabilities recover signed activity masses and native finite-support residual laws.",
        H("Finite Two-Phase Length Window"),
        Blocks(
            Paragraph(Text("Fix n distinct rates r_i in [1/3,2/5] and set u_i=1-r_i, xi_i=r_i*u_i. The signed carrier has two real n-coordinate vectors p and q. It does not assert that arbitrary signed masses are native posteriors. The odd row at j is the sum of (r_i*p_i+u_i*q_i)*xi_i^j; the even row at j is the sum of (u_i^2*p_i+r_i^2*q_i)*xi_i^j; use 0<=j<n.")),
            Node("paired-window-injective", "window_injective", "Paired window injectivity",
                "For every n and injective rate vector in the stated interval, the paired length window is injective on the entire signed two-phase carrier. The nodes xi_i are distinct because r_i+r_l<1. Two applications of finite Vandermonde tomography recover the odd and even coefficient vectors; the local determinant r_i^3-u_i^3 is strictly negative, so both masses are recovered. The checked windowLinearEquiv is the corresponding fixed linear equivalence."),
            Node("fixed-phase-odd-injective", "fixed_phase_odd_injective", "Fixed-phase odd window",
                "For the same distinct rates and either known phase, n odd moments recover an arbitrary signed weight vector; Vandermonde injectivity and the positive factor r_i or u_i give the result."),
            Node("signed-linear-feature-lower-bound", "linear_feature_lower_bound", "Signed-carrier linear feature lower bound",
                "For any linear map from the whole signed two-phase carrier into k real coordinates, if equality of feature values implies equality of the paired window on the whole carrier, then 2*n<=k. The feature is injective by the paired window theorem; finite-dimensional linear algebra gives the bound. This does not alone supply the actual fixed-prior history-span bound or a lower bound for nonlinear features."),
            Node("actual-mixture-window", "actual_mixture_window", "Actual finite posterior length atoms",
                "Let e embed Fin n into positive natural depths and let nu be a PMF vanishing outside its image. For each starting phase and j in Fin n, the actual posterior length probabilities at lengths 2*j+1 and 2*j+2 are the corresponding paired window coordinates, with the phase mass in its own block. The proof uses the existing native real length atom formulas, includes the beta length-one atom through PMF normalization, and reindexes each supported countable sum."),
            Node("finite-mixture-window-recovers", "finite_mixture_window_recovers", "Finite mixture recovery with unknown phase",
                "Two PMFs supported on the same finite depth embedding, possibly with different starting phases, have equal phases and are equal as distributions when their first n odd and n even length probabilities agree. Native rates are injective and satisfy the interval bounds. The normalized PMF has nonzero mass in its phase block, so equality of signed carrier vectors identifies the phase. Equality of the real singleton masses then identifies every PMF atom."),
            Node("native-finite-window-recovers", "native_finite_window_recovers", "Recovery of actual native histories' residual law",
                "For two legal initialized histories in active fourth-segment phases, their installed depth priors can differ, but both vanish outside a common finite depth embedding. Equality of their first n odd and n even actual conditional length probabilities implies equality of their phases, actual posteriors, and original residual transcript laws. Native posterior normalization preserves prior support, and the existing posterior phase law transport supplies the transcript equality."),
            Node("native-length-window-iff-residual", "native_length_window_iff_residual", "The exact original residual-law equivalence",
                "Under the same legal native history, phase and finite prior support hypotheses, equality of these 2*n conditional length probabilities is equivalent to equality of the original residual transcript laws. The reverse direction uses the existing complete original recovery equivalence. This is a statement about distributions, not an extra probability query port or a claim of identifying the actually sampled hidden depth."),
            Paragraph(Text("For every specified seed rho and first three markers b1,b2,b3, use the native no-return PrefixForm with acquired rho and three successive segment 0 b1, segment 0 b2, segment 0 b3, then active 0 p. The existing frozen NativeAcquiredPrefixState.run_render establishes that its rendered history reaches the reconstructed third-latched p state with exactly those marker registers; this direct application requires no duplicate theorem.")),
            Node("survival-history-legal", "survival_history_legal", "Every prescribed p or beta survival cut is legal",
                "From any such actual p cut, append j native beta-alpha return pairs and, for beta only, one final beta. The resulting initialized run has the exact preserved marker registers, increased return bank and counters, and specified phase. No reset or fresh depth is introduced."),
            Node("actual-survival-family-independent", "actual_survival_family_independent", "Actual histories span both activity blocks",
                "Let a single installed prior have nonzero probability at every indexed depth, with distinct positive Fibonacci ratios. From one reachable active p cut take the n p and n beta histories described above, for j from zero to n-1. Their actual posterior signed-carrier vectors are linearly independent. Each row is the positive initial history mass multiplied by xi_i^j and divided by its positive native normalizer, with the extra beta factor u_i in the beta block. Vandermonde invertibility and the nonzero row and column scalings show each block is independent. Both actual phase blocks are disjoint."),
            Node("actual-native-linear-decoder-lower-bound", "actual_native_linear_decoder_lower_bound", "Sharp fixed linear decoder dimension on actual histories",
                "If the same installed prior vanishes outside the n indexed depths and is positive on them, any assignment of k real features to these 2*n actual histories, even an arbitrary nonlinear assignment from histories, requires k>=2*n whenever one fixed linear decoder recovers each full paired actual conditional length vector. Compose that decoder with the checked fixed inverse of the paired window; the decoded native mass rows are linearly independent, so the feature rows are linearly independent and their number cannot exceed the feature dimension. The 2*n paired window itself attains the bound. This proves actual fixed-linear-decoder minimality and does not claim a nonlinear decoder lower bound, extra measurement port, or physical realization of signed masses."))));

    private static DocumentBlock.Describe Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
