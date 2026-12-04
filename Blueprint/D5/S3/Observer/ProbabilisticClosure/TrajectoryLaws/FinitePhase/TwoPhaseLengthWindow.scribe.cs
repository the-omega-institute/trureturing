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
            Paragraph(Text("The actual-history span and linear decoder optimality for a single installed positive prior require the separate positive-history construction of source theorem 29.1. No such bound is inferred from signed-carrier injectivity alone.")))));

    private static DocumentBlock.Describe Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
