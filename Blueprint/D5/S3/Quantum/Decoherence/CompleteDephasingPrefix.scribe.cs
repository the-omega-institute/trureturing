using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class CompleteDephasingPrefixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Decoherence/CompleteDephasingPrefix.";
    private const string HistorySource =
        "https://github.com/the-omega-institute/trureturing-books/blob/"
        + "66a7ae09494bb04804556ee7d07b3de70e96bffc/books/quantum-geometry/en/"
        + "ch04-s02-s02-finite-environment-histories.md";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact dephasing prefix and the next reduced map for one retained finite environment.",
        H("Complete Qubit Dephasing Prefix"),
        Blocks(
            Paragraph(Text(
                "Let d be the environment dimension and W a fixed joint unitary on the qubit "
                + "and the environment. The reduced map at time k conjugates the Kronecker "
                + "product of the input X and the fixed density sigma by W to the kth power, "
                + "then traces out the environment. Complete dephasing retains exactly the "
                + "computational-basis diagonal of X. Every equality of reduced maps below "
                + "holds for every complex qubit matrix X.")),
            Result(
                "arbitrary-density-bound", "prefix_bound",
                "Every realization satisfies the dimension bound",
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Quantum/qiclean2026gramunitary")),
                "For every natural d and N, take any positive semidefinite sigma of trace one "
                + "on the d-dimensional environment and any joint unitary W. If the reduced "
                + "map is complete dephasing at every time from 1 through N, then N + 1 <= d*d.",
                "Factor sigma as C C*, allowing C to be singular. At a computational-basis "
                + "input, the wrong output diagonal entry sums the squared magnitudes of the "
                + "wrong-branch weighted history columns. Its vanishing forces those columns "
                + "to stay in the original branch. Consecutive lists of branch histories have "
                + "equal Gram matrices. Applying Gram unitary extension to the two lists in "
                + "each branch gives two unitaries A and B on the same environment.",
                "Through time N the reduced off-diagonal multiplier is the trace of the orbit "
                + "of sigma under T(Y) = A Y B*. A linear relation among the first N + 1 "
                + "iterates would give a nonzero trace after applying the inverse power of T "
                + "indexed by its first nonzero coefficient. All later terms have zero trace. "
                + "The resulting independent list lies in a space of dimension d*d.",
                "For real lambda with -1 < lambda < 1, Quantum Geometry J.1 gives the arbitrary-density bound for geometric "
                + "coherence with |lambda| < 1. This theorem formalizes the complete-dephasing "
                + "case, lambda = 0. [J.1 dimension bound](" + HistorySource + "#L6-L104)"),
            Result(
                "saturated-prefix-revival", "saturated_prefix_revival",
                "A maximal prefix forces global branch preservation and revival",
                AssessedProvenance.FromRepo(),
                "Let d >= 2. For any such sigma and W, suppose the reduced map is complete "
                + "dephasing at all positive times strictly below d*d. Then W itself is "
                + "block-controlled by two environment unitaries, and there is a diagonal "
                + "qubit unitary D for which the actual reduced map at d*d sends every X to D X D*.",
                "The orbit now spans all matrices. For either branch, Cayley–Hamilton expresses "
                + "every history column in the span of columns through time d - 1. The columns "
                + "of the full matrix orbit belong to this span. They span the whole environment, "
                + "as one sees by taking columns of the identity. The same argument for the "
                + "adjoint orbit handles the other branch. These generating columns all occur "
                + "before the last observed step, so W agrees with the extensions on both "
                + "whole branches.",
                "On the matrix orbit space the transfer is unitary. Its characteristic "
                + "recurrence gives the trace at time d*d as the negative constant "
                + "coefficient, since all intervening traces vanish. The constant coefficient "
                + "has modulus one by unitarity and the determinant formula. The two diagonal "
                + "entries are fixed and the off-diagonal coefficients are conjugates. This "
                + "gives the displayed conjugation on the full reduced map."),
            Result(
                "clock-shift-period", "clock_step_periodic",
                "The clock and shift realize the exact periodic pattern",
                AssessedProvenance.FromRepo(),
                "For d > 0 and every primitive root zeta of order d*d, take sigma = I/d "
                + "and let W control the diagonal clock with entries zeta^j and the cyclic "
                + "shift taking j to j + 1 modulo d. This sigma is positive semidefinite "
                + "of trace one and W is unitary. At every natural time k the reduced map "
                + "is the identity if d*d divides k, and is complete dephasing otherwise.",
                "When d does not divide k the shift power has zero diagonal. For k = d q "
                + "the shift power is the identity. The multiplier is then the normalized "
                + "geometric sum of the powers of zeta^(d q). Its value is one when d "
                + "divides q and zero otherwise.",
                "Quantum Geometry J.1 gives the saturated complete-dephasing witness in every "
                + "positive dimension using Fourier coordinates. With its chosen root omega, "
                + "the Fourier conjugate of the diagonal with entries omega^(-d j) is the "
                + "forward cyclic shift. [J.1 Fourier construction](" + HistorySource + "#L621-L657)",
                "For the qutrit environment, take the ninth root exp(2 pi i / 9). "
                + "The same W and sigma dephase at steps one through eight and give "
                + "the identity at step nine. The four-step qutrit result treats every real "
                + "lambda with |lambda| < 1. "
                + "[Four-step qutrit construction](https://github.com/the-omega-institute/trureturing/issues/31054)"),
            Result(
                "exact-prefix-threshold", "prefix_iff",
                "The dimension bound is sufficient",
                AssessedProvenance.FromRepo(),
                "For each d > 0 and each natural N, a positive semidefinite trace-one "
                + "environment density and one fixed joint unitary realize complete "
                + "dephasing on every qubit matrix at times one through N exactly when "
                + "N + 1 <= d*d. The periodic construction provides the same realization "
                + "for every eligible N at that dimension."),
            Result(
                "dimension-one-next-channel", "dimension_one_next_channel",
                "One environment dimension permits every qubit unitary",
                AssessedProvenance.FromRepo(),
                "For every trace-one environment matrix in dimension one, a map F is the "
                + "actual time-one reduced map of some joint unitary exactly when F is "
                + "conjugation by some qubit unitary. The maximal prefix in dimension one "
                + "has length zero."))));

    private static DocumentBlock Result(string id, string declaration, string title,
        AssessedProvenance provenance, params string[] paragraphs) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), provenance,
            Blocks(paragraphs.Select(paragraph => Paragraph(Text(paragraph))).ToArray()),
            DescribeRole.Theorem);
}
