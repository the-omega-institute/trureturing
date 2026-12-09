using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class RealSkewSpectralBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/RealSkewSpectralBounds";
    private static readonly LibraryNoteRef SkewRank =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/gantmacher1959skewrank");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank parity and the spectral theorem give bounds for real skew contractions.",
        H("Rank and trace bounds for real skew matrices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-skew-determinant"),
                DeclarationHandle.Create(Module + ".det_skew_odd"),
                H("Singularity in odd dimension"),
                Display(Seq(Call("det", F.Id("K")), Sp, Eq, Sp, F.D(0))),
                AssessedProvenance.FromLiterature(SkewRank),
                Blocks(Paragraph(Text(
                    "A real skew-symmetric square matrix K of odd order is singular. " +
                    "Gantmacher records the classical even-rank theorem in The Theory of Matrices, " +
                    "volume II, chapter XI, section 4, Theorem 6. Here alternation descends to the " +
                    "radical quotient, and a symplectic basis makes its dimension even. " +
                    "That quotient dimension equals the matrix rank."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("trace-below-rank"),
                DeclarationHandle.Create(Module + ".trace_le_rank_of_complement_posSemidef"),
                H("Trace is at most rank below the identity"),
                Display(Seq(Call("tr", F.Id("A")), Sp, Leq, Sp, Call("rank", F.Id("A")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let A be a finite real square matrix. If I minus A is positive semidefinite, " +
                    "then A is symmetric, and its eigenvalues are at most one by the spectral theorem. " +
                    "Every zero eigenvalue contributes zero to the trace, and each nonzero eigenvalue " +
                    "contributes at most one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("skew-frobenius-defect"),
                DeclarationHandle.Create(Module + ".skew_trace_defect_lower"),
                H("Loss of squared Frobenius norm"),
                Display(Seq(F.Id("n"), Sp, Minus, Sp, Call("tr", Seq(F.Id("K"), Sup(F.Id("T")), F.Id("K"))),
                    Sp, Geq, Sp, F.Id("d"))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real skew-symmetric n-by-n contraction K, the displayed inequality holds " +
                    "with d equal to one when n is odd, and with d equal to two when n is even and K " +
                    "is singular. The contraction hypothesis means I minus K transpose times K " +
                    "is positive semidefinite. The spectral trace bound gives a loss at least the " +
                    "nullity of K. Rank parity supplies the two nullity bounds. The three-by-n " +
                    "flat-product purity proof uses these inequalities in request #1831."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("singular-skew-defect-rank"),
                DeclarationHandle.Create(Module + ".even_singular_skew_defect_rank_lower"),
                H("Rank of the even singular skew defect"),
                Display(Seq(F.D(2), Sp, Leq, Sp, Call("rank", Seq(F.Id("I"), Sp, Minus, Sp,
                    F.Id("K"), Sup(F.Id("T")), F.Id("K"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a real singular skew-symmetric matrix K of even order, the kernel of K " +
                    "has dimension at least two. The defect fixes every vector of that kernel, " +
                    "so the kernel lies in its image."))),
                DescribeRole.Theorem))));

    private static Formula Sup(Formula power) => Seq(Caret, Grp(power));

    private static StatementSource Display(Formula formula) =>
        StatementSource.FromAuthor(Disp(formula));
}
