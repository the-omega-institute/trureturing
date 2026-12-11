using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class RightTailInertiaDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/RightTailInertia";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026hankelrighttail");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed spectrum of the Hankel right tail",
        H("Signed spectrum of the Hankel right tail"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("right-tail-inertia"),
                DeclarationHandle.Create(Owner + ".right_tail_inertia"),
                H("Every right tail has infinitely many eigenvalues of both signs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Compress the Lebesgue square-integrable Hankel operator by zero extension and its "
                    + "adjoint. Translate the tail unitarily onto the positive half-line. The resulting integral "
                    + "operator equals the trace-class series for the shifted kernel. Weighted analysis and its "
                    + "adjoint are injective. Finite subspaces with either strict sign transfer from the coefficient "
                    + "space by dense range. The resulting compact self-adjoint operator is injective. Its real "
                    + "eigenvalues occur infinitely often in each sign, and both signs accumulate at zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("large-spacing-trace-expression-of-negative-spectrum"),
                DeclarationHandle.Create(Owner + ".large_spacing_trace_expression_of_negative_spectrum"),
                H("The negative eigenvalues give the excess in the trace-norm expression"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The trace of the full Hankel operator is one sixteenth. Evaluating the trace "
                    + "and trace norm in an orthonormal eigenbasis expresses their difference as twice the "
                    + "absolutely convergent sum of the magnitudes of the negative eigenvalues. Substituting the "
                    + "trace value gives the exact constant in the trace-norm expression used for the large-spacing coefficient."))),
                DescribeRole.Theorem))));
}
