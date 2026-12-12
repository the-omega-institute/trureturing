using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel.FiniteSections;

internal sealed class CyclicApproximationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/FiniteSections/CyclicApproximation";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026largespacing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite Hankel section and its phase average",
        H("The finite Hankel section and its phase average"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-off-diagonal-phase-mean-error"),
                DeclarationHandle.Create(Owner + ".finiteOffDiagonal_phaseMean_error"),
                H("The finite Hankel section has a bounded phase-average error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a positive cell count and spacing at least one, the off-diagonal "
                    + "trace norm differs from the cell count times the phase mean by at most one plus pi "
                    + "times the first moment of the crossing norms. Wrapped rows cost at most the first "
                    + "moment. The finite Fourier transform gives regularly spaced phase samples, and "
                    + "Lipschitz continuity bounds the sampling error by pi times the same moment."))),
                DescribeRole.Theorem))));
}
