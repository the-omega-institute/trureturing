using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class SecondMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/SecondMoment",
            "Exact first and second trace expectations.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Data.Sym.Card")),
        H("The exact second Laplacian trace expectation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-center-lap-sq"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/SecondMoment.integral_centerLap_sq"),
                H("The exact second Laplacian trace expectation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At an interior edge probability the edge variance is one after standardization. Distinct edges cancel in the expectation. On Fin n the normalized traces have second expectations 2 times choose(n,2) divided by n squared for adjacency and 4 times choose(n,2) divided by n squared for the Laplacian."))),
                DescribeRole.Theorem))));
}
