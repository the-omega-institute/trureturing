using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments;

internal sealed class CenteredMatricesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/CenteredMatrices",
            "Edge decompositions of the centered adjacency and Laplacian matrices.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.SimpleGraph.LapMatrix")),
        H("Edge decomposition of the centered Laplacian"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("center-lap-eq"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/CenteredMatrices.centerLap_eq"),
                H("Edge decomposition of the centered Laplacian"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Laplacian is the linear image of the adjacency matrix under diagonal row sums minus the matrix. Subtract the edge expectations and split the centered matrix into standardized scalar edge variables multiplying deterministic edge matrices."))),
                DescribeRole.Theorem))));
}
