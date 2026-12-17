using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class TopEigenvalueDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/TopEigenvalue",
            "Moment bounds on the top adjacency eigenvalue.",
            "evidence-not-specified-by-formal-manifest"),
        H("Control of the leading adjacency eigenvalue"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("adjacency-top-error"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/TopEigenvalue.adjacency_top_error"),
                H("Control of the leading adjacency eigenvalue"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The centered fourth trace bounds the spectral perturbation. The rank-one constant mode gives the leading deterministic contribution to the uncentered adjacency matrix."))),
                DescribeRole.Theorem))));
}
