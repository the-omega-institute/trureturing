using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Spectral;

internal sealed class NormalizedSpectraDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/NormalizedSpectra",
            "Spectral normalization for adjacency and Laplacian traces.",
            "evidence-not-specified-by-formal-manifest"),
        H("Spectral energy bounds in normalized coordinates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("certificate-normalized"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/NormalizedSpectra.certificate_normalized"),
                H("Spectral energy bounds in normalized coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Normalize the centered matrices by the product of the Bernoulli standard deviation and the square root of the vertex count. The scalar certificate then bounds normalized positive and negative spectral energies using normalized traces."))),
                DescribeRole.Theorem))));
}
