using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class AntiregularLaplacianDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Root coordinates of antiregular Laplacian eigenvectors",
        H("Root coordinates of antiregular Laplacian eigenvectors"),
        Blocks(Describe.Lean(
            DescribeId.Create("eigenvector-root-ne-zero"),
            DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/AntiregularLaplacian.eigenvector_root_ne_zero"),
            H("Root coordinates of antiregular Laplacian eigenvectors"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Every nonzero real Laplacian eigenvector of the explicit connected antiregular graph "
                + "has nonzero coordinate at vertex zero. The zero mode is constant. Each nonconstant "
                + "basis mode has a constant initial segment, one entry balancing its sum, and a "
                + "zero tail. Complementing and adjoining a "
                + "universal vertex gives the next graph in the sequence."))),
            DescribeRole.Theorem))));
}
