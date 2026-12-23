using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class RootedRankOneSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Simple spectrum of the augmented matrix",
        H("Simple spectrum of the augmented matrix"),
        Blocks(Describe.Lean(
            DescribeId.Create("apex-rank-one-simple-spectrum"),
            DeclarationHandle.Create("D5/S3/Combinatorics/SpectralGraph/RootedRankOneSpectrum.apexRankOne_simple_spectrum"),
            H("Simple spectrum of the augmented matrix"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Start with a real symmetric positive semidefinite matrix whose kernel is the constant "
                + "line and whose positive eigenvectors never vanish at the distinguished root. Append a "
                + "zero apex and add the outer product of a vector supported at the root and apex. With "
                + "nonzero apex coefficient, the apex coordinate determines each eigenvector up to "
                + "scale. The augmented matrix has simple spectrum and excludes the old positive "
                + "eigenvalues."))),
            DescribeRole.Theorem))));
}
