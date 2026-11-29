using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class ErasedSecondPronyMomentDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact second-moment range in a scalar Prony window with one erased reading.",
        H("An erased reading in a five-moment window"),
        Blocks(Describe.Lean(
            DescribeId.Create("erased-second-moment-iff"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/ErasedSecondPronyMoment."
                + "erased_second_moment_iff"),
            H("The attainable second moments"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The pole cap gives the lower bound and weighted Cauchy–Schwarz gives "
                + "the upper bound. Every admissible completion is realized by symmetric "
                + "outer poles and a possibly inactive pole at zero. For positive fourth "
                + "moment, the leading two-by-two Hankel minor is positive. The determinant "
                + "of the full three-by-three section vanishes only at the upper bound."))),
            DescribeRole.Theorem))));
}
