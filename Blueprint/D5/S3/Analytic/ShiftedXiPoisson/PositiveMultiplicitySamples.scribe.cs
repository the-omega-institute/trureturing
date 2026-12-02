using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class PositiveMultiplicitySamplesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/PositiveMultiplicitySamples";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive sampling of bounded Nyman multiplicities",
        H("The known multiplicity bound determines the rank behavior"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-multiplicity-samples-identify"),
                DeclarationHandle.Create(Module + ".positive_samples_identify_of_even_or_one"),
                H("Identification at every design for one multiplicity or an even bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "With a known positive multiplicity bound M, rescaling the exact coefficient "
                        + "at a positive sample gives one square-root kernel column and the "
                        + "polynomial columns through degree M − 2. The kernel column is positive, "
                        + "which proves the single-weight case.")),
                    Paragraph(Text(
                        "For an even bound, the derivative of the square-root kernel of order M − 1 "
                        + "is strictly negative in the interior. Repeated Rolle steps prevent a "
                        + "polynomial of degree at most M − 2 from matching this column at M points. "
                        + "Continuity at the right endpoint permits the sample at k = 1. "
                        + "The polynomial coordinates then recover all real weights."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-multiplicity-samples-collide"),
                DeclarationHandle.Create(Module + ".positive_samples_collision_of_odd"),
                H("A collision at some design for an odd bound greater than one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For an odd bound of at least three, the derivative of order M − 1 is "
                        + "positive near depth zero and negative near depth one. Moving a strictly "
                        + "ordered tuple of interior depths continuously between those regions "
                        + "makes the leading interpolation coefficient cross zero.")),
                    Paragraph(Text(
                        "The resulting polynomial gives a nonzero weight difference with zero "
                        + "readings. Its positive and negative parts give distinct nonnegative "
                        + "weights with the same exact readings. The total mass may vary."))),
                DescribeRole.Theorem)),
        []));
}
