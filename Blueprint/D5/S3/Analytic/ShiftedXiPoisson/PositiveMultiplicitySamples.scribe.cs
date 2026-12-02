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
                DescribeId.Create("positive-multiplicity-samples-rank"),
                DeclarationHandle.Create(Module + ".positive_samples_injective_iff"),
                H("Rank criterion at distinct positive nodes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a known bound M of at least two and M distinct sample locations "
                        + "in (0, 1], with depth r = 4k/(1 + k)². After rescaling each exact reading "
                        + "by (1 + k)r², an invertible change of the weight coordinates gives "
                        + "the column H(r) = (1 + √(1 − r))²/r² and the polynomial columns "
                        + "of degrees zero through M − 2.")),
                    Paragraph(Text(
                        "The samples identify all real weights exactly when the coefficient of "
                        + "degree M − 1 in the Lagrange interpolant of H is nonzero. If the "
                        + "coefficient vanishes, that interpolant gives a polynomial dependence "
                        + "and a nonzero signed weight vector with zero readings. Splitting the "
                        + "vector into positive and negative parts gives a collision between "
                        + "nonnegative weights with unrestricted total mass."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-multiplicity-samples-identify"),
                DeclarationHandle.Create(Module + ".positive_samples_identify_of_even_or_one"),
                H("Identification at every design for one multiplicity or an even bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a known bound M, take M distinct locations in (0, 1]. At M = 1 "
                        + "the sole rescaled sample is a positive multiple of the single weight.")),
                    Paragraph(Text(
                        "For an even bound, the derivative of the square-root kernel of order M − 1 "
                        + "is strictly negative in the interior. Repeated Rolle steps identify the "
                        + "highest interpolation coefficient with an interior derivative value "
                        + "divided by a positive factorial. Continuity at the right endpoint "
                        + "permits the sample at k = 1."))),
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
