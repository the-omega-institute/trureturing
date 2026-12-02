using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class MultiplicityFixedMeanDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/MultiplicityFixedMean";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed first moment leaves a logarithmic recovery obstruction throughout the interior of its feasible interval.",
        H("Fixed first moments in Nyman multiplicity recovery"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("admissible-first-moment-interval"),
                DeclarationHandle.Create(Module + ".admissible_mean_iff"),
                H("The feasible first moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For integer q at least two, probability weights on the positive integers with q-th moment "
                    + "at most two attain exactly the first moments in the closed interval from one to one plus "
                    + "the reciprocal of 2 raised to q minus one. The affine line through the first two values "
                    + "of the q-th power function gives the necessary inequality. A distribution supported on "
                    + "the first two multiplicities realizes every value in the interval."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unique-first-moment-endpoints"),
                DeclarationHandle.Create(Module + ".admissible_endpoint_unique"),
                H("Unique weights at the endpoints"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At first moment one, the excess mean forces all mass onto multiplicity one. "
                    + "At the upper endpoint, equality in the affine bound forces support on multiplicities "
                    + "one and two. The mass and first moment determine both weights."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fixed-first-moment-instability"),
                DeclarationHandle.Create(Module + ".fixed_mean_coefficient_instability"),
                H("Instability for each interior first moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix an interior first moment. For every integer n at least two, take the parity "
                        + "witnesses from the higher-moment instability construction. Mix each with the same "
                        + "two-point distribution to hit the prescribed mean. The retained fraction of the "
                        + "witness can be chosen positive independently of n. The affine moment bound and "
                        + "the unused part of the moment budget make the mixture feasible.")),
                    Paragraph(Text(
                        "The common distribution cancels in the difference of the two weights. The exact "
                        + "weighted distance and the full-line coefficient difference therefore scale by "
                        + "the retained fraction. The resulting lower bound concerns abstract probability "
                        + "weights. Applying it to actual zeros requires realizing the witness distributions."))),
                DescribeRole.Theorem)),
        []));
}
