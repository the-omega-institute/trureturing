using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class ThreeClockAffineFitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The chord defect determines the uniform affine fitting error at three clocks.",
        H("Three-Clock Affine Fit"),
        Blocks(Describe.Lean(
            DescribeId.Create("three-clock-affine-fit-iff"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/ThreeClockAffineFit."
                + "three_clock_affine_fit_iff"),
            H("Exact fitting criterion from the chord defect"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The middle clock is a convex combination of the endpoints. The endpoint errors "
                + "bound the possible shift at the middle clock. Shifting the chord by half its "
                + "signed defect gives an attaining line. Chapter 14 of Omega Unification uses "
                + "the affine condition on reciprocal readings of a positive single-pole response "
                + "with zero visible offset."))),
            DescribeRole.Theorem))));
}
