using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class ExteriorResolventTwoClockBoundsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed spectral mass and a first exterior reading constrain a second reading.",
        H("Two Exterior Resolvent Readings"),
        Blocks(Describe.Lean(
            DescribeId.Create("exterior-resolvent-two-clock-bounds"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/ExteriorResolventTwoClockBounds."
                + "exterior_resolvent_two_clock_bounds"),
            H("Bounds from the pole range, mass and first reading"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The spectral masses are nonnegative with positive total mass. Both real clocks "
                + "lie above the pole interval. The lower bound uses the chord between the two "
                + "pole endpoints. The upper bound follows from Cauchy–Schwarz applied to the "
                + "two reciprocal ratios of distances from each pole. The fourth-moment defect "
                + "of a scalar compression supplies the total residual mass in Chapter 14 "
                + "of Omega Unification."))),
            DescribeRole.Theorem))));
}
