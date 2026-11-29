using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class ThreeClockOffsetBoundsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three exterior scalar readings bound the visible offset of a positive pole family.",
        H("Visible offset bounds from three clocks"),
        Blocks(Describe.Lean(
            DescribeId.Create("visible-offset-bounds-of-three-clock-fit"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/ThreeClockOffsetBounds."
                + "visible_offset_bounds_of_three_clock_fit"),
            H("An offset interval from an exterior one-pole fit"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Divide every residue by the product of its three distances to the clocks. "
                + "The consecutive divided differences then fix the reweighted mass and first "
                + "moment. The difference between the fitted and actual offsets is the "
                + "reweighted variance about the fitted pole. Its upper bound is the finite "
                + "Bhatia–Davis variance bound on the certified interval. The reduction to "
                + "clock readings applies to the scalar Schur response in Chapter 14 of "
                + "Omega Unification."))),
            DescribeRole.Theorem))));
}
