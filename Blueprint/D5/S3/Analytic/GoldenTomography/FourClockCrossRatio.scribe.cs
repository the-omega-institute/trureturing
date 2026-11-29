using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class FourClockCrossRatioDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four ordered scalar readings can exclude a positive one-pole response under bounded error.",
        H("A cross-ratio obstruction from four noisy clocks"),
        Blocks(Describe.Lean(
            DescribeId.Create("four-clock-no-one-pole"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/FourClockCrossRatio."
                + "no_one_pole_of_clock_cross_ratio_lt"),
            H("Bounded reading errors with a free visible offset"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The two ratios of adjacent to longer differences give their smallest product "
                + "at the alternating corner of four separated reading intervals. "
                + "A positive single-pole response preserves the cross ratio of the clocks. "
                + "A strict gap between the clock value and the corner excludes that response "
                + "throughout the four intervals."))),
            DescribeRole.Theorem))));
}
