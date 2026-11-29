using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class FourClockOffsetIdentityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four exterior scalar readings determine three reweighted moments and an offset relation.",
        H("Recover reweighted moments from four exterior clocks"),
        Blocks(Describe.Lean(
            DescribeId.Create("four-clock-offset-iff"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/FourClockOffsetIdentity."
                + "four_clock_offset_iff"),
            H("Four readings with a free visible offset"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Work with the signed difference of two finite scalar Schur responses. "
                + "After reweighting, each clock reads a cubic polynomial in the pole. "
                + "Subtract the reading at the first clock from the other readings "
                + "and eliminate successively to recover the moments through degree two. "
                + "The remaining cubic moment equals the change in the visible offset. "
                + "This relation applies to the finite observations in Omega Unification "
                + "Chapter 14."))),
            DescribeRole.Theorem))));
}
