using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FourRowCommonWidthShiftDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FourRowCommonWidthShift";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The integer radius-two optimum gives the exact four-width increment.",
        H("The Least Common Width Shift for Four-Row Covers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("four-row-common-step-four"),
                DeclarationHandle.Create(Module + ".common_step_four"),
                H("A four-width step for four-row covers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a wall-free rectangle in the whole-block source model. Let k be the bilateral "
                        + "axis count and take a reachable nearest coarse Manhattan distance D at least k. "
                        + "A nonempty family of at most four feasible positive sets covers the feasible "
                        + "positive sets by inclusion. The least full-target tick gains a constant integer "
                        + "under a four-width shift at every positive odd width and at every width at least "
                        + "3kM+1, where M is the least common multiple of 1 through (k+1) factorial.")),
                    Paragraph(Text(
                        "The grouped real optimum at radius two is integral by the four-row rounding split. "
                        + "If its value is U, the scaled optimum at radius 2j is jU. The even-floor theorem "
                        + "therefore gives the grid score as twice the floor of jU/2. Increasing j by two "
                        + "increases that score by exactly 2U. The least-tick identity gives the claimed "
                        + "gain at odd widths.")),
                    Paragraph(Text(
                        "Concatenating an optimal radius-four probe gives a lower bound by the same gain at "
                        + "every positive width. The twelve-width recurrence has three times this gain, as "
                        + "measured at width one. At or above the cutoff the sum of three consecutive "
                        + "four-width gains equals three times their common lower bound, so each equals "
                        + "the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("four-row-common-width-shift-iff"),
                DeclarationHandle.Create(Module + ".common_width_shift_iff"),
                H("Four is the least positive common eventual shift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A natural width shift works eventually for every rectangle in the stated class "
                        + "exactly when four divides it. The gain and starting width may depend on each rectangle.")),
                    Paragraph(Text(
                        "The four-width recurrence iterates to every multiple. For necessity, take left "
                        + "margins (1,1,1,1), right margins (3,2,2,2), and D=7. This rectangle has the "
                        + "star-and-triple inclusion cover, and the least tick at width 1+4j is 7+21j. "
                        + "Comparing four steps of a candidate shift q with q steps along this sequence "
                        + "gives 4a=21q for the tail gain a, forcing four to divide q."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FamilyFillParity")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowCommonWidthShift")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEvenRadius"))
        ]));
}
