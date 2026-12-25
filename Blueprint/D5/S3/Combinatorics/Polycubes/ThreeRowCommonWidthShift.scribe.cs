using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ThreeRowCommonWidthShiftDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "ThreeRowCommonWidthShift";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonempty cover by at most three feasible rows makes the even-radius score attainable on the grid.",
        H("The Least Common Width Shift for Three-Row Covers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-row-common-step-two"),
                DeclarationHandle.Create(Module + ".common_step_two"),
                H("A two-width step for three-row covers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a wall-free rectangle and minimize the tick for filling the entire target "
                        + "from a family of whole source blocks at fixed nearest coarse Manhattan distance D. "
                        + "Let k count bilateral axes and require D at least k. Use the aligned sign selecting "
                        + "the larger margin on each bilateral axis, with ties oriented to the right. "
                        + "Take a nonempty family of at most three feasible positive sets. Every feasible positive set contains a member of this family.")),
                    Paragraph(Text(
                        "A width step of two has the same tick gain at every positive odd width and every "
                        + "width at least 3kM+1, where M is the least common multiple of 1 through (k+1) factorial. "
                        + "The gain is the least tick at width three minus the least tick at width one.")),
                    Paragraph(Text(
                        "A nonzero even-radius rounding loss requires three interior grouped coordinates. "
                        + "An extreme point with three interior coordinates requires at least four tight rows. "
                        + "With at most three rows the exact grouped optimum is attained on the original grid. "
                        + "Scaling the even-radius optimum gives its linear growth. Appending a radius-two "
                        + "optimal probe gives a one-sided increment at every positive width. The prior twelve-width "
                        + "recurrence fixes the gain on the tail and forces equality along the two-width step."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-row-common-width-shift-iff"),
                DeclarationHandle.Create(Module + ".common_width_shift_iff"),
                H("Two is the least positive common eventual shift"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A natural width step works eventually for every fixed rectangle in this class "
                        + "exactly when the step is even. The gain and starting width may depend on the rectangle.")),
                    Paragraph(Text(
                        "The two-width recurrence iterates to all even steps. The complementary two-row "
                        + "rectangle with left margins (1,1,1), right margins (3,2,2) and D=5 belongs to "
                        + "the class. Its odd and even stabilized branches have different constants, which "
                        + "excludes every odd common step."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ComplementaryMarginOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowCommonWidthShift")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEvenRadius"))
        ]));
}
