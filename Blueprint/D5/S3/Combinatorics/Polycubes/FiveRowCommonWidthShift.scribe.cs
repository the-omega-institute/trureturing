using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowCommonWidthShiftDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowCommonWidthShift";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Five covering rows suffice for a common affine width shift of twelve, and two rectangles force its minimality.",
        H("The Least Common Width Shift for Five-Row Covers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-step-twelve"),
                DeclarationHandle.Create(Module + ".common_step_twelve"),
                H("An affine shift of twelve widths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In the wall-free whole-block source model of Quantum Geometry §38.48.2 "
                        + "([English](https://github.com/the-omega-institute/trureturing-books/blob/"
                        + "bf8cca94eedc77f7385283255eaabf206737c38d/books/quantum-geometry/en/"
                        + "ch38-s48-fractal-isomorphic-hierarchy-and-1to2-spatiotemporal-renormalization.md#L202), "
                        + "[Chinese](https://github.com/the-omega-institute/trureturing-books/blob/"
                        + "bf8cca94eedc77f7385283255eaabf206737c38d/books/quantum-geometry/zh/"
                        + "ch38-s48-fractal-isomorphic-hierarchy-and-1to2-spatiotemporal-renormalization.md#L202)), "
                        + "take a nearest coarse Manhattan distance at least the number k of bilateral axes. "
                        + "Assume a nonempty family of at most five "
                        + "feasible positive sets such that every feasible positive set contains a member of the family. "
                        + "The least full-target tick has a constant integer gain under a twelve-width shift at "
                        + "every positive odd width and at every width at least 3kM+1, where M is the least common "
                        + "multiple of the positive integers through (k+1) factorial. The gain may depend on the rectangle and distance.")),
                    Paragraph(Text(
                        "At even radius, the mixed-coordinate box and its signed row offsets scale from radius two. "
                        + "At radius two the frozen floor theorem gives the loss as zero, two thirds, one, or four thirds. "
                        + "Three times the continuous score is therefore integral. A radius shift of twelve changes "
                        + "half the continuous score by an integer, which passes unchanged through the grid floor. "
                        + "The least-tick grid identity yields the "
                        + "recurrence at odd widths. Appending an optimal radius-twelve probe gives the matching "
                        + "one-sided inequality at every positive width. Comparing repeated shifts with the "
                        + "dimension-only recurrence identifies the gain after subtracting linear growth. "
                        + "The certified-step constancy theorem makes the inequality an equality from its established cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-width-shift-iff"),
                DeclarationHandle.Create(Module + ".common_width_shift_iff"),
                H("Classification of common eventual width shifts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "A natural width shift has an eventual constant integer gain on every rectangle in the "
                        + "stated class exactly when twelve divides the shift. The cutoff and gain may vary "
                        + "independently with the instance. The frozen exact tick formula for the four-row star "
                        + "and the exact grid scores for the sharp five-row rectangle force divisibility by four "
                        + "and by six, respectively. Iteration "
                        + "of the twelve-width recurrence proves sufficiency."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ComplementaryFillShift")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "EffectiveFillPeriod")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowRadiusSpectrum")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FamilyFillParity"))
        ]));
}
