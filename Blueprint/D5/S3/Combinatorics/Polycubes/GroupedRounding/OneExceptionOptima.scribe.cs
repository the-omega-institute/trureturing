using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OneExceptionOptimaDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Polycubes + "GroupedRounding/OneExceptionOptima";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three row-pair minima determine the real and grid optima with one exceptional membership pattern.",
        H("Exact grouped scores with one exceptional pattern"),
        Blocks(
            Paragraph(Text("Reflect the counts of patterns absent from the root row. Let p be the parity of the reflected root offset and let a_i be half the difference between the reflected offset of row i and p. The exceptional bit records whether a row disagrees with the root on the designated pattern.")),
            Describe.Lean(DescribeId.Create("one-exception-real-optimum"),
                DeclarationHandle.Create(Module + ".grouped_real_optimum_one_exception"),
                H("The exact real grouped optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Given a nonempty row order, designate an occupied pattern that disagrees with the root on at least one row. Require at most two changes for every other occupied pattern. Set the real height offset of row i to a_i divided by two. The cost of a row pair is the sum of its two height offsets and the capacities of the regular patterns on which both rows agree with the root. Allow repeated rows.")),
                    Paragraph(Text("Let L, N and R be the minimum costs for pairs with exceptional bits 00, 01 and 11 respectively. With exceptional capacity c, the real score is p plus twice the smallest of N, L plus c, R, and the average of L and R. Fixing the exceptional count z leaves an interval problem. The three least pair costs become L plus z, N, and R minus z. The smallest of the four displayed bounds is attained. Calling it q, one attaining count is the greater of zero and q minus L."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("one-exception-grid-optimum"),
                DeclarationHandle.Create(Module + ".grouped_integer_optimum_one_exception"),
                H("The exact grouped grid optimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In addition, let the row order list every row of the cover. In residue class e equal to zero or one, use the integer height offset obtained by flooring (a_i minus e) divided by two. Form the three pair minima in the same way. For that class, take the smallest of N, L plus c, R, and the floor of the average of L and R, then add e. The grid score is p plus twice the larger of the two class optima.")),
                    Paragraph(Text("For a fixed integer exceptional count, the interval slice has an integer optimizer. The two residues are the remainders when converting an integer score threshold into an integer height. In each residue program the minimum of all four bounds is attained at an integer count within the box."))),
                DescribeRole.Theorem),
            Paragraph(Text("These formulas determine the two grouped optima. For an odd-radius natural-threshold cover with mixed offset residues, compare their difference to two score points to decide whether the real-score floor can exceed the grid tick, with the wall-free rectangle and exact tick hypotheses in force."))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalHeightDual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "ThresholdRelaxedTick"))
        ]));
}
