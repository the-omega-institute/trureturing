using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class OddRadiusTwoExceptionPeriodDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Directory + "GroupedRounding/";
    private const string Module = Grouped + "OddRadiusTwoExceptionPeriod";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For the fixed six-axis rectangle and odd radii at least three, the real-score floor exceeds the earliest tick by one exactly when three divides the radius.",
        H("The odd-radius period of the floor discrepancy"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-radius-rectangle-floor-period"),
                DeclarationHandle.Create(Module + ".actual_and_real_floor_at_odd_radius"),
                H("The discrepancy for every odd radius at least three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Keep the complete seven-row cover of the fixed rectangle with six left margins one, right margins (2, 2, 3, 3, 4, 4) and distance fourteen. For each odd radius r at least three, the real score is four thirds of r. The floor of the real-score tick formula equals the least attainable tick plus one if three divides r, and equals it in the other two odd residue classes modulo six.")),
                    Paragraph(Text("For odd radius at least three, labels r/3, r/3, 2r/3, 2r/3, r and r attain score four thirds of r. Denote the first pair by a and b, the middle pair by c and d, and the last pair by e and f. For a common score s, the row pair 29 and 46 gives s at most c plus d. Row 51 then gives a plus b at least twice s minus e minus f. The row pair 52 and 56 gives a plus b at most e plus f minus s. Hence three times s is at most twice e plus twice f, at most four times r. Equality makes rows 52 and 56 tight and forces c and d to equal 2r/3. When three divides r those labels are even, excluding equality on the odd grid.")),
                    Paragraph(Text("Writing r as 6n plus its residue, the grid maximizers can be chosen as (2n+1, 2n+1, 4n+1, 4n+1, 6n+1, 6n+1) in residue one, (2n+1, 2n+1, 4n+3, 4n+1, 6n+3, 6n+3) in residue three, and (2n+1, 2n+1, 4n+3, 4n+3, 6n+5, 6n+5) in residue five. The best grid score is twice the floor of two thirds of r, with two subtracted when three divides r. In this rectangle the common offset in the tick numerator is even. The score calculation and exact timing inequality give the asserted discrepancy."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusTwoExceptionRefutation")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "IntervalGroupedScore")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FillTimePeriodicity"))
        ]));
}
