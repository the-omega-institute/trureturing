using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedTwoExceptionFirstRadiusDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedTwoExceptionFirstRadius";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "If every occupied pattern except for two changes at most twice in a complete row order, then the positive even two-point gap radii are empty or exactly the odd multiples of two.",
        H("The first two-point gap radius"),
        Blocks(
            Describe.Lean(DescribeId.Create("first-two-point-gap-radius"),
                DeclarationHandle.Create(Module + ".gap_iff_odd_half_radius_and_gap_at_two"),
                H("A gap at a positive even radius is determined at radius two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a finite cover with a complete nonempty row order and two distinct occupied membership patterns. Every other pattern changes at most twice between consecutive rows. For a positive integer h, there is a grid optimum p at radius 2h whose successor threshold p plus two is real-feasible exactly when h is odd and the attained real optimum at radius two is two above the grid optimum there.")),
                    Paragraph(Text("Suppose the gap occurs at radius 2h. Let s be the even optimal real score and take a half-grid optimizer with doubled exceptional counts A and B, both odd. For each prescribed pair of exceptional signs, there is a probability weight on tight rows, balanced on all interior columns and positive on at least one row of the prescribed pair. The finite Farkas alternative gives this weight because a direction raising all those rows would yield a small feasible step and contradict the tight-row theorem.")),
                    Paragraph(Text("Represent the weight as consecutive cells of the unit interval. A half-turn of the cell coordinate pairs each positive-weight row with a tight row. A balanced ordinary column occupies an interval of half the mass after orientation, so the interior ordinary contributions cancel. A boundary doubled count is a multiple of 2h, and the sum of two signs is even. Thus the sum of the two scores is congruent modulo 4h to the contributions of the two exceptional columns.")),
                    Paragraph(Text("The oddness of A and B and the evenness of s force the exceptional signs of a pair to flip together or to repeat together. Two flips imply that s is a multiple of 2h. If the signs always repeat, use the tight sign choices plus-plus, plus-minus and minus-plus. Their congruences yield that A and B are multiples of h. Oddness of A makes h odd, and evenness of s then forces s to be a multiple of 2h as well.")),
                    Paragraph(Text("Scaling back to radius two therefore gives an even real optimum. The least positive half-radius in the period theorem is one, so radius two has a gap and h is odd. Conversely the radius-multiple law propagates a gap at radius two to every positive odd multiple."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/Convexity/FarkasAlternative")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionRadiusClass")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionRadiusMultiples")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionTightRows"))
        ]));
}
