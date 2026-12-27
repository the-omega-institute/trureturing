using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class GroupedTwoExceptionFourMultipleDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "GroupedTwoExceptionFourMultiple";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cover with two exceptional membership patterns cannot attain a two-point real-to-grid score gap at a positive multiple of four.",
        H("Multiples of four exclude a two-point gap"),
        Blocks(
            Describe.Lean(DescribeId.Create("no-two-point-gap-at-a-multiple-of-four"),
                DeclarationHandle.Create(Module + ".no_gap_at_four_multiple"),
                H("The real threshold at the grid optimum plus two is infeasible"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a finite cover, a complete nonempty row order and two distinct occupied membership patterns. All other patterns change at most twice. At a positive radius divisible by four, if the grouped grid evaluator returns p, the grouped real evaluator cannot attain the threshold p plus two.")),
                    Paragraph(Text("A gap at such a radius would occur at a least gap radius also divisible by four, since all gap radii are odd multiples of the first. If the real optimum there were divisible by four, halving the radius would give an even real optimum at a smaller radius, contradicting the characterization of the first radius. It suffices to exclude a gap with real score congruent to two modulo four.")),
                    Paragraph(Text("At that score, use the half-grid witness and the necessity of all four exceptional-bit combinations on tight rows. The finite Farkas alternative supplies a probability weight on tight rows, balanced on all interior coordinates, with positive mass on a specified exceptional-bit relation. Otherwise a small feasible step with the boundary coordinates fixed would raise every tight row with that relation.")),
                    Paragraph(Text("Representing row weights as consecutive cells of a unit interval pairs that positive-weight row with the cell half a unit away modulo one. Every balanced ordinary column occupies an interval of half the mass after orientation, so its signs cancel across the pair when the count is interior. Boundary counts have doubled coordinates divisible by four, so their contributions to the paired score vanish modulo eight. The exceptional doubled counts are odd, and the paired score is four modulo eight. This forces the exceptional signs within each row to have a relation determined by the two counts modulo four. Choosing the opposite relation for the positive-weight row gives the contradiction."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/Convexity/FarkasAlternative")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionRadiusClass")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "GroupedTwoExceptionTightRows"))
        ]));
}
