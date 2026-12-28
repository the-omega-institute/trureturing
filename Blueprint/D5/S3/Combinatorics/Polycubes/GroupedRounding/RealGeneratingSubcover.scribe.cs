using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class RealGeneratingSubcoverDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Polycubes + "GroupedRounding/";
    private const string Module = Grouped + "RealGeneratingSubcover";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A generating subcover preserves the entire grouped real threshold set.",
        H("Real thresholds on a generating subcover"),
        Blocks(
            Describe.Lean(DescribeId.Create("real-threshold-generating-subcover"),
                DeclarationHandle.Create(Module + ".real_scores_generating_subcover"),
                H("Preservation of real threshold feasibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a finite cover and a subcover such that each original row contains a retained row. Choose a nonempty, complete listing for each cover, allowing repetitions. At any natural radius, both covers have the same set of feasible real thresholds, using each cover's own membership groups.")),
                    Paragraph(Text("The real axis-label correspondence puts both covers' constraints on the same axis-label box. From the original cover, keep the same labels and retain its inequalities for the subcover. In the other direction, choose a retained row contained in each original row and transfer its lower bound. Enlarging the retained row changes each added axis's contribution from minus its label to plus its label. All labels are nonnegative, so the score can only increase.")),
                    Paragraph(Text("The argument includes zero axes and zero radius. The threshold equivalence concerns real feasibility. Grid parity and the conditions on changes in a one-exception row order require separate arguments."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FourAxisOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "IntervalGroupedScore"))
        ]));
}
