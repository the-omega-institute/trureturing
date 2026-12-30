using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class AxisCountCutoffDocument : IScribeDocumentDefinition
{
    private const string Polycubes = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Polycubes + "GroupedRounding/";
    private const string Module = Grouped + "AxisCountCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A uniform odd-radius cutoff on one more bilateral axis also works on the original axes.",
        H("How the uniform cutoff depends on axis count"),
        Blocks(
            Describe.Lean(DescribeId.Create("physical-cutoff-of-succ"),
                DeclarationHandle.Create(Module + ".physical_cutoff_of_succ"),
                H("A valid cutoff descends by one axis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let the axis count and cutoff be natural numbers. If the cutoff works uniformly with one more bilateral axis, it also works at the original axis count. Both cutoff conditions use reachable exact covers, a complete row listing with one varying membership pattern, and at most two changes in every other pattern. The odd-radius comparison uses each radius's own least attainable tick, when both ticks exist.")),
                    Paragraph(Text("In the finite-window test, add a zero-weight axis absent from every cover row. The old quota, the row count, and all old membership patterns are preserved. The new axis belongs to the constant absent pattern. That pattern may already occur among the old axes.")),
                    Paragraph(Text("The new axis contributes its label with a minus sign in every row. For real scores, assigning it the smallest admissible label, the radius modulo two, attains the optimum of the lifted cover. For grid scores, add that same label to the aggregate of the always-absent pattern. To go back, subtract that label and clip the aggregate at its old upper bound, which has the required parity. If the pattern was absent before the lift, its old aggregate is zero. Thus the real and grid optima decrease by the same amount, and the floor gaps agree at every radius. The finite-window criterion transfers the comparison to the smaller axis count.")),
                    Paragraph(Text("This lets a failed cutoff in any dimension give a lower bound in every larger dimension. The larger dimensions still require their own upper bounds."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OneExceptionOptima")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealAxisScores")),
            DocumentEdge.Dependency.Create(GidRef.Create(Polycubes + "MembershipParityFill"))
        ]));
}
