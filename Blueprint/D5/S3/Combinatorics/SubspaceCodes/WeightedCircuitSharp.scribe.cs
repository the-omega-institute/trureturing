using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class WeightedCircuitSharpDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact extremizers of the weighted parity rank cap",
        H("Exact extremizers of the weighted parity rank cap"), Blocks(
            Describe.Lean(DescribeId.Create("weighted-circuit-tight-segment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.weightedCubeParity_segment"),
                H("An entire sharp response-loss segment is attained"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Keep the exact signed-shift and loss kernels of WeightedCircuitParity. Give every residual coordinate weight a+b and tune the shift so a chosen level evaluates in the interval from a-b through a. Every other level is outside both kernels. The two exact aggregate readouts therefore trace a continuous tight segment on any maximizing level."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-circuit-rank-plateau"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_plateau_attains"),
                H("An entire winning level inside the kernel plateau attains the cap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("In the unequal-weight problem, extend or restrict any other subset to the chosen level. The resulting signed-shift gap is at least twice the minimum weight per rank step. Opposite-parity contributions cancel on the tail, while off-level same-parity contributions vanish. The converse antichain rigidity argument is separate written work."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-circuit-rank-window"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitSharp.rank_window"),
                H("Two extreme rank sums determine the exact plateau window"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Only the smallest and largest attainable weight sums at the selected rank are needed to test whether all its shifted arguments are on the plateau. This removes the subset scan from that witness check and does not presume a Bell routing optimum."))), DescribeRole.Theorem))));
}
