using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class JointKernelHexagonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A joint hexagon obstruction for three sector kernel lines",
        H("A joint hexagon obstruction for three sector kernel lines"), Blocks(
            Describe.Lean(DescribeId.Create("mub-kernel-edge-hexagon-support"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.edge_hexagon_support"),
                H("One zero-sum edge has a hexagon support bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three literal raw dots on one edge sum to zero. Their common absolute cap bounds each weighted edge evaluation by the cap times the difference between the largest and smallest weight. For a nonnegative cap, assigning the two extreme weights opposite saturated dots and the remaining weight a zero attains this bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-kernel-dual-row-contraction"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.weighted_kernel_equation"),
                H("The four original site kernel equations give the literal edge weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A freely chosen real dual vector is contracted with the four kernel equations of a unit-diagonal symmetric site Gram. Every edge coefficient is the sum of the two cross products of a kernel coordinate and a dual coordinate. This formula does not introduce joint diagonalization, nearly flat frame assumptions or a surrogate cross Gram."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-kernel-six-edge-support"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.actual_heron_kernel_dual_bound"),
                H("The six edges give one joint certificate across all sectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three inputs are real symmetric four-by-four matrices with unit diagonals and supplied kernel vectors. Each unordered pair of sites has a triple of off-diagonal entries satisfying both signed Heron inequalities. Summing the edge support bounds gives a necessary dual inequality for any three dual rows."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-kernel-dense-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.dense_orthogonal_kernel_gap"),
                H("Three dense orthogonal kernel directions fail the joint test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three explicit integer columns have common normalization 171 and come from a rational orthogonal frame. The three literal kernel equations together contradict the common six-edge zero-sum and cap conditions at eleven sixteenths. In the displayed integer normalization the dual requires 5378 and permits at most 43021/8."))), DescribeRole.Theorem))));
}
