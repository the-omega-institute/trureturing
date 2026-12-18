using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class JointKernelHexagonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A joint hexagon obstruction for three sector kernel lines",
        H("A joint hexagon obstruction for three sector kernel lines"), Blocks(
            Describe.Lean(DescribeId.Create("mub-kernel-edge-hexagon-support"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.edge_hexagon_support"),
                H("One raw edge has an exact hexagon support bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three literal raw dots on one edge sum to zero. Their common absolute cap bounds each weighted edge evaluation by the cap times the difference between the largest and smallest weight. The bound is attained by the vertex with opposite extreme dots and a zero; at the sharp Heron radius the nonlinear constraints already contain all six vertices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-kernel-dual-row-contraction"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.weighted_kernel_equation"),
                H("The four original site kernel equations give the literal edge weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A freely chosen real dual vector is contracted with the four kernel equations of a unit-diagonal symmetric site Gram. Every edge coefficient is the sum of the two cross products of a kernel coordinate and a dual coordinate. This formula does not introduce joint diagonalization, nearly flat frame assumptions or a surrogate cross Gram."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-kernel-six-edge-support"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.joint_dual_bound"),
                H("The six edges give one joint certificate across all sectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the exact support bounds over the six sites pairs. For arbitrary kernel frames, the written separation argument makes the family of dual tests complete for the convex edge relaxation, not for the underlying nonlinear physical problem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-kernel-dense-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.dense_orthogonal_kernel_gap"),
                H("Three dense orthogonal kernel directions fail the joint test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three explicit integer columns have common normalization 171 and come from a rational orthogonal frame. Each separately has a rational positive semidefinite rank-three completion of unit diagonal and small raw dots, as checked by exact replay. Nevertheless the three literal kernel equations together contradict the common six-edge zero-sum and cap conditions, already at eleven sixteenths. This is outside the near-Hadamard obstruction and is not a solution of unrestricted MUB-six."))), DescribeRole.Theorem))));
}
