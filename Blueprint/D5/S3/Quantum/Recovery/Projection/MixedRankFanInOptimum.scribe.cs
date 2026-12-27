using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class MixedRankFanInOptimumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mixed-rank fan-in optimum", H("Exact actual three-label full-gate loss and directed fan-in"), Blocks(
            Describe.Lean(DescribeId.Create("compressed-lower-bound"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum.compressed_lower_bound"),
                H("Exact compressed mixed-rank source-budget lower bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The protected binary row cone with the displayed two shared-type source reserves implies an explicit quadratic inequality in the loss. The least possible positive loss is the isolated radical (39 plus square root of 905) divided by 77. This is a compressed local full row-gate bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-fan-in-lower-bound"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum.actual_fan_in_lower_bound"),
                H("Actual three-label loss cannot be smaller than the quadratic root"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary nonnegative effective coefficients on branching (1,1,2), reference dimension two, the physical residual source caps are t,t,5t minus 4 after private commitments. Testing the full reciprocal simplex gate, averaging the two unit-label denominators and using the strict arithmetic reciprocal inequality produces the compressed protected binary cone. The lower bound requires no symmetry of the original row."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("compressed-attainment"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum.compressed_attainment"),
                H("Exact directed compressed allocation at the quadratic loss"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal forward-only effective coefficients satisfy the exact compressed row cone and the source amounts. Both reserve radicands are controlled by the same algebraic relation; no numerical root or discretized adversary is used."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-fan-in-attainment"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum.actual_fan_in_attainment"),
                H("Full actual three-label simplex gate and physical payments attained"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit original effective row has equal positive forward cross returns from the two unit labels to the rank-two label. All other crosses vanish. Its exact per-source physical payments are the displayed caps. A rational concavity remainder for the two own denominators proves the full simplex gate, not merely its symmetric, singleton or pair-face tests. Combined with the actual lower bound this establishes exact optimality in the effective scalar row model; the general finite group and arbitrary CPTP attachment is the previous written incidence theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("compressed-mandatory"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum.compressed_mandatory"),
                H("Compressed optimal full-gate coefficients are forced"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the exact radical loss, weighted arithmetic-geometric mean bounds expose the compressed full cone. The two source bounds force both equalities, reverse cross zero, and the unique forward and own coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-fan-in-mandatory"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum.actual_fan_in_mandatory"),
                H("Every optimal actual effective row is the same directed fan-in"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The compressed mandatory coefficients and the original physical budget inequalities eliminate within-unit and reverse crosses. An explicit positive interior tight probability then forces equality of the two original unit-label denominators by the squared strict convexity remainder. Both original forward crosses and both unit own entries are forced, not just their average. This is rigidity for this particular actual three-label row, not a statement about all nonbinary recovery."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-fan-in-own-only-gap"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/MixedRankFanInOptimum.actual_fan_in_own_only_gap"),
                H("Actual own-only routes fail even at loss nine tenths"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any own-only original route at positive loss no more than nine tenths with the same physical source caps would contradict the compressed determinant cone. Since the exact fan-in loss lies strictly below nine tenths, directed fan-in gives a strict physical improvement. The more general two-homogeneous-type price and cap theorem and exact global private-row family attachment remain written proofs, not extra native claims."))), DescribeRole.Theorem)
        )));
}
