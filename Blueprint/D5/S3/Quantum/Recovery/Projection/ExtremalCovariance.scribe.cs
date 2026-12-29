using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class ExtremalCovarianceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ExtremalCovariance", H("Finite extremal covariance rigidity"), Blocks(
            Describe.Lean(DescribeId.Create("off-axis-covariance"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ExtremalCovariance.offAxisCovariance"),
                H("Finite normalized off-axis covariance"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two off-axis price-side sets carry a sum of finite weighted squares."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("extremal-covariance-deficiency"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ExtremalCovariance.extremal_covariance_deficiency"),
                H("Exact extremal covariance deficiency"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A disjoint finite partition into same-sign, opposite-sign and two off-axis price sides, reciprocal axis balance, two vanishing moments, and exact or floor-cross budgets imply an explicit diagonal deficiency inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-rank-off-axis-zero"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ExtremalCovariance.full_rank_off_axis_zero"),
                H("Full branch rank forces off-axis zeros"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the same finite partition and moment hypotheses, full own-diagonal rank, positive off-axis weights and nonnegative own-axis excess force every off-axis coordinate to vanish. The physical recovery-row route derivation and repeated peeling remain written mathematics."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reciprocal-floor-obstruction"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/ExtremalCovariance.reciprocal_floor_obstruction"),
                H("Reciprocal double-floor obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A strict squared directional cosine bound excludes simultaneous lower bounds at the positive floor for the two reciprocal products."))), DescribeRole.Theorem))));
}
