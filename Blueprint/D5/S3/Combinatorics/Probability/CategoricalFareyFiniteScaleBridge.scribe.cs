using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalFareyFiniteScaleBridgeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareyFiniteScaleBridge", H("Finite determinant bridge by exact consecutive Farey coin gaps"), Blocks(
            Paragraph(Text("For determinant caps 36 through 200, twelve forbidden-interval covers with 1606 blocks certify the lower scale thresholds needed by the terminal simplex conductor. Each block names an actual consecutive denomination pair; ordinary Lean reduction checks all inequalities and coverage. No native decision oracle, floating point or numerical approximation is used. The separate terminal simplex and actual positive-box attachment are not asserted in this producer.")),
            Describe.Lean(DescribeId.Create("consecutive-coin-gap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.consecutive_coin_gap"),
                H("Consecutive coin obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonnegative combination of q and q−1 with at most k total coins is at most kq; with at least k+1 coins it is at least (k+1)(q−1). Every integer strictly between these bounds is forbidden."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("gap-cover-sound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.gapCover_sound"),
                H("Soundness of checked interval covers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Starting at the left endpoint, each checked block excludes every scale through its inclusive right endpoint using one actual bounded consecutive coin test. Induction over the checked list excludes every scale below the terminal threshold."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-bridge-scale-lower"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyFiniteScaleBridge.finite_bridge_scale_lower"),
                H("Exact finite bridge lower threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every determinant cap from 36 through 200 belongs to one of twelve ranges. Use the smaller cap's checked consecutive-coin obstruction list to certify the range threshold. Every positive scale passing all its bounded consecutive coin tests must be at least that threshold."))), DescribeRole.Theorem)
        )));
}
