using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Estimation.DecisionRisk;

internal sealed class PairedLikelihoodSlackDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Estimation/DecisionRisk/PairedLikelihoodSlack";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Opposite decision errors on paired trajectories force slack in a finite likelihood bound.",
        H("Paired trajectories and likelihood-test slack"),
        Blocks(Describe.Lean(
            DescribeId.Create("paired-likelihood-slack"),
            DeclarationHandle.Create(Owner + ".likelihood_dual_slack_ge_pair_price"),
            H("A shared target mass bounds the sum of pair prices"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "At each endpoint, give a target mass, a real score, and a decision error in [0,1]. " +
                    "Each paired atom has nonnegative mass. Count both endpoints of every atom toward " +
                    "the same target mass budget. For positive-mass pairs, the two endpoint errors " +
                    "sum to one and the pair price is at most the negative part of each endpoint score.")),
                Paragraph(Text(
                    "The sum of target mass times score times error is bounded above by the " +
                    "sum of target mass times positive score, minus the total mass-weighted pair price. " +
                    "The proof first prices each positive-mass pair, then sums both endpoint projections " +
                    "with multiplicity."))),
            DescribeRole.Theorem))));
}
