using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability;

internal sealed class AdaptiveTranscriptFisherDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Probability/AdaptiveTranscriptFisher";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite adaptive transcripts have an exact Fisher chain rule and a two-point deficit controlled by prefix overlap.",
        H("Fisher information of finite adaptive transcripts"),
        Blocks(
            Paragraph(Text(
                "A single policy selects a setting from the observed prefix at each round. The outcome type can depend on the setting. "
                + "The empty prefix has mass one, and appending an outcome multiplies the current mass by its conditional mass curve. "
                + "Near each parameter under consideration these curves are nonnegative and sum to one, and they are differentiable at the parameter. "
                + "Fisher information sums squared mass derivatives divided by the mass, with a zero contribution at a zero mass.")),
            Describe.Lean(
                DescribeId.Create("prefix-mass-extend"),
                DeclarationHandle.Create(Module + ".prefixMass_extend"),
                H("Appending an outcome"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every parameter, prefix and outcome of the selected setting, the mass of the extended transcript "
                    + "is the product of the prefix mass and the conditional outcome mass."))),
                DescribeRole.Lemma),
            Describe.Lean(
                DescribeId.Create("prefix-mass-marginal"),
                DeclarationHandle.Create(Module + ".prefixMass_marginal"),
                H("Consistent prefix marginals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At any round and any fixed prefix, summing the extended masses over the selected setting's outcomes recovers "
                    + "the prefix mass as an equality of curves in a neighborhood of the parameter."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("fisher-chain-rule"),
                DeclarationHandle.Create(Module + ".fisher_chain_rule"),
                H("Fisher chain rule"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The Fisher information of the full transcript through n rounds is the sum, from round zero through round n−1, "
                    + "of the selected one-round information averaged under the law of the prefix before that round. On positive masses "
                    + "the product rule adds the two scores. Differentiating conditional normalization centers the increments, so the "
                    + "cross term vanishes. At an outcome of zero mass the mass derivative vanishes by local nonnegativity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("average-transcript-fisher-le"),
                DeclarationHandle.Create(Module + ".averageTranscriptFisher_le"),
                H("Two-point Fisher deficit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose every setting has Fisher information at most Q at each of two parameter values, and its average at those "
                    + "values is at most C. For every n the mean of the two transcript informations is bounded above by nQ minus Q−C "
                    + "times the sum of the prefix overlaps through prefix length n−1. Each overlap sums the smaller of the two masses "
                    + "of the same prefix. At a given prefix the setting agrees at both parameters, so the two nonnegative deficits "
                    + "can both be weighted by that smaller mass. Opposite parameter values give the two-sign instance."))),
                DescribeRole.Theorem))));
}
