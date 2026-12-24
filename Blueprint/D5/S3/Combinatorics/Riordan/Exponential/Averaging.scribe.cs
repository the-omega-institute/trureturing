using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Riordan.Exponential;

internal sealed class AveragingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The normalized finite averages intertwine the original and diagonal actions.",
        H("Averaging formal substitutions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("average-intertwines"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Riordan/Exponential/Averaging.average_intertwines"),
                H("The averaging identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Average the substitutions after dividing by their linear coefficients, and average the multipliers separately in each residue after dividing by their constant coefficients. The substitution average has zero constant coefficient and linear coefficient one. Each multiplier average has constant coefficient one.")),
                    Paragraph(Text(
                        "For a finite group representation by common substitutions and block multipliers, left translation reindexes both sums. The original action followed by the averages equals the averages followed by the action of the original linear and constant coefficients."))),
                DescribeRole.Theorem)),
        []));
}
