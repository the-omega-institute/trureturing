using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Probability;

internal sealed class StrictQuantileCouplingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict order of a real coupling persists in the increasing common-rank quantiles.",
        H("Strict quantile order from a strictly ordered coupling"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("quantile-strict-ae"),
                DeclarationHandle.Create("D5/S3/Analytic/Probability/StrictQuantileCoupling.quantile_strict_ae"),
                H("The common-rank coupling preserves strict order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a probability measure on the real plane be supported almost everywhere on pairs with first coordinate strictly less than the second. The quantile of the first marginal is strictly below the quantile of the second for Lebesgue-almost every rank in the open unit interval.")),
                    Paragraph(Text("At each common value of the marginal cumulative distribution functions, a strictly ordered crossing has zero probability. A countable subset of the contacts detects every crossing that begins at a contact, so the first marginal gives the contact set zero mass.")),
                    Paragraph(Text("If the quantiles are equal at a rank, the rank lies between the lower and upper cumulative values forced by the order. At an atom of the first marginal this leaves only its lower endpoint rank. The atom endpoint ranks form a countable null set. Away from the atoms the shared quantile would have to be a contact, which the quantile pushforward excludes almost everywhere."))),
                DescribeRole.Theorem)
        ), []));
}
