using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class OnePoleClockReplacementsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Distinct clocks recover a one-pole scalar response despite unknown replacements.",
        H("A one-pole response with replaced clock readings"),
        Blocks(Describe.Lean(
            DescribeId.Create("one-pole-replaced-clocks"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/OnePoleClockReplacements."
                + "response_eq_of_few_replaced_clocks"),
            H("Uniqueness with a free offset and arbitrary replacements"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Each fit may leave a different set of readings unexplained. "
                + "If twice the allowed number of replacements plus two is smaller "
                + "than the number of clocks, at least three clocks agree in both fits. "
                + "The cleared difference has degree at most two, so the responses "
                + "coincide at every frequency outside their poles."))),
            DescribeRole.Theorem))));
}
