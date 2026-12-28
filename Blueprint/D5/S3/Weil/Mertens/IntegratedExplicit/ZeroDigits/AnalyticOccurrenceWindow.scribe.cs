using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class AnalyticOccurrenceWindowDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/AnalyticOccurrenceWindow";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp positive windows from the normalized kernel", H("Sharp positive windows from the normalized kernel"),
        Blocks(
            Describe.Lean(DescribeId.Create("analytic-occurrence-window-of-integrated-explicit-formula"),
                DeclarationHandle.Create(Module + ".analytic_occurrence_window_of_integrated_explicit_formula"),
                H("Analytic occurrence window of integrated explicit formula"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The normalized bump kernel supplies all hypotheses of the sharp-window estimate on the analytic-order counting measure."))),
                DescribeRole.Theorem))));
}
