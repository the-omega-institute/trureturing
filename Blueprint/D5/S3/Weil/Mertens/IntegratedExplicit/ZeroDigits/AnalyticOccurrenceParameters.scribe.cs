using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroDigits;

internal sealed class AnalyticOccurrenceParametersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/ZeroDigits/AnalyticOccurrenceParameters";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Analytic multiplicity of the ordinate measures", H("Analytic multiplicity of the ordinate measures"),
        Blocks(
            Describe.Lean(DescribeId.Create("analytic-ordinate-measure-eq"),
                DeclarationHandle.Create(Module + ".analyticOrdinateMeasure_eq"),
                H("Analytic ordinate measure eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Transport the occurrence enumeration to the fiber of size zeroMult over each distinct nontrivial zero and push counting measure forward by ordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("positive-analytic-ordinate-measure-eq"),
                DeclarationHandle.Create(Module + ".positiveAnalyticOrdinateMeasure_eq"),
                H("Positive analytic ordinate measure eq"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Restrict the same correspondence to positive ordinates. Repeated ordinates and repeated zeros are counted with their analytic multiplicities."))),
                DescribeRole.Theorem))));
}
