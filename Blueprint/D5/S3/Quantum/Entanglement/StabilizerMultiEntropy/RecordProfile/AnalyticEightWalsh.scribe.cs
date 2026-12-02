using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.StabilizerMultiEntropy.RecordProfile;
internal sealed class AnalyticEightWalshDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eight binary labels have sharp mean Walsh mass at most nine quarters.", H("Eight binary labels have sharp mean Walsh mass at most nine quarters"),
        Blocks(Describe.Lean(DescribeId.Create("analytic-eight-upper"),
            DeclarationHandle.Create("D5/S3/Quantum/Entanglement/StabilizerMultiEntropy/RecordProfile/AnalyticEightWalsh.analytic_eight_upper"),
            H("Eight binary labels have sharp mean Walsh mass at most nine quarters"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Distinct labels have no two-point zero-sum relations. The complements of their six-point relations form a matching, and any two give a distinct four-point relation. The exact eight-sign polynomial then bounds the mean absolute Walsh coefficient by nine quarters, without enumerating the ranks or the geometric configurations of the labels."))),
            DescribeRole.Theorem))));
}
