using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.SpinChains.FerydouniNachtergaele;

internal sealed class InsertionEstimateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Triplet form under singlet insertion",
        H("Triplet form under singlet insertion"),
        Blocks(Describe.Lean(
            DescribeId.Create("insertionestimate-result"),
            DeclarationHandle.Create("D5/S3/Quantum/SpinChains/FerydouniNachtergaele/InsertionEstimate.normalized_triplet_defect_le"),
            H("Triplet form under singlet insertion"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The normalized sine insertion transports the triplet form between the two chain lengths with uniform error 36. The overlap terms are supported at separations at most two after subtracting the transported form."))),
            DescribeRole.Theorem))));
}
