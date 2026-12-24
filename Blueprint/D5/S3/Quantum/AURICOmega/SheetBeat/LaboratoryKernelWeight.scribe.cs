using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class LaboratoryKernelWeightDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A laboratory pinch retains the diagonal and scales the off-diagonal entries by the retention.",
        H("Kernel weight after a laboratory pinch and square"),
        Blocks(Describe.Lean(
            DescribeId.Create("kernel-weight-normalized"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/LaboratoryKernelWeight.kernel_weight_normalized"),
            H("Normalized kernel weight in four dimensions"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("A Hermitian zero-diagonal involution must preserve the laboratory diagonal algebra. For every nonzero positive semidefinite input, the pinched square is positive semidefinite after trace normalization. Its weight on the negative eigenspace has a lower bound determined by the retention."))),
            DescribeRole.Theorem))));
}
