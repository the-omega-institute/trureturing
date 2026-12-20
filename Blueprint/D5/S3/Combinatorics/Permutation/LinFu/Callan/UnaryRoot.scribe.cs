using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanUnaryRootDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Factoring a unary root exposes a smaller tree and its threshold readouts.",
        H("Weighted readout after adjoining a root"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-unary-root"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryRoot.treeToStream_prependRoot_C"),
                H("Weighted readout after adjoining a root"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adjoin a new root with a single child and raise every old label by one. At threshold h the corrected weighted count is the old count at h minus one, with natural subtraction and an extra unit when h is zero."))),
                DescribeRole.Theorem)),
        []));
}
