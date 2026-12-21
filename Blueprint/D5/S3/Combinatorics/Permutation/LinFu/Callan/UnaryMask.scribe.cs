using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanUnaryMaskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rotating first-slot unary indicators preserves legality and tracks the threshold statistic.",
        H("Rotation of unary indicators"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-unary-mask"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/UnaryMask.rotateMask_trace"),
                H("Rotation of unary indicators"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a trace of internal operations starting with positive width, mark the expansions that insert one child in the first slot. Removing these degree-neutral steps leaves the same width evolution on the unmarked operations. Rotating the mask and reinserting the marked steps preserves legality on this segment."))),
                DescribeRole.Theorem)),
        []));
}
