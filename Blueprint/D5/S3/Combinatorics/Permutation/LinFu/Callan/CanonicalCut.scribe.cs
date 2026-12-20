using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.Callan;

internal sealed class LinFuCallanCanonicalCutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The last root branch determines the canonical cut and its first label.",
        H("The canonical cut of a Callan tree"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-callan-canonical-cut"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/Callan/CanonicalCut.canonical_cut"),
                H("The canonical cut of a Callan tree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive order cut the last branch from the root. Its last leaf has the largest label. The two sorted alphabets recover the split into disjoint nonroot labels, with the largest label allocated by the cut."))),
                DescribeRole.Theorem)),
        []));
}
