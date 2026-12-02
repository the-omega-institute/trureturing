using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.RelativeCollapse;

internal sealed class RelativeExteriorCollapseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compatible apex choices on exterior faces give a relative elementary collapse.",
        H("Relative collapse by exterior apex toggles"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("relative-exterior-collapse-sequence"),
                DeclarationHandle.Create("D5/S3/Geometry/RelativeCollapse/RelativeExteriorCollapse.exists_sequence"),
                H("Apex toggles give a sequence to the retained subcomplex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let L be a subcomplex of K on a finite decidable vertex type. Assign an apex to each finite vertex set. For every face of K outside L, inserting its apex must give a face of K and erasing that apex must leave a nonempty face outside L. Comparable faces of K outside L must have the same apex.")),
                    Paragraph(Text("Choose an inclusion-maximal exterior face missing its apex. Agreement on comparable exterior faces makes its apex insertion its sole strict coface. Deleting this free pair retains L and preserves apex insertion on the remaining exterior faces. Induction on the number of remaining faces gives a sequence from K to L."))),
                DescribeRole.Theorem))));
}
