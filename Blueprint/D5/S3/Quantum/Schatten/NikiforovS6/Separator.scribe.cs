using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class SeparatorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/Separator";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integer quadratic separation", H("Integer quadratic separation"), Blocks(
            Describe.Lean(DescribeId.Create("separator-three-le-card-of-capped-mass"),
                DeclarationHandle.Create(Module + ".three_le_card_of_capped_mass"), H("three_le_card_of_capped_mass"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A sign class of mass one half with frequency cap one sixth contains at least three types."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("separator-rejects-sound"),
                DeclarationHandle.Create(Module + ".rejects_sound"), H("rejects_sound"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A strict integer separation test contradicts the weighted Gram inequalities and sign-class mass bounds."))), DescribeRole.Theorem))));
}
