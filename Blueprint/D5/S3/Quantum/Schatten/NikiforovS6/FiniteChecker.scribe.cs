using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten.NikiforovS6;

internal sealed class FiniteCheckerDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/NikiforovS6/FiniteChecker";
    private static AssessedProvenance Provenance =>
        AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Eigenstructure/nikiforov2015extrema"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Soundness of the finite obstruction check", H("Soundness of the finite obstruction check"), Blocks(
            Describe.Lean(DescribeId.Create("finitechecker-check-core-sound"),
                DeclarationHandle.Create(Module + ".check_core_sound"), H("check_core_sound"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A core whose inverse data and all maximal extension obstructions pass the checker cannot admit a weight model."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitechecker-maximal-extension-sound"),
                DeclarationHandle.Create(Module + ".maximal_extension_sound"), H("maximal_extension_sound"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("A passing extension list contains the mandatory types, has no duplicates, is pairwise compatible and is maximal by inclusion of types. Any compatible list containing all its types contributes no new type."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitechecker-inverse-check-sound"),
                DeclarationHandle.Create(Module + ".inverse_check_sound"), H("inverse_check_sound"),
                StatementSource.WithoutFormula(), Provenance,
                Blocks(Paragraph(Text("The checked integer matrix product and positive denominator identify the inverse of the real core as the scaled certificate numerator."))), DescribeRole.Theorem))));
}
