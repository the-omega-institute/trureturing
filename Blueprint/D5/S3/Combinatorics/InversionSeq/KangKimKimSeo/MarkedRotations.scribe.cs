using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.InversionSeq.KangKimKimSeo;

internal sealed class KangKimKimSeoMarkedRotationsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/kang2026avoiding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive cyclic words carry their starting positions through the rotation equivalence.",
        H("Marked rotations"),
        Blocks(
            Node("rotationEquiv", "Marked rotations",
                "The source pairs each cyclic word with a start satisfying strict positivity of every nonempty prefix. The target pairs a positive word with a position. Keeping that position preserves multiplicity even when the word is periodic.", DescribeRole.Definition),
            Node("starts_card", "Number of admissible starts",
                "When the total increment is the positive integer h and each increment is at most one, there are h admissible starting positions.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("kang-kim-kim-seo-" + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create("D5/S3/Combinatorics/InversionSeq/KangKimKimSeo/MarkedRotations." + declaration),
            H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
