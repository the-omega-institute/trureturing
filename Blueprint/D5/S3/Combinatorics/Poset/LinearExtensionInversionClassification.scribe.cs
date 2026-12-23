using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset;

internal sealed class LinearExtensionInversionClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/andornolacina2026linearextensions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify weak-inversion orders of finite posets by acyclic orientations of at most three incomparable pairs.",
        H("A local classification of linear extension orders"),
        Blocks(
            Result("linear-extension-partial-pattern", "allowed_iff_extension",
                "Realizing a partial orientation",
                "Add the prescribed arcs to the strict poset. Compress intervening strict paths "
                + "to comparisons of selected endpoints. An acyclic local graph therefore extends "
                + "to a total order by applying the order-extension theorem to reachability."),
            Result("linear-extension-three-tests", "three_tests_iff",
                "Reconstructing full orientations",
                "Use the poset orientation on comparable pairs. A tournament that fails "
                + "transitivity has a directed triangle, whose edges use at most three "
                + "incomparable-pair coordinates. Its prescribed arcs cannot occur together."),
            Result("linear-extension-weak-swap", "weak_le_iff_swap",
                "Inversions and adjacent swaps",
                "The order is inclusion of value inversions relative to the reference extension. "
                + "An increasing adjacent swap reverses one incomparable pair in reference order. "
                + "A source-adjacent pair reversed by the target exists whenever the orders differ, "
                + "since adjacent comparisons generate the source total order."),
            Result("linear-extension-hamming-distance", "weakGraph_dist",
                "Cover graph distance",
                "Each step changes one bit. Repeatedly reversing an adjacent pair on which "
                + "the orders disagree gives a walk with length equal to the Hamming distance. "
                + "Massow's Lemma 2.2 gives the corresponding graph distance result."),
            Result("linear-extension-order-classification", "orderIso_iff_preservesTests",
                "Classification by local tests",
                "For each upward cover, the extensions closer to its upper endpoint are exactly "
                + "the extensions with the flipped bit equal to one. Every coordinate occurs on "
                + "a cover. Order isomorphisms permute these oriented semicubes and preserve "
                + "the local tests. Conversely, a permutation of coordinates preserving the tests "
                + "transports the full extension vectors and preserves inclusion. "
                + "The test graphs have at most six endpoints. The result allows equal references "
                + "and an empty coordinate set. For Question 1.1, apply Lacina's Theorem 6.6 "
                + "externally via the maximal chain's label word. The Lean theorem concerns "
                + "the weak-inversion orders."))));

    private static DocumentBlock Result(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
