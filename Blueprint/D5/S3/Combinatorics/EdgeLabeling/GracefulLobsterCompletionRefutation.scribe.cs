using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.EdgeLabeling;

internal sealed class GracefulLobsterCompletionRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/EdgeLabeling/GracefulLobsterCompletionRefutation.";
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/okechukwu2026gracefulsupertrees");
    private static readonly LibraryNoteRef Construction =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/barrientoskrop2016relaxedgraceful");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The once-subdivided three-edge star has a Barrientos–Krop labeling of span seven "
            + "whose minimum label-preserving graceful completion span is eight.",
        H("Same-span graceful lobster completion"),
        Blocks(
            Definition("witness", "The six-edge lobster",
                "Subdivide each edge of the three-edge star once. Vertex 2 is the hub, and "
                    + "the three arms from the hub have midpoint and leaf pairs (1, 0), "
                    + "(3, 5), and (4, 6). The diameter path 0, 1, 2, 4, 6 has length four. "
                    + "Every vertex lies within distance two of vertex 2. Root the tree at 0.",
                AssessedProvenance.FromRepo(Construction)),
            Definition("label", "The left-layered labels",
                "The ordered levels are (0), (1), (2), (3, 4), and (5, 6). Midpoints 3 and 4 "
                    + "have equal descendant height and degree. Their leaves inherit their order. "
                    + "Only the last level has positive excess. Its two leaves have different "
                    + "parents, and the left parent has one vertex to its right.",
                AssessedProvenance.FromLiterature(Construction),
                "For d = 4, the even-level bases add the sizes and excesses of preceding "
                    + "even levels from the bottom up. Their total B is five. The odd intervals "
                    + "come from the size and excess sums from level one downward, starting "
                    + "at B. Read each even level in descending label order and each odd "
                    + "level in ascending order. The labels are (4), (5), (3), (6, 7), "
                    + "and (1, 0). The six differences are 1, 2, 3, 4, 5, and 7. "
                    + "The largest label equals the lobster bound (3m − d)/2 = 7."),
            Definition("Completion", "A label-preserving graceful supertree",
                "Completion(R) asks for a tree G with m edges, a bijection from its vertices "
                    + "to the integers 0 through m with distinct absolute edge differences, "
                    + "and an embedding of the given lobster preserving its edges and labels. "
                    + "Every host label must be at most R. A graceful host is finite because "
                    + "its labels form a bijection with Fin (m + 1).",
                AssessedProvenance.FromLiterature(Question)),
            Definition("claim", "Completion within the same interval",
                "The proposition asks whether this particular Barrientos–Krop labeling "
                    + "extends gracefully within the interval [0, 7]. Any finite host can be "
                    + "represented at universe zero via the bijection to its labels.",
                AssessedProvenance.FromLiterature(Question)),
            Describe.Lean(
                DescribeId.Create("graceful-lobster-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A counterexample to same-span completion"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Question),
                Blocks(Paragraph(Text(
                    "A graceful host has at least six edges and uses each positive difference "
                        + "up to its edge count. A difference-six edge inside [0, 7] must join "
                        + "labels 0 and 6, or 1 and 7. These vertices are already present, and "
                        + "injectivity fixes their identities. The first edge would close "
                        + "the cycle 0, 7, 3, 6, 0, and the second would close "
                        + "1, 6, 3, 7, 1. Both contradict acyclicity."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("okechukwu-2026-same-span-graceful-lobster-completion"),
                    ResolutionKind.Refuted)),
            Describe.Lean(
                DescribeId.Create("graceful-lobster-minimum-span"),
                DeclarationHandle.Create(Prefix + "minimum_span"),
                H("Minimum completion span eight for the same labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Question),
                Blocks(Paragraph(Text(
                    "Keep the same six edges and extend the leaf labeled 0 by a path "
                        + "through two new vertices labeled 8 and 2. The new differences "
                        + "are eight and six. The enlarged tree uses each of the labels "
                        + "0 through 8 and each of the positive differences 1 through 8. "
                        + "Every span below eight is bounded by seven and is therefore "
                        + "excluded by the same obstruction."))),
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Definition(string name, string title, string prose,
        AssessedProvenance provenance, string details = "") => Describe.Lean(
        DescribeId.Create("graceful-lobster-" + name.ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name),
        H(title), StatementSource.WithoutFormula(), provenance,
        details.Length == 0 ? Blocks(Paragraph(Text(prose))) :
            Blocks(Paragraph(Text(prose)), Paragraph(Text(details))),
        DescribeRole.Definition);
}
