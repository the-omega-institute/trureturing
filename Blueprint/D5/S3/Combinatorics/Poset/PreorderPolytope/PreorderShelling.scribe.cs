using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.PreorderPolytope;

internal sealed class PreorderShellingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/PreorderPolytope/PreorderShelling";
    private const string Problem = "athanasiadis-chapoton-2026-question-4-6-shellability";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/athanasiadischapoton2026preorders");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Prove shellability of the lattice-point poset of every finite preorder.",
            "symbolic-finite-preorder-proof"),
        H("Shellability of preorder lattice-point posets"),
        Blocks(
            Describe.Lean(DescribeId.Create("preorder-shellability-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The shellability assertion in Question 4.6"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "For every finite preordered ground set E, consider the natural "
                        + "vectors whose sum over each lower ideal is bounded by the size of "
                        + "that ideal. There is one coordinate per element of E. Order the "
                        + "vectors coordinatewise and take their order complex.")),
                    Paragraph(Text(
                        "The facets form a finite nonempty set, each facet has |E| + 1 "
                        + "vertices, and there is a strict total order on the facets. For "
                        + "every F before G, there is an H before G such that the "
                        + "intersection of H and G is G with a single vertex removed. "
                        + "That vertex belongs to G and lies outside F."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("preorder-shellability-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("A shelling of the full order complex"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Fix a coordinate enumeration and order endpoints in decreasing "
                        + "lexicographic order. Within each endpoint block, compare the "
                        + "words of unit steps lexicographically, placing coordinates that "
                        + "can donate a unit to reach an earlier endpoint after the other "
                        + "coordinates.")),
                    Paragraph(Text(
                        "In the same block an adjacent descent gives an earlier word by "
                        + "swapping the two letters. Across blocks the endpoint exchange "
                        + "supplies a donor after the last common vertex. Use an adjacent "
                        + "swap there or replace the last letter by a recipient. Each move "
                        + "changes one vertex outside the prescribed earlier facet.")),
                    Paragraph(Text(
                        "For an empty ground set the zero vector gives the sole facet."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create(Problem), ResolutionKind.Proved)))));
}
