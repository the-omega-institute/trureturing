using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class YoshidaTargetCensusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus.";
    private static readonly LibraryNoteRef Yoshida =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/yoshida2026targetramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The graph6 census classifies the isolate-free six-edge graphs of order above five.",
        H("The six-edge graph census"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-edge-target-census"),
                DeclarationHandle.Create(Module + "six_edge_target_census_iff"),
                H("Classification by graph6 representatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Yoshida),
                Blocks(
                    Paragraph(Text(
                        "A finite simple graph has full support, exactly six edges, and more than " +
                        "five vertices if and only if it is isomorphic to the graph decoded from " +
                        "a label in the six-edge target list.")),
                    Paragraph(Text(
                        "The input consists of 62 short graph6 records, with counts 15, 20, 15, 7, " +
                        "3, 1, and 1 at orders six through twelve. The first character gives the " +
                        "order. The payload gives the upper-triangle entries by columns, high bit " +
                        "first within each character. The decoder is used on these supplied labels.")),
                    Paragraph(Text(
                        "Deleting an edge and restricting to the remaining support gives a smaller " +
                        "isolate-free graph. Reinsertion joins old vertices, adds a leaf, or adds a " +
                        "disjoint edge. Every extension is identified with a listed representative " +
                        "by a checked permutation. Completeness follows from these permutations and " +
                        "the deletion argument. The nauty enumeration supplies input data. The " +
                        "classification follows from checking that data in Lean."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-edge-target-distinctness"),
                DeclarationHandle.Create(Module + "targets_pairwise_nonisomorphic"),
                H("Pairwise nonisomorphism of the representatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Yoshida),
                Blocks(Paragraph(Text(
                    "The decoded graphs at any two different positions in the list are " +
                    "nonisomorphic. Their signatures compare each vertex's degree, its ordered " +
                    "triangle count, and the multiset of these two counts at its neighbors."))))),
        []));
}
