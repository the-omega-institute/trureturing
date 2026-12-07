using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1122Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1122";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximum deletion for 1122 avoidance.",
        H("Maximum deletion for 1122 avoidance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("reconstruct-avoids-iff"),
                DeclarationHandle.Create(Module + ".reconstruct_avoids_iff"),
                H("Reinserting the maximum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("The reconstructed word avoids 1122 exactly when the reduced word avoids it and at most one inserted maximum lies strictly after the first old repeat. For an all-distinct reduced word every position set is legal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("count-succ"),
                DeclarationHandle.Create(Module + ".count_succ"),
                H("Counting by distinct-prefix length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("At each positive length and for each distinct-prefix length up to it, sum over shorter lengths and their possible prefix lengths. Multiply the old count by the number of legal surviving position sets that induce that transition. The earlier of the second inserted maximum and the first relocated old repeat determines the new prefix length."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("avoidercount-eq-sum-count"),
                DeclarationHandle.Create(Module + ".avoiderCount_eq_sum_count"),
                H("Recovering the original count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("At every length, summing over all distinct-prefix lengths gives the original avoidance count."))),
                DescribeRole.Theorem))));
}
