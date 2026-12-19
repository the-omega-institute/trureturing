using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class RealizationRelabelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/RealizationRelabel.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A vertex and edge relabeling preserving lengths and unordered endpoints acts on disjoint interior coordinates by the identity or reversal of positions.",
        H("Isomorphisms of subdivisions"),
        Blocks(
            Describe.Lean(DescribeId.Create("realization-iso"),
                DeclarationHandle.Create(Prefix + "realizationIso"), H("Subdivision graph isomorphism"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The explicit coordinate equivalence preserves adjacency in both directions under endpoint and length transport."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("relabel-admissible"),
                DeclarationHandle.Create(Prefix + "relabel_admissible"), H("Relabeled length admissibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An endpoint-preserving permutation preserves the simplicity constraints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("parallel-realization-iso"),
                DeclarationHandle.Create(Prefix + "parallelRealizationIso"), H("Parallel-edge isomorphism"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Permuting lengths among parallel edges gives an isomorphic simple subdivision."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("normalize-realization"),
                DeclarationHandle.Create(Prefix + "normalize_realization"), H("Normalized realization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normalization preserves total and numerator and yields an isomorphism of the two actual simple graphs."))), DescribeRole.Theorem))));
}
