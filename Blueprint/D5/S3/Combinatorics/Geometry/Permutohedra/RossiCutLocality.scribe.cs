using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Permutohedra;

internal sealed class RossiCutLocalityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Geometry/Permutohedra/RossiCutLocality";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/rossi2026permutohedron");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting a cut merges two adjacent blocks and preserves the identities of surviving cuts.",
        H("Cover deletion and cut locality"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rossi-cover-merge"),
                DeclarationHandle.Create(Module + ".cover_iff_existsUnique_mergeAt"),
                H("Covers of an ordered partition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural n, ordered partition p of Fin n, and cut chain y on Fin n, the face of p is covered by the face of y exactly when there is a unique separator index of p whose adjacent merge gives y. The merge deletes that cumulative cut and preserves the other cuts. Reverse inclusion of cuts supplies the cover test."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rossi-bad-cut-extrema"),
                DeclarationHandle.Create(Module + ".bad_iff_min_lt_max"),
                H("Bad cuts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any ordered partition and any of its separators, the cut is bad exactly when the minimum element of the right block is strictly smaller than the maximum element of the left block. Both blocks are nonempty by surjectivity of the block index."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rossi-good-merge-locality"),
                DeclarationHandle.Create(Module + ".badAtRank_iff_of_good_merge"),
                H("Status under merging"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Identify a cut by its cardinality. For any partition, deleting a cut that is good leaves the bad status at every other present cut unchanged.")),
                    Paragraph(Text("After any deletion, an existing bad cut stays bad if it survives. Only the neighboring surviving cuts can change status, since the merge changes the blocks on those sides. If the deleted cut was good, every entry in its left block precedes every entry in its right block in the numerical order. The two extrema of the merged block then leave both neighboring tests unchanged."))),
                DescribeRole.Theorem))));
}
