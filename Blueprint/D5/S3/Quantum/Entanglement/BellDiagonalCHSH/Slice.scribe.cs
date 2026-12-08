using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class SliceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Bell correlation tetrahedron and its ordered sector.",
        H("The Bell correlation tetrahedron and its ordered sector"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("corner-slice"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.corner_slice_iff"),
                H("The positive concurrence plane"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The distinguished Bell weight exceeds one half. Its prescribed value fixes the sum of the reflected correlations, and nonnegativity of the remaining three weights gives the three side inequalities."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("corner-weights"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.corner_weights"),
                H("The four weights on the plane"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Substitution of the fixed coordinate sum gives the individual weights in Bell order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.ordered_iff_rotate"),
                H("The ordered triangle"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The orthogonal change of coordinates takes the three sides of the ordered region to the base, the sloping side and the vertical line at the right endpoint."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-area"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.volume_ordered"),
                H("Area of the ordered sector"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The determinant of the orthogonal map has absolute value one. Integrating the linear height gives the ordered area."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-sectors"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Slice.volume_slice_inter"),
                H("Permutation-invariant area"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six coordinate orderings cover the slice. The affine permutations preserve planar area, and two sectors can intersect only on lines of measure zero."))),
                DescribeRole.Theorem))));
}
