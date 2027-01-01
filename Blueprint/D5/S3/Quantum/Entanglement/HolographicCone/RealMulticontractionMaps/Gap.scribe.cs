using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps;

internal sealed class GapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ternary midpoint distributions and the wheel cut minimum.",
        H("Gap"), Blocks(
            Paragraph(Text("Six prescribed attachments connect to three interior vertices in a triangle. Attachment edges have capacity two and interior edges have capacity one. Every boundary coloring with the prescribed attachment colors has minimum cut cost eight. Midpoints of ternary point masses provide the probability vectors for the simplex obstruction.")),
            Describe.Lean(DescribeId.Create("decl1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.T"),
                H("T"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The ternary color type T is Fin 3."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.Six"),
                H("Six"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The type Six is Fin 6, indexing six terminal attachments or six simplex points."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.tv"),
                H("tv"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The total-variation distance between two functions on a finite color type is half the sum of the absolute differences of their coordinates."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl4"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.Simplex"),
                H("Simplex"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("A function on a finite color type lies in the probability simplex when each coordinate is nonnegative and the sum of all coordinates equals one."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl5"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.IsSimplexMulticontractionMap"),
                H("IsSimplexMulticontractionMap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("A simplex multicontraction map assigns a simplex probability vector to every input word and output index, takes the prescribed point mass at each boundary input word, and has beta-weighted total-variation distance bounded by the alpha-weighted input distance at every input pair."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl6"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.lab"),
                H("lab"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The six attachment colors are zero, one, one, two, two, zero in that order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl7"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.wheel"),
                H("wheel"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For any attachment map b from Six to the party type A, wheel has vertex type A plus T and nine edges. Six edges of capacity two join the prescribed party vertices to three interior vertices, and three edges of capacity one form the interior triangle. Boundary vertices are the A summand."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl8"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.wheel_exact"),
                H("wheel_exact"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("If the boundary coloring B gives the six attachments their prescribed lab colors, the minimum ternary multiway-cut cost of wheel b is exactly eight. The attachment map may identify attachments when these color constraints remain consistent."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl9"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.mid"),
                H("mid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The midpoint distribution mid x y is half the sum of the point masses at ternary colors x and y, including the degenerate case x equals y."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl12"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Gap.mid_simplex"),
                H("mid_simplex"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Every midpoint of two ternary point masses has nonnegative coordinates summing to one."))), DescribeRole.Theorem)
        )));
}
