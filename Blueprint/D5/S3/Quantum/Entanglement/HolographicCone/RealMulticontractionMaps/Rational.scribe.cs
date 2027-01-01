using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps;

internal sealed class RationalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational",
            "Rational certificates characterize real validity with zero-output consistency.", "algebraically-proved"),
        H("Rational"), Blocks(
            Paragraph(Text("For rational coefficients, universal validity over real-weighted graphs is equivalent to a rational distributional certificate, provided every zero-weight output admits a boundary-preserving coloring. Comparison of finite minimizing colorings preserves the minimum under the rational-to-real embedding.")),
            Describe.Lean(DescribeId.Create("decl1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.liftSpec"),
                H("liftSpec"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("A rational specification is regarded as a real specification by embedding each alpha and beta coefficient into the reals. Boundary input and output words are preserved, and nonnegativity follows from the order-preserving embedding."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.liftGraph"),
                H("liftGraph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("A rational capacitated graph is regarded as a real graph by embedding its capacities into the reals. Vertices, edges, endpoint maps and the boundary map are preserved."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cast-delta"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.castD"),
                H("castD"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For any color type and two colors, embedding their rational discrete separation into the reals gives their real discrete separation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.cast_normalized"),
                H("cast_normalized"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Embedding every coordinate of a rational function on a finite type into the reals preserves a coordinate sum equal to one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cast-entropy"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.cast_entropy"),
                H("cast_entropy"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For any rational graph with injective boundary map and every boundary coloring into a finite nonempty color type, embedding its rational minimum cut cost into the reals gives exactly the minimum cut cost of the embedded graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl4"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Rational.rational_hmec_iff"),
                H("rational_hmec_iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Let s have rational nonnegative coefficients and satisfy ZeroConsistent s. Its real lift is valid over every finite real-weighted graph with injective boundary if and only if s has a distributional multicontraction certificate with rational law coefficients."))), DescribeRole.Theorem)
        )));
}
