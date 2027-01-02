using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class RationalDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/grimaldi2026realcontraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational",
            "Exact rational certificates for real-valid inequalities.", "finite-mathematical-argument"),
        H("Rational"),
        Blocks(
            Paragraph(Text("Rational graph entropies agree with their real casts. Under the ZeroConsistent compatibility premise, Complete.rational_hei_valid_iff_exists_rational_rcm uses these identities to equate real validity of rational coefficients with an exact rational box certificate.")),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.realSpec"),
                H("realSpec"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A rational specification gives a real specification by casting its coefficients and preserving its two subset families."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.realGraph"),
                H("realGraph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A rational graph gives a real graph by casting every capacity and preserving its boundary map."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.cast_entropy"),
                H("cast_entropy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any finite rational-capacity graph with injective boundary map, the real cast of each rational cut entropy equals the cut entropy of its real-capacity graph."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational.cast_bit"),
                H("cast_bit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The rational-to-real embedding preserves each Boolean zero-one value. This identity is used both in graph entropy transport and in the rational completeness proof in Complete."))),
                DescribeRole.Theorem))));
}
