using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class FiniteDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/grimaldi2026realcontraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite",
            "Hamming distances and unit-weight certificates.", "finite-mathematical-argument"),
        H("Finite"),
        Blocks(
            Paragraph(Text("Column subsets and Hamming distance express unit-weight contraction certificates for arbitrary finite occurrence matrices.")),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.countD"),
                H("countD"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The Hamming distance countD counts the coordinates where two Boolean labels differ."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.unit_dist"),
                H("unit_dist"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every pair of Boolean labels, their unit-weight absolute-difference distance over K is the scalar cast of their Hamming distance."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.setsOf"),
                H("setsOf"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The family setsOf x consists of the column subsets of the Boolean row matrix x."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.occ_sets"),
                H("occ_sets"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The occurrence vector of party a in the column subsets setsOf x is exactly the original row x(a)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry4"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite.units"),
                H("units"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The specification units K x y uses the column subsets of x and y and assigns coefficient one to every left and right coordinate."))),
                DescribeRole.Definition))));
}
