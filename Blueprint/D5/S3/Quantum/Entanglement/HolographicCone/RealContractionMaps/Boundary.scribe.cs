using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class BoundaryDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/grimaldi2026realcontraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Boundary consistency at positive output coefficients.",
        H("Boundary"),
        Blocks(
            Paragraph(Text("For any specification, validity forces boundary agreement at every output coordinate with a strictly positive coefficient.")),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.singleEdge"),
                H("singleEdge"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For parties a and b, singleEdge has the party set itself as vertex set, the identity boundary map, unit capacity on the ordered pair from a to b, and zero capacity elsewhere."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.edge_entropy"),
                H("edge_entropy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The entropy of a party subset in singleEdge is the absolute difference of its membership bits at the two selected parties."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary.positive_boundary"),
                H("positive_boundary"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If a specification is valid, parties with identical left occurrence labels have identical membership bits in every right coordinate whose coefficient is strictly positive."))),
                DescribeRole.Theorem))));
}
