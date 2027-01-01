using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps;

internal sealed class BoxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box",
            "Boolean output laws are equivalent to box contraction maps.", "algebraically-proved"),
        H("Box"), Blocks(
            Paragraph(Text("When every output color set is Boolean, distributional certificates are equivalent to point-valued maps into the unit box with the weighted absolute-value metric. Input color sets remain arbitrary finite nonempty types. Threshold intervals turn each box coordinate into a law on whole Boolean colorings; the opposite direction takes the marginal probability of true.")),
            Describe.Lean(DescribeId.Create("decl2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.IsBoxRealContractionMap"),
                H("IsBoxRealContractionMap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("With Boolean output color types, a box contraction map sends each input word to one scalar per output. It agrees with the prescribed zero-one boundary outputs, every scalar lies between zero and one, and its beta-weighted absolute-value distance is bounded by the alpha-weighted input distance for every pair of input words."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.threshold_law"),
                H("threshold_law"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Fix an output coordinate j and a function p from the finite input-word product into the unit interval. If p agrees with the prescribed zero-one boundary values, there is a nonnegative probability law on Part s j whose expected separation at every input pair u,v is exactly the absolute difference between p u and p v."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl4"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Box.bipartite_distributional_iff_rcm"),
                H("bipartite_distributional_iff_rcm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("When every output color type is Boolean, a distributional multicontraction certificate exists if and only if a point-valued box contraction map exists. Input color types may be arbitrary finite types; the conclusion does not require them to be Boolean."))), DescribeRole.Theorem)
        )));
}
