using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps;

internal sealed class CompleteDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite deterministic separations and the real simplex obstruction.",
        H("Complete"), Blocks(
            Paragraph(Text("The rational nine-vertex simplex obstruction transfers to a real simplex certificate whose proposed inequality fails. Rational.castD preserves discrete separations, and Rational.cast_normalized preserves probability sums under the rational-to-real embedding. The transfer also preserves nonnegativity, boundary values and total-variation distances. Binary and ternary deterministic separations follow from Examples.deterministic_incomplete. These statements concern finite graph multiway-cut entropies.")),
            Describe.Lean(DescribeId.Create("decl3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_obstruction"),
                H("real_obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The real lift of the rational specification badSpec is not valid on all finite real-weighted graphs with injective boundary maps."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl4"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_unsound"),
                H("real_simplex_unsound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Embedding the rational witness coordinates into the reals gives a simplex multicontraction certificate for the real lift of badSpec, even though that real specification is not universally valid."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("universal-claim"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.SimplexMulticontractionSoundTernaryReal"),
                H("SimplexMulticontractionSoundTernaryReal"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The universal closed claim asserts that ternary simplex multicontraction certificates imply validity for all real-weighted specifications with arbitrary finite boundary, input and output index types."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("universal-refutation"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Complete.real_simplex_refutation"),
                H("real_simplex_refutation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The real lift of badSpec disproves SimplexMulticontractionSoundTernaryReal: a real ternary simplex certificate exists, yet the associated inequality fails on the nine-vertex graph."))), DescribeRole.Theorem)
        )));
}
