using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps;

internal sealed class ExamplesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projection certificates and deterministic versus distributional separations.",
        H("Examples"), Blocks(
            Paragraph(Text("For every finite nonempty nontrivial color type, equal mass on two coordinate projections yields a valid inequality unavailable to a single deterministic map.")),
            Describe.Lean(DescribeId.Create("decl1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples.Deterministic"),
                H("Deterministic"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("A deterministic certificate chooses one boundary-preserving whole coloring p j for every output and requires their beta-weighted separation to be bounded by the alpha-weighted input distance at every pair of input words."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl7"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples.doubled"),
                H("doubled"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For a color type C, doubled has party type C, two C-valued input coordinates each of weight one, and one C-valued output coordinate of weight two. Every party a has both input coordinates and its output equal to a."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl8"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples.projectPart"),
                H("projectPart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For either Boolean input index, its coordinate projection is a whole output coloring for doubled K C that preserves every prescribed boundary value."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl9"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples.halves"),
                H("halves"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The law halves gives equal mass to the two coordinate projections of doubled K C, adding their point masses and dividing by two. If the projections coincide, their masses add at that same coloring."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl10"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples.two_laws"),
                H("two_laws"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Suppose two families p and q of boundary-preserving whole colorings have average beta-weighted separation bounded by the input distance at every input pair. The half-and-half mixture of their point masses is then a distributional multicontraction certificate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl11"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples.half_certificate"),
                H("half_certificate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("The half-and-half projection law is a distributional multicontraction certificate for doubled K C, for every finite color type C. Its expected output separation reproduces the sum of the two input separations after multiplication by the output coefficient two."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl12"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Examples.deterministic_incomplete"),
                H("deterministic_incomplete"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For every finite nonempty nontrivial color type C, doubled K C is valid on every finite graph with injective boundary but admits no deterministic certificate. The distributional projection law proves validity while two distinct colors obstruct a single deterministic output."))), DescribeRole.Theorem)
        )));
}
