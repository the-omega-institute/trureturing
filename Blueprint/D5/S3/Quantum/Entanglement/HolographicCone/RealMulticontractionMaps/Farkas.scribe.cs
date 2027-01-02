using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps;

internal sealed class FarkasDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas",
            "Affine probability constraints and explicit dual graph capacities.", "algebraically-proved"),
        H("Farkas"), Blocks(
            Describe.Lean(DescribeId.Create("dual-budget-nonnegative"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.dual_budget_nonneg"),
                H("dual_budget_nonneg"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("A nonnegative weighted sum of input-pair distances is nonnegative. This is the distance budget of the dual graph."))), DescribeRole.Theorem),
            Paragraph(Text("The affine system has one row for each input pair, each nonnegativity constraint, and each of the two normalization inequalities for every output. Zero-output consistency requires a boundary-preserving coloring whenever the corresponding output coefficient is zero. Positive output coefficients do not require this separate assumption.")),
            Describe.Lean(DescribeId.Create("decl1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Pair"),
                H("Pair"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Pair X is the ordered-pair type of input words, indexing the pairwise contraction constraints."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Col"),
                H("Col"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Col s is the dependent sum of Part s j over output indices j. A coefficient vector on Col s contains all output-law coefficients."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.Row"),
                H("Row"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Row s indexes all affine inequalities: input-word pairs, nonnegativity constraints for individual coefficients, and the two opposite normalization inequalities for each output."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl4"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.unpack"),
                H("unpack"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("A coefficient vector on Col s is converted into its family of output laws by evaluating the vector at the dependent pair consisting of j and its boundary-preserving coloring p."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl5"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.row"),
                H("row"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For an input pair, row is beta-weighted expected output separation minus input distance. For a coefficient it is its negative. The two normalization rows are total mass minus one and one minus total mass. Requiring every row to be nonpositive is exactly the certificate feasibility system."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("decl6"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.row_affine"),
                H("row_affine"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Each row of the certificate system is affine: its value at f plus t times g equals its value at f plus t times the difference between its values at g and at zero. This holds for every row index and all coefficient vectors f and g and scalars t."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl7"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.ZeroConsistent"),
                H("ZeroConsistent"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Zero-output consistency requires Part s j to be nonempty whenever beta j equals zero. Thus even an output term absent from the weighted inequality has at least one boundary-preserving whole coloring available for a normalized law."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("dual-graph"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas.dualGraph"),
                H("The graph determined by a nonnegative separator"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For nonnegative weights w on ordered input-word pairs, dualGraph has vertex type A plus Cube X and edge type Pair X plus A. Its boundary map is Sum.inl. Each input pair joins its two word vertices with capacity w. Each boundary party is joined to its prescribed input word by a pendant edge of common capacity M, where D is the sum of w times input distance and M is the sum over output indices j of (D+1) divided by beta j. These capacities are nonnegative, including when an output coefficient is zero."))), DescribeRole.Definition)
        )));
}
