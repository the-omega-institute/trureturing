using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps;

internal sealed class DualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual",
            "Distributional completeness and explicit Farkas-dual counterexample graphs.", "algebraically-proved"),
        H("Dual"), Blocks(
            Paragraph(Text("Fourier-Motzkin separation supplies nonnegative edge weights when the probability and contraction constraints are infeasible. A graph on boundary parties and input words joins each party to its input word. Sufficient pendant capacities force minimizing positive-weight output cuts to respect the prescribed boundary values. The resulting graph separates universal validity from infeasible distributional certificates. Completeness assumes zero-output consistency; strictly positive output coefficients suffice.")),
            Describe.Lean(DescribeId.Create("farkas-counterexample"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual.farkas_counterexample"),
                H("A separating law yields an explicit counterexample topology"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("Assume ZeroConsistent s and that no distributional multicontraction certificate exists. Then there are nonnegative weights w on ordered input-word pairs such that dualGraph s w has an injective boundary map and violates the specified inequality. This graph has exactly the declared vertex type A plus Cube X and edge type Pair X plus A; its boundary map is Sum.inl, its pair-edge capacities are w, and its common pendant capacity is determined by D and the output coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("decl1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Dual.hmec_valid_iff_exists_distributional_mcm"),
                H("hmec_valid_iff_exists_distributional_mcm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/juzhao2026hmec")),
                Blocks(Paragraph(Text("For any linearly ordered field, finite index and party types, and finite nonempty input and output color types, assume ZeroConsistent s. Then validity on every finite graph with injective boundary is equivalent to existence of a distributional multicontraction certificate."))), DescribeRole.Theorem)
        )));
}
