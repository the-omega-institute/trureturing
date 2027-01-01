using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class CoareaDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/grimaldi2026realcontraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea",
            "Finite coarea and real contraction soundness.", "finite-mathematical-argument"),
        H("Coarea"),
        Blocks(
            Paragraph(Text("Finite threshold cuts bound total variation and establish soundness of real contraction maps over arbitrary linearly ordered fields, extending the real-scalar contraction framework.")),
            Describe.Lean(DescribeId.Create("threshold-gap"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.threshold_gap"),
                H("threshold_gap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Suppose a finite set contains every value of a potential below a positive threshold a. There is a nonnegative predecessor b below a such that every potential value is at most b or at least a. If b is positive it belongs to the finite set, and every potential value below b belongs to that set with b removed."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("layer"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.layer"),
                H("layer"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let b be at most a in a linearly ordered field, and suppose each of x and y is at most b or at least a. Raising the truncation level from b to a changes the absolute difference by the gap width a minus b multiplied by the absolute difference of the threshold bits at a. This also holds when the gap width is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.finite_coarea_cut_ge_minCut"),
                H("finite_coarea_cut_ge_minCut"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every finite nonnegative-capacity graph and party subset, a vertex potential in the interval from zero to one with the prescribed zero-one boundary data has total variation at least the cut entropy."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.exchange"),
                H("exchange"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For finite vertex and coordinate types, the weighted sum of coordinate total variations equals the sum over ordered edges of capacity times weighted coordinate distance."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.rcm_soundness"),
                H("rcm_soundness"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For any real contraction map and finite nonnegative-capacity graph, feasibility of every left boundary cut implies feasibility of every right boundary cut and the stated graph inequality."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Coarea.rcm_valid"),
                H("rcm_valid"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every specification admitting a real contraction map is valid on all finite nonnegative-capacity graphs with injective boundary maps."))),
                DescribeRole.Theorem))));
}
