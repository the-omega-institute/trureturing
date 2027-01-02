using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class DualityDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/grimaldi2026realcontraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality",
            "Counterexample graphs and exact real contraction criteria.", "finite-mathematical-argument"),
        H("Duality"),
        Blocks(
            Paragraph(Text("Affine separation supplies capacity-bounded conserved currents, a counterexample graph, and exact real contraction criteria over arbitrary linearly ordered fields, with zero-weight boundary consistency explicit.")),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality.farkas_dual_counterexample_graph"),
                H("farkas_dual_counterexample_graph"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume zero-weight boundary consistency and nonexistence of a box real contraction map. There is a finite graph on the disjoint union of input labels and terminal labels, with the terminal inclusion as injective boundary map, together with conserved output currents bounded by the corresponding coefficient times edge capacity. Its left entropy sum is at most the input-length budget; that budget is strictly less than the total boundary flux, which is at most its right entropy sum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Duality.hei_valid_iff_exists_rcm"),
                H("hei_valid_iff_exists_rcm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every specification satisfying zero-weight boundary consistency, validity over finite graphs is equivalent to existence of a box real contraction map."))),
                DescribeRole.Theorem))));
}
