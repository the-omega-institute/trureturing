using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class FlowDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/grimaldi2026realcontraction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow",
            "Capacity-bounded conserved currents from row multipliers.", "finite-mathematical-argument"),
        H("Flow"),
        Blocks(
            Paragraph(Text("Nonnegative signed-row multipliers give the capacity bound. Constancy of total flux and the Kirchhoff conservation law additionally require the separating strict-positivity premise: the weighted affine-row sum is strictly positive at every variable vector f. Nonnegativity of the multipliers alone does not imply conservation.")),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.Mult"),
                H("Mult"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A multiplier family assigns a scalar to each pair consisting of a split-graph ordered edge and a right-output Boolean sign vector."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry1"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.capacity"),
                H("capacity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The capacity attached to an edge is the sum of all sign-row multipliers on that edge."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry2"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.current"),
                H("current"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For output coordinate j, the current on an edge is the multiplier-weighted signed sum of its right coefficient."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry3"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.flux"),
                H("flux"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The flux of an ordered-edge current against a vertex potential is the sum of current times oriented potential difference."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry4"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.total"),
                H("total"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The total flux sums, over right coordinates, the flux of each induced current against its extended output potential."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry5"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.budget"),
                H("budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The input-length budget is the sum over split-graph edges of multiplier capacity times weighted input-label distance."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry6"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.dual_identity"),
                H("dual_identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every variable potential, the multiplier-weighted sum of affine rows equals total output flux minus the input-length budget."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry7"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.capacity_bound"),
                H("capacity_bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Nonnegative row multipliers make the absolute current in each right coordinate at most its coefficient times the induced edge capacity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry8"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.constant_total"),
                H("constant_total"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If the multiplier-weighted affine row sum is strictly positive at every variable vector, total output flux is independent of that vector and equals its value at zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("entry9"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.Conserved"),
                H("Conserved"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A current is conserved when its flux is zero against every potential vanishing at all terminal vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("entry10"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Flow.kirchhoff"),
                H("kirchhoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If the multiplier-weighted affine row sum is strictly positive at every variable vector, each right-coordinate current is conserved in the stated weak Kirchhoff sense."))),
                DescribeRole.Theorem))));
}
