using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.LpHullGap;

internal sealed class LpHullGapProjectionConstantDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/LpHullGap/ProjectionConstant.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Evaluation on the real dual unit ball gives an isometric embedding into the supremum norm.",
        H("The canonical absolute projection constant"),
        Blocks(
            Describe.Lean(DescribeId.Create("projection-transfer"),
                DeclarationHandle.Create(Module + "exists_projection_transfer"),
                H("Transfer of a bounded projection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Extend each coordinate functional by Hahn–Banach with its norm preserved. The extensions assemble into a contractive map into the supremum norm space. Compose with the original projection and transport its range through the two isometries."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("canonical-relative-comparison"),
                DeclarationHandle.Create(Module + "relProjConst_le_absProjConst"),
                H("Comparison with arbitrary superspaces"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In finite dimension every isometric copy has a bounded projection. The infimum of projection norms in the dual-ball superspace bounds all relative projection constants above."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("injective-realization"),
                DeclarationHandle.Create(Module + "absProjConst_eq_relProjConst_lp"),
                H("Other supremum norm realizations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Transferring projections in both directions identifies the relative constant of any isometric embedding into a supremum norm space of bounded real functions with the canonical value."))),
                DescribeRole.Theorem))));
}
