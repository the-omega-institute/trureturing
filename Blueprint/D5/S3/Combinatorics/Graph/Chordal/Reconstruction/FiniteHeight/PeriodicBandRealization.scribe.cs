using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight;

internal sealed class PeriodicBandRealizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandRealization";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For positive integers w and q with w(q+1) at most h, every threshold below the weighted periodic trace ratio is strictly exceeded by a finite chordal gain in a real finite-dimensional Banach space. The rolling prefix tree gives a clique-tree height at most h.",
        H("Finite realization of the weighted periodic rows"),
        Blocks(Describe.Lean(DescribeId.Create("main"),
            DeclarationHandle.Create(Module + ".exists_height_weighted_periodic_band"),
            H("Finite-dimensional strict witnesses"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The signed order cochain for a light initial row has unit edge and curl budgets after scaling and subtracting an age gradient. The gradient vanishes on residual chains. Localization controls the marked-vertex errors and the summed row inequalities force the trace bound."))), DescribeRole.Theorem))));
}
