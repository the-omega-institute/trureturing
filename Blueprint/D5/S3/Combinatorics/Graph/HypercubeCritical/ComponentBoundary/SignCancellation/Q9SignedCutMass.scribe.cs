using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.SignCancellation;

internal sealed class Q9SignedCutMassDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9SignedCutMass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coherent signed rows control absolute mass and force repeated incidences.",
        H("Absolute mass at a signed cut"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("q9-signed-cut-mass"),
                DeclarationHandle.Create(Module + ".signed_cut_mass"),
                H("Coherent signed rows give a mass identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On an occupied row, a coherent lower contribution of magnitude at most the eigenvalue leaves an upper contribution with the same phase. Their magnitudes add to the eigenvalue. On unoccupied rows the two contributions cancel and have equal magnitude. Summing both cases gives the exact mass identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q9-signed-cut-collision"),
                DeclarationHandle.Create(Module + ".collision_lower_bound"),
                H("A capacity bound forces repeated incidences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A bound on the upper absolute mass bounds the lower absolute mass through the identity. Subtracting absolute mass from squared mass counts each lower row of magnitude r with weight r(r − 1). This counts ordered pairs in the net magnitude, so rows of magnitude zero or one contribute zero.")),
                    Paragraph(Text("In the centered 33-edge case at order 90, write a for the number of lower triangles. When the lower wedge contribution has squared mass 99 and occupied-row mass 33, the upper contraction capacity is six times the number 34 − a of occupied six-sets. With 45 − a occupied five-rows the bound becomes 3a − 36."))),
                DescribeRole.Theorem))));
}
