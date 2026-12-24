using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class AdjacentBalancedSpokesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Balanced spokes restrict the original third transition",
        H("Balanced spokes restrict the original third transition"), Blocks(
            Describe.Lean(DescribeId.Create("common-c3-adjacent-balanced-spokes"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/AdjacentBalancedSpokes.physical_two_balanced_spokes_force_third"),
                H("Two balanced determinant-one spokes force a balanced original third edge"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use both cyclic readouts of the actual relative sector matrix. Their exact complementary norms give strict individual overlaps and a combined Heron energy bound. After normalizing the balanced spokes, their shared interference phases are cubic roots. Three distinct roots violate the energy bound, two roots force a forbidden endpoint, and a constant root gives balanced overlap on the third edge. This is an actual conditioned three-edge result, not a resolution of the four-basis problem."))),
                DescribeRole.Theorem))));
}
