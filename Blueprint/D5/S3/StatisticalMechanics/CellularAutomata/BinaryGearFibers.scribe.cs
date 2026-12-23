using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class BinaryGearFibersDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/StatisticalMechanics/CellularAutomata/BinaryGearFibers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The parity readout compares the two current frames of a pair of binary cells.",
        H("Exact fibers of the nested binary gear"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coarse-fiber-card"),
                DeclarationHandle.Create(Gid + ".coarse_fiber_card"),
                H("All output corners have exactly 512 preimages"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Choose the two past frames and the outer current frame independently. The inner "
                    + "current frame is uniquely determined by its parity with the outer current frame."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("coarse-depth-fiber-card"),
                DeclarationHandle.Create(Gid + ".coarse_depth_fiber_card"),
                H("Each independent layer contributes one factor of 512"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The preimage of a list of prescribed coarse outputs is the dependent product of "
                    + "the single-layer fibers. The outputs can differ between layers."))),
                DescribeRole.Theorem))));
}
