using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Schur;

internal sealed class ThreePortMagnitudeObstructionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Matrix/Schur/ThreePortMagnitudeObstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three-port responses at a common pole can share magnitudes and have different ranks.",
        H("Entrywise magnitude and the hidden dimension"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("three-port-magnitude-claim"),
                DeclarationHandle.Create(Module + "claim"),
                H("Proposed rank recovery at a known pole"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take two real couplings from three visible ports into finite hidden spaces. "
                    + "With both diagonal blocks zero, each response is its coupling Gram "
                    + "matrix divided by the frequency. The proposed criterion says that equal "
                    + "entrywise magnitudes at every nonzero real frequency imply equal Gram ranks."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("three-port-magnitude-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("Equal magnitudes with ranks three and two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let J be the three-by-three all-ones matrix. The Gram matrices I+J "
                        + "and 3I−J have equal diagonal entries and opposite off-diagonal entries. "
                        + "The first has rank three. The second has a nonzero two-by-two minor "
                        + "and factors through two rows, so it has rank two.")),
                    Paragraph(Text(
                        "Scaling the two residues by 1/16 gives full block norms 1/2 "
                        + "and sqrt(3)/4. At frequency one, the normalized sum of the first "
                        + "two ports gives readings 3/16 and 1/16. This coherent reading "
                        + "distinguishes the responses in Omega Unification, Chapter 14."))),
                DescribeRole.Theorem)),
        []));
}
