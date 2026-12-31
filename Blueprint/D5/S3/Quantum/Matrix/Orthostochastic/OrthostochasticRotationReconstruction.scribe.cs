using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Orthostochastic;
internal sealed class OrthostochasticRotationReconstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "OrthostochasticRotationReconstruction", H("Orthostochastic rotation reconstruction"), Blocks(
            Describe.Lean(DescribeId.Create("weight-gates-rotation-product"),
                DeclarationHandle.Create("D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticRotationReconstruction.weight_gates_rotation_product"),
                H("Positive weight equations reconstruct two proper rotations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The candidate weights are strictly positive, the supplied real rank-two mixed factorization and six exact normalization and orthogonality equations give literal square-root row factors. Completion by actual cross products gives two proper rotation matrices. Their entrywise product equals precisely the prescribed three rows using the preceding cofactor factorization. The full converse, two-candidate convexity bound, rank-inertia check and Walsh attachment are separate written proofs, not extra native conclusions."))), DescribeRole.Theorem)
        )));
}
