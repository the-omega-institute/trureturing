using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.BlockNorm;

internal sealed class OptimizedPhaseSquareDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/BlockNorm/OptimizedPhaseSquare.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full complex phase circle controls the second harmonic in the evaluated weighted square.",
        H("Optimized phase-square bound"),
        Blocks(Describe.Lean(
            DescribeId.Create("evaluated-phase-square-bound"),
            DeclarationHandle.Create(Owner + "evaluated_phase_square_bound"),
            H("Optimize the phase of the evaluated square"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Let K be positive definite. Suppose K plus z L plus the conjugate of z times the adjoint of L is positive semidefinite for every unit complex phase z. " +
                "For any test vector x, its real quadratic evaluation on K bounds the real sum of the two directed weighted energies plus twice the modulus of its evaluation on L K-inverse L. " +
                "The Schur complement for opposite phases yields a square bound. A unit complex phase aligns the second-harmonic coefficient with the nonnegative real axis."))),
            DescribeRole.Theorem))));
}
