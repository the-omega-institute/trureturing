using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.BlockNorm;

internal sealed class FourPhaseWeightedDefectDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/BlockNorm/FourPhaseWeightedDefect.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four matrix contraction inequalities control two weighted cross terms.",
        H("Weighted defect of four contractive phases"),
        Blocks(Describe.Lean(
            DescribeId.Create("weighted-defect-four-phases"),
            DeclarationHandle.Create(Owner + "weighted_defect_of_four_phases"),
            H("Forward and reverse cross terms"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Suppose C + W, C minus W, C + iW, and C minus iW have Euclidean operator norm at most one. " +
                "Let D be the common diagonal defect I minus the two Gram matrices, and let B be the cross term C-adjoint times W. " +
                "For any positive definite upper bound E on D, the sum of B E-inverse B-adjoint and B-adjoint E-inverse B is bounded above by D. " +
                "For each opposite pair of phases, a real change of basis gives a positive block matrix. " +
                "Its Schur complement uses E. Averaging the two resulting bounds cancels the pure cross squares."))),
            DescribeRole.Theorem))));
}
