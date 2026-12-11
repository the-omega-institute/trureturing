using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class LiteralSectorBellCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual spinor complement and its rank-two Bell cap",
        H("The actual spinor complement and its rank-two Bell cap"), Blocks(
            Describe.Lean(DescribeId.Create("mub-literal-sector-complement"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor"),
                H("The actual complement of four spinor pairs becomes the literal Pauli operator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pair each original spinor with the determinant-one spin flip of the other. In the charge-one normalization, the single-site terms cancel exactly. Multiplying the actual complement by six leaves twice the identity plus the two-site correlation from the same spinors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-literal-sector-two-mode-cap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap"),
                H("Actual complement positivity bounds two literal singular modes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A genuine two-mode expression with mutually orthogonal unit axes on each site makes the two Pauli tensors commute and square to identity. Their traces and product trace vanish, so the common negative-axis projector has nonzero trace. Its quadratic test yields the cap without an assumed eigenvector or an independent spectral positivity surrogate. Extraction of actual axes from a real singular-value decomposition stays outside this theorem."))), DescribeRole.Theorem))));
}
