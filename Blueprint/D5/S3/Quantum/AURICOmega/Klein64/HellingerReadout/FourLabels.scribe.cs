using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout;

internal sealed class Klein64HellingerFourLabelsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/FourLabels.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Four-label obstruction to the phase-free formula.",
        H("Four-label obstruction to the phase-free formula"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-hellinger-four-labels"),
                DeclarationHandle.Create(Module + "four_label_obstruction"),
                H("A positive Gram matrix with indefinite entrywise modulus"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the Gram matrix of the four real unit vectors at angles zero, a quarter of pi, half pi, and three quarters of pi. Its entrywise modulus has eigenvalue one minus the square root of two on the alternating-sign vector."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-hellinger-four-label-refutation"),
                DeclarationHandle.Create(Module + "result"),
                H("Failure of the zero-phase value on four labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The squared entry magnitudes of the normalized signed Gram matrix give a probability table realized by a density matrix with squared Hellinger distance zero. Its zero-phase matrix has Frobenius norm one and a nonzero negative part. The positive part has norm strictly below one, so the zero-phase formula gives a strictly positive value."))),
                DescribeRole.Theorem))));
}
