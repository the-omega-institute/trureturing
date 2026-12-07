using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingNegativityDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingNegativity.minimum_bell_weight_negativity";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The largest marginal probability controls the smallest attainable Bell-weight negativity.",
        H("Minimum Bell-weight negativity at fixed Pauli marginals"),
        Blocks(
            Describe.Lean(DescribeId.Create("minimum-negativity"), DeclarationHandle.Create(Gid),
                H("Sharp minimum over equal-marginal joint laws"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let p be a probability vector on the four Pauli labels and let m be its largest weight. "
                    + "For each joint law with both marginals p, let q be its XOR probabilities. The minimum of "
                    + "max(0, max q − 1/2) is max(0, 2m − 3/2), and some joint law attains it. "
                    + "The entry pairing a heaviest label with itself bounds the identity weight below. "
                    + "A star coupling centered at that label gives an attaining law. "
                    + "For the Bell-diagonal output in the prepared-singlet Pauli model, this scalar is the negativity."))),
                DescribeRole.Theorem)),
        []));
}
