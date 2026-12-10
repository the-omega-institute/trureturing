using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingBiasedBellDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Biased Bell inputs can obstruct the three calibration laws of a single channel.",
        H("A sharp Bell sampling obstruction from the local calibrations"),
        Blocks(
            Describe.Lean(DescribeId.Create("biased-bell-calibration-obstruction"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell.biased_bell_calibration_obstruction"),
                H("The larger Bell half-pair gives an attained calibration gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a nonuniform law on the four singlet-relative input labels, some "
                        + "nonidentity Pauli axis t splits the inputs into two pairs of unequal "
                        + "mass. Let M be the mass of the heavier pair. The channel averages two "
                        + "product unitary conjugations, related by simultaneous angle reversal. "
                        + "The choice of equal or opposite angles makes the heavier pair active.")),
                    Paragraph(Text(
                        "For squared sine λ, both local Pauli laws have mass λ at t and "
                        + "1−λ at the identity. The measured Bell XOR mass at t is 4Mλ(1−λ). "
                        + "Any nonnegative table with those marginals has XOR mass at t at "
                        + "most 2λ, because XOR t requires at least one local label t.")),
                    Paragraph(Text(
                        "At λ=(2M−1)/(4M) the operational excess is (2M−1)²/(4M). This "
                        + "positive value is attained by the same channel that supplies both "
                        + "local laws and the Bell law. It is greatest among all angles "
                        + "and both sign choices at that axis."))),
                DescribeRole.Theorem)),
        []));
}
