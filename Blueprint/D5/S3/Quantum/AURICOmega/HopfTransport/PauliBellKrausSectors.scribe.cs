using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliBellKrausSectorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Resolve each Kraus operator by the XOR of the Bell input and output labels.",
        H("Bell XOR sectors of a finite Kraus family"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-bell-kraus-sector-decomposition"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors.bell_kraus_sector_decomposition"),
                H("Born probabilities and Pauli weights under the sector decomposition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a finite Kraus family and a pair of Bell labels. The component " +
                        "with their input-output XOR preserves the original Born transition. " +
                        "The other components give zero for that transition.")),
                    Paragraph(Text(
                        "Removing a sector's displacement by a Pauli word gives an operator " +
                        "diagonal in the Bell basis. Its squared amplitudes determine the " +
                        "sector Gram operator, and their character transform gives the " +
                        "same-displacement Pauli weights. If the family is trace preserving, " +
                        "its sector components are trace preserving in aggregate, and the " +
                        "squared amplitudes at each Bell input sum to one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pauli-bell-diagonal-kraus-synthesis"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors.bell_diagonal_kraus_synthesis"),
                H("Construct Kraus operators from Bell amplitude profiles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Give every Kraus operator a real diagonal profile in the Bell basis " +
                        "and a Pauli word that shifts its output. The synthesized family is trace " +
                        "preserving when the sum of squared amplitudes is one at every input.")),
                    Paragraph(Text(
                        "The Born transition selects the profiles whose Pauli shift connects " +
                        "the given labels. The normalized Pauli weights are the corresponding " +
                        "squared Bell-character means."))),
                DescribeRole.Theorem)),
        []));
}
