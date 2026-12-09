using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingSharpSingletGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a fixed singlet input, the observed Bell XOR mass can exceed the exact bound from two classical Pauli marginals.",
        H("The sharp Bell calibration gap at singlet input"),
        Blocks(
            Describe.Lean(DescribeId.Create("pauli-sharp-singlet-matching-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSharpSingletGap.sharp_singlet_matching_gap"),
                H("A universal bound and an attaining channel"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use one two-qubit completely positive trace-preserving map for signed " +
                        "local Pauli tomography and a Bell trial prepared in the singlet. For " +
                        "each nonidentity target, subtract the pointwise overlap of the resulting " +
                        "local marginals after shifting the right label by that target.")),
                    Paragraph(Text(
                        "Every such map has excess at most three times one plus the square root " +
                        "of 129, divided by 64. For each target a channel with four Kraus " +
                        "operators attains this value. The proof reindexes the same channel " +
                        "between the operational matrix conventions and the Bell-sector proof."))),
                DescribeRole.Theorem)),
        []));
}
