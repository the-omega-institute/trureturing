using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.QuantumChannels.CyclicPauli;

internal sealed class CyclicQutritAxialPhaseCrossingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At coupling −4/21 the least normalized Choi pairing crosses zero as the prescribed axial kernel rotates.",
        H("Axial phase crossing for cyclic qutrit tests"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cyclic-qutrit-axial-phase-crossing"),
                DeclarationHandle.Create(Owner + "angle_crossing"),
                H("The unique zero in both Choi orientations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The Frobenius-unit tests annihilate the sector vector (1, 2 exp(iθ), 0, 0)/√5. " +
                    "The maximal sector score is the root in (1, 2) of the phase cubic. " +
                    "The least normalized physical pairing is positive below arccos(−4037/10752)/2, " +
                    "zero there, and negative above it on the closed arc from 0 to π/2. " +
                    "The same minimum applies to either orientation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cyclic-qutrit-axial-rank-three-attainment"),
                DeclarationHandle.Create(Owner + "physical_rank_three_attainment"),
                H("A physical rank-three test attains the minimum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every complex axial parameter of squared modulus four, a sector maximizer annihilates the prescribed vector. " +
                    "Conjugating the test by the canonical unitary frame gives a Frobenius-unit matrix of exact rank three " +
                    "whose normalized Choi pairing is the least pairing on that prescribed support. " +
                    "This attainment includes both endpoints and the zero of the pairing for either orientation."))),
                DescribeRole.Theorem))));
}
