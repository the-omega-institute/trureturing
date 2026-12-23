using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class PauliCouplingCirculationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With three Pauli labels in the marginals, an XOR output leaves at most one circulation parameter.",
        H("Three-label Pauli circulation and total-variation diameter"),
        Blocks(
            Describe.Lean(DescribeId.Create("three-label-circulation-fiber"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation.circulation_fiber_iff"),
                H("An interval of joint tables at fixed XOR output"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The fourth label has zero mass in both marginals, so the fourth row and column vanish. "
                    + "Orient the remaining triangle as 0 to X to Y to 0. The three paired edge masses are "
                    + "q(X), q(Z) and q(Y). Write t for the oriented imbalance on the last edge. "
                    + "The first two oriented imbalances are t plus the marginal difference at 0 "
                    + "and t minus the marginal difference at Y. Halving a paired mass plus or minus its imbalance "
                    + "recovers its two cells. At each vertex, the marginal sum minus both incident masses "
                    + "is twice the diagonal. Nonnegative diagonals and the three edge constraints "
                    + "give exactly the stated interval. Equal total input and output mass fixes the "
                    + "identity output as the remaining diagonal mass."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-label-circulation-diameter"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCirculation.circulation_diameter"),
                H("The endpoints attain the full diameter"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The six directed entries change by half the circulation difference in absolute value. "
                    + "The diagonal stays fixed. Total variation is half the entrywise absolute sum, "
                    + "so it is three halves of the circulation distance. The endpoint tables are "
                    + "both feasible and attain the interval width multiplied by three halves."))),
                DescribeRole.Theorem)),
        []));
}
