using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class KramersEqualAxialOppositeGateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersEqualAxialOppositeGate", H("Exact equal-axial chirp mass and physical quaternion gate obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("opposite-mass-cubic"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersEqualAxialOppositeGate.opposite_mass_cubic"),
                H("Opposite-chirp cyclic masses force a cubic axial square"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two exact real mass-closure equations in the normalized half-angle ratio eliminate that ratio without dividing by it, yielding the cubic 9k^3-3k-2=0 and the strict lower bound k>1/2."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-chirp-mass-balance"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersEqualAxialOppositeGate.equal_chirp_mass_balance"),
                H("Equal-chirp mass equations force the balanced axial square"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual scalar square and real/imaginary cyclic closure equations of the equal-rotor chart force k=1/3 via exact algebra. The separate written proof derives those equations from physical chirp gauges and applies the credited balanced Dita D0 pair exclusion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("opposite-chirp-actual-gate-positive"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/KramersEqualAxialOppositeGate.opposite_chirp_actual_gate_positive"),
                H("Actual scaled opposite-chirp quaternion physical gate is strictly positive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal Mathlib quaternion overlap and two target Bloch directions are multiplied and conjugated to derive the exact cleared-scale physical dot gate. The preceding mass cubic and an exact polynomial remainder certificate force its strict positivity, not merely a scalar phase obstruction. The full rotor normalization, physical sign and chirp branches, and equality to the original gate under positive scaling remain the written attachment; unrestricted MUB6 is not claimed."))), DescribeRole.Theorem)
        )));
}
