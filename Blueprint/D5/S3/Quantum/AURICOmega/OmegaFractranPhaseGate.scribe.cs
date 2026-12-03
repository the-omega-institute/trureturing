using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class OmegaFractranPhaseGateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A prime-power flag selects a specified integer-quaternion divisibility gate in a nonincreasing list.",
        H("Prime-power selection in quaternion divisibility gates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("flag-enabling"),
                DeclarationHandle.Create(Module + ".enabled_iff_flag_covers_index"),
                H("The flag exponent bounds the enabled divisor exponents"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a prime that divides neither the work spinor norm square nor the rotor norm square. Applying the quaternion norm to an exact transition gives a divisibility between prime powers after cancelling their coprime norm factors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-phase-selection"),
                DeclarationHandle.Create(Module + ".select_gate"),
                H("The first enabled gate consumes the flag and writes its rotor"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Scan a nonincreasing list that contains the selected index. The prime-power enabling criterion rejects every gate before the first occurrence of that index. The flag cancels there, so determinism gives the unflagged quaternion product as the unique output.")),
                    Paragraph(Text("The norm of the product remains coprime to the flag prime, so the updated integer work value can be used in subsequent applications of the selection theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-phase-write"),
                DeclarationHandle.Create(Module + ".select_normalized_phase"),
                H("The selected rotor multiplies the normalized work phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Each rotor in the list has squared norm equal to the square of its denominator, which is coprime to the flag prime. A prime above the table's denominator budget suffices. Normalizing the unique output using its norm gives the product of the normalized work quaternion and the selected unit rotor."))),
                DescribeRole.Theorem))));
}
