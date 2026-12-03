using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class OmegaFractranPhaseGateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A prime-power flag selects a specified integer-quaternion divisibility gate in a decreasing list.",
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
                    Paragraph(Text("Scan a decreasing list of gate indices that contains the selected index. The prime-power enabling criterion rejects every earlier gate. At the selected index the flag cancels, so determinism gives the unflagged quaternion product as the unique output.")),
                    Paragraph(Text("The norm of the product remains coprime to the flag prime. For a table of rational unit phases this permits repeated phase writing on a separate integer work register."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("normalized-phase-write"),
                DeclarationHandle.Create(Module + ".select_normalized_phase"),
                H("The selected rotor multiplies the normalized work phase"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For each rotor, its squared norm is the square of its positive denominator. Choosing a flag prime greater than the denominators ensures that every gate obeys the enabling criterion. The real quaternion readout of the exact output is the product of the work readout and the selected unit rotor."))),
                DescribeRole.Theorem))));
}
