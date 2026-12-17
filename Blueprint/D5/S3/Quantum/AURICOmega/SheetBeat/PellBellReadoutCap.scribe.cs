using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellBellReadoutCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bound uses the fixed trace-one Pell seed and retention 9/10 throughout the history.",
        H("Laboratory Bell bound for every finite Pell history"),
        Blocks(Describe.Lean(
            DescribeId.Create("native-cross-bound"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.native_cross_bound"),
            H("The signed-cross cap in the initial coordinates"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Every finite list of chronological comoving rows bounds the absolute trace against four arms with unit-bounded weights."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("laboratory-bound"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.laboratory_bound"),
            H("Rational Bell readout for every native gate list"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Start with the outer product of (2, 1, 1, −2) divided by ten, pinch at the fixed laboratory row, and trace-normalize each square. The signed Bell score has absolute value at most 14121/5000, including the empty list."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("real-laboratory-bound"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellBellReadoutCap.realLaboratory_bound"),
            H("Real Bell readout for the same protocol"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The rational laboratory proof transfers to the real matrix realization with the same Bell reader, initial state and retention."))),
            DescribeRole.Theorem))));
}
