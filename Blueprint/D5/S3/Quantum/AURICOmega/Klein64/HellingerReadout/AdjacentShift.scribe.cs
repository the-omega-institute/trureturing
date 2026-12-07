using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout;

internal sealed class Klein64HellingerAdjacentShiftDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact loss for a mixture of two shifts.",
        H("Exact loss for a mixture of two shifts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-hellinger-shift-gap"),
                DeclarationHandle.Create(Module + "adjacent_pair_shift_minimum"),
                H("The exact distance in the parent system"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Average the actual readings of the two consecutive balanced pairs, then extend that target by zero to the whole parent system. The minimum squared Hellinger distance is one minus the square root of one minus the square of the unique negative eigenvalue of its square-root block. The minimum is attained. The same exact constant is a lower bound for the total variation of the target and every physical output distribution."))),
                DescribeRole.Theorem))));
}
