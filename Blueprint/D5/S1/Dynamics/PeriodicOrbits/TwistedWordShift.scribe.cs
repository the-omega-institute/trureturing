using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.PeriodicOrbits;

internal sealed class TwistedWordShiftDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/PeriodicOrbits/TwistedWordShift.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The residue selects the source letter and the quotient counts boundary crossings.",
        H("Twisted shifts of finite words"),
        Blocks(
            Describe.Lean(DescribeId.Create("twisted-shift"),
                DeclarationHandle.Create(Prefix + "twistedShift"), H("Twisted shift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a word of positive length, move each letter one place left. "
                    + "Apply an arbitrary letter map to the first letter as it moves to the last position."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("twisted-shift-coordinate"),
                DeclarationHandle.Create(Prefix + "iterate_twistedShift_apply"),
                H("Source position and number of crossings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For position i after t shifts on a word of length n, divide i plus t by n. "
                        + "The remainder selects the source position, and the quotient tells how many times "
                        + "to apply the letter map to the original letter there.")),
                    Paragraph(Text("After a full lap each position has its original letter with one application "
                        + "of the map. Two laps return the original word when the map is an involution."))),
                DescribeRole.Theorem))));
}
