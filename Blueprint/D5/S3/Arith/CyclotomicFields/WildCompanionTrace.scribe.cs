using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class WildCompanionTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Generator-invariant split-prime companion trace",
        H("Generator-invariant split-prime companion trace"), Blocks(
            Describe.Lean(DescribeId.Create("wild-companion-generator-transport"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/WildCompanionTrace.generator_invariant_trace"),
                H("The golden congruence preserves the actual prime-power companion trace test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Change the split generator by a power of the golden unit, using its two conjugate local factors. Even powered conjugates agree at a genuine golden precision, and their product comes from norm minus one, so their squared contribution cancels exactly. The root divisible by the residue prime is nilpotent and its powered deviation from one is a unit; this retains the exact trace comparison at every precision. In odd residue characteristic the opposite squared sign cannot occur when both powered companions are principal units: their differences from one are nilpotent, making the sums with one units.")),
                    Paragraph(Text("The doubled-exponent test is independent of the principal-unit hypotheses. The undoubled test states them explicitly. At the ordinary split exponent p minus one they hold for both actual p-unit companions by Fermat. Nonnegative powers are the literal Lean statement; inverse unit powers follow in the golden application by transporting in the reverse direction. The recurrence uses the actual powered product rather than choosing its sign, so it allows either norm sign."))),
                DescribeRole.Theorem))));
}
