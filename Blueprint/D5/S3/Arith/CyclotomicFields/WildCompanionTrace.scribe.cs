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
                DescribeRole.Theorem),
            Paragraph(Text("The arithmetic application starts with the Lucas and golden-unit relation in the Example Primer. In the genuine anti-ray class field of the real golden quadratic field, the local uniformizer symbol can be expressed using the companion unit after division by the global prime generator. The ray-class transfer and rational norm criterion by the Hasse norm theorem are written steps, not part of this Lean endpoint. In particular, a generator-independent congruence is not an integral norm test or a solution of Wall–Sun–Sun.")),
            Paragraph(Text("The split prime eleven is a useful negative control. With the ordinary exponent ten at precision 121, the raw digit changes when multiplying a generator by the golden unit. That precision is not golden, so this does not contradict transport. The exact transport replay also uses explicit exponent multiples as synthetic higher-precision golden controls; these are not positive Wall–Sun–Sun primes.")))));
}
