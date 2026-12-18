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
                    Paragraph(Text("For an odd prime p at positive precision d, take a positive even exponent k. The local factors a,b satisfy ab=−1 and a^k=b^k. Twisting by nonnegative m scales x by b^m and the p-divisible companion y by a^m. The comparison at exponent 2k is invariant. The comparison at exponent k also holds when x^k and the twisted companion power are both congruent to one modulo p.")),
                    Paragraph(Text("A split-prime application supplies the local factors and the power congruence at the specified precision. At k=p−1, a p-unit x and its twist satisfy the principal-unit hypotheses by Fermat. The trace test uses the actual powered product in both exponents."))),
                DescribeRole.Theorem))));
}
