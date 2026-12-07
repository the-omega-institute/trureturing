using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class CRTWordsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/CRTWords";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CRT digit words.",
        H("CRT digit words"),
        Blocks(
            Describe.Lean(DescribeId.Create("low-digits-iff"), DeclarationHandle.Create(Module + ".lowDigits_iff"),
                H("Lowdigits iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first n base-p digits of two natural numbers agree exactly when their remainders modulo pⁿ agree."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prefix-ge-iff"), DeclarationHandle.Create(Module + ".prefix_ge_iff"),
                H("Prefix ge iff"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive p and d at most the word length, the common prefix has length at least d exactly when the remainders modulo pᵈ agree."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("crt-words-prefix"), DeclarationHandle.Create(Module + ".crtWords_prefix"),
                H("Crtwords prefix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each prime divisor of a nonzero modulus the CRT words have common prefix length equal to the exponent of that prime in the cyclic difference gcd."))), DescribeRole.Theorem))));
}
