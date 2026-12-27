using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Divisors;

internal sealed class QuetCoverageDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Divisors/QuetCoverage.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/quet2007a128556");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every positive integer occurs exactly once in Quet’s sequence of greedy multiples.",
        H("Coverage in Quet’s divisor-count sequence"),
        Blocks(
            Describe.Lean(DescribeId.Create("quet-candidate"),
                DeclarationHandle.Create(Prefix + "candidate"),
                H("An eligible multiple"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The next term must be a positive multiple of the number of "
                    + "positive divisors of the current term. It must differ from every term "
                    + "up to and including the current position."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("quet-sequence"),
                DeclarationHandle.Create(Prefix + "seq"),
                H("Greedy selection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Leroy Quet starts at one and always takes the least eligible "
                    + "multiple. The formal sequence stores the prefix in reverse order and "
                    + "uses position zero for the initial one."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("oeis-a128556-quet-coverage"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Every positive integer occurs"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A divisor count seen m times forces its first m positive "
                    + "multiples. In a long prefix the divisor bound guarantees one frequent "
                    + "count. Among its multiples, increase each prime exponent to one less "
                    + "than a power of two. Each output divides the square of the input, and "
                    + "all inputs for that output are its divisors. Thus many distinct outputs "
                    + "have counts that are powers of two. A frequent such count forces any "
                    + "sufficiently large prescribed power of two by choosing the prefix length "
                    + "as its tenth power. This forces every sufficiently large prime, then "
                    + "all even numbers, every prime power and finally all multiples of each "
                    + "prime. The exclusion rule prevents repetition."))),
                DescribeRole.Theorem, new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a128556-quet-coverage"),
                    ResolutionKind.Proved))), []));
}
