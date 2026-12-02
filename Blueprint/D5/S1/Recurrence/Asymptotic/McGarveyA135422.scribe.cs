using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Asymptotic;

internal sealed class McGarveyA135422Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Asymptotic/McGarveyA135422.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/mcgarvey2007a135422");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "McGarvey's Fibonacci-exponent recurrence has the conjectured double-exponential asymptotic.",
        H("McGarvey's Fibonacci-exponent recurrence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mcgarvey-a135422-sequence"),
                DeclarationHandle.Create(Prefix + "sequence"),
                H("The sequence A135422"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Write F for the Fibonacci sequence with F(0)=0 and F(1)=1. "
                    + "The natural-valued sequence starts at a(1)=1. For each natural n≥2, "
                    + "a(n) sums a(k) raised to F(n−k) over the natural indices 1≤k<n. "
                    + "The auxiliary value a(0)=0 is outside the range of the recurrence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mcgarvey-a135422-exponent-shift"),
                DeclarationHandle.Create(Prefix + "exponentShift"),
                H("The exact shift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let φ=(1+√5)/2 and let log denote the natural logarithm. "
                    + "The real shift c is 4 + log(√5·log(φ)/log(4))/log(φ). "
                    + "Its decimal expansion begins 3.47348961175710091."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("mcgarvey-a135422-asymptotic"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The double-exponential equivalent"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "As the natural index n tends to infinity, the quotient "
                        + "φ raised to φ raised to (n−c), divided by a(n), tends to 1. "
                        + "Here n is cast to a real before subtracting c. Both powers of φ "
                        + "and the division are over the reals.")),
                    Paragraph(Text(
                        "The index k=4 contributes exactly 4 raised to F(n−4). "
                        + "Fibonacci addition gives a uniform exponent gap for every 7≤k<n "
                        + "under the inductive upper bound on a(k). The number of indices "
                        + "is at most 2 raised to F(n−8)+1, so the entire tail fits within "
                        + "the induction budget. The fixed indices give separate exact or "
                        + "bounded powers of two. The normalized error is at most "
                        + "7 divided by 2 raised to F(n−9) for n≥9.")),
                    Paragraph(Text(
                        "Binet's formula changes the ratio of the proposed numerator and "
                        + "the k=4 term into a power of 4 whose exponent is "
                        + "((1−√5)/2) raised to (n−4), divided by √5. That exponent tends to "
                        + "zero, while the sequence divided by its k=4 term tends to one. "
                        + "Their quotient gives McGarvey's limit."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a135422-mcgarvey-double-exponential"),
                    ResolutionKind.Proved)))));
}
