using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Abundancy;

internal sealed class BeriZelinskyQuestion5Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Weil/berizelinsky2025norton");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict separation of the Norton and KS threshold lengths.",
        H("Strict separation at every starting index"),
        Blocks(
            Describe.Lean(DescribeId.Create("ks-lt-a"),
                DeclarationHandle.Create("D5/S3/Arith/Abundancy/BeriZelinskyQuestion5.ks_lt_a"),
                H("The perturbed product crosses two in fewer factors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Question 5 asks whether a(n)>KS(n) at every "
                        + "positive prime index. Equation (11) defines a(n) as "
                        + "the least positive length k for which the product of "
                        + "P_r/(P_r-1) from r=n through r=n+k-1 exceeds two. "
                        + "In the arXiv v2 HTML, equation (12) uses the fixed "
                        + "endpoint n+a(n)-1 and puts 1/P_r^2 outside the "
                        + "product, leaving its r unbound. The preceding proof "
                        + "uses the perturbed factor at each prime. The corrected "
                        + "KS(n) is the least positive k for which the product "
                        + "of (P_r/(P_r-1)+1/P_r^2) from r=n through r=n+k-1 "
                        + "exceeds two. Both PDFs give KS(3)=5. Under this "
                        + "interpretation the first five factors from prime 5 "
                        + "give 73039188560769/37066020992000 < 2 and six give "
                        + "4293081194294089/2058589781248000 > 2, so KS(3)=6.")),
                    Paragraph(Text("The Lean statement uses the threshold definitions "
                        + "from BeriZelinskyQuestion6 and proves KS(n)<a(n) for every "
                        + "natural n. Its starting prime prime(n-1) is the source's "
                        + "n-th prime when n>=1. Natural subtraction gives the same "
                        + "starting prime 2 and the same products at n=0 and n=1.")),
                    Paragraph(Text("For P>=64, let k=KS(n) and let B be the last "
                        + "prime in that crossing. Every prime in the block [P,B] "
                        + "is coprime to 6. Counting the two coprime residues per "
                        + "block of six via Nat.primeCounting'_add_le gives "
                        + "3k<=B+7-P<=B, allowing for the last partial block. "
                        + "The perturbed logarithmic increment at each q in the block "
                        + "is less than 32/(31*q). The strict crossing and "
                        + "2/3<=log(2) give a reciprocal sum greater than 31/48.")),
                    Paragraph(Text("Cauchy-Schwarz bounds the reciprocal-square sum "
                        + "below by the square of the reciprocal sum divided by k. "
                        + "The logarithmic perturbation log(1+(q-1)/q^3) exceeds "
                        + "31/(32*q^2). Together these bounds put the total "
                        + "perturbation above 9/(8*B), while the last perturbed "
                        + "increment is below 32/(31*B). The excess above log(2) "
                        + "is at most that last increment. Subtracting the perturbation "
                        + "leaves the Norton product below two at length k. Its "
                        + "factors exceed one, so a(n)>k.")),
                    Paragraph(Text("For each of the 18 starting primes P<64, "
                        + "the checker enumerates the primes in a closed interval "
                        + "with a verified prime endpoint. At scale 2^64 it rounds "
                        + "the Norton product up and the KS product down. The KS "
                        + "lower bound exceeds two in every row. The Norton upper "
                        + "bound is below two except on [2,2], where it equals "
                        + "two. The crossing is strict, so for the interval's "
                        + "length k the bounds give KS(n)<=k<a(n). At P=2 the "
                        + "first KS factor is 9/4."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("beri-zelinsky-2025-norton-question-five"),
                    ResolutionKind.Proved)))));
}
