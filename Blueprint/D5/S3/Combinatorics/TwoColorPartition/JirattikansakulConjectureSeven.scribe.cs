using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoColorPartition;

internal sealed class JirattikansakulConjectureSevenDocument : IScribeDocumentDefinition
{
    private const string Declaration =
        "D5/S3/Combinatorics/TwoColorPartition/JirattikansakulConjectureSeven.conjecture_seven";
    private const string Slug = "jirattikansakul-2026-conjecture-7-shifted-divisor-sum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/jirattikansakul2026congruences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sum of positive divisor counts at positive square shifts of 16n+6 is divisible by four.",
        H("Jirattikansakul et al., Conjecture 7"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("jirattikansakul-conjecture-seven"),
                DeclarationHandle.Create(Declaration),
                H("The shifted divisor congruence at 16n+6"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every natural number n, including zero, put N = 16n+6. "
                        + "Write σ₀(m) for the number of positive divisors of m. "
                        + "The sum of σ₀(N−k²) over integers 1 ≤ k < √N is zero modulo four. "
                        + "This is Conjecture 7 in the preprint and Conjecture 1 in the journal. "
                        + "The Lean sum filters range N by 0 < k and k² < N. "
                        + "Every positive k with k² < N already satisfies k < N, and each residual is positive.")),
                    Paragraph(Text(
                        "The argument uses N ≡ 6 modulo eight before specializing to 16n+6. "
                        + "For odd k the residual is 5 modulo eight. It is odd and nonsquare, so its divisors "
                        + "pair as a < d with ad = N−k². With A the number of positive odd triples "
                        + "(a,d,k) satisfying that equation and a < d, the entire odd-shift contribution is exactly 2A.")),
                    Paragraph(Text(
                        "For even k = 2z the residual is 2u with u positive and odd. "
                        + "Divisor multiplicativity gives σ₀(2u) = 2σ₀(u). The divisor pairing of u has "
                        + "one fixed divisor when u is a square and none otherwise, so modulo four each "
                        + "even shift contributes two precisely when u = b² for a positive odd b. "
                        + "These shifts correspond bijectively to the positive solutions of 2b²+4z²=N "
                        + "with b odd. If C counts those solutions, the even-shift contribution is 2C modulo four.")),
                    Paragraph(Text(
                        "The Zagier parity argument in OmegaZagierCount.ShiftedDivisorBridge "
                        + "uses the finite set of positive tuples (b,x,y,z) with b and x odd and "
                        + "b²+x²+4yz=N. For each b, Zagier's involution acts on (x,y,z) at residual "
                        + "N−b² ≡ 5 modulo eight and fixes exactly x=y. The fixed-point set has A elements. "
                        + "Indeed, ad ≡ 1 modulo four forces a ≡ d modulo four, and "
                        + "(a,d,k) maps to (k,a,a,(d−a)/4), with inverse (b,x,x,z) ↦ (x,x+4z,b).")),
                    Paragraph(Text(
                        "A finite set and the fixed points of an involution on it have the same cardinality modulo two. "
                        + "On the whole tuple set, swapping y and z reduces the parity count to y=z. "
                        + "On that fixed set, swapping b and x reduces it further to b=x and y=z, "
                        + "which gives the C tuples (b,b,z,z). Thus A and C have the same parity. "
                        + "The total is 2A+2C ≡ 0 modulo four. The named Lean declaration specializes "
                        + "the calculation to N = 16n+6."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create(Slug), ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/TwoColorPartition/OmegaZagierCount"))]));
}
