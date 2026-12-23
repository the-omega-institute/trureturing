using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingOriginalIndicator;

internal sealed class OriginalIndicatorTranscendenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingOriginalIndicator/Transcendence.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original indicator series is transcendental over the rational function field for every modulus at least two.",
        H("Transcendence of Ding’s original indicator series"),
        Blocks(
            Describe.Lean(DescribeId.Create("original-indicator"), DeclarationHandle.Create(Prefix + "a"),
                H("Original coefficients"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For natural m and n, the initial values are aₘ(0) = 0 and aₘ(1) = 1. "
                    + "For positive n, aₘ(2n) = aₘ(n) and aₘ(2n + 1) = aₘ(n) + aₘ(n + e), "
                    + "where e is zero when m divides aₘ(n) and one otherwise. For m ≥ 2 these are "
                    + "the coefficients of Ding’s original indicator sequence. "
                    + "https://arxiv.org/html/2612.17056v2#S10.E1"))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("original-indicator-recurrence"),
                DeclarationHandle.Create(Prefix + "OriginalRecurrence"),
                H("Recurrence predicate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a natural modulus m and a natural-valued sequence f, "
                    + "the predicate requires the two initial values and both positive-parent equations "
                    + "of (10.1), with f as the sequence. "
                    + "https://arxiv.org/html/2612.17056v2#S10.E1"))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("original-indicator-solution"),
                DeclarationHandle.Create(Prefix + "sourceSolution"),
                H("Solution of the recurrence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At every natural modulus the recursively constructed sequence "
                    + "satisfies the recurrence. Strong induction on the index gives uniqueness, "
                    + "since both possible parent indices in the odd equation are smaller."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("original-indicator-series"),
                DeclarationHandle.Create(Prefix + "indicatorSeries"),
                H("Ordinary generating series"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a sequence f from natural numbers to natural numbers, "
                    + "the coefficient at n is f(n) cast to ℚ."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("original-indicator-transcendence"),
                DeclarationHandle.Create(Prefix + "ding_q5_original_indicator"),
                H("Transcendence in both formal series conventions"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every integer m ≥ 2 and every natural-valued f satisfying (10.1), "
                        + "write A for its ordinary generating series. The image of A in ℚ((x)) is "
                        + "transcendental over the embedded ℚ(x). For every nonzero P in ℚ[x][Y], "
                        + "substituting A for Y gives a nonzero element of ℚ[[x]]. "
                        + "https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1")),
                    Paragraph(Text("At the index 2^(m−1) + 1 the coefficient is m. In the descendant "
                        + "blocks of this index the first component remains divisible by m. The two "
                        + "child first components are u and 2u, so the descendant mass triples at "
                        + "each step. For the upper bound, use the weight u on a divisible pair "
                        + "(u, v) and u + v otherwise. The total weight of the two children is at "
                        + "most three times the parent weight. Thus the sum of the coefficients "
                        + "over 2^k ≤ n < 2^(k+1) lies between m·3^(k−(m−1)) and 2·3^k for "
                        + "k ≥ m−1. https://arxiv.org/html/2612.17056v2#Thmlemma8")),
                    Paragraph(Text("At xₖ = exp(−2/2^k), the real sum A(xₖ) lies between "
                        + "exp(−4)·m·3^(k−(m−1)) and 3·3^k for k ≥ m−1. The coefficients are at "
                        + "most their indices, giving absolute convergence for real x with |x| < 1. "
                        + "The absolute Cauchy product makes real summation at xₖ multiplicative, "
                        + "so a formal polynomial identity gives an identity of these real values.")),
                    Paragraph(Text("If pᵢ is a nonzero coefficient of P and has vanishing order rᵢ at 1, "
                        + "the magnitude of pᵢ(xₖ)A(xₖ)^i has upper and lower bounds proportional "
                        + "to (3^i/2^rᵢ)^k. Prime-3 valuations show these bases are distinct. "
                        + "After normalization by the largest base, the leading magnitude stays "
                        + "positive and the other terms tend to zero. Clearing denominators "
                        + "and using the injective Laurent embedding gives the equivalence of the "
                        + "two formal statements."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-original-indicator-transcendence"),
                    ResolutionKind.Proved)))));
}
