using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PrimeProducts;

internal sealed class InclusiveAbelExpansionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion";
    private const string Digest = "Inclusive Abel summation gives the third prime-counting term and the fourth-scale integral remainder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Weil/primenumbertheoremand2026medium");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Inclusive Abel expansions"),
        Blocks(
            Describe.Lean(DescribeId.Create("inclusive-abel-expansion"),
                DeclarationHandle.Create(Module + ".T_two_terms_bigO"), H("Abel integral expansion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write sⱼ(x) = x/(log x)ʲ and Jⱼ(x) for the integral of (log t)⁻ʲ from 2 to x. The integral T(x) of θ(t)/(t(log t)²) from 2 to x equals s₂(x) + 2s₃(x) + O(s₄(x)) as real x tends to infinity.")),
                    Paragraph(Ref("D5/S3/Weil/PrimeNumberTheorem/MediumPNT.MediumPNT"),
                        Text(" gives a bound for ψ(x) − x that decays faster than every fixed reciprocal logarithmic power relative to x. The estimate for ψ − θ yields the same decay for θ(x) − x. Integrating the error gives T(x) − J₂(x) = o(s₄(x)). The recurrence for J leaves 6J₄(x) and a fixed endpoint term after subtracting s₂(x) + 2s₃(x). The bound J₄(x) = O(s₄(x)) gives the required remainder."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("inclusive-prime-count-three-terms"),
                DeclarationHandle.Create(Module + ".primeCount_three_terms"), H("Third term of the inclusive prime count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For real x tending to infinity, the real cast of Nat.primeCounting at the natural floor of x equals s₁(x) + s₂(x) + 2s₃(x) + o(s₃(x)).")),
                    Paragraph(Text("For x at least two, inclusive Abel summation gives π(x) = θ(x)/log x + T(x). The theta error divided by log x is little-o of s₄(x). The coefficient of s₃(x) is the second term of T(x), and s₄(x) is little-o of s₃(x)."))),
                DescribeRole.Theorem))));

}
