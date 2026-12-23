using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntegralCirculant;

internal sealed class PowerTwoSedentarinessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two divisor classes determine the adjacency return of a power-of-two integral circulant.",
        H("Sedentariness at power-of-two orders"),
        Blocks(
            Describe.Lean(DescribeId.Create("gcd-graph"), DeclarationHandle.Create(Module + ".gcdGraph"),
                H("Integral circulant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For positive order n and a finite set D of proper divisors of n, "
                    + "vertices u and v of the cyclic group are adjacent exactly when the gcd of n and "
                    + "the canonical representative of u minus v belongs to D."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("return-fourier"), DeclarationHandle.Create(Module + ".return_fourier"),
                H("Fourier return amplitude"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every positive order n, proper-divisor mask D, vertex u, and real time t, "
                    + "the diagonal adjacency return is the average over all frequencies j of the phases "
                    + "exp(itλⱼ), where λⱼ is the sum over d in D of the Ramanujan sums c(n/d,j)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("classify"), DeclarationHandle.Create(Module + ".classify"),
                H("Classification and return bounds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let n = 2^k with k at least two and let D be any subset of its "
                    + "proper divisors. At each vertex of the integral circulant, the diagonal of the "
                    + "positive-sign adjacency exponential is sedentary exactly when n/2 and n/4 both "
                    + "belong to D or both lie outside D. In those cases the modulus is at least 1/2 "
                    + "for every real time. If membership differs, the return amplitude vanishes at "
                    + "time π/2 at every vertex. The classification includes the empty divisor set "
                    + "and disconnected graphs.")),
                    Paragraph(Text("The normalized Fourier vectors give weight 1/n to each frequency "
                    + "at each vertex. The odd frequencies contribute half the weight. Frequencies "
                    + "congruent to two modulo four contribute a quarter. These two classes have "
                    + "the same eigenvalue when the divisor memberships agree. When they differ, "
                    + "at time π/2 the phase of every even frequency is the negative of the common "
                    + "odd phase."))), DescribeRole.Theorem))));
}
