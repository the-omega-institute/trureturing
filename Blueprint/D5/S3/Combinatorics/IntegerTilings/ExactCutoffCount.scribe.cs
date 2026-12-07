using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class ExactCutoffCountDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/ExactCutoffCount";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact finite count of power-of-two tiles at every cutoff.",
        H("Exact cutoff count for tiles among powers of two"),
        Blocks(
            Describe.Lean(DescribeId.Create("exact-cutoff-count"),
                DeclarationHandle.Create(Module + ".exact_cutoff_count"),
                H("The exact cutoff count"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/benjaminikozmatzalik2026tiles")),
                Blocks(
                    Paragraph(Text("The left side counts all nonempty subsets of the integer set of powers from 2⁰ through 2ⁿ that tile the integers by disjoint translates from some translation set. This is the counting clause of Benjamini, Kozma and Tzalik's Question 9. The odd sizes run from 3 through n + 1. Every singleton and pair tiles, and all larger even sizes are excluded.")),
                    Paragraph(Text("For a size k and a positive exponent gap t, powerDepth gives the vector of exponents of the primes dividing k in 2ᵗ − 1. The candidate signatures are the nonempty subsets of the set of such vectors from gaps 1 through n. The accepted signatures are exactly those for which k times the independence number of the compressed prefix graph equals its order. Its vertices are products of words over the prime alphabets. Edges join distinct words whose common-prefix lengths form an allowed difference signature after ranking the occurring depths.")),
                    Paragraph(Text("For a tile candidate of size k greater than one, use a positive cyclic modulus N whose prime divisors are exactly those of k. Sands's criterion requires the factor cardinalities to multiply to N and their nonzero cyclic differences to have disjoint gcd labels. For distinct integers a and b, the depth at a prime p dividing k of the cyclic difference gcd is min(vₚ(|a − b|), vₚ(N)). Enlarge the period by a sufficiently large power of k so every raw difference depth is strictly less than its coordinate height vₚ(N) at the enlarged modulus. The gcd depths of the candidate then equal its raw difference depths and the reduction is injective. In the prime-power word coordinates, Sands's criterion identifies complements with independent sets of the required size. Deleting an unused depth scales the independence number and graph order by the same prime, preserving the acceptance equality and giving the finite graph criterion for any prime support.")),
                    Paragraph(Text("For a signature F, the multiplicity sums the size-k clique counts in the graphs allowing labels in U, over all U contained in F, with sign negative one to the power |F| − |U|. Thus each exponent subset with signature F contributes once. The cutoff formula uses only finite label sets and graphs. Clique and independence recurrences evaluate their counts by splitting on a selected vertex."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("benjamini-kozma-tzalik-2026-power-of-two-tile-count"), ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var k = F.Id("k");
        var signature = F.Id("F");
        var count = Call("countNonemptyTilingSubsets", Call("powers", Call("range", Add(n, D(1)))));
        var singleton = Call("integer", Add(n, D(1)));
        var pairs = Call("choose", Add(n, D(1)), D(2));
        var accepted = Call("acceptedSignatures", k, n);
        var term = Call("multiplicity", Call("bktLabel", Call("powerDepth", k)), Call("range", Add(n, D(1))), k, signature);
        var sum = SumOver(k, Call("oddSizes", n), SumOver(signature, accepted, term));
        return All(n, Nat, Seq(count, Sp, Eq, Sp, Add(Add(singleton, pairs), sum)));
    }

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Add(Formula x, Formula y) => Seq(x, Sp, Plus, Sp, y);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(Formula name, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(name, Colon, type)), Comma, Sp, body);
    private static Formula SumOver(Formula variable, Formula domain, Formula body) =>
        Seq(Sum, Underscore, Grp(variable, Sp, InMacro, Sp, domain), Sp, Par(body));
    private static Formula Par(Formula body) => Seq(Open, body, Close);
}
