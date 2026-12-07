using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.IncreasingRoots;

internal sealed class PrimeSquareProductClassificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimeSquareProductClassification";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/bouvelfertinvialette2026increasing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every proper-divisor upset at a product of two distinct prime squares is an increasing-root profile.",
        H("Increasing-Root Profiles at Products of Two Prime Squares"),
        Blocks(Describe.Lean(DescribeId.Create("all-upsets-prime-square-product"),
            DeclarationHandle.Create(Module + ".all_upsets_prime_square_mul_prime_square"),
            H("Realization of every upset"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For distinct primes p and q, every upward-closed set of proper "
                    + "nontrivial divisors of n = p²q² is the exact increasing-root profile of a "
                    + "permutation of length n. This settles the p²q² family within Bouvel, Fertin "
                    + "and Vialette's question in §5.2.")),
                Paragraph(Text("A root count k corresponds to the part size d = n/k. This "
                    + "complement reverses divisibility and converts a count upset to a size downset. "
                    + "The seven proper sizes are p, p², q, pq, p²q, q² and pq². Their prime exponent "
                    + "pairs identify divisibility with coordinatewise order. There are eighteen "
                    + "antichains of maximal elements of downsets: the empty set, seven singletons, nine pairs "
                    + "and the triple {p², pq, q²}.")),
                Paragraph(Text("Equal-width skew blocks give the principal size downsets, including "
                    + "the empty profile. The identity permutation gives the full profile, whose "
                    + "size antichain is {p²q, pq²}.")),
                Paragraph(Text("For an interval [lo, hi] with 0 < lo ≤ hi < n, take the skew sum of two ascending "
                    + "blocks of widths lo and n−hi, followed by a higher ascending tail of "
                    + "length hi−lo. At count k with d = n/k, the sum of the two ceiling scores "
                    + "is at most k exactly when a multiple of d lies in the closed interval, by the "
                    + "two-block score criterion for x = n−hi, y = lo and tail = hi−lo.")),
                Paragraph(Text("For the four pairs {p^a, q^b}, with a and b each either one or two, "
                    + "the Chinese remainder theorem gives 0 < B < n with B congruent to p^a modulo "
                    + "p² and to q^b+1 modulo q². The interval [B−1,B] admits precisely the proper "
                    + "sizes dividing p^a or q^b. For the pair {p²q,q²}, choose 0 < B < p²q with "
                    + "B congruent to zero modulo p² and to one modulo q. In [q(B−1),qB], a size "
                    + "divisible by q can hit only the endpoints, and any proper size coprime to q "
                    + "divides p². Thus this interval admits exactly the required downset. "
                    + "Interchanging the two primes gives {p²,pq²}.")),
                Paragraph(Text("For {pq,q²}, take the skew sum of p blocks of length L = pq², "
                    + "each with the first two positions exchanged within an otherwise increasing "
                    + "block. Every increasing part lies in a single block, and the two "
                    + "inverted positions belong to different parts. Consequently a size d can occur only if d divides L "
                    + "and d < L. Conversely, writing L = sd with s ≥ 2, the local positions "
                    + "in each residue class modulo s form an increasing part of size d. The "
                    + "resulting proper sizes are precisely those dividing pq or q². Exchanging "
                    + "the primes realizes {p²,pq}.")),
                Paragraph(Text("For the triple, order the primes so p < q and put A = p²q and "
                    + "ℓ = A floor(q²/A). The three integers q², ℓ+p² and ℓ+pq lie strictly "
                    + "between ℓ and ℓ+A. Their enclosing closed interval contains a multiple "
                    + "of each required size and avoids every multiple of A. Since q²−ℓ is "
                    + "a positive multiple of q and p+1 ≤ q, one has ℓ+A ≤ pq². The interval "
                    + "also avoids multiples of pq². Every remaining proper size divides at "
                    + "least one of p², pq and q².")),
                Paragraph(Text("These constructions realize every generator pattern. Reversing "
                    + "the divisibility complement returns precisely the prescribed count upset, "
                    + "with counts outside the proper nontrivial divisors excluded."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var p = F.Id("p");
        var q = F.Id("q");
        var u = F.Id("U");
        var pi = Pi;
        var n = Seq(new Formula.Power(p, D(2)), Sp, Cdot, Sp, new Formula.Power(q, D(2)));
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        return Seq(Forall, Sp, p, Comma, Sp, q, Colon, Sp, nat, Comma, Sp,
            Call("Prime", p), Sp, Implies, Sp, Call("Prime", q), Sp, Implies, Sp,
            p, Sp, Neq, Sp, q, Sp, Implies, Sp,
            Forall, Sp, u, Colon, Sp, Call("Set", nat), Comma, Sp,
            Call("ProperDivisorUpset", n, u), Sp, Implies, Sp,
            Exists, Sp, pi, Colon, Sp, Call("Perm", Call("Fin", n)), Comma, Sp,
            Call("RootProfile", pi), Sp, Eq, Sp, u);
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
