using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.IncreasingRoots;

internal sealed class FourPrimeClassificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/IncreasingRoots/FourPrimeClassification";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/bouvelfertinvialette2026increasing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every proper-divisor upset at length four times an odd prime is an increasing-root profile.",
        H("Increasing-Root Profiles at Four Times an Odd Prime"),
        Blocks(Describe.Lean(DescribeId.Create("all-upsets-four-times-prime"),
            DeclarationHandle.Create(Module + ".all_upsets_four_mul_prime"),
            H("Realization of every upset"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For each odd prime q, every upward-closed set of proper nontrivial "
                    + "divisors of 4q is the exact increasing-root profile of a permutation of length "
                    + "4q. This gives the 4q family in Bouvel, Fertin and Vialette's question in §5.2.")),
                Paragraph(Text("The proper nontrivial divisors are 2, 4, q and 2q. The only strict "
                    + "divisibility relations are from 2 to 4 and 2q and from q to 2q. "
                    + "Uniform skew blocks realize the principal upsets, with 4q skew blocks of "
                    + "width one giving the empty profile and one block of width 4q giving the full "
                    + "profile.")),
                Paragraph(Text("For a skew-block shape with a higher ascending tail, the scorer at "
                    + "count k sums the ceilings of the block widths divided by the part size 4q/k. "
                    + "The count occurs exactly when this sum is at most k.")),
                Paragraph(Text("Widths (2q+1, 1) with a tail of length 2q−2 give sums "
                    + "3, 4, (q+3)/2 and q+2 at counts 2, 4, q and 2q, respectively. "
                    + "They realize the profile {4, q, 2q}.")),
                Paragraph(Text("A tail of length one with widths (3q−1, q) for q congruent to 1 "
                    + "modulo 4, or (3q, q−1) for q congruent to 3 modulo 4, gives sums "
                    + "3, 4, q+1 and 2q at the same counts. These shapes realize {4, 2q}. "
                    + "Both constructions apply at q=3."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var q = F.Id("q");
        var u = F.Id("U");
        var pi = Pi;
        var n = Seq(D(4), Sp, Cdot, Sp, q);
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        return Seq(Forall, Sp, q, Colon, Sp, nat, Comma, Sp,
            Call("Prime", q), Sp, Implies, Sp, Call("Odd", q), Sp, Implies, Sp,
            Forall, Sp, u, Colon, Sp, Call("Set", nat), Comma, Sp,
            Call("ProperDivisorUpset", n, u), Sp, Implies, Sp,
            Exists, Sp, pi, Colon, Sp, Call("Perm", Call("Fin", n)), Comma, Sp,
            Call("RootProfile", pi), Sp, Eq, Sp, u);
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
