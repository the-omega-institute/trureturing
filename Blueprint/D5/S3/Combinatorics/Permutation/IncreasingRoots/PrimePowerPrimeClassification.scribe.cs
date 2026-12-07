using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.IncreasingRoots;

internal sealed class PrimePowerPrimeClassificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/IncreasingRoots/PrimePowerPrimeClassification";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/bouvelfertinvialette2026increasing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every proper-divisor upset at a prime-power-times-prime length is an increasing-root profile.",
        H("Increasing-Root Profiles at Prime-Power-Times-Prime Lengths"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-block-score-iff-interval"),
                DeclarationHandle.Create(Module + ".two_block_score_iff_interval"),
                H("Two-block ceiling score and interval criterion"),
                StatementSource.FromAuthor(Disp(ScoreStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a positive part size D and total length Dk, the sum of the "
                    + "ceiling scores of blocks of widths x and y is at most k precisely when a "
                    + "multiple of D lies between y and y + tail, inclusive. The tail contributes "
                    + "to the total length."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("all-upsets-prime-power-times-prime"),
            DeclarationHandle.Create(Module + ".all_upsets_prime_pow_mul_prime"),
            H("Realization of every upset"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For distinct primes p and q and every exponent a at least one, every "
                    + "upward-closed set of proper nontrivial divisors of n = p^a q is the exact "
                    + "increasing-root profile of a permutation of length n. This gives the "
                    + "prime-power-times-prime family in Bouvel, Fertin and Vialette's question in §5.2.")),
                Paragraph(Text("Each proper nontrivial divisor lies in one of two divisibility chains, "
                    + "the powers p^h with 1 ≤ h ≤ a and the products p^h q with 0 ≤ h < a. "
                    + "The cross-chain relation from p^i to p^j q holds exactly when i ≤ j. "
                    + "Equal-width skew blocks realize the principal upsets, including the empty "
                    + "profile with n blocks of width one. Every other upset has a minimum exponent i "
                    + "on the pure chain and j on the mixed chain, with 0 ≤ j < i ≤ a.")),
                Paragraph(Text("Put M = p^i q, s = p^(a−i), and e = i−j. Choose B between 0 and M "
                    + "by the Chinese remainder theorem. It is zero modulo q and has residue 1 "
                    + "modulo p^i when j = 0, or residue p^e + 1 when j > 0. Thus B > 1, p does "
                    + "not divide B, and p^e divides B−1. When j > 0, p^(e+1) does not divide B−1. "
                    + "The two skew blocks have widths s(M−B) and s(B−1), followed by a higher "
                    + "ascending tail of length s.")),
                Paragraph(Text("At a count k with part size sD, the sum of the two ceiling scores is "
                    + "at most k exactly when a multiple of D lies between B−1 and B, inclusive. "
                    + "Below i on the pure chain, D = p^(i−h)q, so neither endpoint is a multiple "
                    + "of D. Below i on the mixed chain, D = p^(i−h), and B−1 is a multiple exactly "
                    + "when h ≥ j. At levels h ≥ i in either chain, the part size divides the first "
                    + "block width, so the two blocks and the tail fit within the count."))),
            DescribeRole.Theorem))));

    private static Formula ScoreStatement()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var tail = F.Id("tail");
        var part = F.Id("D");
        var k = F.Id("k");
        var c = F.Id("c");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        return Seq(Forall, Sp, x, Comma, Sp, y, Comma, Sp, tail, Comma, Sp,
            part, Comma, Sp, k, Colon, Sp, nat, Comma, Sp,
            D(0), Sp, Lt, Sp, part, Sp, Implies, Sp,
            x, Sp, Plus, Sp, y, Sp, Plus, Sp, tail, Sp, Eq, Sp, part, Sp, Cdot, Sp, k,
            Sp, Implies, Sp, Open,
                Call("ceilDiv", x, part), Sp, Plus, Sp, Call("ceilDiv", y, part), Sp, Le, Sp, k,
                Sp, Iff, Sp, Exists, Sp, c, Colon, Sp, nat, Comma, Sp,
                y, Sp, Le, Sp, part, Sp, Cdot, Sp, c, Sp, Land, Sp,
                part, Sp, Cdot, Sp, c, Sp, Le, Sp, y, Sp, Plus, Sp, tail, Close);
    }

    private static Formula Statement()
    {
        var p = F.Id("p");
        var q = F.Id("q");
        var a = F.Id("a");
        var u = F.Id("U");
        var pi = Pi;
        var n = Seq(new Formula.Power(p, a), Sp, Cdot, Sp, q);
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        return Seq(Forall, Sp, p, Comma, Sp, q, Comma, Sp, a, Colon, Sp, nat, Comma, Sp,
            Call("Prime", p), Sp, Implies, Sp, Call("Prime", q), Sp, Implies, Sp,
            p, Sp, Neq, Sp, q, Sp, Implies, Sp, D(1), Sp, Le, Sp, a, Sp, Implies, Sp,
            Forall, Sp, u, Colon, Sp, Call("Set", nat), Comma, Sp,
            Call("ProperDivisorUpset", n, u), Sp, Implies, Sp,
            Exists, Sp, pi, Colon, Sp, Call("Perm", Call("Fin", n)), Comma, Sp,
            Call("RootProfile", pi), Sp, Eq, Sp, u);
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
}
