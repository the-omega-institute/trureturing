using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CompleteSets;

internal sealed class AgamaPowerSetsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CompleteSets/AgamaPowerSets";
    private const string DigestText =
        "A finite set of positive powers of an integer is complete exactly in the singleton and exceptional cases.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        DigestText,
        H("Complete sets of integer powers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("agama-integer-power-set"),
                DeclarationHandle.Create(Gid + ".powerSet"),
                H("The finite set of positive powers"),
                StatementSource.FromAuthor(Disp(PowerSetDefinition())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both arXiv versions ask in Question 1, “Does there exist complete sets of the form "
                    + "{r, r², r³, …, rⁿ}?” Definition 3.1 calls an integer set complete when its product "
                    + "is an integer multiple of its sum. The finite image counts a repeated power only once. "
                    + "[ArXiv v1, §5](https://arxiv.org/pdf/1802.05124v1#page=6) · "
                    + "[ArXiv v2, Definitions 2.1 and 3.1 and §5](https://arxiv.org/pdf/1802.05124v2#page=6)"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("agama-complete-power-set-classification"),
                DeclarationHandle.Create(Gid + ".complete_powerSet_iff"),
                H("Classification for positive length"),
                StatementSource.FromAuthor(Disp(Classification())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For n = 1, r = 0, or r = 1 the set is a singleton. "
                        + "For r = −1 and n ≥ 2 the set is {−1, 1}, with sum zero and product −1. "
                        + "The exceptional set {−2, 4} has product −8 and sum 2.")),
                    Paragraph(Text("When |r| > 1, distinct exponents give distinct powers. If S is "
                        + "the sum from exponent 0 through n−1, then the set sums to rS, and its product "
                        + "is a power of r. Since S is congruent to 1 modulo r, completeness forces S "
                        + "to be a unit. The identity S(r−1) = rⁿ−1 then gives rⁿ = r or rⁿ = 2−r. "
                        + "For n ≥ 2 the first case contradicts growth in absolute value. The second gives "
                        + "|r|² ≤ |r|ⁿ ≤ |r|+2, hence |r| = 2 and n = 2. Substitution gives r = −2.")),
                    Paragraph(Text("For positive bases the geometric quotient is a generalized repunit. "
                        + "The Nagell–Ljunggren equation asks when that quotient is a perfect power. Here "
                        + "coprimality forces the quotient to be a unit. "
                        + "[Bugeaud and Mihăilescu](https://doi.org/10.7146/math.scand.a-15038)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("agama-empty-power-set"),
                DeclarationHandle.Create(Gid + ".not_complete_powerSet_zero"),
                H("Length zero"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, R, Colon, Sp, Z, Comma, Sp,
                    Neg, Sp, Complete(PowerSet(D(0)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At length zero the set is empty. Its product is one and its sum is zero."))),
                DescribeRole.Theorem))));

    private static readonly Formula R = F.Id("r");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula I = F.Id("i");
    private static readonly Formula Z = Seq(Mathbb, Grp(F.Id("Z")));
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula PowerSet(Formula length) => Call("powerSet", R, length);

    private static Formula Complete(Formula set) => Call("Complete", set);

    private static Formula PowerSetDefinition() =>
        Seq(Forall, Sp, R, Colon, Sp, Z, Comma, Sp, N, Colon, Sp, Nat, Comma, Sp,
            PowerSet(N), Sp, Eq, Sp, OpenBrace, R, Caret, Grp(I), Sp, Mid, Sp,
            D(1), Sp, Le, Sp, I, Sp, Le, Sp, N, CloseBrace);

    private static Formula Classification() =>
        Seq(Forall, Sp, R, Colon, Sp, Z, Comma, Sp, N, Colon, Sp, Nat, Comma, Sp,
            D(1), Sp, Le, Sp, N, Sp, Rightarrow, Sp, Open, Complete(PowerSet(N)), Sp, Iff, Sp,
            N, Sp, Eq, Sp, D(1), Sp, Lor, Sp, R, Sp, Eq, Sp, D(0), Sp, Lor, Sp,
            R, Sp, Eq, Sp, D(1), Sp, Lor, Sp, Open, R, Sp, Eq, Sp, Minus, D(2), Sp,
            Land, Sp, N, Sp, Eq, Sp, D(2), Close, Close);
}
