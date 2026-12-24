using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class MultiGapFillDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/MultiGapFill.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equal-gap classes reduce the exact minimum over directions to a capacity recurrence.",
        H("Several Margin-Gap Classes in Cooperative Fill"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("multi-gap-fill"),
                DeclarationHandle.Create(Module + "multi_gap_fill"),
                H("Exact class-count score and fill criterion"),
                StatementSource.FromAuthor(Result()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a wall-free rectangle with natural left and right margins and a reachable " +
                        "whole-source distance D at least the number k of bilateral axes. Fix any " +
                        "enumeration of these axes by increasing absolute margin gap. Group the axes " +
                        "into nonempty classes of strictly increasing gap g with sizes m. Within each " +
                        "class the enumeration preserves axis order. The empty bilateral set has " +
                        "the empty list of classes.")),
                    Paragraph(Text(
                        "A profile has lower centered coordinate a and a positive lower count l in " +
                        "each class. The first l coordinates equal a and the remaining m minus l " +
                        "equal a plus two. Both used levels lie on the nonnegative radius-r parity " +
                        "grid, and the largest value of an earlier class is at most the smallest " +
                        "of a later class. This describes an attained full-grid optimum by the " +
                        "balanced fill theorem. Each admissible profile expands to a valid probe " +
                        "by the inverse alignment.")),
                    Paragraph(Text(
                        "Let H be twice D minus the baseline capacity that includes both margins " +
                        "on bilateral axes and twice the available margin on one-sided axes. Let " +
                        "T be the nonnegative part of the ceiling of half the sum of H and all " +
                        "products g times m. Choosing p positive signs in each class is feasible " +
                        "exactly when the sum of g times p is at least T. The class cost is a times " +
                        "the difference of twice p and m, plus four times the positive part of p " +
                        "minus l, minus twice the difference of m and l. Putting the positive signs at the smallest coordinates " +
                        "of the class attains it. The class choices are independent once their " +
                        "counts satisfy the common threshold.")),
                    Paragraph(Text(
                        "The recurrence for a remaining natural capacity t tries each count from " +
                        "zero to m in the first class and adds its cost to the tail cost at t minus " +
                        "g times p, with the subtraction truncated at zero. It takes the minimum " +
                        "over reachable terms. An empty tail returns zero at capacity zero and " +
                        "is unreachable at positive capacity. The root capacity is T. The result " +
                        "uses products of class counts to bound the total tuples before imposing " +
                        "the threshold. This product is at most the number of sign vectors and " +
                        "strictly smaller whenever some class has at least two axes.")),
                    Paragraph(Text(
                        "CountBound(m,k) is the weak and strict product comparison just described. " +
                        "P(r) is the full parity-grid score. ProfileScore(r,v) means some admissible " +
                        "profile has recurrence value v. Fill(r,n) means a whole-source family at " +
                        "nearest distance exactly D fills by tick n at width r plus one. The two " +
                        "equivalences hold for the same class decomposition at every radius. " +
                        "Checking every admissible profile in the tick law is equivalent to testing " +
                        "an attaining profile.")),
                    Paragraph(Text(
                        "The take-or-skip capacity update in Staudacher, Wagner and Filipp (2022), " +
                        "Algorithm 1, DOI 10.3390/g13010006, counts coalition multiplicities. Here " +
                        "the recurrence minimizes attained scores over counts within each equal " +
                        "margin class. A bottom-up implementation can share equal remaining " +
                        "capacities. The recursive definition and equivalences give no bit-complexity " +
                        "bound for the outer maximization."))),
                DescribeRole.Theorem))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Result()
    {
        var m = F.Id("m");
        var k = F.Id("k");
        var r = F.Id("r");
        var n = F.Id("n");
        var z = F.Id("z");
        var v = F.Id("v");
        var d = F.Id("D");
        return Disp(new Formula.Aligned([
            Seq(Apply("CountBound", m, k), Sp, Land),
            Seq(Open, Forall, Sp, r, Comma, Sp, z, Comma, Sp, z, Sp, Le, Sp,
                Apply("P", r), Sp, Leftrightarrow, Sp, Exists, Sp, v, Comma, Sp,
                Apply("ProfileScore", r, v), Sp, Land, Sp, z, Sp, Le, Sp, v, Close, Sp, Land),
            Seq(Open, Forall, Sp, r, Comma, Sp, n, Comma, Sp, Apply("Fill", r, n), Sp,
                Leftrightarrow, Sp, Forall, Sp, v, Comma, Sp, Apply("ProfileScore", r, v), Sp, Rightarrow),
            Seq(Num(2), Open, r, Plus, Num(1), Close, d, Plus, v, Sp, Le, Sp,
                Num(2), n, Plus, k, r, Close)
        ]));
    }
}
