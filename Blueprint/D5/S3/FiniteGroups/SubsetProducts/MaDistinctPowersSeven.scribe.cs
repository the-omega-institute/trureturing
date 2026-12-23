using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubsetProducts;

internal sealed class MaDistinctPowersSevenDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every seven-element subset of a finite group with no elements of orders 2 through 8 "
        + "admits pairwise distinct powers with exponents 1 through 7.",
        H("Ma's seven-element distinct-powers question"),
        Blocks(Describe.Lean(
            DescribeId.Create("ma-distinct-powers-seven"),
            DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven.result"),
            H("The unrestricted seven-element case in Section 9"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/ma2026distinctpowers")),
            Blocks(
                Paragraph(Text("Dingying Ma asks this question in Section 9, p. 16 of arXiv:2611.13582v1. "
                    + "The group is arbitrary and finite. The excluded orders apply to every group element. "
                    + "The equivalence lists every element of the subset once, and the exponent at index i is i + 1.")),
                Paragraph(Text("Each allowed power preserves the generated cyclic subgroup. "
                    + "The size-four theorem covers all partitions with class sizes at most four. "
                    + "A class of size five uses exponents 3 through 7. The remaining elements use 1 and 2, "
                    + "with the endpoint-pair result if they belong to the same generator class.")),
                Paragraph(Text("A class of size six uses exponents 1, 3, 4, 5, 6, 7 below full order 49 "
                    + "and exponents 2 through 7 at full order at least 49. "
                    + "A class of size seven uses all seven exponents. The small-order arrangements use a "
                    + "Vandermonde identity. At large orders, collision counting and multiplier bounds "
                    + "show that fewer than all permutations collide."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("ma-2026-distinct-powers-seven"), ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var g = F.Id("G");
        var a = F.Id("A");
        var x = F.Id("x");
        var k = F.Id("k");
        var i = F.Id("i");
        var j = F.Id("j");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var index = App(F.Id("Fin"), D(7));
        var order = Par(Seq(Forall, Sp, Binder(x, g), Sp, Binder(k, nat), Comma, Sp,
            D(2), Sp, Le, Sp, k, Sp, To, Sp, k, Sp, Le, Sp, D(8),
            Sp, To, Sp, App(F.Id("orderOf"), x), Sp, Neq, Sp, k));
        var members = Seq(OpenBrace, x, Sp, Colon, Sp, g, Sp, Mid, Sp, x, Sp, InMacro, Sp, a, CloseBrace);
        var enumeration = Seq(Exists, Sp,
            Binder(F.Id("a"), Seq(index, Sp, Equiv, Sp, members)),
            Comma, Sp, Forall, Sp, Par(Seq(i, Sp, j, Sp, Colon, Sp, index)), Comma, Sp,
            Power(i, g), Sp, Eq, Sp, Power(j, g), Sp, To, Sp, i, Sp, Eq, Sp, j);
        return Seq(Forall, Sp, Binder(g, F.Id("Type")), Sp, Instance("Group", g), Sp, Instance("Finite", g),
            Sp, Binder(a, App(F.Id("Finset"), g)), Comma, Sp, a, Dot, F.Id("card"), Sp, Eq, Sp, D(7),
            Sp, To, Sp, order, Sp, To, Sp, enumeration);
    }

    private static Formula Power(Formula i, Formula g) =>
        new Formula.Power(Binder(App(F.Id("a"), i), g), Seq(i, Dot, F.Id("val"), Sp, Plus, Sp, D(1)));

    private static Formula App(Formula fn, Formula value) => new Formula.Apply(fn, [value]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Binder(Formula value, Formula type) => Par(Seq(value, Sp, Colon, Sp, type));
    private static Formula Instance(string name, Formula type) =>
        Seq(OpenBracket, App(F.Id(name), type), CloseBracket);
}
