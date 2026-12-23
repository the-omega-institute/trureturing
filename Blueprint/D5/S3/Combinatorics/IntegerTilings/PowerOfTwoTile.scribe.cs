using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class PowerOfTwoTileDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/PowerOfTwoTile";
    private static LibraryNoteRef Source => LibraryNoteRef.Create("D5/L/Convexity/benjaminikozmatzalik2026tiles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A three-element subset of the powers of two tiles the integers by translation.",
        H("A three-element tile among the powers of two"),
        Blocks(
            Describe.Lean(DescribeId.Create("tiles"), DeclarationHandle.Create(Module + ".Tiles"),
                H("Translational tiling"), StatementSource.FromAuthor(Disp(Tiles())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Page 1 defines a tile by a disjoint union of translates. At x, the unique tile "
                    + "element s specifies the unique translation x − s."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("The size restriction in Question 9"), StatementSource.FromAuthor(Disp(Claim())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Question 9 on page 6 asks whether every tile contained in the powers from 2⁰ "
                    + "through 2ⁿ has size one or two. The tiling predicate forces S to be nonempty "
                    + "by requiring a representation of zero."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("Refutation at cutoff four"), StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "At n = 4 take S = {1, 4, 16} and T = {0, 1, 2} + 9ℤ. The three sums of each "
                    + "tile point with the representatives 0, 1, 2 yield the residue triples (1, 2, 3), "
                    + "(4, 5, 6), and (7, 8, 0) modulo 9. Each integer therefore selects one tile point s "
                    + "and one translation x − s. The tile has cardinality three. Question 9 also asks "
                    + "for the full count at each cutoff."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("benjamini-kozma-tzalik-2026-power-of-two-tiles"),
                    ResolutionKind.Refuted)))));

    private static Formula Tiles()
    {
        var s = F.Id("s");
        var u = F.Id("u");
        var x = F.Id("x");
        var tile = F.Id("S");
        var translations = F.Id("T");
        Formula Admissible(Formula point) => Par(Seq(
            Member(point, tile), Land, Sp, Member(Seq(x, Minus, Sp, point), translations)));
        var unique = All(u, Integers, Seq(Admissible(u), Implies, Sp, u, Eq, s));
        var body = Some(translations, Call("Set", Integers), All(x, Integers,
            Some(s, Integers, Seq(Admissible(s), Land, Sp, Par(unique)))));
        return All(tile, Call("Finset", Integers),
            Seq(Call("Tiles", tile), Iff, Sp, Par(body)));
    }

    private static Formula Claim()
    {
        var n = F.Id("n");
        var tile = F.Id("S");
        var s = F.Id("s");
        var i = F.Id("i");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var powers = All(s, Integers, Seq(Member(s, tile), Implies, Sp, Some(i, naturals,
            Seq(i, Le, Sp, n, Land, Sp, s, Eq, new Formula.Power(D(2), i)))));
        var size = Call("card", tile);
        var small = Par(Seq(size, Eq, D(1), Lor, Sp, size, Eq, D(2)));
        return Seq(F.Id("claim"), Iff, Sp, Par(All(n, naturals, All(tile, Call("Finset", Integers),
            Seq(Par(powers), Implies, Sp, Call("Tiles", tile), Implies, Sp, small)))));
    }

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(Formula name, Formula type, Formula body) =>
        Seq(Forall, Sp, Par(Seq(name, Colon, type)), Comma, Sp, body);
    private static Formula Some(Formula name, Formula type, Formula body) =>
        Seq(Exists, Sp, Par(Seq(name, Colon, type)), Comma, Sp, body);
    private static Formula Member(Formula value, Formula set) => Seq(value, InMacro, Sp, set);
}
