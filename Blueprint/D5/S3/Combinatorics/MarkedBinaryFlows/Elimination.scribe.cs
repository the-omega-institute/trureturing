using System.Linq;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MarkedBinaryFlows;

internal sealed class EliminationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact integer background elimination for marked binary flows.",
        H("Signed sums on marked binary spaces"),
        Blocks(
            PhaseConvention(),
            Describe.Lean(DescribeId.Create("binary-background-sum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.background_eq"),
                H("The unmarked sum"), StatementSource.FromAuthor(BackgroundStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Character orthogonality gives the absolute value. Rotation "
                    + "of a pair to (y,x+y) partitions the negative terms into triples and "
                    + "determines the sign modulo three. Symmetry is essential here. On two binary coordinates, "
                    + "multiply the first coordinate of the left input by the second coordinate of the right input. "
                    + "This pairing has a one-dimensional left kernel and background sum four. "
                    + "The symmetric formula would give minus eight."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marked-coset-coefficient"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.marked_fiber_eq"),
                H("Coefficient of a pair of cosets"), StatementSource.FromAuthor(FiberStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A coset survives when it meets the orthogonal complement "
                    + "of the background subspace. The surviving coefficient uses the phase of "
                    + "the two chosen representatives. Translating by a radical vector pairs "
                    + "opposite signs in each vanishing coefficient."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-marked-elimination"),
                DeclarationHandle.Create("D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.weighted_marked_elimination"),
                H("Elimination for arbitrary weights"), StatementSource.FromAuthor(WeightedStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integer signs and the background scalar are central in every unital ring, "
                    + "so matrix-valued weights are allowed. The marking codomain need not be finite. "
                    + "Its surviving labels form a finite subtype because each surviving label has a lift in the "
                    + "finite space V, and the proof sums through the finite image of the marking. "
                    + "Summing by labels eliminates the background coordinates. The remaining sum ranges over ordered pairs of surviving labels. In a "
                    + "cycle space this applies to the polynomial obtained by retaining a "
                    + "separate variable on each marked edge."))), DescribeRole.Theorem))));

    private static DocumentBlock PhaseConvention()
    {
        var character = F.Id("c");
        var pairing = F.Id("B");
        var u = F.Id("u");
        var v = F.Id("v");
        return Paragraph(Text("The integer character "), Math(Seq(character, Colon, BinaryField, To, Integers)),
            Text(" has values "), Math(Equal(At(character, D(0)), D(1))),
            Text(" and "), Math(Equal(At(character, D(1)), Seq(Minus, D(1)))), Text(". For a binary pairing write "),
            Math(Seq(PhaseSign(pairing, u, v), Colon, Eq,
                At(character, Seq(At(pairing, u, u), Plus, At(pairing, v, v), Plus, At(pairing, u, v))))),
            Text("."));
    }

    private static Formula BackgroundStatement()
    {
        var vSpace = F.Id("V");
        var pairing = F.Id("B");
        var x = F.Id("x");
        var y = F.Id("y");
        return Lines(
            Seq(Forall, Sp, vSpace, Quad, Sp, Say("finite vector space over"), BinaryField, Comma),
            Bilinear(pairing, vSpace),
            Symmetry(pairing, vSpace),
            RadicalDefinition(pairing, vSpace),
            Equal(SumOver(x, vSpace, SumOver(y, vSpace, PhaseSign(pairing, x, y))),
                Factor(Integers, pairing, vSpace)));
    }

    private static Formula FiberStatement()
    {
        var vSpace = F.Id("V");
        var pairing = F.Id("B");
        var kSpace = F.Id("K");
        var x = F.Id("x");
        var y = F.Id("y");
        var z = F.Id("z");
        var a = F.Id("a");
        var k = F.Id("k");
        var j = F.Id("j");
        Formula CosetLifts(Formula point) =>
            At(Indexed(MathcalLetter("C"), Seq(pairing, Comma, kSpace)), point);
        Formula Lift(Formula point) => At(Indexed(Ell, Seq(pairing, Comma, kSpace)), point);
        var survivesX = Seq(CosetLifts(x), Neq, Varnothing);
        var survivesY = Seq(CosetLifts(y), Neq, Varnothing);

        return Lines(
            Seq(Forall, Sp, vSpace, Quad, Sp, Say("vector space over"), BinaryField, Comma),
            Bilinear(pairing, vSpace),
            Symmetry(pairing, vSpace),
            Seq(Forall, Sp, kSpace, Quad, Sp, Say("finite subspace of"), vSpace, Comma, Quad, Sp,
                Forall, Sp, x, Comma, y, InMacro, Sp, vSpace, Comma),
            RadicalDefinition(pairing, kSpace),
            Seq(CosetLifts(z), Colon, Eq, OpenBrace, z, Plus, a, Mid, Sp,
                a, InMacro, Sp, kSpace, Comma, Sp,
                Forall, Sp, k, InMacro, Sp, kSpace, Comma, At(pairing, Add(z, a), k), Eq, D(0),
                CloseBrace, Quad, Sp, Open, z, InMacro, Sp, vSpace, Close, Comma),
            Seq(Say("choose"), Lift(z), InMacro, Sp, CosetLifts(z), Quad, Sp,
                Say("for each"), z, InMacro, Sp, vSpace, Quad, Sp,
                Say("with"), CosetLifts(z), Neq, Varnothing, Comma),
            SumOver(k, kSpace, SumOver(j, kSpace, PhaseSign(pairing, Add(x, k), Add(y, j)))),
            Seq(Eq, Begin, Grp(F.Id("cases")),
                PhaseSign(pairing, Lift(x), Lift(y)), Thin, Factor(Integers, pairing, kSpace),
                Amp, Say("if"), survivesX, Land, survivesY, Comma, RowBreak,
                D(0), Amp, Say("if"), survivesX, Land, CosetLifts(y), Eq, Varnothing, Comma, RowBreak,
                D(0), Amp, Say("if"), CosetLifts(x), Eq, Varnothing,
                End, Grp(F.Id("cases"))));
    }

    private static Formula WeightedStatement()
    {
        var vSpace = F.Id("V");
        var labels = F.Id("M");
        var pairing = F.Id("B");
        var kSpace = F.Id("K");
        var ring = F.Id("S");
        var weight = F.Id("w");
        var x = F.Id("x");
        var y = F.Id("y");
        var p = F.Id("p");
        var q = F.Id("q");
        var z = F.Id("z");
        var k = F.Id("k");
        var support = Indexed(MathcalLetter("T"), Seq(pairing, Comma, Pi));
        var lift = Indexed(Ell, Seq(pairing, Comma, Pi));
        var cast = Indexed(Iota, ring);
        Formula WeightTerm(Formula u, Formula v, Formula a, Formula b) =>
            Seq(At(cast, PhaseSign(pairing, u, v)), Thin, At(weight, a, b));

        return Lines(
            Seq(Forall, Sp, vSpace, Quad, Sp, Say("a finite vector space over"), BinaryField, Comma,
                Quad, Sp, Forall, Sp, labels, Quad, Sp, Say("a vector space over"), BinaryField, Comma),
            Bilinear(pairing, vSpace),
            Symmetry(pairing, vSpace),
            Seq(Forall, Sp, Pi, Colon, vSpace, To, Sp, labels, Quad, Sp, Say("linear"), Comma, Quad, Sp,
                Forall, Sp, ring, Quad, Sp, Say("unital ring"), Comma),
            Seq(Forall, Sp, weight, Colon, labels, Times, Sp, labels, To, Sp, ring, Comma, Quad, Sp,
                cast, Colon, Integers, To, Sp, ring, Quad, Sp, Say("the canonical integer cast"), Comma),
            Seq(kSpace, Colon, Eq, Ker, Sp, Pi, Comma, Quad, Sp, RadicalDefinition(pairing, kSpace)),
            Seq(support, Colon, Eq, OpenBrace, p, InMacro, Sp, labels, Mid, Sp,
                Exists, Sp, z, InMacro, Sp, vSpace, Comma, At(Pi, z), Eq, p, Land,
                Open, Forall, Sp, k, InMacro, Sp, kSpace, Comma, At(pairing, z, k), Eq, D(0), Close,
                CloseBrace, Comma),
            Seq(Say("the subtype of surviving labels is finite because each label has a lift in"), Sp, vSpace, Comma),
            Seq(Say("choose"), lift, Colon, support, To, Sp, vSpace, Quad, Sp, Say("with")),
            Seq(Forall, Sp, p, InMacro, Sp, support, Comma, Quad, Sp,
                At(Pi, At(lift, p)), Eq, p, Land, Open, Forall, Sp, k, InMacro, Sp, kSpace, Comma,
                At(pairing, At(lift, p), k), Eq, D(0), Close, Comma),
            SumOver(x, vSpace, SumOver(y, vSpace, WeightTerm(x, y, At(Pi, x), At(Pi, y)))),
            Seq(Eq, Factor(ring, pairing, kSpace), Thin,
                SumOver(p, support, SumOver(q, support, WeightTerm(At(lift, p), At(lift, q), p, q)))));
    }

    private static Formula BinaryField => Indexed(Seq(Mathbb, Grp(F.Id("F"))), D(2));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula MathcalLetter(string name) => Seq(Mathcal, Grp(F.Id(name)));

    private static Formula Bilinear(Formula pairing, Formula space) =>
        Seq(Forall, Sp, pairing, Colon, space, Times, Sp, space, To, BinaryField,
            Quad, Sp, Say("bilinear"), Comma);

    private static Formula Symmetry(Formula pairing, Formula space)
    {
        var u = F.Id("u");
        var v = F.Id("v");
        return Seq(Say("with"), Open, Forall, Sp, u, Comma, v, InMacro, Sp, space, Comma,
            At(pairing, u, v), Eq, At(pairing, v, u), Close, Comma);
    }

    private static Formula RadicalDefinition(Formula pairing, Formula space)
    {
        var r = F.Id("r");
        var t = F.Id("t");
        return Seq(Radical(pairing, space), Colon, Eq, OpenBrace, r, InMacro, Sp, space, Mid, Sp,
            Forall, Sp, t, InMacro, Sp, space, Comma, Sp, At(pairing, r, t), Eq, D(0),
            CloseBrace, Comma);
    }

    private static Formula Factor(Formula ring, Formula pairing, Formula space) =>
        Seq(Open, Minus, D(2), Colon, ring, Close, Caret,
            Grp(Dimension(space), Plus, Dimension(Radical(pairing, space))));

    private static Formula Dimension(Formula space) =>
        Seq(Indexed(Seq(Operatorname, Grp(F.Id("dim"))), BinaryField), Thin, space);

    private static Formula Radical(Formula pairing, Formula space) =>
        At(Indexed(F.Id("R"), space), pairing);

    private static Formula PhaseSign(Formula pairing, Formula x, Formula y) =>
        At(Indexed(F.Id("s"), pairing), x, y);

    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);

    private static Formula Indexed(Formula symbol, Formula index) =>
        Seq(symbol, Underscore, Grp(index));

    private static Formula SumOver(Formula variable, Formula domain, Formula body) =>
        Seq(Sum, Underscore, Grp(variable, InMacro, Sp, domain), Sp, body);

    private static Formula Lines(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Say(string words) =>
        Seq(F.Text, Grp([.. words.Split(' ').SelectMany(word => new[] { F.Id(word), Sp })]));
}
