using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviNineteenCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Horizontal and transverse bounds for nineteen shifts",
        H("Horizontal and transverse bounds for nineteen shifts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-nineteen-deficit"),
                DeclarationHandle.Create(Module + ".nineteenDeficit"),
                H("The nineteen-shift deficit"),
                StatementSource.FromAuthor(Disp(TargetDeficit())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a residue r modulo twenty-seven, val(r) is its natural representative. "
                    + "The inner maximum is the omitted-shift minimum. Natural subtractions "
                    + "truncate at zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-nineteen-transverse-occupancy"),
                DeclarationHandle.Create(Module + ".strict_nineteen_deficit_impossible"),
                H("The joint deficit and spread bound"),
                StatementSource.FromAuthor(Disp(DeficitStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "TripleResidue is the sum of the three occupancies modulo twenty-seven. "
                    + "TripleHorizontal is the refined horizontal cost at prefix size s and cap q "
                    + "from the eighteen-shift certificate. Spread is the largest natural occupancy "
                    + "minus the smallest. The table composition bounds total horizontal cost "
                    + "for a finite set of indices.")), Paragraph(Text(
                    "Each of the three slice occupancies lies between zero and twenty-seven. "
                    + "Their sum modulo twenty-seven supplies a residue, and their maximum minus "
                    + "their minimum supplies a spread. For each prefix size and directional cap, "
                    + "the occupancy potential at the total residue and spread is bounded by h. "
                    + "The terminal inequalities for nineteen shifts show that this potential "
                    + "plus the remaining directional deficits cannot fall below DeficitNineteen."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula ResidueType => Call("ZMod", D(2, 7));
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula All(Formula name, Formula type) => Seq(Forall, Sp, name, Colon, Sp, type, Comma, Sp);
    private static Formula SumOver(Formula i, Formula indices, Formula term) =>
        Seq(new Formula.Subscript(Sum, Seq(i, Sp, InMacro, Sp, indices)), Sp, term);

    private static Formula TargetDeficit()
    {
        Formula r = F.Id("r"), m = Call("val", r);
        Formula omitted = Call("max", D(0),
            Seq(m, Sp, Minus, Sp, D(9)), Seq(D(2), m, Sp, Minus, Sp, D(2, 7)));
        return Seq(All(r, ResidueType), Call("DeficitNineteen", r), Sp, Eq, Sp,
            D(1, 9), m, Sp, Plus, Sp, D(8), omitted, Sp, Minus, Sp, m, Caret, D(2));
    }

    private static Formula DeficitStatement()
    {
        Formula indexType = F.Id("T"), indices = F.Id("I"), i = F.Id("i");
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c");
        Formula s = F.Id("s"), q = F.Id("q"), h = F.Id("h"), r = F.Id("r");
        Formula ai = Call("a", i), bi = Call("b", i), ci = Call("c", i);
        Formula occupancies = new Formula.TypeArrow(indexType, Call("Fin", D(2, 8)));
        Formula sizes = Seq(OpenBrace, D(7), Comma, D(9), Comma, D(1, 1), Comma,
            D(1, 3), Comma, D(1, 5), Comma, D(1, 7), CloseBrace);
        Formula m = Call("val", r);
        Formula distance = Call("min", m, Seq(D(2, 7), Sp, Minus, Sp, m));
        Formula residueSum = SumOver(i, indices, Call("TripleResidue", ai, bi, ci));
        Formula horizontalSum = SumOver(i, indices, Call("TripleHorizontal", s, q, ai, bi, ci));
        Formula spreadSum = SumOver(i, indices,
            Call("Spread", Call("val", ai), Call("val", bi), Call("val", ci)));
        return Seq(
            All(indexType, F.Id("Type")), All(indices, Call("Finset", indexType)),
            All(a, occupancies), All(b, occupancies), All(c, occupancies),
            All(s, Nat), All(q, Nat), All(h, Nat), All(r, ResidueType),
            s, Sp, InMacro, Sp, sizes, Sp, Land, Sp,
            residueSum, Sp, Eq, Sp, r, Sp, Land, Sp,
            horizontalSum, Sp, Leq, Sp, h, Sp, Land, Sp,
            spreadSum, Sp, Leq, Sp, q, Sp, Land, Sp,
            q, Sp, Plus, Sp, D(1), Sp, Leq, Sp, Call("min", distance, D(9)), Sp, Land, Sp,
            h, Sp, Leq, Sp, Parenthesized(Seq(s, Sp, Minus, Sp, D(1))), q, Sp, Land, Sp,
            h, Sp, Plus, Sp, Parenthesized(Seq(D(1, 9), Sp, Minus, Sp, s)), q,
            Sp, Lt, Sp, Call("DeficitNineteen", r), Sp, Implies, Sp, F.Id("False"));
    }
}
