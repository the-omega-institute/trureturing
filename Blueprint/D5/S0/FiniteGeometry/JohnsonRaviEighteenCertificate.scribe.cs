using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviEighteenCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Horizontal and transverse bounds for eighteen shifts",
        H("Horizontal and transverse bounds for eighteen shifts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-eighteen-transverse-occupancy"),
                DeclarationHandle.Create(Module + ".strict_deficit_impossible"),
                H("The joint deficit and spread bound"),
                StatementSource.FromAuthor(Disp(DeficitStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let I be a finite set of indices, and let a, b and c be occupancy functions "
                    + "with values in Fin 28. Write R for the sum of their triple residues in Z/27Z, "
                    + "H for the sum of the refined horizontal bounds at prefix size s and cap q, "
                    + "and G for the sum of the spreads. Let h be a natural horizontal budget, r "
                    + "a residue, and d its cyclic distance from zero. Deficit18 is eighteen times "
                    + "the residue representative plus nine times the omitted-shift minimum, minus "
                    + "the square of the representative. All natural subtractions truncate at zero.")), Paragraph(Text(
                    "The occupancies of the three cube slices in each fiber lie between zero "
                    + "and twenty-seven. Their sum modulo twenty-seven supplies a residue, and "
                    + "their maximum minus their minimum supplies a spread. The local horizontal "
                    + "bound includes two additional units in the exceptional occupancy cases "
                    + "at the stated caps. Eight tables cover the six prefix sizes and the "
                    + "three cap ranges for seven shifts. Local inequalities give a potential "
                    + "by occupancy, residue and spread. The composition inequalities and "
                    + "induction bound the potential for a whole finite family of fibers. "
                    + "The terminal inequalities combine the two budgets to exclude any strict "
                    + "deficit below the eighteen-shift threshold."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-eighteen-strong-nine"),
                DeclarationHandle.Create(Module + ".nine_cube_strong_upper"),
                H("The strengthened nine-shift cube profile"),
                StatementSource.FromAuthor(Disp(NineStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A and C are finite sets in the ternary cube. The hypotheses say that A has "
                    + "nine elements, contains zero, is closed under negation, and spans the cube "
                    + "over the ternary field. StrongNine denotes the checked occupancy row, and "
                    + "CountTriples counts the ordered triples with shift in A and both points in C.")), Paragraph(Text(
                    "A symmetric spanning set of nine cube shifts consists of zero and four "
                    + "opposite pairs. If one triple of directions is dependent, normalize "
                    + "the three coplanar directions and split the cube into three planes. "
                    + "The seven plane shifts use the omitted-shift estimate, and the other pair "
                    + "contributes at least twice the spread to the deficit. If all four "
                    + "triples are independent, their bounds sum to three times the total "
                    + "directional deficit with the opposite pairs counted. The rounded average "
                    + "and the earlier nine-shift bound give the stated occupancy row."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula DeficitStatement()
    {
        Formula s = F.Id("s"), q = F.Id("q"), h = F.Id("h"), r = F.Id("r");
        Formula sizes = Seq(OpenBrace, D(7), Comma, D(9), Comma, D(1, 1), Comma,
            D(1, 3), Comma, D(1, 5), Comma, D(1, 7), CloseBrace);
        return Seq(
            s, Sp, InMacro, Sp, sizes, Sp, Land, Sp,
            F.Id("R"), Sp, Eq, Sp, r, Sp, Land, Sp,
            F.Id("H"), Sp, Leq, Sp, h, Sp, Land, Sp,
            F.Id("G"), Sp, Leq, Sp, q, Sp, Land, Sp,
            q, Sp, Plus, Sp, D(1), Sp, Leq, Sp, Call("min", Call("d", r), D(9)), Sp, Land, Sp,
            h, Sp, Leq, Sp, Open, s, Sp, Minus, Sp, D(1), Close, q, Sp, Land, Sp,
            h, Sp, Plus, Sp, Open, D(1, 8), Sp, Minus, Sp, s, Close, q,
            Sp, Lt, Sp, Call("Deficit18", r), Sp, Implies, Sp, F.Id("False"));
    }

    private static Formula NineStatement()
    {
        Formula a = F.Id("A"), c = F.Id("C");
        return Seq(
            Call("card", a), Sp, Eq, Sp, D(9), Sp, Land, Sp, D(0), Sp, InMacro, Sp, a,
            Sp, Land, Sp, Call("NegationClosed", a), Sp, Land, Sp, Call("SpansCube", a),
            Sp, Implies, Sp, Call("CountTriples", a, c), Sp, Plus, Sp,
            Call("StrongNine", Call("card", c)), Sp, Leq, Sp, D(9), Call("card", c));
    }
}
