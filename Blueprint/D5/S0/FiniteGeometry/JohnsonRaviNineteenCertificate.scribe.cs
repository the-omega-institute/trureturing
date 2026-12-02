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
                DescribeId.Create("johnson-ravi-nineteen-transverse-occupancy"),
                DeclarationHandle.Create(Module + ".strict_nineteen_deficit_impossible"),
                H("The joint deficit and spread bound"),
                StatementSource.FromAuthor(Disp(DeficitStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let I be a finite set of indices, and let a, b and c be occupancy functions "
                    + "with values in Fin 28. Write R for the sum of their triple residues in Z/27Z, "
                    + "H for the sum of the refined horizontal bounds at prefix size s and cap q, "
                    + "and G for the sum of the spreads. Let h be a natural horizontal budget, r "
                    + "a residue, and d its cyclic distance from zero. If m is the representative "
                    + "of r in the range zero through twenty-six, DeficitNineteen is 19m plus "
                    + "eight times max(0,m-9,2m-27), minus the square of m. All natural subtractions "
                    + "truncate at zero.")), Paragraph(Text(
                    "Each of the three slice occupancies lies between zero and twenty-seven. "
                    + "Their sum modulo twenty-seven supplies a residue, and their maximum minus "
                    + "their minimum supplies a spread. For each prefix size and directional cap, "
                    + "the occupancy potential at the total residue and spread is bounded by h. "
                    + "The terminal inequalities for nineteen shifts show that this potential "
                    + "plus the remaining directional deficits cannot fall below DeficitNineteen."))),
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
            h, Sp, Plus, Sp, Open, D(1, 9), Sp, Minus, Sp, s, Close, q,
            Sp, Lt, Sp, Call("DeficitNineteen", r), Sp, Implies, Sp, F.Id("False"));
    }
}
