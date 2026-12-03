using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven;

internal sealed class JohnsonRaviTwentyFourToTwentySevenMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Maximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact ordered triple maximum at 24 through 27 shifts.",
        H("Johnson–Ravi Problem 7.1 for twenty-four through twenty-seven shifts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-24-27-published"),
                DeclarationHandle.Create(Module + ".problem_7_1_24_to_27"),
                H("The maximum under the published hypotheses"),
                StatementSource.FromAuthor(Disp(ResultFormula(true))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "CountTriples counts ordered triples (a,b,b′) in A × B × B with a+b=b′. "
                    + "The paper takes N=3^n and h to be the least power of three at least s. "
                    + "For each of the four shift counts h=27, and the stated quotient and "
                    + "remainder are the Euclidean division of t by 27. IsGreatest asserts "
                    + "attainment and bounds every admissible pair of sets."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-24-27-all-residues"),
                DeclarationHandle.Create(Module + ".result_24_to_27_all_residues"),
                H("The maximum at every residue in dimension at least four"),
                StatementSource.FromAuthor(Disp(ResultFormula(false))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use the upper bounds at 23, 25 and 27 shifts. For a fixed B, overlaps "
                        + "of opposite shifts agree. The best even score is the midpoint between "
                        + "its adjacent odd scores, and the proposed maxima have the same midpoint "
                        + "identity. The odd bounds therefore imply the 24- and 26-shift bounds.")),
                    Paragraph(Text(
                        "For each s, take the first s cube shifts in base-three order. Fill whole "
                        + "cube cosets and an initial segment of r sites in a further coset. Every "
                        + "full coset contributes 27s. In the last coset, each of the 27−s omitted "
                        + "shifts contributes max(0,r−9,2r−27) to the full r² overlap sum. "
                        + "At residue zero the formula gives st, including t=0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-24-27-least-power"),
                DeclarationHandle.Create(Module + ".least_power_of_three"),
                H("The least admissible power of three is 27"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The preceding power is nine, below every s in this range."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula(bool published)
    {
        Formula n = F.Id("n"), s = F.Id("s"), t = F.Id("t"), m = F.Id("m"), r = F.Id("r");
        Formula z = F.Id("z"), A = F.Id("A"), B = F.Id("B");
        Formula ambient = Seq(D(3), Caret, Grp(n));
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula count = Call("CountTriples", A, B);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp,
            Exists, Sp, A, Colon, Sp, sets, Comma, Sp, Exists, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, s, Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp, count, Sp, Eq, Sp, z, CloseBrace);
        Formula shifts = Seq(D(2, 4), Sp, Leq, Sp, s, Sp, Leq, Sp, D(2, 7));
        Formula scope = published
            ? Seq(shifts, Sp, Land, Sp, s, Sp, Lt, Sp, Frac, Grp(ambient), Grp(D(3)),
                Sp, Land, Sp, D(0), Sp, Lt, Sp, t, Sp, Lt, Sp, ambient, Sp, Land, Sp,
                Call("mod", t, D(2, 7)), Sp, Neq, Sp, D(0), Sp, Land, Sp,
                t, Sp, Eq, Sp, D(2, 7), m, Sp, Plus, Sp, r, Sp, Land, Sp,
                D(0), Sp, Lt, Sp, r, Sp, Lt, Sp, D(2, 7))
            : Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp, shifts, Sp, Land, Sp,
                t, Sp, Lt, Sp, ambient, Sp, Land, Sp, r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(s, Open, t, Sp, Minus, Sp, r, Close, Sp, Plus, Sp,
            r, Caret, D(2), Sp, Minus, Sp, Open, D(2, 7), Sp, Minus, Sp, s, Close,
            Call("max", D(0), Call("max", Seq(r, Sp, Minus, Sp, D(9)),
                Seq(D(2), r, Sp, Minus, Sp, D(2, 7)))));
        Formula variables = published ? Seq(n, Comma, s, Comma, t, Comma, m, Comma, r)
            : Seq(n, Comma, s, Comma, t, Comma, r);
        return Seq(Forall, Sp, variables, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
