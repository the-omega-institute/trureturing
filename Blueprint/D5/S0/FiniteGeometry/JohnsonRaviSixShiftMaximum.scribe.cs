using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviSixShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviSixShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for six shifts in a ternary vector space.",
        H("Johnson–Ravi's six-shift maximum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-six-shift-maximum"),
                DeclarationHandle.Create(Module + ".result_six"),
                H("The greatest attainable six-shift count"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For every n at least two and natural t < 3^n, the theorem gives the maximum "
                        + "ordered triple count with six shifts, including t = 0 and t divisible by nine.")),
                    Paragraph(DefinitionDsl.Text(
                        "The shift scores allow zero, two opposite pairs and one further signed shift "
                        + "to dominate any six shifts. In rank two the nine shift scores sum to the square "
                        + "of the plane occupancy m. The three occupied line sizes for any omitted shift "
                        + "give its score at least max(0,m-3,2m-9).")),
                    Paragraph(DefinitionDsl.Text(
                        "In rank three the five-shift bound applies in each of the three horizontal planes. "
                        + "The third-axis contribution is bounded by the sum of the three pairwise minima "
                        + "of the slice occupancies. An inequality on occupancies from zero through nine "
                        + "combines these bounds into the six-shift deficit.")),
                    Paragraph(DefinitionDsl.Text(
                        "Cyclic subadditivity combines the coset deficits. Complete plane cosets and a "
                        + "partial coset formed from consecutive full rows and one partial row attain the "
                        + "bound. The three omitted shifts advance the row coordinate, and each attains the "
                        + "minimum omitted score in the partial coset."))),
                DescribeRole.Theorem),
            Shared("johnson-ravi-lift-three-direction-deficit", "lift_three_direction_deficit",
                "Lifting a three-direction deficit bound", DeficitFormula(),
                "Let M, P and C be additive commutative groups, P and C finite, and equality "
                + "on M and P decidable. Let e be an additive equivalence from M to P × C, "
                + "B a finite subset of M, and u, v and w in M with images (U,0), (V,0) and "
                + "(W,0). Let s and k be natural numbers and δ a natural-valued function on "
                + "natural occupancies. Assume δ applied to the sum of m(i) over any finite "
                + "subset I of C is at most the sum of δ(m(i)), for all m from C to the naturals. "
                + "For every finite subset D of P, assume the displayed inequality with "
                + "B,u,v,w replaced by D,U,V,W. The inequality then holds in M."))));

    private static DocumentBlock Shared(
        string id, string declaration, string title, Formula formula, string scope,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(scope))),
            role);

    private static Formula DeficitFormula()
    {
        Formula b = F.Id("B"), k = F.Id("k"), s = F.Id("s");
        Formula card = Call("card", b);
        Formula Shift(string direction) => Call("shiftCount", b, F.Id(direction));
        return Seq(card, Sp, Plus, Sp, D(2), Sp, Cdot, Sp, Shift("u"), Sp, Plus, Sp,
            D(2), Sp, Cdot, Sp, Shift("v"), Sp, Plus, Sp, k, Sp, Cdot, Sp, Shift("w"), Sp, Plus, Sp,
            DeltaLower, Open, card, Close, Sp, Leq, Sp, s, Sp, Cdot, Sp, card);
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), s = D(6), t = F.Id("t"), r = F.Id("r");
        Formula z = F.Id("z"), A = F.Id("A"), B = F.Id("B");
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula count = Call("CountTriples", A, B);
        Formula attainable = Seq(
            Exists, Sp, A, Colon, Sp, sets, Comma, Sp,
            Exists, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, s, Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(
            OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula greatest = Call(
            "IsGreatest", values, Seq(
                s, Sp, Open, t, Sp, Minus, Sp, r, Close, Sp,
                Plus, Sp, r, Caret, D(2), Sp, Minus, Sp,
                D(3), Sp, Times, Sp,
                Max, Sp, Open, D(0), Comma, Sp, r, Sp, Minus, Sp,
                D(3), Comma, Sp, D(2), Sp, Times, Sp, r, Sp, Minus, Sp,
                D(9), Close));
        Formula sizeScope = Seq(t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(9)));
        Formula scope = Seq(D(2), Sp, Leq, Sp, n, Sp, Land, Sp, sizeScope);
        Formula conclusion = Seq(Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp, greatest);
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp, conclusion);
    }
}
