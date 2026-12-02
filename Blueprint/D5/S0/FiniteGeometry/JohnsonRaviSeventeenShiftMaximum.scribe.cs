using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviSeventeenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviSeventeenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for seventeen shifts at every residue.",
        H("Johnson–Ravi's seventeen-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-seventeen-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_seventeen"),
            H("The greatest attainable seventeen-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For n at least four and natural t below 3^n, CountTriples(A,B) "
                    + "counts ordered triples (a,b,b') in A times B times B with a+b=b'. "
                    + "The set A has seventeen shifts and B has t points. Write r for t modulo 27. "
                    + "Subtraction in the formula is in the natural numbers. Problem 7.1 "
                    + "takes positive t and nonzero r. The formula gives 17t at residue zero.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, a shift scores the number of points it sends back into B. "
                    + "Zero scores t and opposite shifts have equal scores, so a maximizing "
                    + "set contains zero and eight greedily chosen opposite pairs. Delete one "
                    + "sign of the last pair and apply the sixteen-shift bound. The target "
                    + "deficits differ by min(d,9) for d = min(r,27-r). The total deficit "
                    + "of the eight pairs and the seventeen-shift target are both even. "
                    + "Thus any strict counterexample has last-pair directional deficit "
                    + "at most min(d,9) minus two.")),
                Paragraph(DefinitionDsl.Text(
                    "If the selected shifts stay in a three-dimensional span, the ten omitted "
                    + "shifts supply the cube bound. Cyclic subadditivity sums the deficit "
                    + "across affine cubes. Otherwise take the first shift outside the span "
                    + "of the preceding shifts, once that span has rank three. The preceding "
                    + "horizontal set has size s in {7,9,11,13,15}. Its score dominates all "
                    + "remaining scores up to the bound given by the first transverse shift. "
                    + "For s = 9 and d at least seven, the weighted fifth-direction bound "
                    + "already reaches the target.")),
                Paragraph(DefinitionDsl.Text(
                    "Write q for the transverse deficit. In each affine fiber of the four "
                    + "directions, the three cube occupancies determine a horizontal lower "
                    + "bound and a spread. The total horizontal deficit is at most (s-1)q "
                    + "and the sum of the spreads is at most q. The joint bound in "
                    + "JohnsonRaviSeventeenCertificate forces s = 7, d = 6, q = 4, "
                    + "total horizontal deficit 24, total spread 3 and a fiber with "
                    + "occupancy multiset {0,3,3} or {24,24,27}. "
                    + "These multisets are exchanged by complementing in the 81-point fiber, "
                    + "which preserves the directional deficits.")),
                Paragraph(DefinitionDsl.Text(
                    "For occupancy {0,3,3}, a total horizontal deficit at most 24 forces "
                    + "both three-point slices to attain their individual score bounds. "
                    + "A saturated slice has overlap in at most one coordinate direction, "
                    + "as follows by translating one of its points to zero and checking "
                    + "the two remaining points. Each of the three independent directions "
                    + "must have positive overlap in at least one slice because each loses "
                    + "at most four of the six points. Two slices cannot cover three "
                    + "directions. Hence this fiber alone exceeds the total horizontal cap.")),
                Paragraph(DefinitionDsl.Text(
                    "For attainment take the first seventeen shifts in base-three cube order. "
                    + "Fill whole cube cosets and take the first r points of one further cube "
                    + "in that order. The residual segment attains the stated count at every "
                    + "residue modulo 27."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n"), t = F.Id("t"), r = F.Id("r");
        Formula z = F.Id("z"), A = F.Id("A"), B = F.Id("B");
        Formula space = Seq(new Formula.Subscript(Seq(Mathbb, Grp(F.Id("F"))), D(3)), Caret, Grp(n));
        Formula sets = Call("Finset", space);
        Formula count = Call("CountTriples", A, B);
        Formula attainable = Seq(
            Exists, Sp, A, Colon, Sp, sets, Comma, Sp,
            Exists, Sp, B, Colon, Sp, sets, Comma, Sp,
            Call("card", A), Sp, Eq, Sp, D(1, 7), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 7), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(1, 0),
            Call("max", Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
