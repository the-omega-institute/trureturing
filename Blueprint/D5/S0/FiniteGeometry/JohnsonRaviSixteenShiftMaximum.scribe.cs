using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviSixteenShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviSixteenShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for sixteen shifts at every residue.",
        H("Johnson–Ravi's sixteen-shift maximum"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-sixteen-shift-maximum"),
            DeclarationHandle.Create(Module + ".result_sixteen"),
            H("The greatest attainable sixteen-shift count"),
            StatementSource.FromAuthor(Disp(ResultFormula())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text(
                    "For n at least four and natural t below 3^n, CountTriples(A,B) "
                    + "counts ordered triples (a,b,b') in A times B times B with a+b=b'. "
                    + "The set A has sixteen shifts and B has t points. Write r for t modulo 27. "
                    + "Subtraction in the formula is in the natural numbers. Problem 7.1 "
                    + "takes positive t and nonzero r. The formula gives 16t at residue zero.")),
                Paragraph(DefinitionDsl.Text(
                    "For fixed B, a shift scores the number of points it sends back into B. "
                    + "Its deficit is t minus that score. Zero has score t and opposite "
                    + "shifts have equal scores. Greedy selection gives zero, seven opposite "
                    + "pairs and an eighth direction used once. The eighth score bounds every "
                    + "remaining score. The target deficit from 16t exceeds the fifteen-shift "
                    + "deficit by min(d,9), where d = min(r,27-r). If the eighth deficit is "
                    + "at least min(d,9), the fifteen-shift bound pays for the prefix and "
                    + "the eighth shift pays the difference.")),
                Paragraph(DefinitionDsl.Text(
                    "In the other case all selected directions have deficit less than d. "
                    + "If there are four independent directions, the small-distance bound "
                    + "forces d at least five. Let Q be the four-direction deficit bound "
                    + "increased by one at distances five and six. In those two cases each "
                    + "direction loses at most d-1. The cap passes to every affine fiber of "
                    + "the four directions. Complementing in an 81-point fiber preserves "
                    + "directional deficits, so at most 40 occupied points suffice. "
                    + "The ordinary slice estimates leave equality cases with sorted "
                    + "occupancies (0,2,3), (1,1,3), (1,2,2) at distance five and "
                    + "(0,3,3), (2,2,2) at distance six. Attaining the slice bounds in these "
                    + "cases forces a coordinate direction above the cap. Subadditivity "
                    + "modulo 27 combines the strengthened bounds across fibers.")),
                Paragraph(DefinitionDsl.Text(
                    "If the fourth direction first reaches rank four, the seven remaining "
                    + "shift scores cost at least the ceiling of Q/4 apiece, for a total "
                    + "deficit of at least 2Q + 7 ceil(Q/4). If the fifth direction first "
                    + "reaches rank four, reorder the four preceding pairs inside their cube. "
                    + "The basis bound and the score order give at least "
                    + "2Q + 3 ceil(Q/4) + 2 ceil(Q/2). Both bounds meet the target for d at least five.")),
                Paragraph(DefinitionDsl.Text(
                    "If the sixth, seventh or eighth direction first leaves the cube, the "
                    + "horizontal counts are eleven, thirteen and fifteen, and the transverse "
                    + "weights are five, three and one. In each four-dimensional fiber the "
                    + "transverse deficit is at least the spread of the three cube occupancies. "
                    + "For the sixth direction the horizontal deficit is at most 40 when d = 5 "
                    + "and at most 50 when d = 6, since each of the ten nonzero horizontal "
                    + "shifts has deficit at most d-1. Each fiber inherits that cap. The "
                    + "sixth-direction profile sets the entries at distances two, three and "
                    + "four to 25, 30 and 43. The cap-50 profile also sets distance five "
                    + "to 51, and the unrestricted profile also sets distance six to 54. "
                    + "The seventh-direction profile sets distances two and three to 27 "
                    + "and 36. The eighth-direction profile is the target itself. Slice "
                    + "inequalities and cyclic subadditivity give the target in each "
                    + "applicable distance range.")),
                Paragraph(DefinitionDsl.Text(
                    "If the shifts stay in a cube, each of the eleven omitted shifts costs "
                    + "at least max(0,m-9,2m-27) in a cube with m occupied points. Sum the "
                    + "resulting cyclically subadditive deficit over the affine cubes. "
                    + "For attainment take the first sixteen shifts in base-three cube order. "
                    + "Fill whole cube cosets and take the first r points of one more cube "
                    + "in the same order. The finite calculation gives the attaining count "
                    + "for all 27 residual segment sizes."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-shift-count-translate"),
                DeclarationHandle.Create(Module + ".shiftCount_translate"),
                H("Translation preserves directional overlap"),
                StatementSource.FromAuthor(Disp(TranslationFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "Cube is the third power of the ternary field. For any finite subset S of the cube "
                    + "and any cube vectors t and a, translating every point of S by t preserves its "
                    + "overlap count in direction a. A point p and its neighbor p+a belong to S "
                    + "exactly when p+t and (p+t)+a belong to the translated set."))),
                DescribeRole.Theorem))));

    private static Formula TranslationFormula()
    {
        Formula s = F.Id("S"), t = F.Id("t"), a = F.Id("a"), cube = F.Id("Cube");
        return Seq(
            Forall, Sp, s, Colon, Sp, Call("Finset", cube), Comma, Sp,
            Forall, Sp, t, Comma, Sp, a, Colon, Sp, cube, Comma, Sp,
            Call("Overlap", Call("Translate", s, t), a), Sp, Eq, Sp, Call("Overlap", s, a));
    }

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
            Call("card", A), Sp, Eq, Sp, D(1, 6), Sp, Land, Sp,
            Call("card", B), Sp, Eq, Sp, t, Sp, Land, Sp,
            count, Sp, Eq, Sp, z);
        Formula values = Seq(OpenBrace, z, Sp, Mid, Sp, attainable, CloseBrace);
        Formula scope = Seq(D(4), Sp, Leq, Sp, n, Sp, Land, Sp,
            t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(2, 7)));
        Formula maximum = Seq(D(1, 6), Open, t, Sp, Minus, Sp, r, Close, Sp,
            Plus, Sp, r, Caret, D(2), Sp, Minus, Sp, D(1, 1),
            Call("max", Seq(r, Sp, Minus, Sp, D(9)), Seq(D(2), r, Sp, Minus, Sp, D(2, 7))));
        return Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp,
            Call("IsGreatest", values, maximum));
    }
}
