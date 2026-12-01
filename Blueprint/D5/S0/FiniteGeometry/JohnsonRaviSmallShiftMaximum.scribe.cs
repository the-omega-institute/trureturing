using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry;

internal sealed class JohnsonRaviSmallShiftMaximumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviSmallShiftMaximum";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/johnsonravi2026additive");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp ordered additive triple count for four, five, or six shifts in a ternary vector space.",
        H("Johnson–Ravi's four-, five-, and six-shift maxima"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("johnson-ravi-small-shift-maximum"),
                DeclarationHandle.Create(Module + ".result"),
                H("The greatest attainable triple count"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For every n at least three, s equal to four or five, and natural t < 3^n, the theorem gives the greatest element of the set of "
                        + "literal ordered triple counts obtained from subsets A and B of F_3^n with "
                        + "cardinalities s and t. CountTriples counts ordered triples (a,b,b') in A times B times B with a+b=b'.")),
                    Paragraph(DefinitionDsl.Text(
                        "Write r for t modulo nine. The greatest attainable count is "
                        + "s(t-r)+r^2 less the product of 9-s and the maximum of 0, r-3 and 2r-9. "
                        + "The IsGreatest assertion includes both an attaining pair of sets and "
                        + "the upper bound for every admissible pair.")),
                    Paragraph(DefinitionDsl.Text(
                        "For fixed B, the shift score c(a) is the cardinality of B intersected with B-a. "
                        + "The zero shift is largest and opposite shifts have equal score. Thus a maximizing "
                        + "four-shift set uses 0,u,-u,v, while a maximizing five-shift set also uses -v. "
                        + "The two directions preserve the affine cosets of their nine-point span.")),
                    Paragraph(DefinitionDsl.Text(
                        "The finite nine-point calculation assigns each occupancy m its exact deficit D_s(m). "
                        + "The two-direction line counts give the rows D_4 and D_5, complementation gives "
                        + "symmetry, and residue subadditivity combines cosets. The resulting upper bound is "
                        + "attained by filling complete cosets and one extremal partial coset. Proposition 5.1 "
                        + "and Remarks 5.4–5.5 supply the earlier lower construction and established residue "
                        + "cases. The plane bound gives exact values at residues two, four, five and seven for both sizes beyond the small and complementary endpoints."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("johnson-ravi-problem-7-1-small-shift-maximum"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Module + ".result_six")])),
            Describe.Lean(
                DescribeId.Create("johnson-ravi-six-shift-maximum"),
                DeclarationHandle.Create(Module + ".result_six"),
                H("The greatest attainable six-shift count"),
                StatementSource.FromAuthor(Disp(ResultFormula(six: true))),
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
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula ResultFormula(bool six = false)
    {
        Formula n = F.Id("n"), s = six ? D(6) : F.Id("s"), t = F.Id("t"), r = F.Id("r");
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
                six ? D(3) : Seq(Open, D(9), Sp, Minus, Sp, s, Close), Sp, Times, Sp,
                Max, Sp, Open, D(0), Comma, Sp, r, Sp, Minus, Sp,
                D(3), Comma, Sp, D(2), Sp, Times, Sp, r, Sp, Minus, Sp,
                D(9), Close));
        Formula sizeScope = Seq(t, Sp, Lt, Sp, D(3), Caret, n, Sp, Land, Sp,
            r, Sp, Eq, Sp, Call("mod", t, D(9)));
        Formula scope = six
            ? Seq(D(2), Sp, Leq, Sp, n, Sp, Land, Sp, sizeScope)
            : Seq(D(3), Sp, Leq, Sp, n, Sp, Land, Sp,
                D(4), Sp, Leq, Sp, s, Sp, Land, Sp, s, Sp, Leq, Sp, D(5), Sp, Land, Sp, sizeScope);
        Formula conclusion = Seq(Forall, Sp, t, Colon, Sp, Nat, Comma, Sp,
            Forall, Sp, r, Colon, Sp, Nat, Comma, Sp, scope, Sp, Implies, Sp, greatest);
        return six
            ? Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp, conclusion)
            : Seq(Forall, Sp, n, Colon, Sp, Nat, Comma, Sp,
                Forall, Sp, s, Colon, Sp, Nat, Comma, Sp, conclusion);
    }
}
