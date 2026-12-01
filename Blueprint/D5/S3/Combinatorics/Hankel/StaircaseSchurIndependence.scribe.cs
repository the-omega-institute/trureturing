using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel;

internal sealed class StaircaseSchurIndependenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/StaircaseSchurIndependence";
    private static readonly LibraryNoteRef Anzis =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/anzis2016jacobitrudi");
    private static readonly LibraryNoteRef Barry =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/barry2012hurwitz");
    private static readonly LibraryNoteRef Hankel =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/garciaarmas2011hankel");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Vanishing events for any finite same-parity selection of staircase Schur functions have a product count.",
        H("Staircase Schur vanishing over finite fields"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("staircase-schur-coefficient"),
                DeclarationHandle.Create(Module + ".coefficient"),
                H("Finite specialization of complete homogeneous coordinates"),
                StatementSource.FromAuthor(CoefficientFormula()),
                AssessedProvenance.FromRepo(Anzis),
                Blocks(Paragraph(Text(
                    "An assignment h gives one coordinate h(z−1) for each positive index z up to 2N−1. "
                    + "The sample length uses natural-number subtraction, so N=0 gives an empty sample. "
                    + "The index zero contributes one. Negative indices and indices beyond the sample contribute zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("staircase-schur-determinant"),
                DeclarationHandle.Create(Module + ".staircaseDet"),
                H("Staircase Jacobi–Trudi determinant"),
                StatementSource.FromAuthor(DeterminantFormula()),
                AssessedProvenance.FromRepo(Anzis),
                Blocks(Paragraph(Text(
                    "For an integer-indexed sequence a, the determinant uses zero-based row and column indices. "
                    + "When a is the finite specialization h with k at most N, the largest needed index is 2k−1. "
                    + "This is the Jacobi–Trudi determinant for the partition (k,k−1,…,1)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("staircase-schur-joint-pattern-card"),
                DeclarationHandle.Create(Module + ".joint_pattern_card"),
                H("Exact joint pattern count for Conjecture 8.7"),
                StatementSource.FromAuthor(CountFormula()),
                AssessedProvenance.FromRepo(Anzis, Barry, Hankel),
                Blocks(
                    Paragraph(Text(
                        "Fix any finite field F of cardinality q and any positive natural N. "
                        + "Let S be a finite set of indices between 1 and N with one common residue modulo two, "
                        + "and let Z be a subset of S. The same h is used at every selected index. "
                        + "The formula includes an empty selection, N=1, and finite fields of characteristic two.")),
                    Paragraph(Text(
                        "The unit-constant even series A and the odd series B give a finite triangular "
                        + "bijection from B to the coefficients of B/A. Barry’s Hurwitz transform gives "
                        + "leading Hankel determinants on the quotient coefficients, starting at index zero "
                        + "for odd staircases and at index one for even staircases.")),
                    Paragraph(Text(
                        "The leading Hankel recurrence is that of García-Armas, Ghorpade, and Ram. "
                        + "If r is the last nonsingular order before n, the previous statuses depend only on "
                        + "moments below r+n−1. A nonsingular leading solve uses moments only below that pivot, "
                        + "and the subsequent zero run is equivalent to earlier residual equations. "
                        + "The pivot gives one zero choice and q−1 nonzero choices. Each unspecified "
                        + "status contributes a factor of q.")),
                    Paragraph(Text(
                        "Dividing the count by the size of the shared sample space gives mutual "
                        + "independence of the vanishing events in each parity family."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("anzis-staircase-schur-independence"), ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Card(Formula value) => Seq(Left, Bar, value, Right, Bar);

    private static Formula Binder(Formula name, Formula type) => Seq(Open, name, Colon, Sp, type, Close);

    private static Formula Instance(string name, Formula type) =>
        Seq(OpenBracket, Call(name, type), CloseBracket);

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula SampleLength(Formula n) => Seq(D(2), n, Minus, D(1));

    private static Formula SampleType(Formula n, Formula field) =>
        Seq(Call("Fin", SampleLength(n)), Sp, To, Sp, field);

    private static Formula CoefficientFormula()
    {
        var field = F.Id("F");
        var h = F.Id("h");
        var z = F.Id("z");
        var n = F.Id("N");
        return Disp(Seq(Forall, Sp, Binder(field, F.Id("Type")), Sp, Instance("Field", field), Sp,
            Binder(n, Naturals), Sp, Binder(h, SampleType(n, field)), Sp, Binder(z, Integers), Comma, Quad,
            Call("coefficient", h, z), Eq,
            Begin, Grp(F.Id("cases")),
            D(1), Amp, z, Eq, D(0), RowBreak,
            Call("h", Seq(z, Minus, D(1))), Amp, D(1), Le, Sp, z, Le, Sp, SampleLength(n), RowBreak,
            D(0), Amp, z, Lt, D(0), Sp, Lor, Sp, SampleLength(n), Lt, z,
            End, Grp(F.Id("cases"))));
    }

    private static Formula DeterminantFormula()
    {
        var field = F.Id("F");
        var a = F.Id("a");
        var k = F.Id("k");
        var i = F.Id("i");
        var j = F.Id("j");
        var entry = new Formula.Subscript(a, Seq(k, Minus, D(2), i, Plus, j));
        return Disp(Seq(Forall, Sp, Binder(field, F.Id("Type")), Sp, Instance("Field", field), Sp,
            Binder(a, Seq(Integers, Sp, To, Sp, field)), Sp, Binder(k, Naturals), Comma, Quad,
            Call("staircaseDet", a, k), Eq, Operatorname, Grp(F.Id("det")),
            new Formula.Subscript(Seq(Left, OpenBracket, entry, Right, CloseBracket),
                Seq(i, Comma, j, Colon, Sp, Call("Fin", k)))));
    }

    private static Formula CountFormula()
    {
        var field = F.Id("F");
        var h = F.Id("h");
        var k = F.Id("k");
        var n = F.Id("N");
        var s = F.Id("S");
        var z = F.Id("Z");
        var parity = F.Id("p");
        var q = F.Id("q");
        var indices = Call("Finset", Naturals);
        var selectedIndex = Seq(Forall, Sp, k, InMacro, Sp, s, Comma, Sp);
        var boundsAndParity = Seq(selectedIndex, D(1), Le, Sp, k, Le, Sp, n, Sp, Land, Sp,
            k, Equiv, Sp, parity, Pmod, Grp(D(2)));
        var status = Seq(Call("staircaseDet", Call("coefficient", h), k), Eq, D(0), Iff, Sp, k, InMacro, Sp, z);
        var sample = Seq(Left, OpenBrace, h, Colon, Sp, SampleType(n, field), Sp,
            Mid, Sp, selectedIndex, Open, status, Close, Right, CloseBrace);
        return Disp(Seq(Begin, Grp(F.Id("aligned")),
            Amp, Forall, Sp, Binder(field, F.Id("Type")), Sp, Instance("Field", field), Sp,
            Instance("Fintype", field), Sp, Binder(n, Naturals), Sp,
            Binder(Seq(s, Comma, z), indices), Sp, Binder(parity, Call("Fin", D(2))), Sp,
            Binder(q, Naturals), Comma, RowBreak,
            Amp, Open, q, Eq, Card(field), Sp, Land, Sp, D(1), Le, Sp, n, Sp, Land, Sp,
            z, Subseteq, Sp, s, Sp, Land, Sp, Open, boundsAndParity, Close, Close, RowBreak,
            Amp, Longrightarrow, Sp, Card(sample), Eq,
            new Formula.Power(q, Seq(SampleLength(n), Minus, Card(s))),
            new Formula.Power(Seq(Open, q, Minus, D(1), Close), Seq(Card(s), Minus, Card(z))),
            End, Grp(F.Id("aligned"))));
    }
}
