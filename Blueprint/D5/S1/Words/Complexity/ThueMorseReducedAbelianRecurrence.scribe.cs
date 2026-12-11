using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Complexity;

internal sealed class ThueMorseReducedAbelianRecurrenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/Complexity/ThueMorseReducedAbelianRecurrence.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/campbell2025reduced");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binary digits determine the signed even-length gap and both even recurrence branches.",
        H("Signed Gap and Recurrence for Reduced Abelian Thue–Morse Complexity"),
        Blocks(
            Paragraph(Text("Write R for the reduced abelian complexity over all starting positions. "
                + "Campbell, Currie and Rampersad ask how to determine the sign of "
                + "R(4n+2) - R(4n) when it is nonzero and how to recur for R(4n). "
                + "Both questions appear in Section 3, the Conclusion, on page 15 of "
                + "arXiv:2509.16034v1 and printed page 14 of the journal version.")),
            Node("alternation-parity-state", "AlternationParity", "Four parity coordinates",
                StateFormula(),
                "In the computed state the first two natural numbers are the minimum and "
                + "maximum parities at n edges. The last two are those parities at n+1 edges. "
                + "The corresponding factor lengths are n+1 and n+2. The computed state has "
                + "each coordinate in {0, 1}.", DescribeRole.Definition,
                AssessedProvenance.FromRepo()),
            Node("alternation-parity-digits", "alternationParity", "Binary digit transitions",
                DigitFormula(),
                "Write A for alternationParity. Starting from A(0), read the binary digits from "
                + "most to least significant. Appending 0 or 1 replaces n by 2n or 2n+1. "
                + "Induction using the two extrema recurrences from the paper's Lemma 2 "
                + "identifies the four coordinates with the promised extrema modulo two. "
                + "The base uses the empty edge interval and the one-edge factors 11 and 01.",
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source)),
            Node("even-recurrence-and-signed-difference",
                "reducedAbelianComplexity_even_recurrence_and_signed_difference",
                "Both even branches and their signed difference", RecurrenceFormula(),
                "Here a(n) and b(n) are the first two coordinates of A(n). Lemma 3 gives the "
                + "weighted run interval endpoints. For positive n the two intervals share the "
                + "interval for R(n+1) shifted up by 2n. "
                + "The weight 1 + (r mod 2) is invariant under that "
                + "translation. The lower and upper endpoints contribute 1+a(n) and 1+b(n) "
                + "respectively. Subtracting the two counts in the integers gives b(n)-a(n). "
                + "At n equal to zero, the empty factor gives R(0)=1 and R(2)=3.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("campbell-currie-rampersad-sign-and-recurrence"),
                    ResolutionKind.Proved)),
            Paragraph(Text("For n positive, n+1 is smaller than both 4n and 4n+2. "
                + "At odd lengths 2n+1 with n positive, the argument n+1 is also smaller by "),
                Ref("D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd.reducedAbelianComplexity_odd"),
                Text(". The remaining initial value R(1)=2 counts the two single letters. "
                    + "Together the branches give a recursion at every factor length.")),
            Paragraph(Text("For n positive, the signed gap is +1 when (a(n), b(n)) is (0, 1), "
                + "and -1 when it is (1, 0). Equal bits give zero. Equation (11) is the "
                + "absolute-value identity proved in "),
                Ref("D5/S1/Words/Complexity/ThueMorseReducedAbelianEven.reducedAbelianComplexity_even_difference"),
                Text(". Its letters at the paper's indices n+1 and 3n+1 are the zero-indexed "
                    + "letters at n and 3n. The factor lengths are identical in both conventions.")))));

    private static DocumentBlock Node(string id, string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? claim = null) => Describe.Lean(
        DescribeId.Create(id),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
        provenance, Blocks(Paragraph(Text(prose))), role, claim);

    private static Formula StateFormula() => Disp(Seq(
        Word("AlternationParity"), Dot, Word("mk"), Sp, Colon, Sp,
        Naturals(), Sp, To, Sp, Naturals(), Sp, To, Sp, Naturals(), Sp, To, Sp,
        Naturals(), Sp, To, Sp, Word("AlternationParity")));

    private static Formula DigitFormula()
    {
        var n = F.Id("n");
        var a = F.Id("a");
        var b = F.Id("b");
        var c = F.Id("c");
        var d = F.Id("d");
        var twice = Mul(D(2), n);
        return Disp(new Formula.Aligned([
            Seq(F.Id("A"), Sp, Colon, Sp, Naturals(), Sp, To, Sp, Word("AlternationParity")),
            Equal(Call("A", D(0)), Tuple(D(0), D(0), D(0), D(1))),
            Seq(NatBound(n), Sp, NatBound(Seq(a, Comma, b, Comma, c, Comma, d)), Sp,
                Equal(Call("A", n), Tuple(a, b, c, d)), Sp, Rightarrow, Sp),
            Seq(Equal(Call("A", twice), Tuple(b, a, Sub(D(1), d), Sub(D(1), a))),
                Sp, Land, Sp),
            Equal(Call("A", Add(twice, D(1))), Tuple(Sub(D(1), d), Sub(D(1), a), d, c))]));
    }

    private static Formula RecurrenceFormula()
    {
        var n = F.Id("n");
        var zero = Equal(n, D(0));
        var four = Call("R", Mul(D(4), n));
        var fourPlusTwo = Call("R", Add(Mul(D(4), n), D(2)));
        var smaller = Add(Call("R", Add(n, D(1))), D(1));
        var a = Call("a", n);
        var b = Call("b", n);
        return Disp(new Formula.Aligned([
            NatBound(n),
            Seq(Equal(four, If(zero, D(1), Add(smaller, a))), Sp, Land, Sp),
            Seq(Equal(fourPlusTwo, If(zero, D(3), Add(smaller, b))), Sp, Land, Sp),
            Equal(Sub(AsInt(fourPlusTwo), AsInt(four)),
                If(zero, D(2), Sub(AsInt(b), AsInt(a))))]));
    }

    private static Formula Word(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
    private static Formula NatBound(Formula names) =>
        Seq(Forall, Sp, Parenthesized(Seq(names, Sp, Colon, Sp, Naturals())), Comma);
    private static Formula Call(string name, Formula argument) =>
        Seq(F.Id(name), Parenthesized(argument));
    private static Formula Tuple(Formula a, Formula b, Formula c, Formula d) =>
        Parenthesized(Seq(a, Comma, Sp, b, Comma, Sp, c, Comma, Sp, d));
    private static Formula Equal(Formula a, Formula b) => Seq(a, Sp, Eq, Sp, b);
    private static Formula Add(Formula a, Formula b) => Seq(a, Sp, Plus, Sp, b);
    private static Formula Sub(Formula a, Formula b) => Seq(a, Sp, Minus, Sp, b);
    private static Formula Mul(Formula a, Formula b) => Seq(a, Sp, Cdot, Sp, b);
    private static Formula If(Formula test, Formula yes, Formula no) =>
        Parenthesized(Seq(Word("if"), Sp, test, Sp, Word("then"), Sp, yes,
            Sp, Word("else"), Sp, no));
    private static Formula AsInt(Formula value) =>
        Parenthesized(Seq(value, Sp, Colon, Sp, Mathbb, Grp(F.Id("Z"))));
}
