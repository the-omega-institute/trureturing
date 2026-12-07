using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence;

internal sealed class HardinA233261MinimumOrderDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA233261MinimumOrder";
    private const string Source = "D5/L/Automata/hardin2013a233261";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least eventual recurrence order of the literal A233261 count.",
        H("Minimum recurrence order for A233261"),
        Blocks(Describe.Lean(DescribeId.Create("a233261-least-eventual-order"),
            DeclarationHandle.Create(Owner + ".a233261_least_eventual_order"),
            H("The least eventual order over the complex numbers"),
            StatementSource.FromAuthor(Disp(LeastOrder())),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Source)),
            Blocks(
                Paragraph(Text("Here a is the literal array count in HardinA233261Literal.a. "
                    + "OEIS A233261 revision 8 supplies the array definition and the ten-lag formula. "
                    + "HardinA233261Literal.result proves the formula from width 17 onward, "
                    + "which gives an order-ten recurrence with onset 7 in the displayed indexing.")),
                Paragraph(Text("The alternating colour permutation identifies the proper-label count "
                    + "with U6. The 122-state successor quotient gives the residues of the literal "
                    + "counts at widths 7 through 25 through HardinA233261Literal.counting_bridge. "
                    + "A right inverse modulo 101 certifies that the initial ten-by-ten Hankel "
                    + "determinant is nonzero over the integers and hence over the complex numbers.")),
                Paragraph(Text("Replacing the first Hankel column by the recurrence combination "
                    + "and cycling it to the end multiplies the determinant by "
                    + "−4759259971017064316928. Every Hankel block starting at width at least 7 "
                    + "therefore has independent columns. At any competing onset N, use the block "
                    + "starting at max(7,N). An order r below ten expresses its column r as a linear "
                    + "combination of the earlier columns. The empty combination covers order zero."))),
            DescribeRole.Theorem))));

    private static Formula LeastOrder()
    {
        var r = F.Id("r");
        var c = F.Id("c");
        var n = F.Id("n");
        var onset = F.Id("N");
        var j = F.Id("j");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var fin = Call("Fin", r);
        var lhs = ComplexCount(Seq(n, Plus, r), complex);
        var rhs = Seq(Sum, Underscore, Grp(j, Sp, InMacro, Sp, fin), Sp,
            Call("c", j), Cdot, Sp, ComplexCount(Seq(n, Plus, Call("val", j)), complex));
        var recurrence = Seq(Exists, Sp, c, Colon, Sp, fin, Sp, Rightarrow, Sp, complex, Comma, Sp,
            Exists, Sp, onset, Colon, Sp, naturals, Comma, Sp,
            Forall, Sp, n, Colon, Sp, naturals, Comma, Sp,
            onset, Sp, Leq, Sp, n, Sp, Longrightarrow, Sp, lhs, Eq, rhs);
        var orders = Seq(Left, OpenBrace, r, Colon, Sp, naturals, Sp, Mid, Sp, recurrence,
            Right, CloseBrace);
        return Call("IsLeast", orders, D(1, 0));
    }

    private static Formula ComplexCount(Formula index, Formula complex) =>
        Seq(Open, Call("a", index), Colon, Sp, complex, Close);
}
