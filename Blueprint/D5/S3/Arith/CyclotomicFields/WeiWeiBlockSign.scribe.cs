using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using FormulaDsl = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class WeiWeiBlockSignDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CyclotomicFields/WeiWeiBlockSign";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/weiwei2026oddzeta");

    private static Formula Parenthesized(params Formula[] parts) => Seq(Open, Seq(parts), Close);

    public DocumentDefinition Create()
    {
        var m = FormulaDsl.Id("M");
        var n = FormulaDsl.Id("n");
        var x = FormulaDsl.Id("x");
        var q = Seq(Mathbb, Grp(FormulaDsl.Id("Q")));
        var c = Seq(Mathbb, Grp(FormulaDsl.Id("C")));
        var positive = Seq(Mathbb, Grp(FormulaDsl.Id("N")), Underscore, Grp(Gt, D(0)));
        var order = Seq(D(2), n, Plus, D(1));
        var series = Seq(FormulaDsl.Id("S"), Underscore, Grp(n), Parenthesized(m));
        var d = Seq(FormulaDsl.Id("d"), Parenthesized(m));
        var zeta = Seq(Zeta, Underscore, Grp(d));
        var formula = Seq(Forall, Sp, m, Comma, Sp, n, Sp, InMacro, Sp, positive, Comma,
            Sp, Forall, Sp, x, Sp, InMacro, Sp, c, Comma, Sp,
            x, Sp, InMacro, Sp, q, Parenthesized(Frac, Grp(series), Grp(Pi, Caret, Grp(order))),
            Sp, Iff, Sp, Parenthesized(x, Sp, InMacro, Sp, q, Parenthesized(zeta),
                Sp, Land, Sp, Seq(Operatorname, Grp(FormulaDsl.Id("Im")), Parenthesized(x)), Sp, Eq, Sp, D(0)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "The normalized block-sign series generates the maximal real cyclotomic field.",
            H("Wei–Wei's block-sign field generation"),
            Blocks(Describe.Lean(
                DescribeId.Create("wei-wei-block-sign-generation"),
                DeclarationHandle.Create(Gid + ".result"),
                H("The maximal real field"),
                StatementSource.FromAuthor(Disp(formula)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the sine-sign series from Definition 3.14 over the positive odd integers. "
                        + "The conductor d(M) is 4M for even M and M for odd M. "
                        + "Here ζ_d is exp(2πi/d), and the condition on the imaginary part "
                        + "selects precisely the maximal real subfield.")),
                    Paragraph(Text("Cotangent evaluation makes the residue weights algebraic. Under a "
                        + "cyclotomic automorphism the action on the fourth root changes the exponent u "
                        + "to χ₄(u)u. The strictly ordered weights force any automorphism fixing the sum "
                        + "to preserve the lower half of the odd residues. The two possible effective "
                        + "multipliers are exactly those fixing the cyclotomic trace. The Galois "
                        + "correspondence gives equality with the trace field, and complex conjugation "
                        + "identifies its elements with the real elements of the cyclotomic field."))),
                DescribeRole.Theorem))));
    }
}
