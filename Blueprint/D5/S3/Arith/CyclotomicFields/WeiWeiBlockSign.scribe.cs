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
        var zeta4M = Seq(Zeta, Underscore, Grp(D(4), m));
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
                    Paragraph(Text("For positive natural M and n, Sₙ(M) is the sine-sign series from Definition 3.14. "
                        + "Its term at a positive odd integer j is the sign of sin(πj/(2M)) divided by j^(2n+1). "
                        + "The conductor d(M) is 4M for even M and M for odd M. "
                        + "Here ζ_d is exp(2πi/d), and zero imaginary part selects the maximal real subfield.")),
                    Paragraph(Text("For an odd residue a modulo 4M, write W(a) for the bilateral "
                        + "progression weight. Cotangent evaluation puts the normalized weight "
                        + "W(a)/π^(2n+1) in the cyclotomic field of conductor 4M. Half the signed sum of these "
                        + "normalized weights is Sₙ(M)/π^(2n+1). For an automorphism sending "),
                        Math(zeta4M), Text(" to "), Math(Seq(zeta4M, Caret, Grp(FormulaDsl.Id("u")))),
                        Text(", "
                        + "the fourth-root action gives the signed exponent v = χ₄(u)u ≡ 1 mod 4. "
                        + "On the weights it acts by multiplying odd residues by v modulo 4M. "
                        + "Strict rearrangement gives that the automorphism fixes the normalized sum exactly when "
                        + "this permutation preserves the lower half. The unit multipliers preserving this half "
                        + "have representatives 1 and 2M − 1.")),
                    Paragraph(Text("For even M, only 1 satisfies the modulo-four condition, and for "
                        + "M = 1 the two representatives coincide at 1 and the target field is ℚ. For odd M > 1, "
                        + "both representatives satisfy the condition and are distinct. They reduce to 1 and −1 modulo M. "
                        + "Fixing ζ_d + ζ_d⁻¹ means sending ζ_d to itself or its inverse. This yields exactly "
                        + "the same effective multipliers, using the congruence modulo four. The Galois "
                        + "correspondence gives equality with the trace field. Complex conjugation "
                        + "identifies that field with the real elements of the cyclotomic field at conductor d(M)."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wei-wei-2026-block-sign-field-generation"),
                    ResolutionKind.Proved)))));
    }
}
