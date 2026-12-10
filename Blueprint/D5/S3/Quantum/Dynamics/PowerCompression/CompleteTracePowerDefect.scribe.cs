using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PowerCompression;

internal sealed class CompleteTracePowerDefectDocument : IScribeDocumentDefinition
{
    private const string Declaration =
        "D5/S3/Quantum/Dynamics/PowerCompression/CompleteTracePowerDefect."
            + "compressed_power_defect_traceNorm_le";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The squared Hilbert-Schmidt crossing bounds the trace norm of the power defect.",
        H("Trace Norm of the Compressed Power Defect"),
        Blocks(Describe.Lean(
            DescribeId.Create("complete-trace-power-defect"),
            DeclarationHandle.Create(Declaration),
            H("A binomial bound for compressed powers"),
            StatementSource.FromAuthor(TheoremFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let B = PSP be the compressed contraction and C = (1 - P)SP be the crossing "
                        + "from the range of P to its orthogonal complement. The final factor P in "
                        + "the compressed power makes the defect vanish at order zero. For positive "
                        + "orders, BP = B implies that this final factor can be dropped.")),
                Paragraph(Text(
                    "Let T at order n be the adjoint of C followed on its right by the nth power "
                        + "of S and the projection P. Its next term is T multiplied on the right "
                        + "by B plus the product of the adjoint of C, the nth power of S, and C. "
                        + "The last product has trace norm at most the squared Hilbert-Schmidt "
                        + "norm of C by the trace-ideal product inequality and contractivity. "
                        + "Since T starts at zero, its trace norm grows at most linearly.")),
                Paragraph(Text(
                    "The next power defect is the current defect multiplied on the left by B "
                        + "plus T at the current order. The trace-ideal inequality bounds the "
                        + "first term by the current defect's trace norm. Summing the linear "
                        + "bounds for T gives the binomial coefficient."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments)
    {
        var items = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (var i = 0; i < arguments.Length; i++)
        {
            if (i > 0) items.AddRange([Comma, Sp]);
            items.Add(arguments[i]);
        }

        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula Typed(Formula value, Formula type) => Seq(value, Colon, Sp, type);
    private static Formula Class(Formula proposition) => Seq(OpenBracket, proposition, CloseBracket);
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula Power(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula TheoremFormula()
    {
        Formula h = F.Id("H"), p = F.Id("P"), s = F.Id("S"), n = F.Id("n");
        Formula w = F.Id("w"), b = F.Id("b"), i = F.Id("i");
        Formula c = F.Id("C"), d = F.Id("D"), t = F.Id("t");
        Formula complex = Seq(Mathbb, Grp(F.Id("C")));
        Formula natural = Seq(Mathbb, Grp(F.Id("N")));
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula type = Seq(Operatorname, Grp(F.Id("Type")));
        Formula map = Call("ContinuousLinearMap", complex, h, h);
        Formula crossing = Seq(Paren(Seq(D(1), Sp, Minus, Sp, p)), s, p);
        Formula compressed = Paren(Seq(p, s, p));
        Formula defect = Seq(p, Power(s, n), p, Sp, Minus, Sp, Power(compressed, n), p);
        Formula column = Seq(c, Paren(Seq(b, Paren(i))));
        Formula basisSum = Seq(F.Sum, Apos, Underscore, Grp(Typed(i, w)), Sp,
            Power(new Formula.Norm(column), D(2)));

        return Disp(Seq(
            Begin, Grp(F.Id("gathered")),
            Forall, Sp, Typed(h, type), Comma, Sp,
            Class(Call("NormedAddCommGroup", h)), Comma, Sp,
            Class(Call("InnerProductSpace", complex, h)), Comma, Sp,
            Class(Call("CompleteSpace", h)), Comma, RowBreak, Grp(),
            Typed(p, map), Comma, Sp, Typed(s, map), Comma, Sp,
            Typed(w, Call("Set", h)), Comma, Sp, Typed(b, Call("HilbertBasis", w, complex, h)),
            Comma, RowBreak, Grp(),
            Call("IsStarProjection", p), Sp, Rightarrow, Sp,
            Call("IsSelfAdjoint", s), Sp, Rightarrow, Sp,
            new Formula.Norm(s), Sp, Leq, Sp, D(1), Sp, Rightarrow, RowBreak, Grp(),
            c, Sp, Colon, Eq, Sp, crossing, Comma, Quad, Sp,
            Call("IsHilbertSchmidt", c), Sp, Rightarrow, Sp,
            Forall, Sp, Typed(n, natural), Comma, RowBreak, Grp(),
            d, Sp, Colon, Eq, Sp, defect, Comma, Quad, Sp,
            Exists, Sp, Typed(t, Call("IsTraceClass", d)), Comma, RowBreak, Grp(),
            Call("traceNorm", d, t), Sp, Leq, Sp,
            Paren(Typed(Call("choose", n, D(2)), real)), Sp, Cdot, Sp, basisSum, Dot,
            End, Grp(F.Id("gathered"))));
    }
}
