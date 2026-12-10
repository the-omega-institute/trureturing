using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.ResolventCompression.CompleteResolventRemainder;

internal sealed class CompleteResolventRemainderDocument : IScribeDocumentDefinition
{
    private const string Declaration =
        "D5/S3/Quantum/Dynamics/ResolventCompression/CompleteResolventRemainder."
            + "compressed_resolvent_gram_remainder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coisometric compression of a coercive resolvent has a positive Gram remainder.",
        H("Complete Hilbert Space Resolvent Remainder"),
        Blocks(Describe.Lean(
            DescribeId.Create("complete-resolvent-gram-remainder"),
            DeclarationHandle.Create(Declaration),
            H("The compression defect is a positive Gram operator"),
            StatementSource.FromAuthor(TheoremFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The full and retained spaces are complete Hilbert spaces over the same real "
                        + "or complex field. A coisometry carries the full operator's lower bound "
                        + "to the retained operator. After adding the nonnegative shift, both "
                        + "operators have bounded inverses with norm at most the reciprocal gap.")),
                Paragraph(Text(
                    "Lift the retained resolvent by the adjoint of the coisometry. Applying the "
                        + "shifted full operator to this lift gives the adjoint plus a term in the "
                        + "discarded subspace. The two inverse equations then express the "
                        + "compression defect as the full resolvent sandwiched by this term and "
                        + "its adjoint. Positivity follows from the full resolvent, and the norms "
                        + "of the one full and two retained inverse factors give the cubic bound.")),
                Paragraph(Text(
                    "For a positive full-line operator, add a strictly positive multiple of the "
                        + "identity and use that multiple as the gap with shift parameter zero. "
                        + "The coisometric retained-window compression then gives the positive "
                        + "defect for the two resolvents at that parameter."))),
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

    private static Formula Typeclass(Formula proposition) =>
        Seq(OpenBracket, proposition, CloseBracket);

    private static Formula Typed(Formula value, Formula type) =>
        Seq(value, Colon, Sp, type);

    private static Formula Clm(Formula scalar, Formula source, Formula target) =>
        Call("ContinuousLinearMap", scalar, source, target);

    private static Formula Paren(Formula value) => Seq(Open, value, Close);

    private static Formula Compose(params Formula[] maps)
    {
        var items = new List<Formula>();
        for (var i = 0; i < maps.Length; i++)
        {
            if (i > 0) items.AddRange([Sp, Circ, Sp]);
            items.Add(maps[i]);
        }

        return Seq([.. items]);
    }

    private static Formula Adjoint(Formula value) =>
        Seq(value, Caret, Grp(Star));

    private static Formula Inverse(Formula value) =>
        Seq(Paren(value), Caret, Grp(Minus, D(1)));

    private static Formula Power(Formula value, Formula exponent) =>
        Seq(value, Caret, Grp(exponent));

    private static Formula Subscript(Formula value, Formula index) =>
        Seq(value, Underscore, Grp(index));

    private static Formula Norm(Formula value) => new Formula.Norm(value);

    private static Formula TheoremFormula()
    {
        Formula scalar = F.Id("K"), source = F.Id("H"), target = F.Id("E");
        Formula f = F.Id("F"), s = F.Id("S"), a = F.Id("a"), u = F.Id("u");
        Formula p = F.Id("P"), q = F.Id("Q"), c = F.Id("C"), j = F.Id("J"), d = F.Id("D");
        Formula r = F.Id("R"), rE = Subscript(r, target);
        Formula iH = Subscript(F.Id("I"), source), iE = Subscript(F.Id("I"), target);
        Formula real = Seq(Mathbb, Grp(F.Id("R")));
        Formula fAdjoint = Adjoint(f);
        Formula gapCube = Power(Paren(Seq(a, Sp, Plus, Sp, u)), D(3));

        return Disp(Seq(
            Begin, Grp(F.Id("gathered")),
            Forall, Sp, scalar, Comma, Sp, source, Comma, Sp, target,
            Colon, Sp, Operatorname, Grp(F.Id("Type")), Comma, RowBreak, Grp(),
            Typeclass(Call("RCLike", scalar)), Comma, Sp,
            Typeclass(Call("NormedAddCommGroup", source)), Comma, Sp,
            Typeclass(Call("InnerProductSpace", scalar, source)), Comma, Sp,
            Typeclass(Call("CompleteSpace", source)), Comma, RowBreak, Grp(),
            Typeclass(Call("NormedAddCommGroup", target)), Comma, Sp,
            Typeclass(Call("InnerProductSpace", scalar, target)), Comma, Sp,
            Typeclass(Call("CompleteSpace", target)), Comma, RowBreak, Grp(),
            Typed(f, Clm(scalar, source, target)), Comma, Sp,
            Typed(s, Clm(scalar, source, source)), Comma, Sp,
            Typed(a, real), Comma, Sp, Typed(u, real), Comma, RowBreak, Grp(),
            Paren(Seq(Compose(f, fAdjoint), Sp, Eq, Sp, iE)), Sp, Rightarrow, Sp,
            Paren(Call("IsSelfAdjoint", s)), Sp, Rightarrow, Sp,
            Paren(Seq(D(0), Sp, Lt, Sp, a)), Sp, Rightarrow, RowBreak, Grp(),
            Paren(Seq(a, Sp, Cdot, Sp, iH, Sp, Leq, Sp, s)), Sp, Rightarrow, Sp,
            Paren(Seq(D(0), Sp, Leq, Sp, u)), Sp, Rightarrow, RowBreak, Grp(),
            p, Sp, Colon, Eq, Sp, Compose(fAdjoint, f), Comma, Quad, Sp,
            q, Sp, Colon, Eq, Sp, Seq(iH, Sp, Minus, Sp, p), Comma, RowBreak, Grp(),
            r, Sp, Colon, Eq, Sp, Inverse(Seq(s, Sp, Plus, Sp, u, Sp, Cdot, Sp, iH)),
            Comma, Quad, Sp,
            rE, Sp, Colon, Eq, Sp,
            Inverse(Seq(Compose(f, s, fAdjoint), Sp, Plus, Sp, u, Sp, Cdot, Sp, iE)),
            Comma, RowBreak, Grp(),
            c, Sp, Colon, Eq, Sp, Compose(q, s, fAdjoint), Comma, Quad, Sp,
            j, Sp, Colon, Eq, Sp, Compose(c, rE), Comma, Quad, Sp,
            d, Sp, Colon, Eq, Sp, Seq(Compose(f, r, fAdjoint), Sp, Minus, Sp, rE),
            Comma, RowBreak, Grp(),
            Paren(Seq(d, Sp, Eq, Sp, Compose(Adjoint(j), r, j))), Sp, Land, Sp,
            Paren(Seq(D(0), Sp, Leq, Sp, d)), Sp, Land, Sp,
            Paren(Seq(Norm(d), Sp, Leq, Sp, new Formula.Fraction(Power(Norm(c), D(2)), gapCube))),
            Dot, End, Grp(F.Id("gathered"))));
    }
}
