using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.ResolventCompression;

internal sealed class LocalizedResolventTraceNormDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A right-projected trace-class commutator controls the localized resolvent defect.",
        H("Trace norm of the right-localized resolvent defect"),
        Blocks(Describe.Lean(
            DescribeId.Create("localized-resolvent-trace-norm"),
            DeclarationHandle.Create("D5/S3/Quantum/Dynamics/ResolventCompression/"
                + "LocalizedResolventTraceNorm.localized_resolvent_trace_norm"),
            H("Mixed resolvent factorization and cubic trace-norm bound"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The space is any complete complex Hilbert space, including the zero space. "
                    + "The positivity of K and of its compression PKP makes both shifted operators "
                    + "invertible, with inverse norms at most the reciprocal of the positive shift t. "
                    + "The trace-class premise concerns only the right-projected commutator J. "
                    + "The crossing PK(I − P) is measured in operator norm.")),
                Paragraph(Text(
                    "Multiplying out the two resolvent sandwiches of J gives WS − SW and WS − PRW. "
                    + "Subtracting these gives DW. The resolvent equations give SP − PR = SPK(I − P)R. "
                    + "The two-sided trace-ideal inequality then gives membership and the bound, "
                    + "with two factors of S and one factor of R.")),
                Paragraph(Text(
                    "This is the abstract operator estimate behind the localized-product part of "
                    + "the divided Cauchy-window argument. With W equal to multiplication by the "
                    + "window-supported function, S restricts to the retained inverse and SP extends "
                    + "that inverse by zero. The factorization supplies the mixed identity in "
                    + "equation (23) and the trace-norm estimate supplies the cubic decay in "
                    + "equation (25) when the model supplies a uniform trace-norm bound for J. "
                    + "The commutator identity in equation (22), the small-shift estimates, and the "
                    + "trace-norm integration are separate steps. [Books #9873, equations (23) and (25)]"
                    + "(https://github.com/the-omega-institute/trureturing-books/issues/9873#issuecomment-7612673925)."))),
            DescribeRole.Theorem))));

    private static Formula Paren(Formula x) => Seq(Open, x, Close);
    private static Formula Call(string name, Formula x) =>
        Seq(Operatorname, Grp(F.Id(name)), Open, x, Close);
    private static Formula Inverse(Formula x) => new Formula.Power(x, Seq(Minus, D(1)));
    private static Formula Set(Formula name, Formula value) => Seq(name, Sp, Colon, Eq, Sp, value);
    private static Formula TraceNorm(Formula x) => Seq(new Formula.Norm(x), Underscore, Grp(D(1)));

    private static Formula Statement()
    {
        Formula h = F.Id("H"), k = F.Id("K"), p = F.Id("P"), w = F.Id("W"), t = F.Id("t");
        Formula r = F.Id("R"), s = F.Id("S"), j = F.Id("J"), d = F.Id("D"), id = F.Id("I");
        Formula ops = Call("BoundedComplexOperator", h);
        Formula dw = Seq(d, w);
        Formula crossing = Seq(p, k, Paren(Seq(id, Sp, Minus, Sp, p)));
        Formula bound = Seq(TraceNorm(dw), Sp, Leq, Sp, new Formula.Norm(crossing), Sp,
            Inverse(new Formula.Power(t, D(3))), Sp, TraceNorm(j));
        Formula membershipAndBound = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("hDW"),
            Call("IsTraceClass", dw), bound);
        return Disp(Seq(
            Begin, Grp(F.Id("gathered")),
            Forall, Sp, h, Colon, Sp, Operatorname, Grp(F.Id("CompleteComplexHilbertSpace")), Comma, Sp,
            k, Comma, Sp, p, Comma, Sp, w, Colon, Sp, ops, Comma, Sp,
            t, Colon, Sp, Mathbb, Grp(F.Id("R")), Comma, RowBreak, Grp(),
            Call("IsPositive", k), Sp, Rightarrow, Sp, Call("IsSelfAdjoint", p), Sp, Rightarrow, Sp,
            Paren(Seq(p, p, Sp, Eq, Sp, p)), Sp, Rightarrow, Sp,
            Paren(Seq(w, Sp, Eq, Sp, p, w, p)), Sp, Rightarrow, Sp,
            Paren(Seq(D(0), Sp, Lt, Sp, t)), Sp, Rightarrow, RowBreak, Grp(),
            Set(j, Seq(Paren(Seq(k, w, Sp, Minus, Sp, w, k)), p)), Comma, Quad, Sp,
            Forall, Sp, F.Id("hJ"), Colon, Sp, Call("IsTraceClass", j), Comma, RowBreak, Grp(),
            Set(r, Inverse(Paren(Seq(k, Sp, Plus, Sp, t, id)))), Comma, Quad, Sp,
            Set(s, Inverse(Paren(Seq(p, k, p, Sp, Plus, Sp, t, id)))), Comma, Quad, Sp,
            Set(d, Seq(p, Paren(Seq(r, Sp, Minus, Sp, s)), p)), Comma, RowBreak, Grp(),
            Paren(Seq(dw, Sp, Eq, Sp, Paren(Seq(s, p, Sp, Minus, Sp, p, r)), j, s)), Sp, Land, Sp,
            Paren(membershipAndBound), Dot, End, Grp(F.Id("gathered"))));
    }
}
