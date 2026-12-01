using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms;

internal sealed class WeightedArchiveClockDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/WeightedArchiveClock.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite certificate determines whether a visible archive estimates every compatible weighted clock within a given radius.",
        H("Weighted Archive Clocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("visible-archive-decoder"),
                DeclarationHandle.Create(Module + "HasVisibleArchiveDecoder"),
                H("Uniform error from a visible archive"),
                StatementSource.FromAuthor(DecoderFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "One integer-valued decoder receives the visible archive. On every legal word "
                    + "from an allowed start, its estimate and the clock differ by at most the radius."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("visible-radius-certificate"),
                DeclarationHandle.Create(Module + "VisibleRadiusCertificate"),
                H("Closed returns and short differences"),
                StatementSource.FromAuthor(CertificateFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "From two allowed initial states, follow any synchronized prefix. A synchronized "
                    + "return to the resulting ordered pair must have equal clocks. Every synchronized "
                    + "word through the given length bound must have a clock difference within the spread in both directions."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("visible-weighted-archive-radius-iff"),
                DeclarationHandle.Create(Module + "visible_weighted_archive_radius_iff"),
                H("Finite criterion for uniform weighted clock estimation"),
                StatementSource.FromAuthor(TheoremFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the state list cover the state type and let its length be n. A uniform "
                        + "integer radius r exists exactly when every reachable closed synchronized return "
                        + "has equal clocks and all synchronized words of length at most n times its "
                        + "predecessor have absolute clock difference at most 2r.")),
                    Paragraph(Text(
                        "A shortest synchronized word realizing a given clock difference visits distinct "
                        + "ordered pairs before its two runs meet. Repeated ordered pairs factor a synchronized archive "
                        + "into a prefix and a closed return. A nonzero return can be repeated. Once both "
                        + "runs reach the same state, their remaining costs agree. The finite criterion "
                        + "reduces the remaining gap bounds to short archives."))),
                DescribeRole.Theorem))));

    private static Formula Id(string name) => F.Id(name);
    private static Formula X => Id("X");
    private static Formula A => Id("A");
    private static Formula Y => Id("Y");
    private static Formula S => Id("S");
    private static Formula Starts => Id("s");
    private static Formula States => Id("t");
    private static Formula Radius => Id("r");
    private static Formula Naturals => Seq(Mathbb, Grp(Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(Id("Z")));
    private static Formula Words => Call("List", A);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [.. arguments]);

    private static Formula Relation(Formula left, Formula token, Formula right) =>
        Seq(left, Sp, token, Sp, right);

    private static Formula Group(Formula formula) => Seq(Open, formula, Close);
    private static Formula PlusOf(Formula left, Formula right) => Relation(left, Plus, right);
    private static Formula Within(Formula left, Formula right) => Relation(left, Leq, right);

    private static Formula And(Formula left, Formula right) =>
        Relation(Group(left), Land, Group(right));

    private static Formula Implies(Formula left, Formula right) =>
        Relation(Group(left), Rightarrow, Group(right));

    private static Formula Equivalent(Formula left, Formula right) =>
        Relation(Group(left), Iff, Group(right));

    private static Formula Bound(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, body);

    private static Formula Member(Formula value, Formula list) =>
        Relation(value, InMacro, list);

    private static Formula FromStarts(Formula x, Formula body) =>
        Bound(x, X, Implies(Member(x, Starts), body));

    private static Formula Common(Formula body) =>
        Seq(Forall, Sp, X, Comma, Sp, A, Comma, Sp, Y, Sp, Colon, Sp, Id("Type"), Comma, Sp,
            Bound(S, Call("System", X, A, Y), Bound(Starts, Call("List", X), body)));

    private static Formula Clock(Formula state, Formula word) =>
        Call("clock", S, state, word);

    private static Formula After(Formula state, Formula word) =>
        Call("stateAfter", S, state, word);

    private static Formula Sync(Formula left, Formula right, Formula word) =>
        Call("SynchronizedPath", S, left, right, word);

    private static Formula DecoderFormula()
    {
        var x = Id("x");
        var w = Id("w");
        var decoder = Id("f");
        var decoderType = Relation(Call("List", Call("Prod", A, Y)), To, Integers);
        var read = new Formula.Apply(decoder, [Call("visibleArchive", S, x, w)]);
        var estimate = And(Within(Clock(x, w), PlusOf(read, Radius)),
            Within(read, PlusOf(Clock(x, w), Radius)));
        var law = FromStarts(x, Bound(w, Words, Implies(Call("Legal", S, x, w), estimate)));
        var exists = Seq(Exists, Sp, decoder, Sp, Colon, Sp, decoderType, Comma, Sp, law);
        return Disp(Common(Bound(Radius, Naturals,
            Equivalent(Call("HasVisibleArchiveDecoder", S, Starts, Radius), exists))));
    }

    private static Formula CertificateFormula()
    {
        var x = Id("x");
        var y = Id("y");
        var p = Id("p");
        var u = Id("u");
        var w = Id("w");
        var budget = Id("k");
        var spread = Id("d");
        var a = After(x, p);
        var b = After(y, p);
        var returns = And(Sync(a, b, u),
            And(Relation(After(a, u), Eq, a), Relation(After(b, u), Eq, b)));
        var closed = Bound(p, Words, Implies(Sync(x, y, p),
            Bound(u, Words, Implies(returns, Relation(Clock(a, u), Eq, Clock(b, u))))));
        var shortWord = And(Within(Call("length", w), budget), Sync(x, y, w));
        var shortGap = And(Within(Relation(Clock(x, w), Minus, Clock(y, w)), spread),
            Within(Relation(Clock(y, w), Minus, Clock(x, w)), spread));
        var law = FromStarts(x, FromStarts(y, And(closed, Bound(w, Words, Implies(shortWord, shortGap)))));
        return Disp(Common(Bound(budget, Naturals, Bound(spread, Naturals,
            Equivalent(Call("VisibleRadiusCertificate", S, Starts, budget, spread), law)))));
    }

    private static Formula TheoremFormula()
    {
        var x = Id("x");
        var length = Call("length", States);
        var budget = Relation(length, Times, Call("pred", length));
        var certificate = Call("VisibleRadiusCertificate", S, Starts, budget, PlusOf(Radius, Radius));
        var result = Equivalent(Call("HasVisibleArchiveDecoder", S, Starts, Radius), certificate);
        return Disp(Common(Bound(States, Call("List", X), Bound(Radius, Naturals,
            Implies(Bound(x, X, Member(x, States)), result)))));
    }
}
