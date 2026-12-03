using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.Algorithms;

internal sealed class WeightedArchiveClockPrefixDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/ObserverMemory/Algorithms/WeightedArchiveClockPrefix.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bound on the spread of compatible clocks characterizes estimation through a given length.",
        H("Weighted Clock Estimation Through a Fixed Length"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("visible-archive-decoder-through"),
                DeclarationHandle.Create(Module + "HasVisibleArchiveDecoderThrough"),
                H("A decoder through a given length"),
                StatementSource.FromAuthor(DecoderFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A decoder gives one integer estimate for each visible archive. Its error is at most "
                    + "the radius on every legal execution from an allowed start through the given length."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("visible-archive-prefix-spread"),
                DeclarationHandle.Create(Module + "has_visible_archive_decoder_through_iff"),
                H("A spread bound characterizes a decoder"),
                StatementSource.FromAuthor(SpreadFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take two legal executions from allowed starts, each within the length bound. "
                        + "If their archives agree, their signed clock difference is at most twice "
                        + "the radius. Both orders of the two executions occur in the quantifier.")),
                    Paragraph(Text(
                        "For an archive that occurs, one compatible clock minus twice the radius "
                        + "bounds all compatible clocks from below. The least compatible integer "
                        + "clock therefore exists. Adding the radius gives an estimate within the "
                        + "radius of every compatible clock."))),
                DescribeRole.Theorem))));

    private static Formula X => F.Id("X");
    private static Formula A => F.Id("A");
    private static Formula Y => F.Id("Y");
    private static Formula System => F.Id("S");
    private static Formula Starts => F.Id("s");
    private static Formula Horizon => F.Id("h");
    private static Formula Radius => F.Id("r");
    private static Formula Word => F.Id("w");
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Rel(Formula left, Formula token, Formula right) =>
        Seq(left, Sp, token, Sp, right);

    private static Formula Group(Formula formula) => Seq(Open, formula, Close);

    private static Formula Implies(Formula hypothesis, Formula conclusion) =>
        Rel(Group(hypothesis), Rightarrow, Group(conclusion));

    private static Formula And(Formula left, Formula right) =>
        Rel(Group(left), Land, Group(right));

    private static Formula Bound(Formula quantifier, Formula variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, body);

    private static Formula FromStart(Formula x, Formula body) =>
        Bound(Forall, x, X, Implies(Rel(x, InMacro, Starts), body));

    private static Formula OverWords(Formula word, Formula body) =>
        Bound(Forall, word, Call("List", A), body);

    private static Formula Common(Formula body) =>
        Seq(Forall, Sp, X, Comma, Sp, A, Comma, Sp, Y, Sp, Colon, Sp, F.Id("Type"), Comma, Sp,
            Bound(Forall, System, Call("System", X, A, Y),
                Bound(Forall, Starts, Call("List", X),
                    Bound(Forall, Horizon, Naturals, Bound(Forall, Radius, Naturals, body)))));

    private static Formula Decoder => Call("HasVisibleArchiveDecoderThrough", System, Starts, Horizon, Radius);
    private static Formula Short(Formula word) => Rel(Call("length", word), Leq, Horizon);
    private static Formula Legal(Formula x, Formula word) => Call("Legal", System, x, word);
    private static Formula Clock(Formula x, Formula word) => Call("clock", System, x, word);
    private static Formula Archive(Formula x, Formula word) => Call("visibleArchive", System, x, word);

    private static Formula DecoderFormula()
    {
        var x = F.Id("x");
        var f = F.Id("f");
        var clock = Clock(x, Word);
        var estimate = new Formula.Apply(f, [Archive(x, Word)]);
        var fit = And(Rel(clock, Leq, Rel(estimate, Plus, Radius)),
            Rel(estimate, Leq, Rel(clock, Plus, Radius)));
        var decoderType = Rel(Call("List", Call("Prod", A, Y)), To, Integers);
        var definition = Bound(Exists, f, decoderType,
            FromStart(x, OverWords(Word, Implies(Legal(x, Word), Implies(Short(Word), fit)))));
        return Disp(Common(Rel(Decoder, Iff, Group(definition))));
    }

    private static Formula SpreadFormula()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var left = F.Id("u");
        var right = F.Id("v");
        var same = Rel(Archive(x, left), Eq, Archive(y, right));
        var gap = Rel(Rel(Clock(x, left), Minus, Clock(y, right)), Leq, Rel(Radius, Plus, Radius));
        var bound = OverWords(left, OverWords(right,
            Implies(Short(left), Implies(Short(right),
                Implies(Legal(x, left), Implies(Legal(y, right), Implies(same, gap)))))));
        return Disp(Common(Rel(Decoder, Iff, Group(FromStart(x, FromStart(y, bound))))));
    }
}
