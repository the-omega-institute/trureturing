using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class NathansonMeasurableSumsetRacesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/NathansonMeasurableSumsetRaces.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/nathanson2026sumsetraces");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula RealSet = Call("Set", Reals);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compact real sets realize arbitrary differences of Lebesgue measures of iterated sumsets.",
        H("Nathanson's Problem 2 on the real line"),
        Blocks(
            Describe.Lean(DescribeId.Create("sumset-races-interval-union"),
                DeclarationHandle.Create(Prefix + "IntervalUnion"), H("Unions of closed intervals"),
                StatementSource.FromAuthor(Disp(IntervalUnionFormula())), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An interval with reversed endpoints is empty. A union indexed by Fin m therefore expresses an upper bound of m closed intervals."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("nathanson-problem-two-real"),
                DeclarationHandle.Create(Prefix + "nathanson_problem_two_real"),
                H("Prescribed real measure differences and identical higher sumsets"),
                StatementSource.FromAuthor(Disp(TheoremFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Problem 2 on printed page 3 of arXiv:2601.11490v1 asks for the real-line prescription for n, H ≥ 2. "
                        + "The source's Theorem 5 covers arrays that are a common positive real scale times integers. Here the independently adjustable gap lengths give arbitrary real entries on the actual sumsets. The group-valued Haar-measure alternative is treated in the written dossier. The source's row and order are i.val + 1 and k.val + 1. In the formula the angle brackets form indices in Fin n from the indicated values. "
                        + "The product with an order denotes pointwise Minkowski addition with repetitions. The zero-fold sumset is the singleton {0}. "
                        + "Volume is Lebesgue measure and its real-valued form is used for differences. Each sumset is measurable and has finite volume.")),
                    Paragraph(Text(
                        "Take δ = 1/(16H²). The negative cumulative row sums give offsets whose adjacent differences are the requested data. "
                        + "Use successive differences of the offsets to perturb one gap length per order, with a common positive dilation large enough to keep each normalized gap between (r − 1)δ and rδ. "
                        + "Adding [0,(h − 1)δ] leaves exactly the gaps with r ≥ h. Their length changes telescope to the offset at order h divided by the dilation.")),
                    Paragraph(Text(
                        "Place the gapped set Y in [7/6,5/3], and adjoin [0,5/6] and [2,17/6] to form Z. "
                        + "In the sumset of [0,δ] ∪ (4 + Z), group terms by the number chosen from 4 + Z. "
                        + "The zero-copy block and the union of blocks with at least two copies are fixed. "
                        + "At each measured order the one-copy block is disjoint from both fixed parts. Its dependence on the data comes from Y + [0,(h − 1)δ]. "
                        + "The final dilation restores the requested differences. The H gaps leave at most H + 1 intervals in Y, and the other three intervals give the bound H + 4.")),
                    Paragraph(Text(
                        "At order H + 1 and above every gap closes in the one-copy block. "
                        + "All blocks then agree as sets across the family, and their union agrees even at orders where blocks overlap."))),
                DescribeRole.Theorem)),
        []));

    private static Formula Call(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula Apply(Formula head, params Formula[] args) => new Formula.Apply(head, [.. args]);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Par(Seq(name, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula All(Formula name, Formula type, Formula body) => Bind(Forall, name, type, body);
    private static Formula Some(Formula name, Formula type, Formula body) => Bind(Exists, name, type, body);
    private static Formula Arrow(Formula left, Formula right) => new Formula.TypeArrow(left, right);
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Sub(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula EqTo(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Conjoin(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.And, Par(right));
    private static Formula ImpliesTo(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.Implies, right);
    private static Formula Fin(Formula size) => Call("Fin", size);

    private static Formula IntervalUnionFormula()
    {
        var m = F.Id("m");
        var s = F.Id("S");
        var a = F.Id("a");
        var b = F.Id("b");
        var j = F.Id("j");
        var endpoints = Arrow(Fin(m), Reals);
        var interval = Call("Icc", Apply(a, j), Apply(b, j));
        var family = Par(Seq(LambdaLower, Sp, j, Sp, Mapsto, Sp, interval));
        var decomposition = Some(a, endpoints, Some(b, endpoints, EqTo(s, Call("iUnion", family))));
        return All(m, Naturals, All(s, RealSet,
            new Formula.Logic(Call("IntervalUnion", m, s), FormulaLogicOperator.Iff, Par(decomposition))));
    }

    private static Formula AtIndex(Formula value) => Seq(Langle, Sp, value, Sp, Rangle);
    private static Formula Minkowski(Formula order, Formula set) => Seq(Par(order), Sp, Cdot, Sp, set);
    private static Formula RealVolume(Formula set) => Seq(Mu, Sp, Par(set));

    private static Formula TheoremFormula()
    {
        var n = F.Id("n");
        var bound = F.Id("H");
        var data = F.Id("theta");
        var a = F.Id("A");
        var i = F.Id("i");
        var j = F.Id("j");
        var k = F.Id("k");
        var h = F.Id("h");
        var rows = Fin(Sub(n, D(1)));
        var orders = Fin(bound);
        var witnesses = Fin(n);
        var ai = Apply(a, i);
        var aj = Apply(a, j);
        var hi = Minkowski(h, ai);
        var hj = Minkowski(h, aj);
        var sample = Add(Call("val", k), D(1));
        var row = Call("val", i);
        var next = Add(row, D(1));
        var first = Minkowski(sample, Apply(a, AtIndex(row)));
        var second = Minkowski(sample, Apply(a, AtIndex(next)));
        var compact = All(i, witnesses,
            Conjoin(Call("IsCompact", ai), Call("IntervalUnion", Add(bound, D(4)), ai)));
        var measurable = All(i, witnesses, All(h, Naturals,
            Conjoin(Call("MeasurableSet", Par(hi)), NotEqual(Call("volume", Par(hi)), Infty))));
        var differences = All(i, rows, All(k, orders,
            EqTo(Sub(RealVolume(first), RealVolume(second)), Apply(data, i, k))));
        var tail = All(i, witnesses, All(j, witnesses, All(h, Naturals,
            ImpliesTo(AtMost(Add(bound, D(1)), h), EqTo(hi, hj)))));
        var conclusion = Some(a, Arrow(witnesses, RealSet),
            Conjoin(compact, Conjoin(measurable, Conjoin(differences, tail))));
        return All(n, Naturals, All(bound, Naturals,
            ImpliesTo(AtMost(D(2), n), ImpliesTo(AtMost(D(2), bound),
                All(data, Arrow(rows, Arrow(orders, Reals)), conclusion)))));
    }
}
