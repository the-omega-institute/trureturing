using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.CellularAutomata;

internal sealed class MunozNunoEdgeRecurrenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/CellularAutomata/MunozNunoEdgeRecurrence";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Automata/munoznuno2026exactstructure");
    private static readonly Formula N = F.Id("n"), R = F.Id("r"), L = Add(N, D(1));
    private static readonly Formula X = F.Id("x"), Y = F.Id("y"), I = F.Id("i");
    private static readonly Formula C = F.Id("C"), B = F.Id("b"), S = F.Id("s");
    private static readonly Formula A = F.Id("a"), Old = F.Id("d"), RightBit = F.Id("c");
    private static readonly Formula Site = Op("Fin", L), Config = Op("Config", N);
    private static readonly Formula Bits = Op("Bool"), Rotations = Op("Fin", D(4));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Recurrence classes for the synchronous Muñoz–Nuño automaton at p = 1.",
        H("Recurrence on the Muñoz–Nuño edge p = 1"),
        Blocks(
            Paragraph(Text("The ring has length L = n + 1. Arithmetic on sites is modulo L. "
                + "The Boolean values false and true are written 0 and 1.")),
            Def("site", "Site", "Sites of the ring", Equal(Op("Site", N), Site)),
            Def("config", "Config", "Binary configurations", Equal(Config, Seq(Site, Sp, To, Sp, Bits))),
            Def("next", "next", "Next site", Equal(Op("next", I), Add(I, D(1)))),
            Def("prev", "prev", "Previous site", Equal(Op("prev", I), Subtract(I, D(1)))),
            Def("kernel", "kernel", "Local kernel at p = 1", KernelFormula(),
                "If the two old neighbours agree, the site takes their bit with probability r and "
                + "the other bit with probability 1 − r. If they disagree, it keeps its old bit."),
            Def("transition", "transition", "Synchronous transition matrix",
                Equal(T(X, Y), Seq(Prod, Underscore, Grp(Seq(I, Sp, InMacro, Sp, Site)),
                    K(Read(X, Op("prev", I)), Read(X, I), Read(X, Op("next", I)), Read(Y, I)))),
                "Every factor uses the same input configuration, as in equations (1)–(2)."),
            Def("edge", "Edge", "Allowed synchronous moves",
                Bi(Edge(X, Y), For(I, Site, Imp(Tie(X), Equal(Read(Y, I), Read(X, I)))))),
            Def("frozen", "Frozen", "Frozen configurations", Bi(Op("Frozen", X), For(I, Site, Tie(X)))),
            Def("absorbing", "Absorbing", "Absorbing configurations",
                Bi(Op("Absorbing", R, X), For(Y, Config, Imp(Pos(T(X, Y)), Equal(Y, X))))),
            Def("consensus", "consensus", "Constant consensus", Equal(Read(Consensus(B), I), B)),
            Def("rotation", "rotation", "Rotations of repeated 0011",
                Bi(Equal(Read(Rotation(S), I), D(1)),
                    Seq(D(2), Sp, Leq, Sp, Op("mod", Add(Op("val", I), Op("val", S)), D(4))))),
            Def("reach", "PositiveReach", "Positive reachability",
                Equal(Op("PositiveReach", R),
                    Op("ReflexiveTransitiveClosure", Seq(Par(Seq(X, Comma, Y)), Sp, Mapsto, Sp,
                        Pos(T(X, Y))))), "Paths may have length zero."),
            Def("class", "communicatingClass", "Communicating class of a configuration",
                Equal(Op("communicatingClass", R, X), Set(Seq(Y, Sp, InMacro, Sp, Config, Sp, Mid,
                    Sp, Reach(X, Y), Sp, Land, Sp, Reach(Y, X))))),
            Def("closed-class", "ClosedClass", "Closed communicating classes",
                Bi(Closed(C), Conj(
                    Seq(Exists, Sp, X, Sp, InMacro, Sp, Config, Comma, Sp,
                        Equal(C, Op("communicatingClass", R, X))),
                    For(X, C, For(Y, Config, Imp(Pos(T(X, Y)), Seq(Y, Sp, InMacro, Sp, C))))))),
            Describe.Lean(DescribeId.Create("all-ring-edge-classification"),
                DeclarationHandle.Create(Module + ".all_ring_classification"),
                H("Exact support and recurrence for every ring length"),
                StatementSource.FromAuthor(Disp(Endpoint())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The product is positive exactly when all tie sites retain "
                        + "their old bits. Either consensus can reach every configuration in one step.")),
                    Paragraph(Text("Xor each wall bit with the parity of its site. Interior flips "
                        + "transpose unequal adjacent staggered bits, enabling every arrangement "
                        + "of a fixed weight. In odd length a boundary flip changes weight by two. "
                        + "In even length an eligible adjacent pair can flip at once to change 010 "
                        + "into 111 or 101 into 000.")),
                    Paragraph(Text("The wall sum fixes the parity of the target weight. The even-length "
                        + "extremes are frozen. Every other weight can be moved to the consensus weight "
                        + "and the staggered bits rearranged to the parity word.")),
                    Paragraph(Text("When four divides the length, the frozen states are the four "
                        + "distinct phases of 0011. Every other state can reach them via consensus "
                        + "and has no return path from them. Otherwise every pair is connected "
                        + "through consensus."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("munoz-nuno-2026-p1-recurrence"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Def(string id, string name, string title, Formula formula,
        string? explanation = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(explanation ?? title))), DescribeRole.Definition);

    private static Formula KernelFormula() => new Formula.Aligned([
        Seq(Equal(K(A, Old, RightBit, B), R), Quad, Sp, Equal(A, RightBit), Comma, Sp, Equal(B, A)),
        Seq(Equal(K(A, Old, RightBit, B), Subtract(D(1), R)), Quad, Sp,
            Equal(A, RightBit), Comma, Sp, NotEqual(B, A)),
        Seq(Equal(K(A, Old, RightBit, B), D(1)), Quad, Sp,
            NotEqual(A, RightBit), Comma, Sp, Equal(B, Old)),
        Seq(Equal(K(A, Old, RightBit, B), D(0)), Quad, Sp,
            NotEqual(A, RightBit), Comma, Sp, NotEqual(B, Old)),
    ]);

    private static Formula Endpoint()
    {
        Formula divisible = Seq(D(4), Sp, Mid, Sp, L);
        Formula configurationSet = Op("Set", Config);
        Formula absorbs = Bi(Op("Absorbing", R, X),
            Conj(divisible, Par(Unique(S, Rotations, Equal(X, Rotation(S))))));
        Formula onlySingletons = Bi(Closed(C), Unique(S, Rotations, Equal(C, Set(Rotation(S)))));
        Formula fullClass = Bi(Closed(C), Equal(C, Op("univ")));
        return new Formula.Aligned([
            Seq(Binder(N, Seq(Mathbb, Grp(F.Id("N")))), Binder(R, Seq(Mathbb, Grp(F.Id("R")))),
                Par(Conj(Seq(D(3), Sp, Leq, Sp, L), Seq(D(0), Lt, R, Lt, D(1)))), Sp, Longrightarrow),
            AndNext(For(X, Config, For(Y, Config, Bi(Pos(T(X, Y)), Edge(X, Y))))),
            AndNext(For(X, Config, For(Y, Config, Seq(D(0), Sp, Leq, Sp, T(X, Y))))),
            AndNext(For(X, Config, Equal(Seq(Sum, Underscore,
                Grp(Seq(Y, Sp, InMacro, Sp, Config)), T(X, Y)), D(1)))),
            AndNext(For(B, Bits, For(X, Config, Pos(T(Consensus(B), X))))),
            AndNext(For(X, Config, For(B, Bits,
                Bi(Reach(X, Consensus(B)), Seq(Neg, Sp, Op("Frozen", X)))))),
            AndNext(For(X, Config, absorbs)),
            AndNext(Imp(divisible, For(C, configurationSet, onlySingletons))),
            Par(Imp(Seq(Neg, Sp, Par(divisible)), Par(Conj(
                For(X, Config, For(Y, Config, Reach(X, Y))), For(C, configurationSet, fullClass))))),
        ]);
    }

    private static Formula Tie(Formula x) =>
        NotEqual(Read(x, Op("prev", I)), Read(x, Op("next", I)));
    private static Formula T(Formula x, Formula y) => Op("transition", R, x, y);
    private static Formula K(params Formula[] args) => Op("kernel", [R, .. args]);
    private static Formula Edge(Formula x, Formula y) => Op("Edge", x, y);
    private static Formula Reach(Formula x, Formula y) => Op("PositiveReach", R, x, y);
    private static Formula Closed(Formula c) => Op("ClosedClass", R, c);
    private static Formula Consensus(Formula b) => Op("consensus", N, b);
    private static Formula Rotation(Formula s) => Op("rotation", N, s);
    private static Formula Pos(Formula x) => Seq(D(0), Lt, x);
    private static Formula Bi(Formula a, Formula b) => Seq(a, Sp, F.Iff, Sp, b);
    private static Formula Imp(Formula a, Formula b) => Seq(a, Sp, Longrightarrow, Sp, b);
    private static Formula Conj(Formula a, Formula b) => Seq(Par(a), Sp, Land, Sp, Par(b));
    private static Formula AndNext(Formula x) => Seq(Par(x), Sp, Land);
    private static Formula Set(Formula x) => Seq(OpenBrace, x, CloseBrace);
    private static Formula Par(Formula x) => Seq(Open, x, Close);
    private static Formula Binder(Formula v, Formula t) => Seq(Forall, Sp, v, Colon, Sp, t, Comma, Sp);
    private static Formula For(Formula v, Formula t, Formula body) => Seq(Binder(v, t), body);
    private static Formula Unique(Formula v, Formula t, Formula body) =>
        Seq(Exists, Bang, Sp, v, Colon, Sp, t, Comma, Sp, body);
    private static Formula Read(Formula f, Formula i) => new Formula.Apply(f, [i]);
    private static Formula Op(string name, params Formula[] args) =>
        args.Length == 0 ? Seq(Operatorname, Grp(F.Id(name))) :
            new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
