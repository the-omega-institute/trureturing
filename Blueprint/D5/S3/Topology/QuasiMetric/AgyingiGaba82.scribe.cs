using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuasiMetric;

internal sealed class AgyingiGaba82Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Topology/QuasiMetric/AgyingiGaba82.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Topology/agyingigaba2026smythcompleteness");

    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Ordinal = Universe("Ordinal", "u");
    private static readonly Formula UnitInterval = Name("UnitI");
    private static readonly Formula Indices = Call("Index", Alpha);
    private static readonly Formula OrdinalCube = Call("Cube", Indices);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An asymmetric cube realizes every ordinal as a first fixed stage.",
        H("Exact transfinite Kleene stages in asymmetric cubes"),
        Blocks(
            Definition("unit-interval", "UnitI", "The unit interval",
                DefinedAs(UnitInterval, QualifiedCall("Set", "Icc", Typed(D(0), Reals), D(1))),
                "The closed real interval is used as a subtype, with bottom zero and top one."),
            Definition("ordinal-index", "Index", "Ordinal coordinates",
                Quantified(Forall, Typed(Alpha, Ordinal),
                    DefinedAs(Indices, QualifiedCall("Set", "Iio", Alpha))),
                "The coordinates are the ordinal subtype strictly below alpha."),
            Definition("interval-cube", "Cube", "The interval cube",
                Quantified(Forall, Typed(F.Id("K"), Universe("Type", "u")),
                    DefinedAs(Call("Cube", F.Id("K")), Seq(F.Id("K"), To, Sp, UnitInterval))),
                "The cube consists of all functions from K into UnitI, with the complete pointwise order."),
            Definition("asymmetric-distance", "d", "The asymmetric distance", DistanceDefinition(),
                "The distance takes the real supremum of the coordinatewise positive parts, with zero "
                + "adjoined. The same formula gives zero when the coordinate type is empty."),
            Definition("predecessor-step", "step", "The predecessor step", StepDefinition(),
                "At each coordinate, step takes the infimum in UnitI of the values at all strict "
                + "predecessors. The empty infimum is one. The function val projects a subtype "
                + "element to its underlying value."),
            Definition("transfinite-orbit", "orbit", "The transfinite orbit",
                Quantified(Forall, Typed(Seq(Alpha, Comma, F.Id("j")), Ordinal),
                    DefinedAs(Typed(Orbit(F.Id("j")), OrdinalCube),
                        Call("transfiniteIterate", Call("step", Alpha), F.Id("j"), Perp))),
                "The Mathlib transfinite iteration applies step at each successor and starts at "
                + "the cube bottom, the all-zero function."),
            Describe.Lean(
                DescribeId.Create("asymmetric-cube-exact-kleene-stage"),
                DeclarationHandle.Create(Prefix + "problem8_2"),
                H("Every ordinal occurs as the first fixed stage"),
                StatementSource.FromAuthor(Disp(ProblemStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every ordinal alpha in universe u, the complete coordinatewise order on "
                        + "Cube(Index(alpha)) is the specialization order given by d(x,y) = 0. The "
                        + "ball intersection clause uses an arbitrary index type J in an independent "
                        + "universe v and real forward and backward radii.")),
                    Paragraph(Text(
                        "For the ball intersection, take the coordinatewise supremum of "
                        + "the centers minus the forward radii, with zero adjoined. The "
                        + "compatibility in the reverse index order supplies the upper bound "
                        + "from each backward radius. For nonexpansiveness, the positive part "
                        + "of the predecessor infimum of x minus d(x,y) is a lower bound for "
                        + "all the corresponding predecessor coordinates of y.")),
                    Paragraph(Text(
                        "The orbit is the indicator of the initial segment below its stage. "
                        + "At a successor, coordinate j changes from zero to one whenever "
                        + "j is below alpha. At a nonzero limit, each earlier coordinate "
                        + "already appeared at a smaller successor. At and after alpha the "
                        + "orbit is the all-one function. For alpha zero the empty cube is "
                        + "a singleton and its sole point is fixed at stage zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("agyingi-gaba-2026-problem-8-2"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string id, string declaration, string title,
        Formula formula, string prose) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula DistanceDefinition()
    {
        Formula k = F.Id("K"), i = F.Id("i"), x = F.Id("x"), y = F.Id("y");
        Formula coordinate = Seq(Max, Parenthesized(Seq(
            Subtract(Typed(At(x, i), Reals), Typed(At(y, i), Reals)), Comma, Sp, D(0))));
        Formula values = QualifiedCall("Set", "range", Seq(LambdaLower, Sp, Typed(i, k), Comma, Sp, coordinate));
        return Seq(Forall, Sp, Typed(k, Universe("Type", "u")), Sp,
            Typed(Seq(x, Comma, y), Call("Cube", k)), Comma, Sp,
            DefinedAs(Typed(Call("d", x, y), Reals), Call("sSup", Call("insert", D(0), values))));
    }

    private static Formula StepDefinition()
    {
        Formula x = F.Id("x"), gamma = GammaLower;
        Formula predecessors = Seq(OpenBrace, Typed(gamma, Indices), Sp, Mid, Sp,
            Call("val", gamma), Lt, Call("val", Beta), CloseBrace);
        return Seq(Forall, Sp, Typed(Alpha, Ordinal), Sp, Typed(x, OrdinalCube), Sp,
            Typed(Beta, Indices), Comma, Sp,
            DefinedAs(At(Step(x), Beta), Seq(Name("inf"), Underscore,
                Grp(Seq(gamma, Colon, Sp, predecessors)), Sp, At(x, Call("val", gamma)))));
    }

    private static Formula ProblemStatement()
    {
        Formula x = F.Id("x"), y = F.Id("y"), z = F.Id("z"), j = F.Id("j"), k = F.Id("k");
        Formula dxy = Call("d", x, y);
        Formula dxz = Call("d", x, z);
        Formula dyz = Call("d", y, z);
        Formula orbitAtJ = Orbit(j);
        Formula limit = Seq(Name("sup"), Underscore, Grp(Seq(k, Colon, Sp, QualifiedCall("Set", "Iio", j))),
            Sp, Orbit(Call("val", k)));
        Formula coordinate = Seq(Name("if"), Sp, Call("val", Beta), Lt, j, Sp,
            Name("then"), Sp, D(1), Sp, Name("else"), Sp, D(0));

        return Quantified(Forall, Typed(Alpha, Ordinal), Parenthesized(Seq(
            Begin, Grp(F.Id("aligned")), Amp,
            Parenthesized(AllCube(Seq(x, Comma, y), Seq(
                D(0), Leq, Sp, dxy, Land, Sp, dxy, Leq, Sp, D(1), Land,
                Parenthesized(Seq(dxy, Eq, D(0), Iff, Sp, x, Leq, Sp, y))))),
            RowBreak, Amp, Land,
            Parenthesized(AllCube(x, Equal(Call("d", x, x), D(0)))),
            RowBreak, Amp, Land,
            Parenthesized(AllCube(Seq(x, Comma, y, Comma, z), Seq(dxz, Leq, Sp, Add(dxy, dyz)))),
            RowBreak, Amp, Land,
            Parenthesized(AllCube(Seq(x, Comma, y), Seq(
                dxy, Eq, D(0), Longrightarrow, Sp, Call("d", y, x), Eq, D(0), Longrightarrow, Sp, x, Eq, y))),
            RowBreak, Amp, Land, Sp, Parenthesized(BallIntersection()),
            RowBreak, Amp, Land,
            Parenthesized(AllCube(Seq(x, Comma, y), Seq(Call("d", Step(x), Step(y)), Leq, Sp, dxy))),
            RowBreak, Amp, Land, Sp, Equal(Orbit(D(0)), Perp),
            RowBreak, Amp, Land,
            Parenthesized(Quantified(Forall, Typed(j, Ordinal),
                Equal(Orbit(QualifiedCall("Order", "succ", j)), Step(orbitAtJ)))),
            RowBreak, Amp, Land,
            Parenthesized(Quantified(Forall, Typed(j, Ordinal),
                Seq(QualifiedCall("Order", "IsSuccLimit", j), Longrightarrow, Sp, orbitAtJ, Eq, limit))),
            RowBreak, Amp, Land,
            Parenthesized(Quantified(Forall, Typed(j, Ordinal),
                Parenthesized(Seq(Step(orbitAtJ), Eq, orbitAtJ, Iff, Sp, Alpha, Leq, Sp, j)))),
            RowBreak, Amp, Land,
            Parenthesized(Quantified(Forall, Seq(Typed(j, Ordinal), Sp, Typed(Beta, Indices)),
                Equal(Typed(At(orbitAtJ, Beta), Reals), coordinate))),
            End, Grp(F.Id("aligned")))));
    }

    private static Formula BallIntersection()
    {
        Formula family = F.Id("J"), x = F.Id("x"), r = F.Id("r"), s = F.Id("s");
        Formula j = F.Id("j"), k = F.Id("k"), z = F.Id("z");
        Formula center = At(x, j);
        Formula radii = Seq(family, To, Sp, Reals);
        return Seq(Begin, Grp(F.Id("aligned")), Amp,
            Forall, Sp, Typed(family, Universe("Type", "v")), Sp,
            Typed(x, Seq(family, To, Sp, OrdinalCube)), Sp, Typed(Seq(r, Comma, s), radii), Comma,
            RowBreak, Amp, Quad,
            Parenthesized(Quantified(Forall, Typed(j, family), Seq(D(0), Leq, Sp, At(r, j)))),
            Longrightarrow,
            Parenthesized(Quantified(Forall, Typed(j, family), Seq(D(0), Leq, Sp, At(s, j)))),
            Longrightarrow,
            Parenthesized(Quantified(Forall, Typed(Seq(j, Comma, k), family),
                Seq(Call("d", center, At(x, k)), Leq, Sp, Add(At(r, j), At(s, k))))),
            RowBreak, Amp, Quad, Longrightarrow,
            Quantified(Exists, Typed(z, OrdinalCube),
                Quantified(Forall, Typed(j, family), Seq(
                    Call("d", center, z), Leq, Sp, At(r, j), Land, Sp, Call("d", z, center), Leq, Sp, At(s, j)))),
            End, Grp(F.Id("aligned")));
    }

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Typed(Formula value, Formula type) => Parenthesized(Seq(value, Colon, Sp, type));
    private static Formula Quantified(Formula quantifier, Formula binder, Formula body) =>
        Seq(quantifier, Sp, binder, Comma, Sp, body);
    private static Formula AllCube(Formula variables, Formula body) =>
        Quantified(Forall, Typed(variables, OrdinalCube), body);
    private static Formula DefinedAs(Formula name, Formula value) => Seq(name, Sp, Colon, Eq, Sp, value);
    private static Formula Name(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Universe(string name, string level) =>
        Seq(Mathrm, Grp(F.Id(name)), Caret, Grp(F.Id(level)));
    private static Formula QualifiedCall(string owner, string name, params Formula[] arguments) =>
        At(Seq(Operatorname, Grp(F.Id(owner), Dot, F.Id(name))), arguments);
    private static Formula At(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Step(Formula value) => Call("step", Alpha, value);
    private static Formula Orbit(Formula stage) => Call("orbit", Alpha, stage);
}
