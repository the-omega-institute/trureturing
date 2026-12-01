using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.QuasiMetric;

internal sealed class AgyingiGaba82Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Topology/agyingigaba2026smythcompleteness");

    private static Formula Stage(params Formula[] index) => Seq(F.Id("a"), Underscore, Grp(index));
    private static Formula Distance(string x, string y) => Call("d", F.Id(x), F.Id(y));
    private static Formula At(string x, string j) => Seq(F.Id(x), Underscore, Grp(F.Id(j)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An asymmetric cube realizes every ordinal as a first fixed stage.",
        H("Exact transfinite Kleene stages in asymmetric cubes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("asymmetric-cube-exact-kleene-stage"),
                DeclarationHandle.Create("D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2"),
                H("Every ordinal occurs as the first fixed stage"),
                StatementSource.FromAuthor(Disp(Seq(
                    Begin, Grp(F.Id("aligned")), Amp,
                    Forall, Sp, F.Id("x"), Comma, F.Id("y"), Sp, InMacro, Sp, F.Id("X"), Comma, Sp,
                    D(0), Leq, Sp, Distance("x", "y"), Leq, Sp, D(1), Land, Sp,
                    Open, Distance("x", "y"), Eq, D(0), Iff, Sp, F.Id("x"), Leq, Sp, F.Id("y"), Close,
                    RowBreak, Amp,
                    Forall, Sp, F.Id("x"), Comma, Sp, Distance("x", "x"), Eq, D(0),
                    Quad, Forall, Sp, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), Comma, Sp,
                    Distance("x", "z"), Leq, Sp, Distance("x", "y"), Plus, Distance("y", "z"),
                    RowBreak, Amp,
                    Forall, Sp, F.Id("x"), Comma, F.Id("y"), Comma, Sp,
                    Distance("x", "y"), Eq, D(0), Land, Sp, Distance("y", "x"), Eq, D(0),
                    Longrightarrow, Sp, F.Id("x"), Eq, F.Id("y"),
                    RowBreak, Amp,
                    Forall, Sp, F.Id("J"), Comma, Sp, F.Id("x"), Colon, F.Id("J"), To, Sp, F.Id("X"),
                    Comma, Sp, F.Id("r"), Comma, F.Id("s"), Colon, F.Id("J"), To, Sp,
                    Mathbb, Grp(F.Id("R")), Comma, Quad,
                    Open, Forall, Sp, F.Id("j"), Comma, Sp,
                    D(0), Leq, Sp, At("r", "j"), Land, Sp, D(0), Leq, Sp, At("s", "j"), Close,
                    RowBreak, Amp, Quad, Land, Sp,
                    Open, Forall, Sp, F.Id("j"), Comma, F.Id("k"), Comma, Sp,
                    Call("d", At("x", "j"), At("x", "k")), Leq, Sp, At("r", "j"), Plus, At("s", "k"),
                    Close, Longrightarrow, Sp, Exists, Sp, F.Id("z"), Sp, InMacro, Sp, F.Id("X"),
                    Comma, Sp, Forall, Sp, F.Id("j"), Comma, Sp,
                    Call("d", At("x", "j"), F.Id("z")), Leq, Sp, At("r", "j"), Land, Sp,
                    Call("d", F.Id("z"), At("x", "j")), Leq, Sp, At("s", "j"),
                    RowBreak, Amp,
                    Forall, Sp, F.Id("x"), Comma, F.Id("y"), Comma, Sp,
                    Call("d", Call("T", F.Id("x")), Call("T", F.Id("y"))), Leq, Sp, Distance("x", "y"),
                    RowBreak, Amp,
                    Stage(D(0)), Eq, F.Id("b"), Quad, Forall, Sp, F.Id("j"), Comma, Sp,
                    Stage(F.Id("j"), Plus, D(1)), Eq, Call("T", Stage(F.Id("j"))),
                    RowBreak, Amp,
                    Forall, Sp, LambdaLower, Sp, F.Text, Grp(F.Id("nonzero"), Esc, F.Id("limit")),
                    Comma, Sp, Stage(LambdaLower), Eq, Operatorname, Grp(F.Id("sup")), Underscore,
                    Grp(F.Id("k"), Lt, LambdaLower), Stage(F.Id("k")),
                    RowBreak, Amp,
                    Forall, Sp, F.Id("j"), Comma, Sp, Call("T", Stage(F.Id("j"))), Eq, Stage(F.Id("j")),
                    Iff, Sp, Alpha, Leq, Sp, F.Id("j"),
                    RowBreak, Amp,
                    Forall, Sp, F.Id("j"), Quad, Forall, Sp, Beta, Sp, Lt, Sp, Alpha,
                    Comma, Sp,
                    Stage(F.Id("j")), Open, Beta, Close, Eq,
                    Begin, Grp(F.Id("cases")),
                    D(1), Amp, Beta, Lt, F.Id("j"), RowBreak, D(0), Amp, F.Id("j"), Leq, Sp, Beta,
                    End, Grp(F.Id("cases")),
                    End, Grp(F.Id("aligned"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take any set-sized ordinal alpha and write X for the unit interval "
                        + "cube on the ordinals strictly below alpha. The distance d is the "
                        + "supremum of the positive parts of x minus y, with zero adjoined. "
                        + "The order is the complete coordinatewise order and is exactly the "
                        + "specialization order defined by d(x,y) = 0. The variables x, y, z "
                        + "range over X except in the radius clause, where x is a family "
                        + "indexed by an arbitrary set J in an independent universe, and "
                        + "j and k range over J. In the orbit clauses, j and k range over "
                        + "ordinals and beta ranges over coordinates below alpha.")),
                    Paragraph(Text(
                        "The value of T at a coordinate is the infimum of all predecessor "
                        + "coordinates, with empty infimum one. Write a for the transfinite "
                        + "iteration of T from b, the all-zero function. At a nonzero limit "
                        + "take the supremum of all earlier iterates in the complete order.")),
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
                DescribeRole.Theorem))));
}
