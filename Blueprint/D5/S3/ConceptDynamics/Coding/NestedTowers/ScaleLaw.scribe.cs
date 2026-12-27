using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.NestedTowers;

internal sealed class ScaleLawDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/NestedTowers/ScaleLaw.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Growing for t steps at the coarse scale agrees with growing for 2t steps at the fine scale exactly "
        + "when a distance identity holds; this is so for sets of whole octants, but it fails between layers "
        + "of general towers.",
        H("Growth at two scales"),
        Blocks(
            Paragraph(
                Text("Take the box "),
                M(
                    OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace, Caret,
                    Grp(F.Id("d"))),
                Text(" of "),
                M(D(4), Caret, Grp(F.Id("d"))),
                Text(" voxels. It consists of "),
                M(D(2), Caret, Grp(F.Id("d"))),
                Text(" octants, each with "),
                M(D(2), Caret, Grp(F.Id("d"))),
                Text(" voxels. One octant serves as a window: it has as many voxels as the box has octants, "
                    + "so each of its voxels can stand for an octant. A set of voxels grows if in each step "
                    + "all neighbours along the coordinate axes are added.")),
            Paragraph(
                Text("One step at the coarse scale covers twice the distance. It is therefore natural to "
                    + "compare "),
                M(F.Id("t")),
                Text(" steps of growth in the window with "),
                M(D(2), F.Id("t")),
                Text(" steps of growth among the octants. This page determines exactly when the two agree.")),
            Definition("tower-scale-law-box-dist", "boxDist", "The distance in the box",
                BoxDistFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the least number of steps along the coordinate axes from "),
                    M(F.Id("x")),
                    Text(" to "),
                    M(F.Id("y")),
                    Text("."))),
            Definition("tower-scale-law-expand", "expand", "One step of growth",
                ExpandFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The set "),
                    M(Op("N"), Open, F.Id("S"), Close),
                    Text(" consists of "),
                    M(F.Id("S")),
                    Text(" and its neighbours. The iterate "),
                    M(Op("N"), Caret, Grp(F.Id("t")), Open, F.Id("S"), Close),
                    Text(" is the set after "),
                    M(F.Id("t")),
                    Text(" steps."))),
            Definition("tower-scale-law-dist-to", "distTo", "The distance from a set",
                DistToFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The infimum of the empty set is "),
                    M(Infty),
                    Text("."))),
            Definition("tower-scale-law-voxel", "voxel", "The voxels of an octant",
                VoxelFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The vector "),
                    M(F.Id("J")),
                    Text(" selects the octant and "),
                    M(F.Id("v")),
                    Text(" the position in it. Every voxel is obtained exactly once."))),
            Definition("tower-scale-law-oct", "oct", "Octants",
                OctFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("An octant is a small box with side length two."))),
            Definition("tower-scale-law-window-voxel", "windowVoxel", "The window voxel of an octant",
                WindowVoxelFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The window is the octant of the vector with all entries one, and "),
                    M(Op("v"), Underscore, Grp(F.Id("J"))),
                    Text(" is the voxel of the window that stands for the octant "),
                    M(F.Id("J")),
                    Text("."))),
            Definition("tower-scale-law-ones", "ones", "The occupied voxels of a tile",
                OnesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The row "),
                    M(F.Id("J")),
                    Text(" of the tile lists the voxels of the octant "),
                    M(F.Id("J")),
                    Text("."))),
            Definition("tower-scale-law-ceil-half", "ceilHalf", "Half a distance, rounded up",
                CeilHalfFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For a natural number "),
                    M(F.Id("n")),
                    Text(" this is the least integer that is at least "),
                    M(F.Id("n"), Slash, D(2)),
                    Text("."))),
            Theorem("tower-scale-law-scale-law-iff", "scale_law_iff", "The scale law is a distance identity",
                ScaleLawIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The set "),
                    M(F.Id("S")),
                    Text(" lives at the coarse scale and "),
                    M(F.Id("S"), Apos),
                    Text(" at the fine scale. The law says that a window voxel is reached after "),
                    M(F.Id("t")),
                    Text(" steps exactly when its whole octant is covered after "),
                    M(D(2), F.Id("t")),
                    Text(" steps. It holds for all times and all octants exactly when the distance to each "
                        + "window voxel is half the largest distance to a voxel of the corresponding octant, "
                        + "rounded up.")),
                Paragraph(
                    Text("The second part gives the natural case in which the law holds. If the fine set is "
                        + "a union of octants and the coarse set consists of their window voxels, then the "
                        + "two growths agree at all times.")),
                Paragraph(
                    Text("A voxel lies in "),
                    M(Op("N"), Caret, Grp(F.Id("t")), Open, F.Id("S"), Close),
                    Text(" exactly when its distance from "),
                    M(F.Id("S")),
                    Text(" is at most "),
                    M(F.Id("t")),
                    Text(", because any two voxels of the box are joined by a shortest path inside the box. "
                        + "So the law compares two thresholds for every "),
                    M(F.Id("t")),
                    Text(", which is the distance identity. For whole octants the largest distance from "),
                    M(Op("Oct"), Open, F.Id("K"), Close),
                    Text(" to a voxel of "),
                    M(Op("Oct"), Open, F.Id("J"), Close),
                    Text(" is twice the number of coordinates in which "),
                    M(F.Id("J")),
                    Text(" and "),
                    M(F.Id("K")),
                    Text(" differ, and the distance of their window voxels is that number."))),
            Theorem("tower-scale-law-scale-law-along-towers", "scale_law_along_towers", "The scale law between layers of towers",
                ScaleLawAlongTowersFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A tower "),
                    M(F.Id("w")),
                    Text(" is a bi-infinite sequence of tiles whose row "),
                    M(F.Id("i"), Underscore, Grp(D(0))),
                    Text(", the window, records the octants of the layer below that are completely occupied: "),
                    M(
                        F.Id("w"), Underscore, Grp(F.Id("k"), Plus, D(1)), Open, F.Id("i"), Underscore, Grp(D(0)),
                        Comma, Sp, F.Id("J"), Close, Eq, D(1)),
                    Text(" exactly when "),
                    M(F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("J"), Comma, Sp, F.Id("v"), Close, Eq, D(1)),
                    Text(" for all "),
                    M(F.Id("v")),
                    Text(". This is the condition "),
                    M(
                        Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
                        F.Id("w"), Close),
                    Text(" for the readout AND. The symbol "),
                    M(F.Id("w"), Eq, D(0)),
                    Text(" denotes the tower without occupied voxels.")),
                Paragraph(
                    Text("In every dimension "),
                    M(F.Id("d"), Sp, Geq, Sp, D(1)),
                    Text(" some tower violates the scale law between two neighbouring layers. The favourable "
                        + "case of the previous theorem, in which each layer consists of whole octants and "
                        + "the next layer of their window voxels, occurs in all layers at once only for the "
                        + "empty tower.")),
                Paragraph(
                    Text("For the first part, occupy all voxels but one of the octant "),
                    M(F.Id("J"), Eq, Open, D(0), Comma, Sp, Dot, Dot, Dot, Comma, Sp, D(0), Close),
                    Text(" in a single layer, and nothing else. No octant is complete, so the next layer is "
                        + "empty and stays empty when it grows, whereas the octant is covered after two "
                        + "steps. For the last part, suppose the layer "),
                    M(F.Id("k")),
                    Text(" consists of the window voxels of the octants in "),
                    M(F.Id("W")),
                    Text(" and is itself a union of octants. It then lies in the window, so it is empty or "
                        + "equal to the window. If it is the window, the layer "),
                    M(F.Id("k"), Plus, D(1)),
                    Text(" is one voxel, which is not a union of octants."))))));

    private static DocumentBlock Theorem(
        string id, string name, string title, Formula formula, AssessedProvenance provenance,
        params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string id, string name, string title, Formula formula, AssessedProvenance provenance,
        params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula BoxDistFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Forall, Sp,
            F.Id("x"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3),
            CloseBrace, Caret, Grp(F.Id("d")), Comma, SemiSpace, Forall, Sp, F.Id("y"), Sp, InMacro, Sp, OpenBrace,
            D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace, Caret, Grp(F.Id("d")), Comma,
            SemiSpace, Op("dist"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close, Eq, Sum, Underscore, Grp(F.Id("i"),
            Eq, D(1)), Caret, Grp(F.Id("d")), Sp, Lvert, Sp, F.Id("x"), Underscore, Grp(F.Id("i")), Minus, F.Id("y"),
            Underscore, Grp(F.Id("i")), Sp, Rvert));

    private static Formula ExpandFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Forall, Sp,
            F.Id("S"), Sp, Subseteq, Sp, OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3),
            CloseBrace, Caret, Grp(F.Id("d")), Comma, SemiSpace, Op("N"), Open, F.Id("S"), Close, Eq, OpenBrace,
            F.Id("u"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3),
            CloseBrace, Caret, Grp(F.Id("d")), Sp, Mid, Sp, Exists, Sp, F.Id("s"), Sp, InMacro, Sp, F.Id("S"), Comma,
            SemiSpace, Op("dist"), Open, F.Id("s"), Comma, Sp, F.Id("u"), Close, Sp, Leq, Sp, D(1), CloseBrace));

    private static Formula DistToFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Forall, Sp,
            F.Id("S"), Sp, Subseteq, Sp, OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3),
            CloseBrace, Caret, Grp(F.Id("d")), Comma, SemiSpace, Forall, Sp, F.Id("u"), Sp, InMacro, Sp, OpenBrace,
            D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace, Caret, Grp(F.Id("d")), Comma,
            SemiSpace, Op("dist"), Open, F.Id("S"), Comma, Sp, F.Id("u"), Close, Eq, Op("inf"), OpenBrace, Op("dist"),
            Open, F.Id("s"), Comma, Sp, F.Id("u"), Close, Sp, Mid, Sp, F.Id("s"), Sp, InMacro, Sp, F.Id("S"),
            CloseBrace, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Sp, Cup, Sp, OpenBrace, Infty, CloseBrace));

    private static Formula VoxelFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Forall, Sp,
            F.Id("J"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Comma,
            SemiSpace, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret,
            Grp(F.Id("d")), Comma, SemiSpace, Op("v"), Open, F.Id("J"), Comma, Sp, F.Id("v"), Close, Eq, Open, D(2),
            F.Id("J"), Underscore, Grp(F.Id("i")), Plus, F.Id("v"), Underscore, Grp(F.Id("i")), Close, Underscore,
            Grp(D(1), Sp, Leq, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("d")), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp,
            D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace, Caret, Grp(F.Id("d"))));

    private static Formula OctFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Forall, Sp,
            F.Id("J"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Comma,
            SemiSpace, Op("Oct"), Open, F.Id("J"), Close, Eq, OpenBrace, Op("v"), Open, F.Id("J"), Comma, Sp,
            F.Id("v"), Close, Sp, Mid, Sp, F.Id("v"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
            Caret, Grp(F.Id("d")), CloseBrace));

    private static Formula WindowVoxelFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Forall, Sp,
            F.Id("J"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Comma,
            SemiSpace, Op("v"), Underscore, Grp(F.Id("J")), Eq, Open, D(2), Plus, F.Id("J"), Underscore,
            Grp(F.Id("i")), Close, Underscore, Grp(D(1), Sp, Leq, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("d"))));

    private static Formula OnesFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("t"), Sp, Colon, Sp,
            OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Sp, To, Sp, OpenBrace, D(0), Comma,
            Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
            Close, Comma, SemiSpace, Op("ones"), Open, F.Id("t"), Close, Eq, OpenBrace, Op("v"), Open, F.Id("J"),
            Comma, Sp, F.Id("v"), Close, Sp, Mid, Sp, F.Id("J"), Comma, Sp, F.Id("v"), Sp, InMacro, Sp, OpenBrace,
            D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Comma, SemiSpace, F.Id("t"), Open, F.Id("J"),
            Comma, Sp, F.Id("v"), Close, Eq, D(1), CloseBrace));

    private static Formula CeilHalfFormula() => Rows(
        Row(
            Open, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace,
            Op("h"), Open, F.Id("n"), Close, Eq, Lfloor, Sp, Open, F.Id("n"), Plus, D(1), Close, Slash, D(2), Sp,
            Rfloor, Close, Sp, Land, Sp, Op("h"), Open, Infty, Close, Eq, Infty));

    private static Formula ScaleLawIffFormula() => Rows(
        Row(Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("S"), Comma, Sp, F.Id("S"), Apos, Sp, Colon, Sp, Op("Set"), Open,
            OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace, Caret, Grp(F.Id("d")),
            Close, Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Open, Forall, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Forall, Sp, F.Id("J"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
            Caret, Grp(F.Id("d")), Comma, SemiSpace, Open, Op("v"), Underscore, Grp(F.Id("J")), Sp, InMacro, Sp,
            Op("N"), Caret, Grp(F.Id("t")), Open, F.Id("S"), Close, Sp, Leftrightarrow, Sp, Op("Oct"), Open,
            F.Id("J"), Close, Sp, Subseteq, Sp, Op("N"), Caret, Grp(D(2), F.Id("t")), Open, F.Id("S"), Apos, Close,
            Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Leftrightarrow, Sp, Forall, Sp, F.Id("J"), Sp, InMacro, Sp, OpenBrace, D(0), Comma,
            Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Comma, SemiSpace, Op("dist"), Open, F.Id("S"), Comma, Sp,
            Op("v"), Underscore, Grp(F.Id("J")), Close, Eq, Op("h"), Open, Max, Sp, OpenBrace, Op("dist"), Open,
            F.Id("S"), Apos, Comma, Sp, F.Id("u"), Close, Sp, Mid, Sp, F.Id("u"), Sp, InMacro, Sp, Op("Oct"), Open,
            F.Id("J"), Close, CloseBrace, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, F.Id("W"), Sp, Subseteq, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
            Caret, Grp(F.Id("d")), Comma, SemiSpace, Forall, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("N")), Close, Comma, SemiSpace, Forall, Sp, F.Id("J"), Sp, InMacro, Sp, OpenBrace, D(0), Comma,
            Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Comma),
        Row(
            Quad, Sp, Quad, Sp, Op("v"), Underscore, Grp(F.Id("J")), Sp, InMacro, Sp, Op("N"), Caret, Grp(F.Id("t")),
            Open, OpenBrace, Op("v"), Underscore, Grp(F.Id("K")), Sp, Mid, Sp, F.Id("K"), Sp, InMacro, Sp, F.Id("W"),
            CloseBrace, Close, Sp, Leftrightarrow, Sp, Op("Oct"), Open, F.Id("J"), Close, Sp, Subseteq, Sp, Op("N"),
            Caret, Grp(D(2), F.Id("t")), Open, OpenBrace, F.Id("u"), Sp, Mid, Sp, Exists, Sp, F.Id("K"), Sp, InMacro,
            Sp, F.Id("W"), Comma, SemiSpace, F.Id("u"), Sp, InMacro, Sp, Op("Oct"), Open, F.Id("K"), Close,
            CloseBrace, Close));

    private static Formula ScaleLawAlongTowersFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("i"), Underscore,
            Grp(D(0)), Sp, Colon, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Close,
            Open, F.Id("q"), Sp, Colon, Sp, Open, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")),
            Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close, Sp, To, Sp, OpenBrace, D(0), Comma, Sp,
            D(1), CloseBrace, Close, Comma, SemiSpace, D(1), Sp, Leq, Sp, F.Id("d"), Sp, Rightarrow, Sp, F.Id("i"),
            Underscore, Grp(D(0)), Eq, Open, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, D(1), Close, Sp, Rightarrow,
            Sp, F.Id("q"), Eq, Op("allEq"), Underscore, Grp(D(1)), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Exists, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, OpenBrace,
            D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1),
            CloseBrace, Caret, Grp(F.Id("d")), Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close, Comma,
            SemiSpace, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("w"), Close, Sp, Land, Sp, Exists, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Exists, Sp, F.Id("J"),
            Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Comma),
        Row(
            Quad, Sp, Quad, Sp, Neg, Sp, Open, Op("v"), Underscore, Grp(F.Id("J")), Sp, InMacro, Sp, Op("N"), Caret,
            Grp(F.Id("t")), Open, Op("ones"), Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Close, Sp,
            Leftrightarrow, Sp, Op("Oct"), Open, F.Id("J"), Close, Sp, Subseteq, Sp, Op("N"), Caret, Grp(D(2),
            F.Id("t")), Open, Op("ones"), Open, F.Id("w"), Underscore, Grp(F.Id("k"), Minus, D(1)), Close, Close,
            Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Sp, To, Sp, OpenBrace, D(0), Comma,
            Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
            Close, Comma, SemiSpace, F.Id("w"), Eq, D(0), Sp, Rightarrow, Sp, Op("Tower"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Sp, To, Sp, OpenBrace, D(0), Comma,
            Sp, D(1), CloseBrace, Caret, Grp(F.Id("d")), Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
            Close, Comma, SemiSpace, Open, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, Exists, Sp, F.Id("W"), Sp, Subseteq, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace,
            Caret, Grp(F.Id("d")), Comma),
        Row(
            Quad, Sp, Quad, Sp, Op("ones"), Open, F.Id("w"), Underscore, Grp(F.Id("k"), Minus, D(1)), Close, Eq,
            OpenBrace, F.Id("u"), Sp, Mid, Sp, Exists, Sp, F.Id("K"), Sp, InMacro, Sp, F.Id("W"), Comma, SemiSpace,
            F.Id("u"), Sp, InMacro, Sp, Op("Oct"), Open, F.Id("K"), Close, CloseBrace, Sp, Land, Sp, Op("ones"), Open,
            F.Id("w"), Underscore, Grp(F.Id("k")), Close, Eq, OpenBrace, Op("v"), Underscore, Grp(F.Id("K")), Sp, Mid,
            Sp, F.Id("K"), Sp, InMacro, Sp, F.Id("W"), CloseBrace, Close, Sp, Leftrightarrow, Sp, F.Id("w"), Eq, D(0)));
}
