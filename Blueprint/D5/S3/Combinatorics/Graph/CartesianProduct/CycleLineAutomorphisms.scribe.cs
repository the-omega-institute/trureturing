using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CartesianProduct;

internal sealed class CycleLineAutomorphismsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.";
    private static readonly LibraryNoteRef ProductAutomorphisms =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/estaji2017distinguishing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The automorphisms of a finite product of cycles and lines are the compositions of translations, "
        + "reflections of single directions and permutations of directions of equal length, unless a factor "
        + "of length four occurs together with another factor of length two or four.",
        H("Automorphisms of products of cycles and lines"),
        Blocks(
            Paragraph(
                Text("A chessboard whose opposite sides are glued is a product of two cycles, and the grid "
                    + "of all points with integer coordinates is a product of lines. This page determines all "
                    + "symmetries of such graphs.")),
            Paragraph(
                Text("Let "),
                M(F.Id("I")),
                Text(" be a set of directions, and let every direction "),
                M(F.Id("e")),
                Text(" have a length "),
                M(F.Id("L"), Underscore, Grp(F.Id("e"))),
                Text(". The points of the product of cycles "),
                M(Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L"))),
                Text(" have a coordinate "),
                M(
                    F.Id("x"), Underscore, Grp(F.Id("e")), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("L"),
                    Underscore, Grp(F.Id("e"))),
                Text(" for every direction. The length "),
                M(D(0)),
                Text(" is allowed and gives the line, because "),
                M(Mathbb, Grp(F.Id("Z")), Slash, D(0), Eq, Mathbb, Grp(F.Id("Z"))),
                Text(". Two points are adjacent if they differ by one step in one direction.")),
            Paragraph(
                Text("Some symmetries are obvious: one may translate all points, reflect single coordinates, "
                    + "and exchange directions of equal length. The question is whether there are others. A "
                    + "cycle of length four is the product of two edges, so its edges can be exchanged with "
                    + "the edges of another direction of length two, or of another cycle of length four. This "
                    + "turns out to be the only exception. The result is an instance of a classical theorem "
                    + "of Imrich and Miller, which describes the automorphisms of a connected Cartesian "
                    + "product by the automorphisms and the permutations of its prime factors. Here it is "
                    + "proved directly, in explicit coordinates.")),
            Definition("Torus", "Points", TorusFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A point has one coordinate for every direction. If all lengths are "),
                    M(D(0)),
                    Text(", the points are those with integer coordinates."))),
            Definition("unit", "Unit steps", UnitFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Adding "),
                    M(Op("u"), Underscore, Grp(F.Id("e"))),
                    Text(" is one step in the direction "),
                    M(F.Id("e")),
                    Text("."))),
            Definition("torusGraph", "Adjacency", TorusGraphFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The graph is the Cartesian product of cycles and lines. A direction of length "),
                    M(D(2)),
                    Text(" gives one edge, and a direction of length "),
                    M(D(1)),
                    Text(" gives nothing."))),
            Theorem("reachable_iff", "Which points are joined by a path", ReachableIffFormula(), AssessedProvenance.FromLiterature(ProductAutomorphisms),
                Paragraph(
                    Text("A path changes only finitely many coordinates, and finitely many coordinates can "
                        + "be corrected one after the other. With finitely many directions the graph is "
                        + "connected. With infinitely many directions, all of length at least two or zero, it "
                        + "is not."))),
            Definition("affine", "Affine maps", AffineFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The coordinate "),
                    M(F.Id("x"), Underscore, Grp(F.Id("e"))),
                    Text(" gets the sign "),
                    M(Varepsilon, Underscore, Grp(F.Id("e"))),
                    Text(" and moves to the direction "),
                    M(F.Id("P"), Open, F.Id("e"), Close),
                    Text(", which has the same length. Then "),
                    M(F.Id("a")),
                    Text(" is added."))),
            Theorem("eq_affine_iff", "Affine maps are the maps with constant increments", EqAffineIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("With finitely many directions, a map of the points to themselves is affine exactly "
                        + "if every step in the direction "),
                    M(F.Id("e")),
                    Text(", wherever it is made, becomes the same step "),
                    M(
                        Varepsilon, Underscore, Grp(F.Id("e")), Op("u"), Underscore, Grp(F.Id("P"), Open, F.Id("e"),
                        Close)),
                    Text(". It is not assumed that the map is a bijection; this follows. In this form the "
                        + "structure of an automorphism is found below."))),
            Theorem("affine_eq_affine_iff", "When two affine maps are equal", AffineEqAffineIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("An affine map determines the translation, the permutation of the directions and "
                        + "the signs, with two exceptions. In a direction of length "),
                    M(D(1)),
                    Text(" all points have the same coordinate, so neither its place nor its sign matters. "
                        + "In a direction of length "),
                    M(D(2)),
                    Text(" the sign does not matter, because "),
                    M(Minus, D(1), Eq, D(1)),
                    Text(". The set of directions may be infinite."))),
            Theorem("automorphism_iff", "All automorphisms", AutomorphismIffFormula(), AssessedProvenance.FromLiterature(ProductAutomorphisms),
                Paragraph(
                    Text("Suppose that no direction of length "),
                    M(D(4)),
                    Text(" occurs together with another direction of length "),
                    M(D(2)),
                    Text(" or "),
                    M(D(4)),
                    Text(". Then the automorphisms are exactly the affine maps. By the previous theorem each "
                        + "of them is described essentially once.")),
                Paragraph(
                    Text("Two steps in different directions from a point "),
                    M(F.Id("x")),
                    Text(" span exactly one square of the graph. An automorphism carries squares to squares, "
                        + "so it moves opposite sides of a square in the same way, provided that it carries "
                        + "steps in different directions to steps in different directions. This follows from "
                        + "the lengths. If "),
                    M(F.Id("L"), Underscore, Grp(F.Id("e"))),
                    Text(" is not "),
                    M(D(2)),
                    Text(" or "),
                    M(D(4)),
                    Text(", then "),
                    M(F.Id("x"), Plus, Op("u"), Underscore, Grp(F.Id("e"))),
                    Text(" and "),
                    M(F.Id("x"), Minus, Op("u"), Underscore, Grp(F.Id("e"))),
                    Text(" have only the neighbour "),
                    M(F.Id("x")),
                    Text(" in common, so they are carried to opposite steps in one direction, and no other "
                        + "step has room there. Two directions of length "),
                    M(D(2)),
                    Text(" could only be carried into a cycle of length "),
                    M(D(4)),
                    Text(", which is excluded. Hence the step in the direction "),
                    M(F.Id("e")),
                    Text(" becomes the same step at every point, and the automorphism is affine by "),
                    Ref("D5/S3/Combinatorics/Graph/CartesianProduct/CycleLineAutomorphisms.eq_affine_iff"),
                    Text(".")),
                Paragraph(
                    Text("One direction of length "),
                    M(D(4)),
                    Text(" is allowed, for instance alone or together with a triangle. With another "
                        + "direction of length "),
                    M(D(2)),
                    Text(" or "),
                    M(D(4)),
                    Text(" the statement fails, because a cycle of length four is the product of two edges, "
                        + "and one of them can be exchanged with an edge of the other direction. The product "
                        + "with the lengths "),
                    M(D(4)),
                    Text(" and "),
                    M(D(2)),
                    Text(" is the graph of the cube. It has "),
                    M(D(4, 8)),
                    Text(" automorphisms, and "),
                    M(D(1, 6)),
                    Text(" of them are affine. The product with the lengths "),
                    M(D(4)),
                    Text(" and "),
                    M(D(4)),
                    Text(" has "),
                    M(D(3, 8, 4)),
                    Text(" automorphisms, and "),
                    M(D(1, 2, 8)),
                    Text(" of them are affine. In these cases one first writes every cycle of length four as "
                        + "a product of two edges; see "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.gray_isomorphism"),
                    Text(".")),
                Paragraph(
                    Text("For a single cycle of even length at least "),
                    M(D(4)),
                    Text(" it is already proved in "),
                    Ref("D5/S3/Geometry/KozakiKakeiCycle.dihedral_of_preserves_adjacency"),
                    Text(" that every automorphism is affine. There the points are the numbers below "),
                    M(D(2), F.Id("m")),
                    Text(", and the affine maps are called rotations and reflections."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "cycle-line-automorphisms-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula TorusFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Mathbb, Grp(F.Id("T")), Underscore,
            Grp(F.Id("L")), Eq, Prod, Underscore, Grp(F.Id("e"), Sp, InMacro, Sp, F.Id("I")), Sp, Mathbb,
            Grp(F.Id("Z")), Slash, F.Id("L"), Underscore, Grp(F.Id("e"))));

    private static Formula UnitFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("e"), Comma, Sp, F.Id("f"), Sp, Colon, Sp,
            F.Id("I"), Close, Comma, SemiSpace, Op("u"), Underscore, Grp(F.Id("e")), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Sp, Land, Sp, Open, Op("u"), Underscore, Grp(F.Id("e")),
            Close, Underscore, Grp(F.Id("e")), Eq, D(1), Sp, Land, Sp, Open, F.Id("f"), Sp, Neq, Sp, F.Id("e"), Sp,
            Rightarrow, Sp, Open, Op("u"), Underscore, Grp(F.Id("e")), Close, Underscore, Grp(F.Id("f")), Eq, D(0),
            Close));

    private static Formula TorusGraphFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Comma),
        Row(
            Quad, Sp, F.Id("x"), Sp, Sim, Sp, F.Id("y"), Sp, Leftrightarrow, Sp, F.Id("x"), Sp, Neq, Sp, F.Id("y"),
            Sp, Land, Sp, Exists, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("y"),
            Eq, F.Id("x"), Plus, Op("u"), Underscore, Grp(F.Id("e")), Sp, Lor, Sp, F.Id("x"), Eq, F.Id("y"), Plus,
            Op("u"), Underscore, Grp(F.Id("e"))));

    private static Formula ReachableIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Comma),
        Row(
            Quad, Sp, Op("Reachable"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close, Sp, Leftrightarrow, Sp,
            Op("Finite"), Open, OpenBrace, F.Id("e"), Sp, InMacro, Sp, F.Id("I"), Sp, Mid, Sp, F.Id("x"), Underscore,
            Grp(F.Id("e")), Sp, Neq, Sp, F.Id("y"), Underscore, Grp(F.Id("e")), CloseBrace, Close));

    private static Formula AffineFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("P"), Sp, Colon, Sp, Op("Perm"), Open, F.Id("I"),
            Close, Close, Open, Varepsilon, Sp, Colon, Sp, F.Id("I"), Sp, To, Sp, OpenBrace, D(1), Comma, Sp, Minus,
            D(1), CloseBrace, Close, Open, F.Id("a"), Comma, Sp, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")),
            Underscore, Grp(F.Id("L")), Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("L"),
            Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close), Eq, F.Id("L"), Underscore, Grp(F.Id("e")), Close, Sp,
            Rightarrow, Sp, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, Op("A"),
            Underscore, Grp(F.Id("P"), Comma, Sp, Varepsilon, Comma, Sp, F.Id("a")), Open, F.Id("x"), Close,
            Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close), Eq, F.Id("a"), Underscore, Grp(F.Id("P"), Open,
            F.Id("e"), Close), Plus, Varepsilon, Underscore, Grp(F.Id("e")), F.Id("x"), Underscore, Grp(F.Id("e"))));

    private static Formula EqAffineIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("P"), Sp, Colon, Sp, Op("Perm"), Open,
            F.Id("I"), Close, Close, Open, Varepsilon, Sp, Colon, Sp, F.Id("I"), Sp, To, Sp, OpenBrace, D(1), Comma,
            Sp, Minus, D(1), CloseBrace, Close, Open, F.Id("a"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")), Underscore,
            Grp(F.Id("L")), Close, Open, F.Id("f"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")),
            Sp, To, Sp, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("L"),
            Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close), Eq, F.Id("L"), Underscore, Grp(F.Id("e")), Close, Sp,
            Rightarrow),
        Row(
            Quad, Sp, Open, F.Id("f"), Eq, Op("A"), Underscore, Grp(F.Id("P"), Comma, Sp, Varepsilon, Comma, Sp,
            F.Id("a")), Sp, Leftrightarrow, Sp, F.Id("f"), Open, D(0), Close, Eq, F.Id("a"), Sp, Land, Sp, Forall, Sp,
            Open, F.Id("x"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Open,
            F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("f"), Open, F.Id("x"), Plus, Op("u"),
            Underscore, Grp(F.Id("e")), Close, Eq, F.Id("f"), Open, F.Id("x"), Close, Plus, Varepsilon, Underscore,
            Grp(F.Id("e")), Op("u"), Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close), Close));

    private static Formula AffineEqAffineIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("L"), Sp, Colon, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("P"), Comma, Sp, F.Id("P"), Apos, Sp, Colon, Sp,
            Op("Perm"), Open, F.Id("I"), Close, Close, Open, Varepsilon, Comma, Sp, Varepsilon, Apos, Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, OpenBrace, D(1), Comma, Sp, Minus, D(1), CloseBrace, Close, Open, F.Id("a"), Comma,
            Sp, F.Id("a"), Apos, Sp, Colon, Sp, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("L"),
            Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close), Eq, F.Id("L"), Underscore, Grp(F.Id("e")), Eq,
            F.Id("L"), Underscore, Grp(F.Id("P"), Apos, Open, F.Id("e"), Close), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Op("A"), Underscore, Grp(F.Id("P"), Comma, Sp, Varepsilon, Comma, Sp, F.Id("a")), Eq,
            Op("A"), Underscore, Grp(F.Id("P"), Apos, Comma, Sp, Varepsilon, Apos, Comma, Sp, F.Id("a"), Apos), Sp,
            Leftrightarrow, Sp, F.Id("a"), Eq, F.Id("a"), Apos, Sp, Land, Sp, Forall, Sp, Open, F.Id("e"), Sp, Colon,
            Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("L"), Underscore, Grp(F.Id("e")), Sp, Neq, Sp, D(1), Sp,
            Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, F.Id("P"), Open, F.Id("e"), Close, Eq, F.Id("P"), Apos, Open, F.Id("e"), Close, Sp,
            Land, Sp, Open, F.Id("L"), Underscore, Grp(F.Id("e")), Sp, Neq, Sp, D(2), Sp, Rightarrow, Sp, Varepsilon,
            Underscore, Grp(F.Id("e")), Eq, Varepsilon, Underscore, Grp(F.Id("e")), Apos, Close, Close));

    private static Formula AutomorphismIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("FiniteType"), Close, Open, F.Id("L"), Sp, Colon, Sp,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Open, Forall, Sp, Open, F.Id("e"),
            Comma, Sp, F.Id("f"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("e"), Sp, Neq, Sp,
            F.Id("f"), Sp, Land, Sp, F.Id("L"), Underscore, Grp(F.Id("e")), Eq, D(4), Sp, Rightarrow, Sp, F.Id("L"),
            Underscore, Grp(F.Id("f")), Sp, Neq, Sp, D(2), Sp, Land, Sp, F.Id("L"), Underscore, Grp(F.Id("f")), Sp,
            Neq, Sp, D(4), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, SigmaLower, Sp, Colon, Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("T")),
            Underscore, Grp(F.Id("L")), Close, Close, Comma, SemiSpace, Open, Forall, Sp, Open, F.Id("x"), Comma, Sp,
            F.Id("y"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")), Close, Comma, SemiSpace,
            SigmaLower, Open, F.Id("x"), Close, Sp, Sim, Sp, SigmaLower, Open, F.Id("y"), Close, Sp, Leftrightarrow,
            Sp, F.Id("x"), Sp, Sim, Sp, F.Id("y"), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Quad, Sp, Exists, Sp, Open, F.Id("P"), Sp, Colon, Sp, Op("Perm"), Open, F.Id("I"), Close, Close,
            Open, Varepsilon, Sp, Colon, Sp, F.Id("I"), Sp, To, Sp, OpenBrace, D(1), Comma, Sp, Minus, D(1),
            CloseBrace, Close, Open, F.Id("a"), Sp, Colon, Sp, Mathbb, Grp(F.Id("T")), Underscore, Grp(F.Id("L")),
            Close, Comma, SemiSpace, Open, Forall, Sp, Open, F.Id("e"), Sp, Colon, Sp, F.Id("I"), Close, Comma,
            SemiSpace, F.Id("L"), Underscore, Grp(F.Id("P"), Open, F.Id("e"), Close), Eq, F.Id("L"), Underscore,
            Grp(F.Id("e")), Close, Sp, Land, Sp, SigmaLower, Eq, Op("A"), Underscore, Grp(F.Id("P"), Comma, Sp,
            Varepsilon, Comma, Sp, F.Id("a"))));
}
