using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations.RationalAxisProducts;

internal sealed class LatticeGraphDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Rotations/RationalAxisProducts/LatticeGraph.";
    private static readonly LibraryNoteRef TreeOfLattices =
        LibraryNoteRef.Create("D5/L/LieTheory/francmasdeu2014fundamental");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In the graph of quaternion lattices over the p-adic numbers a primitive integer quaternion moves "
        + "the standard vertex by the exponent of p in its norm.",
        H("Distances between quaternion lattices"),
        Blocks(
            Paragraph(
                Text("A quaternion is a sum "),
                M(F.Id("a"), Plus, F.Id("bi"), Plus, F.Id("cj"), Plus, F.Id("dk")),
                Text(", where "),
                M(
                    F.Id("i"), Caret, Grp(D(2)), Eq, F.Id("j"), Caret, Grp(D(2)), Eq, F.Id("k"), Caret, Grp(D(2)), Eq,
                    Minus, D(1)),
                Text(" and "),
                M(F.Id("ij"), Eq, F.Id("k"), Eq, Minus, F.Id("ji")),
                Text(". Its norm "),
                M(
                    Op("N"), Open, F.Id("q"), Close, Eq, F.Id("a"), Caret, Grp(D(2)), Plus, F.Id("b"), Caret,
                    Grp(D(2)), Plus, F.Id("c"), Caret, Grp(D(2)), Plus, F.Id("d"), Caret, Grp(D(2))),
                Text(" is multiplicative. The set "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Close),
                Text(" consists of the quaternions with rational coordinates and "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Close),
                Text(" of those with integer coordinates.")),
            Paragraph(
                Text("Fix a prime "),
                M(F.Id("p")),
                Text(". Two integers are close to each other in the "),
                M(F.Id("p")),
                Text("-adic sense when their difference is divisible by a high power of "),
                M(F.Id("p")),
                Text(". The field "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" is the completion of the rational numbers for this distance, and "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text(" is the ring of "),
                M(F.Id("p")),
                Text("-adic integers inside it. The quaternions with coordinates in "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text(" form the lattice "),
                M(
                    F.Id("L"), Eq, Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")),
                    Close),
                Text(" in the four-dimensional space "),
                M(Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close),
                Text(".")),
            Paragraph(
                Text("For an invertible quaternion "),
                M(F.Id("g")),
                Text(" over "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" the set "),
                M(
                    F.Id("gL"), Eq, OpenBrace, F.Id("gz"), Sp, Mid, Sp, F.Id("z"), Sp, InMacro, Sp, F.Id("L"),
                    CloseBrace),
                Text(" is again a lattice. Two lattices are called homothetic when one is a multiple of the "
                    + "other by a nonzero number in "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(". The homothety class of "),
                M(F.Id("gL")),
                Text(" is written "),
                M(Langle, Sp, F.Id("gL"), Sp, Rangle),
                Text(", the set of these classes is "),
                M(F.Id("V"), Underscore, Grp(F.Id("p"))),
                Text(", and "),
                M(F.Id("v"), Underscore, Grp(F.Id("p")), Eq, Langle, Sp, F.Id("L"), Sp, Rangle),
                Text(" is the standard class.")),
            Paragraph(
                Text("The classes in "),
                M(F.Id("V"), Underscore, Grp(F.Id("p"))),
                Text(" are the vertices of a graph. Two of them are joined when one lattice can be scaled to "
                    + "lie strictly between the other lattice and its multiple by "),
                M(F.Id("p")),
                Text(". For lattices in the plane "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2))),
                Text(" the same rule defines the Bruhat-Tits tree, in which every vertex has "),
                M(F.Id("p"), Plus, D(1)),
                Text(" neighbours. For odd "),
                M(F.Id("p")),
                Text(" the ring of quaternions over "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" is isomorphic to the ring of matrices with two rows and two columns. For "),
                M(F.Id("p"), Eq, D(2)),
                Text(" every nonzero quaternion over "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" is invertible.")),
            Definition("LatticeAdj", "Lattices between a lattice and its multiple", LatticeAdjFormula(), AssessedProvenance.FromRepo(TreeOfLattices),
                Paragraph(
                    Text("Both inclusions are strict. The same condition for lattices in the plane is used "
                        + "by Franc and Masdeu, Computing fundamental domains for the Bruhat-Tits tree, "
                        + "Section 2.1."))),
            Definition("latticeGraph", "The graph of lattice classes", LatticeGraphFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The edges have no direction."))),
            Theorem("connected_and_dist", "The distance formula", ConnectedAndDistFormula(), AssessedProvenance.FromRepo(TreeOfLattices),
                Paragraph(
                    Text("The distance "),
                    M(Op("d")),
                    Text(" is the smallest number of edges of a path, and "),
                    M(Op("v"), Underscore, Grp(F.Id("p")), Open, F.Id("n"), Close),
                    Text(" is the exponent of the prime "),
                    M(F.Id("p")),
                    Text(" in the integer "),
                    M(F.Id("n")),
                    Text(". The class "),
                    M(OpenBracket, F.Id("q"), CloseBracket, Sp, Cdot, Sp, F.Id("v"), Underscore, Grp(F.Id("p"))),
                    Text(" is the class of "),
                    M(
                        F.Id("q"), Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")),
                        Close),
                    Text(", and primitive means that the coordinates of "),
                    M(F.Id("q")),
                    Text(" have no common factor. For "),
                    M(F.Id("p"), Eq, D(3)),
                    Text(" the quaternion "),
                    M(D(1), Plus, F.Id("i"), Plus, F.Id("j")),
                    Text(" moves "),
                    M(F.Id("v"), Underscore, Grp(D(3))),
                    Text(" to a neighbour. The quaternion "),
                    M(D(3), Plus, D(2), F.Id("i"), Plus, D(4), F.Id("j"), Minus, D(4), F.Id("k")),
                    Text(" of norm "),
                    M(D(4, 5)),
                    Text(" moves it to distance "),
                    M(D(2)),
                    Text(".")),
                Paragraph(
                    Text("A path of the stated length is obtained by splitting off factors of norm "),
                    M(F.Id("p")),
                    Text(", which exist by "),
                    Ref("D5/S3/Geometry/Rotations/RationalAxisProducts/PrimeNormFactors.prime_dvd_normSq_iff"),
                    Text(". For the other inequality choose a representative of each class whose coordinates "
                        + "lie in "),
                    M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                    Text(" and are not all divisible by "),
                    M(F.Id("p")),
                    Text(". Along an edge the exponent of "),
                    M(F.Id("p")),
                    Text(" in the norm of this representative changes by at most "),
                    M(D(1)),
                    Text(".")),
                Paragraph(
                    Text("The graph is connected because every class has the form "),
                    M(OpenBracket, F.Id("q"), CloseBracket, Sp, Cdot, Sp, F.Id("v"), Underscore, Grp(F.Id("p"))),
                    Text(" for some integer quaternion "),
                    M(F.Id("q")),
                    Text(". This follows from the density of the rational numbers in "),
                    M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                    Text(".")),
                Paragraph(
                    Text("For lattices in the plane the distance formula is a standard property of the "
                        + "Bruhat-Tits tree. The theorem does not assert that the graph has no cycles or that "
                        + "every vertex has "),
                    M(F.Id("p"), Plus, D(1)),
                    Text(" neighbours. For "),
                    M(F.Id("p"), Eq, D(2)),
                    Text(" all distances from "),
                    M(F.Id("v"), Underscore, Grp(D(2))),
                    Text(" are at most "),
                    M(D(2)),
                    Text(", because the norm of a primitive integer quaternion is not divisible by "),
                    M(D(8)),
                    Text("."))))));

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
        "lattice-graph-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula LatticeAdjFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Comma, Sp,
            F.Id("y"), Sp, InMacro, Sp, F.Id("V"), Underscore, Grp(F.Id("p")), Close, Comma, SemiSpace, Op("prime"),
            Open, F.Id("p"), Close, Sp, Rightarrow, Sp, Open, F.Id("E"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
            Sp, Leftrightarrow),
        Row(
            Quad, Sp, Exists, Sp, Open, F.Id("g"), Comma, Sp, F.Id("h"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("H")),
            Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Caret, Grp(Times), Close, Comma,
            SemiSpace, F.Id("x"), Eq, Langle, Sp, F.Id("g"), Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")),
            Underscore, Grp(F.Id("p")), Close, Sp, Rangle, Sp, Land, Sp, F.Id("y"), Eq, Langle, Sp, F.Id("h"), Mathbb,
            Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close, Sp, Rangle),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, F.Id("pg"), Mathbb, Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")),
            Underscore, Grp(F.Id("p")), Close, Sp, Subset, Sp, F.Id("h"), Mathbb, Grp(F.Id("H")), Open, Mathbb,
            Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close, Sp, Land, Sp, F.Id("h"), Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close, Sp, Subset, Sp, F.Id("g"), Mathbb,
            Grp(F.Id("H")), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Close, Close));

    private static Formula LatticeGraphFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("x"), Comma, Sp,
            F.Id("y"), Sp, InMacro, Sp, F.Id("V"), Underscore, Grp(F.Id("p")), Close, Comma, SemiSpace, Op("prime"),
            Open, F.Id("p"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Op("Joined"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close, Sp, Leftrightarrow, Sp,
            F.Id("E"), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close, Sp, Lor, Sp, F.Id("E"), Open, F.Id("y"), Comma,
            Sp, F.Id("x"), Close, Close));

    private static Formula ConnectedAndDistFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("prime"),
            Open, F.Id("p"), Close, Sp, Rightarrow, Sp, Op("Connected"), Open, F.Id("V"), Underscore, Grp(F.Id("p")),
            Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("q"), Sp, Colon, Sp, Mathbb, Grp(F.Id("H")), Open,
            Mathbb, Grp(F.Id("Z")), Close, Close, Comma, SemiSpace, Op("Primitive"), Open, F.Id("q"), Close, Sp,
            Rightarrow, Sp, Op("d"), Open, F.Id("v"), Underscore, Grp(F.Id("p")), Comma, Sp, OpenBracket, F.Id("q"),
            CloseBracket, Sp, Cdot, Sp, F.Id("v"), Underscore, Grp(F.Id("p")), Close, Eq, Op("v"), Underscore,
            Grp(F.Id("p")), Open, Op("N"), Open, F.Id("q"), Close, Close, Close));
}
