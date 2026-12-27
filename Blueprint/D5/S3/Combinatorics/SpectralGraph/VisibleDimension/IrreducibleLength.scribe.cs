using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.VisibleDimension;

internal sealed class IrreducibleLengthDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/IrreducibleLength.";

    private static LibraryNoteRef OrbitSource =>
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/criscuolokwokmowshowitztortora1980group");

    private static readonly Formula
        f = F.Id("f"), G = F.Id("G"), g = F.Id("g"), I = F.Id("I"), i = F.Id("i"), K = F.Id("K"),
        U = F.Id("U"), v = F.Id("v"), x = F.Id("x"), Y = F.Id("Y"), y = F.Id("y"), z = F.Id("z");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a transitive group action the visible dimensions of invariant real symmetric matrices are "
        + "exactly the integers from one to the number of irreducible real summands of the permutation "
        + "representation.",
        H("The Range of the Visible Dimension under a Group Action"),
        Blocks(
            Paragraph(Text("Let a group G act on a finite set Y. A matrix K with rows and columns indexed by Y is "
                + "invariant if K(g x, g y) = K(x,y) for all g, x and y. Its visible dimension v_y(K) at a "
                + "vertex y is the dimension of the span of delta_y, K delta_y, K^2 delta_y and so on. This "
                + "section determines which values it can take when the group is prescribed.")),
            Paragraph(Text("The group acts on R^Y by moving coordinates. A subspace that is mapped to itself by all of "
                + "G is a subrepresentation, and Sub_G(R^Y) is the set of all of them. A nonzero "
                + "subrepresentation is irreducible if it contains no other subrepresentation except zero. "
                + "R^Y is a direct sum of irreducible subrepresentations. The number of summands does not "
                + "depend on the decomposition and is written l(G,Y).")),
            Paragraph(Text("For the rotations of a regular polygon with n corners the number l(G,Y) is n/2 + 1, "
                + "rounded down. For the group of all permutations of at least two points it is two, the "
                + "summands being the constant vectors and the vectors with sum zero.")),
            Definition("permutation-representation", "permRep",
                "The permutation representation",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", Y), CloseBracket,
                        OpenBracket, Fn("MulAction", G, Y), CloseBracket, Open, g, Colon, G, Close, Open, f,
                        Colon, Sup(Reals, Y), Close, Open, y, Colon, Y, Close, Comma, SemiSpace, Open, Pi, Open,
                        g, Close, f, Close, Open, y, Close, Eq, f, Open, Sup(g, Seq(Minus, D(1))), Cdot, Sp, y,
                        Close)),
                "The operator pi(g) preserves the inner product and sends delta_y to delta at g y."),
            Definition("irreducible-length", "irrLength",
                "The number of irreducible real summands",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", Y), CloseBracket,
                        OpenBracket, Fn("MulAction", G, Y), CloseBracket, Comma, SemiSpace, Ell, Open, G, Comma,
                        Y, Close, Eq, Sub(Op("length"), Seq(Reals, OpenBracket, G, CloseBracket)), Open,
                        Sup(Reals, Y), Close)),
                "This is the length of R^Y as a module over the group algebra R[G], that is, the number "
                    + "of steps in a longest strictly increasing chain of subrepresentations. The first "
                    + "theorem below identifies it with the number of irreducible summands."),
            Theorem("irreducible-decomposition", "irreducible_decomposition",
                "Decomposition into irreducible representations",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", Y), CloseBracket,
                        OpenBracket, Fn("MulAction", G, Y), CloseBracket, Comma),
                    Indent(Open, Exists, Sp, U, Colon, Fn("Fin", Seq(Ell, Open, G, Comma, Y, Close)), To, Sp,
                        Sub(Op("Sub"), G), Open, Sup(Reals, Y), Close, Comma, SemiSpace, Sup(Reals, Y),
                        Say("is", "the", "direct", "sum", "of", "the"), Sub(U, i), Sp, Land, Open, Forall, Sp,
                        i, Sp, InMacro, Sp, Fn("Fin", Seq(Ell, Open, G, Comma, Y, Close)), Comma, SemiSpace,
                        Sub(U, i), Say("is", "irreducible"), Close, Close),
                    Indent(Land, Open, Forall, Open, I, Colon, Op("Type"), Close, OpenBracket, Fn("DecidableEq",
                        I), CloseBracket, Open, U, Colon, I, To, Sp, Sub(Op("Sub"), G), Open, Sup(Reals, Y),
                        Close, Close, Comma),
                    Indent(Indent(Sup(Reals, Y), Say("is", "the", "direct", "sum", "of", "the"), Sub(U, i), Sp,
                        Land, Open, Forall, Sp, i, Sp, InMacro, Sp, I, Comma, SemiSpace, Sub(U, i), Say("is",
                        "irreducible"), Close, Rightarrow)),
                    Indent(Indent(I, Say("is", "finite"), Sp, Land, Sp, Lvert, Sp, I, Rvert, Eq, Ell, Open, G,
                        Comma, Y, Close, Close))), AssessedProvenance.FromRepo(),
                "The orthogonal complement of a subrepresentation is again a subrepresentation, so R^Y "
                    + "can be split until all pieces are irreducible. The number of pieces is the length of "
                    + "the module, by the Jordan-Hoelder theorem. The group may be infinite, because only its "
                    + "action on the finite set Y matters."),
            Theorem("range-of-visible-dimension", "range_visibleDim",
                "All values up to the length occur",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", Y), CloseBracket,
                        OpenBracket, Fn("MulAction", G, Y), CloseBracket, OpenBracket, Fn("DecidableEq", Y),
                        CloseBracket, Comma),
                    Indent(Open, G, Say("acts", "transitively", "on"), Y, Close, Rightarrow, Sp, Forall, Sp, y,
                        Sp, InMacro, Sp, Y, Comma),
                    Indent(OpenBrace, Sub(v, y), Open, K, Close, Mid, Sp, K, Sp, InMacro, Sp, Sup(Reals, Seq(Y,
                        Times, Sp, Y)), Comma, SemiSpace, Open, Forall, Sp, x, Comma, z, Sp, InMacro, Sp, Y,
                        Comma, SemiSpace, K, Open, x, Comma, z, Close, Eq, K, Open, z, Comma, x, Close, Close,
                        Comma, SemiSpace, Open, Forall, Sp, g, Sp, InMacro, Sp, G, Comma, SemiSpace, Forall, Sp,
                        x, Comma, z, Sp, InMacro, Sp, Y, Comma, SemiSpace, K, Open, g, Cdot, Sp, x, Comma, g,
                        Cdot, Sp, z, Close, Eq, K, Open, x, Comma, z, Close, Close, CloseBrace),
                    Indent(Eq, OpenBrace, v, Sp, InMacro, Sp, Naturals, Sp, Mid, Sp, D(1), Leq, Sp, v, Leq, Sp,
                        Ell, Open, G, Comma, Y, Close, CloseBrace)), AssessedProvenance.FromRepo(),
                "For an invariant symmetric matrix the eigenspaces are subrepresentations, orthogonal "
                    + "to each other, and v_y(K) is their number. It is at least one and at most l(G,Y). In "
                    + "the other direction, take an orthogonal decomposition into irreducible "
                    + "subrepresentations and let K act on each piece as multiplication by a number. Choosing "
                    + "these numbers with exactly v different values gives an invariant symmetric matrix with "
                    + "visible dimension v.",
                "The action has to be transitive. Let all permutations of three points act on these "
                    + "points and on a fourth point that stays fixed. There are three irreducible summands, "
                    + "but the vectors K^j delta_y for the fixed point y are constant on the three other "
                    + "points, so y sees at most two dimensions. This example was checked by hand and is not "
                    + "compiled in Lean."),
            Theorem("orbit-bound", "visibleDim_le_card_orbits",
                "A vertex sees at most as many dimensions as its stabiliser has orbits",
                Rows(
                    Seq(Forall, Open, G, Colon, Op("Type"), Close, OpenBracket, Fn("Group", G), CloseBracket,
                        Open, Y, Colon, Op("Type"), Close, OpenBracket, Fn("Fintype", Y), CloseBracket,
                        OpenBracket, Fn("MulAction", G, Y), CloseBracket, OpenBracket, Fn("DecidableEq", Y),
                        CloseBracket, Open, K, Colon, Sup(Reals, Seq(Y, Times, Sp, Y)), Close, Comma),
                    Indent(Open, Forall, Sp, g, Sp, InMacro, Sp, G, Comma, SemiSpace, Forall, Sp, x, Comma, z,
                        Sp, InMacro, Sp, Y, Comma, SemiSpace, K, Open, g, Cdot, Sp, x, Comma, g, Cdot, Sp, z,
                        Close, Eq, K, Open, x, Comma, z, Close, Close, Rightarrow),
                    Indent(Forall, Sp, y, Sp, InMacro, Sp, Y, Comma, SemiSpace, Sub(v, y), Open, K, Close, Leq,
                        Sp, Lvert, Sp, Y, Slash, Sub(G, y), Rvert, Comma, Quad, Sp, Sub(G, y), Eq, OpenBrace, g,
                        Sp, InMacro, Sp, G, Sp, Mid, Sp, g, Cdot, Sp, y, Eq, y, CloseBrace)), AssessedProvenance.FromRepo(OrbitSource),
                "Y/G_y is the set of orbits of the stabiliser of y. The stabiliser fixes delta_y and "
                    + "commutes with K, so every vector K^j delta_y is constant on its orbits. The functions "
                    + "with this property form a space whose dimension is the number of orbits. Neither "
                    + "transitivity nor symmetry of K is assumed.",
                "For the adjacency matrix of a graph and a transitive group of automorphisms, "
                    + "Criscuolo, Kwok, Mowshowitz and Tortora proved in 1980 that the degree of the minimal "
                    + "polynomial is at most the number of orbits of a point stabiliser.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(),
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Sub(Formula value, Formula index) => Seq(value, Underscore, Grp(index));

    private static Formula Sup(Formula value, Formula exponent) => Seq(value, Caret, Grp(exponent));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) }), Sp]));

    private static Formula Indent(params Formula[] parts) => Seq(Quad, Sp, Seq(parts));
}
