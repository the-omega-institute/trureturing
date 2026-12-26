using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices.PadicTree;

internal sealed class LatticeTreeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/Lattices/PadicTree/LatticeTree.";
    private static readonly LibraryNoteRef QuaternionAlgebras =
        LibraryNoteRef.Create("D5/L/Algebra/voight2021quaternion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The classes of lattices in the p-adic plane, taken up to scaling, form a tree; the distance "
        + "between two classes is the valuation of a determinant minus twice the least valuation of a matrix "
        + "entry.",
        H("The tree of lattice classes in the p-adic plane"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(F.Id("p")),
                Text(" be a prime. The field "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))),
                Text(" of "),
                M(F.Id("p")),
                Text("-adic numbers carries the absolute value "),
                M(Lvert, Sp, F.Id("x"), Sp, Rvert, Eq, F.Id("p"), Caret, Grp(Minus, Op("v"), Open, F.Id("x"), Close)),
                Text(", where the valuation "),
                M(Op("v"), Open, F.Id("x"), Close),
                Text(" is the exponent of "),
                M(F.Id("p")),
                Text(" in "),
                M(F.Id("x")),
                Text(". The numbers of absolute value at most one form the ring "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text(" of "),
                M(F.Id("p")),
                Text("-adic integers.")),
            Paragraph(
                Text("A lattice in the plane "),
                M(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2))),
                Text(" is a finitely generated "),
                M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                Text("-submodule that spans the plane. Vectors are written as rows, and matrices act on the "
                    + "right.")),
            Definition("stdLattice", "The standard lattice", StdLatticeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("These are the vectors with integral coordinates."))),
            Definition("mulRight", "Moving a submodule by a matrix", MulRightFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("In particular "),
                    M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2)), F.Id("M")),
                    Text(" consists of the integral combinations of the two rows of "),
                    M(F.Id("M")),
                    Text("."))),
            Definition("matContent", "The content of a matrix", MatContentFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("It is the exponent of the largest power of "),
                    M(F.Id("p")),
                    Text(" that divides all four entries. For the zero matrix the set is unbounded, and the "
                        + "supremum is zero by convention."))),
            Theorem("isLeast_matContent", "The content is the least valuation", IsLeastMatContentFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The minimum is attained at a nonzero entry. The second line restates the "
                        + "definition as an equivalence, which holds because the matrix is not zero."))),
            Definition("PadicLattice", "Lattices in the plane", PadicLatticeFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("Over "),
                    M(Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p"))),
                    Text(" every such submodule has a basis of two vectors."))),
            Definition("homothety", "Lattices up to scaling", HomothetyFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("Two such lattices are called homothetic. This is an equivalence relation."))),
            Definition("LatticeVertex", "The vertices", LatticeVertexFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("A vertex is a class "),
                    M(OpenBracket, Lambda, CloseBracket),
                    Text(" of homothetic lattices."))),
            Definition("latticeGraph", "The graph of lattice classes", LatticeGraphFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("Both inclusions are strict. The relation is symmetric, because "),
                    M(F.Id("p"), Gamma, Sp, Subset, Sp, F.Id("p"), Lambda, Sp, Subset, Sp, Gamma),
                    Text(". The graph is written "),
                    M(Op("T"), Underscore, Grp(F.Id("p"))),
                    Text("."))),
            Definition("vertexOf", "The vertex of a matrix", VertexOfFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("An invertible matrix gives the class of the lattice spanned by its rows. Singular "
                        + "matrices receive an arbitrary value."))),
            Definition("rootVertex", "The root", RootVertexFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The root is the class of the standard lattice."))),
            Definition("translate", "Invertible matrices act on the graph", TranslateFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("Multiplication by "),
                    M(F.Id("N")),
                    Text(" preserves scaling and strict inclusion. So "),
                    M(Op("g"), Underscore, Grp(F.Id("N"))),
                    Text(" is an automorphism of the graph, with inverse "),
                    M(Op("g"), Underscore, Grp(F.Id("N"), Caret, Grp(Minus, D(1)))),
                    Text("."))),
            Theorem("isTree_latticeGraph", "The lattice classes form a tree", IsTreeLatticeGraphFormula(), AssessedProvenance.FromLiterature(QuaternionAlgebras),
                Paragraph(
                    Text("This graph is the Bruhat–Tits tree of "),
                    M(
                        Op("GL"), Underscore, Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")),
                        Close),
                    Text(". The first lines say that it is a tree and that every vertex comes from an "
                        + "invertible matrix. The last lines describe the action of invertible matrices, "
                        + "which is a right action and preserves distances.")),
                Paragraph(
                    Text("The distance formula says how far two lattices are from each other. In suitable "
                        + "coordinates the matrix "),
                    M(F.Id("NM"), Caret, Grp(Minus, D(1))),
                    Text(" is diagonal with entries "),
                    M(F.Id("p"), Caret, Grp(F.Id("e"))),
                    Text(" and "),
                    M(F.Id("p"), Caret, Grp(F.Id("f"))),
                    Text(", where "),
                    M(F.Id("e"), Sp, Leq, Sp, F.Id("f")),
                    Text(". Then the determinant has valuation "),
                    M(F.Id("e"), Plus, F.Id("f")),
                    Text(", the content is "),
                    M(F.Id("e")),
                    Text(", and the distance is "),
                    M(F.Id("f"), Minus, F.Id("e")),
                    Text(".")),
                Paragraph(
                    Text("For the proof consider the function that sends "),
                    M(Op("vert"), Open, F.Id("M"), Close),
                    Text(" to "),
                    M(
                        Op("v"), Open, Op("det"), Open, F.Id("M"), Close, Close, Minus, D(2), Op("c"), Open,
                        F.Id("M"), Close),
                    Text(". It does not change when "),
                    M(F.Id("M")),
                    Text(" is scaled, and it satisfies the conditions of a level function in "),
                    Ref("D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.isLevel_iff"),
                    Text(". So the graph is a tree and the function is the distance from the root. The "
                        + "action of "),
                    M(F.Id("M"), Caret, Grp(Minus, D(1))),
                    Text(" moves any vertex "),
                    M(Op("vert"), Open, F.Id("M"), Close),
                    Text(" to the root, which gives the general formula."))))));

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
        "padic-lattice-tree-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula StdLatticeFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Comma, SemiSpace, Mathbb, Grp(F.Id("Z")),
            Underscore, Grp(F.Id("p")), Caret, Grp(D(2)), Eq, OpenBrace, Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
            Sp, InMacro, Sp, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2)), Sp, Mid, Sp, Lvert,
            Sp, F.Id("x"), Sp, Rvert, Sp, Leq, Sp, D(1), Sp, Land, Sp, Lvert, Sp, F.Id("y"), Sp, Rvert, Sp, Leq, Sp,
            D(1), CloseBrace));

    private static Formula MulRightFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, F.Id("N"), Sp, Colon, Sp, Op("Mat"),
            Underscore, Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Open,
            Lambda, Sp, Colon, Sp, Op("Submodule"), Open, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Comma,
            Sp, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2)), Close, Close, Comma, SemiSpace,
            Lambda, Sp, F.Id("N"), Eq, OpenBrace, F.Id("yN"), Sp, Mid, Sp, F.Id("y"), Sp, InMacro, Sp, Lambda,
            CloseBrace));

    private static Formula MatContentFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, F.Id("M"), Sp, Colon, Sp, Op("Mat"),
            Underscore, Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Comma),
        Row(
            Quad, Sp, Op("c"), Open, F.Id("M"), Close, Eq, Op("sup"), OpenBrace, F.Id("c"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, Mid, Sp, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp, OpenBrace,
            D(0), Comma, Sp, D(1), CloseBrace, Close, Comma, SemiSpace, Lvert, Sp, F.Id("M"), Underscore,
            Grp(F.Id("ij")), Sp, Rvert, Sp, Leq, Sp, F.Id("p"), Caret, Grp(Minus, F.Id("c")), CloseBrace));

    private static Formula IsLeastMatContentFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, F.Id("M"), Sp, Colon, Sp, Op("Mat"),
            Underscore, Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Comma,
            SemiSpace, F.Id("M"), Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("c"), Open, F.Id("M"), Close, Eq, Op("min"), OpenBrace, Op("v"), Open, F.Id("M"), Underscore,
            Grp(F.Id("ij")), Close, Sp, Mid, Sp, F.Id("i"), Comma, Sp, F.Id("j"), Sp, InMacro, Sp, OpenBrace, D(0),
            Comma, Sp, D(1), CloseBrace, Comma, SemiSpace, F.Id("M"), Underscore, Grp(F.Id("ij")), Sp, Neq, Sp, D(0),
            CloseBrace),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, F.Id("c"), Sp, Leq, Sp, Op("c"), Open, F.Id("M"), Close, Sp, Leftrightarrow, Sp, Forall, Sp,
            Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close,
            Comma, SemiSpace, Lvert, Sp, F.Id("M"), Underscore, Grp(F.Id("ij")), Sp, Rvert, Sp, Leq, Sp, F.Id("p"),
            Caret, Grp(Minus, F.Id("c"))));

    private static Formula PadicLatticeFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Comma, SemiSpace, Op("Lat"), Underscore,
            Grp(F.Id("p")), Eq, OpenBrace, Lambda, Sp, Colon, Sp, Op("Submodule"), Open, Mathbb, Grp(F.Id("Z")),
            Underscore, Grp(F.Id("p")), Comma, Sp, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Caret,
            Grp(D(2)), Close, Sp, Mid, Sp, Op("FinitelyGenerated"), Open, Lambda, Close, Sp, Land, Sp, Op("Span"),
            Underscore, Grp(Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p"))), Open, Lambda, Close, Eq, Mathbb,
            Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Caret, Grp(D(2)), CloseBrace));

    private static Formula HomothetyFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, Lambda, Comma, Sp, Gamma, Sp, Colon, Sp,
            Op("Lat"), Underscore, Grp(F.Id("p")), Close, Comma, SemiSpace, Lambda, Sp, Sim, Sp, Gamma, Sp,
            Leftrightarrow, Sp, Exists, Sp, Open, F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Q")), Underscore,
            Grp(F.Id("p")), Close, Comma, SemiSpace, F.Id("c"), Sp, Neq, Sp, D(0), Sp, Land, Sp, Gamma, Eq, F.Id("c"),
            Lambda));

    private static Formula LatticeVertexFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Comma, SemiSpace, Op("Vert"), Underscore,
            Grp(F.Id("p")), Eq, Op("Lat"), Underscore, Grp(F.Id("p")), Sp, Slash, Sp, Sim));

    private static Formula LatticeGraphFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, F.Id("v"), Comma, Sp, F.Id("w"), Sp,
            Colon, Sp, Op("Vert"), Underscore, Grp(F.Id("p")), Close, Comma, SemiSpace, Op("Adj"), Underscore,
            Grp(Op("T"), Underscore, Grp(F.Id("p"))), Open, F.Id("v"), Comma, Sp, F.Id("w"), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Exists, Sp, Open, Lambda, Comma, Sp, Gamma, Sp, Colon, Sp, Op("Lat"), Underscore,
            Grp(F.Id("p")), Close, Comma, SemiSpace, OpenBracket, Lambda, CloseBracket, Eq, F.Id("v"), Sp, Land, Sp,
            OpenBracket, Gamma, CloseBracket, Eq, F.Id("w"), Sp, Land, Sp, F.Id("p"), Lambda, Sp, Subset, Sp, Gamma,
            Sp, Land, Sp, Gamma, Sp, Subset, Sp, Lambda));

    private static Formula VertexOfFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, F.Id("M"), Sp, Colon, Sp, Op("Mat"),
            Underscore, Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Comma),
        Row(
            Quad, Sp, Open, Op("det"), Open, F.Id("M"), Close, Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp, Op("vert"),
            Open, F.Id("M"), Close, Eq, OpenBracket, Mathbb, Grp(F.Id("Z")), Underscore, Grp(F.Id("p")), Caret,
            Grp(D(2)), F.Id("M"), CloseBracket, Close, Sp, Land, Sp, Open, Op("det"), Open, F.Id("M"), Close, Eq,
            D(0), Sp, Rightarrow, Sp, Op("vert"), Open, F.Id("M"), Close, Eq, OpenBracket, Mathbb, Grp(F.Id("Z")),
            Underscore, Grp(F.Id("p")), Caret, Grp(D(2)), CloseBracket, Close));

    private static Formula RootVertexFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Comma, SemiSpace, F.Id("o"), Underscore,
            Grp(F.Id("p")), Eq, Op("vert"), Open, D(1), Close));

    private static Formula TranslateFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Open, F.Id("N"), Sp, Colon, Sp, Op("GL"),
            Underscore, Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Open,
            Lambda, Sp, Colon, Sp, Op("Lat"), Underscore, Grp(F.Id("p")), Close, Comma, SemiSpace, Op("g"),
            Underscore, Grp(F.Id("N")), Open, OpenBracket, Lambda, CloseBracket, Close, Eq, OpenBracket, Lambda, Sp,
            F.Id("N"), CloseBracket));

    private static Formula IsTreeLatticeGraphFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("p"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, OpenBracket, Op("Fact"), Open,
            Op("Prime"), Open, F.Id("p"), Close, Close, CloseBracket, Comma, SemiSpace, Op("Tree"), Open, Op("T"),
            Underscore, Grp(F.Id("p")), Close),
        Row(
            Land, Sp, Open, Forall, Sp, Open, F.Id("v"), Sp, Colon, Sp, Op("Vert"), Underscore, Grp(F.Id("p")), Close,
            Comma, SemiSpace, Exists, Sp, Open, F.Id("M"), Sp, Colon, Sp, Op("Mat"), Underscore, Grp(D(2)), Open,
            Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Comma, SemiSpace, Op("det"), Open,
            F.Id("M"), Close, Sp, Neq, Sp, D(0), Sp, Land, Sp, Op("vert"), Open, F.Id("M"), Close, Eq, F.Id("v"),
            Close),
        Row(
            Land, Sp, Open, Forall, Sp, Open, F.Id("M"), Comma, Sp, F.Id("N"), Sp, Colon, Sp, Op("Mat"), Underscore,
            Grp(D(2)), Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Comma, SemiSpace,
            Op("det"), Open, F.Id("M"), Close, Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp, Op("det"), Open, F.Id("N"),
            Close, Sp, Neq, Sp, D(0), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("dist"), Underscore, Grp(Op("T"), Underscore, Grp(F.Id("p"))), Open, Op("vert"), Open,
            F.Id("M"), Close, Comma, Sp, Op("vert"), Open, F.Id("N"), Close, Close, Eq, Op("v"), Open, Op("det"),
            Open, F.Id("NM"), Caret, Grp(Minus, D(1)), Close, Close, Minus, D(2), Op("c"), Open, F.Id("NM"), Caret,
            Grp(Minus, D(1)), Close, Close),
        Row(
            Land, Sp, Forall, Sp, Open, F.Id("N"), Sp, Colon, Sp, Op("GL"), Underscore, Grp(D(2)), Open, Mathbb,
            Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("M"), Sp, Colon, Sp, Op("Mat"), Underscore, Grp(D(2)), Open,
            Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Comma, SemiSpace, Op("det"), Open,
            F.Id("M"), Close, Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp, Op("g"), Underscore, Grp(F.Id("N")), Open,
            Op("vert"), Open, F.Id("M"), Close, Close, Eq, Op("vert"), Open, F.Id("MN"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("M"), Sp, Colon, Sp, Op("GL"), Underscore, Grp(D(2)),
            Open, Mathbb, Grp(F.Id("Q")), Underscore, Grp(F.Id("p")), Close, Close, Open, F.Id("v"), Sp, Colon, Sp,
            Op("Vert"), Underscore, Grp(F.Id("p")), Close, Comma, SemiSpace, Op("g"), Underscore, Grp(F.Id("N")),
            Open, Op("g"), Underscore, Grp(F.Id("M")), Open, F.Id("v"), Close, Close, Eq, Op("g"), Underscore,
            Grp(F.Id("MN")), Open, F.Id("v"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("v"), Comma, Sp, F.Id("w"), Sp, Colon, Sp, Op("Vert"),
            Underscore, Grp(F.Id("p")), Close, Comma, SemiSpace, Op("dist"), Underscore, Grp(Op("T"), Underscore,
            Grp(F.Id("p"))), Open, Op("g"), Underscore, Grp(F.Id("N")), Open, F.Id("v"), Close, Comma, Sp, Op("g"),
            Underscore, Grp(F.Id("N")), Open, F.Id("w"), Close, Close, Eq, Op("dist"), Underscore, Grp(Op("T"),
            Underscore, Grp(F.Id("p"))), Open, F.Id("v"), Comma, Sp, F.Id("w"), Close, Close));
}
