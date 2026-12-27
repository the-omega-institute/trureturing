using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.PlaneClosedLie;

internal sealed class ClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Algebra/PlaneClosedLie/Classification.";

    private static readonly LibraryNoteRef Cantor =
        LibraryNoteRef.Create("D5/L/LieTheory/cantorjezernikzozaya2025twogeneration");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In three-space with the cross product, any two vectors together with their product span a "
            + "space that is closed under the product. All Lie algebras with this property are "
            + "determined, in every dimension and over every field in which three is invertible.",
        H("Lie algebras in which every plane closes up after one bracket"),
        Blocks(
            Paragraph(
                Text("Take two elements "),
                M(F.Id("X")),
                Text(" and "),
                M(F.Id("Y")),
                Text(" of a Lie algebra "),
                M(F.Id("L")),
                Text(" over a field "),
                M(F.Id("K")),
                Text(". The span of "),
                M(F.Id("X")),
                Text(", "),
                M(F.Id("Y")),
                Text(" and "),
                M(OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket),
                Text(" is the first candidate for a subalgebra that contains both. In three-space with "
                    + "the cross product it always is one. In most Lie algebras it is not, because "),
                M(
                    OpenBracket, F.Id("X"), Comma, OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket,
                    CloseBracket),
                Text(" leads out of it. The question is in which Lie algebras this span is a subalgebra "
                    + "for all "),
                M(F.Id("X")),
                Text(" and "),
                M(F.Id("Y")),
                Text(".")),
            Definition("plane-closed-planeclosed",
                "PlaneClosed", "Plane-closed Lie algebras",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace,
                        OpenBracket, Op("Field"), Open, F.Id("K"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieAlgebra"), Open, F.Id("K"), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(1,
                        Op("PlaneClosed"), Open, F.Id("K"), Comma, F.Id("L"), Close, Sp, Leftrightarrow, Sp,
                        Forall, Open, F.Id("X"), Comma, F.Id("Y"), Colon, F.Id("L"), Close, Comma, SemiSpace,
                        Exists, Open, F.Id("S"), Colon, Op("LieSubalgebra"), Open, F.Id("K"), Comma, F.Id("L"),
                        Close, Close, Comma, SemiSpace, F.Id("S"), Eq, Op("span"), Open, F.Id("K"), Comma,
                        OpenBrace, F.Id("X"), Comma, F.Id("Y"), Comma, OpenBracket, F.Id("X"), Comma, F.Id("Y"),
                        CloseBracket, CloseBrace, Close)),
                Paragraph(
                    Text("In an abelian Lie algebra the bracket "),
                    M(OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket),
                    Text(" is zero and every subspace is a subalgebra, so abelian Lie algebras are "
                        + "plane-closed. The same is true when all double brackets vanish."))),
            Definition("plane-closed-isthreedimensionalsimple",
                "IsThreeDimensionalSimple", "The three-dimensional algebras",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace,
                        OpenBracket, Op("Field"), Open, F.Id("K"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieAlgebra"), Open, F.Id("K"), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(0, Forall, Open, Alpha, Comma, Beta, Colon, F.Id("K"), Close, Comma),
                    Row(1,
                        Op("IsThreeDimensionalSimple"), Open, F.Id("K"), Comma, F.Id("L"), Comma, Alpha, Comma,
                        Beta, Close, Sp, Leftrightarrow, Sp, Alpha, Sp, Neq, Sp, D(0), Sp, Land, Sp, Beta, Sp,
                        Neq, Sp, D(0), Sp, Land, Sp, Exists, Open, F.Id("b"), Colon, Op("Basis"), Open,
                        Op("Fin"), Open, D(3), Close, Comma, F.Id("K"), Comma, F.Id("L"), Close, Close, Comma),
                    Row(2,
                        OpenBracket, F.Id("b"), Underscore, Grp(D(0)), Comma, F.Id("b"), Underscore, Grp(D(1)),
                        CloseBracket, Eq, F.Id("b"), Underscore, Grp(D(2)), Sp, Land, Sp, OpenBracket,
                        F.Id("b"), Underscore, Grp(D(1)), Comma, F.Id("b"), Underscore, Grp(D(2)), CloseBracket,
                        Eq, Alpha, Sp, F.Id("b"), Underscore, Grp(D(0)), Sp, Land, Sp, OpenBracket, F.Id("b"),
                        Underscore, Grp(D(2)), Comma, F.Id("b"), Underscore, Grp(D(0)), CloseBracket, Eq, Beta,
                        Sp, F.Id("b"), Underscore, Grp(D(1)))),
                Paragraph(
                    Text("For "),
                    M(Alpha, Eq, Beta, Eq, D(1)),
                    Text(" these are the rules of the cross product. Such an algebra is spanned by its "
                        + "brackets. It is therefore simple, because a Lie algebra of dimension one or "
                        + "two is never spanned by its brackets. Conversely, every three-dimensional Lie "
                        + "algebra that is spanned by its brackets has a basis of this form. The numbers "),
                    M(Alpha),
                    Text(" and "),
                    M(Beta),
                    Text(" depend on the basis."))),
            Theorem("plane-closed-planeclosed-tfae",
                "planeClosed_tfae", "Equivalent forms",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace,
                        OpenBracket, Op("Field"), Open, F.Id("K"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieAlgebra"), Open, F.Id("K"), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(1, Open, Op("PlaneClosed"), Open, F.Id("K"), Comma, F.Id("L"), Close),
                    Row(2,
                        Leftrightarrow, Sp, Open, Forall, Open, F.Id("X"), Comma, F.Id("Y"), Colon, F.Id("L"),
                        Close, Comma, SemiSpace, OpenBracket, F.Id("X"), Comma, OpenBracket, F.Id("X"), Comma,
                        F.Id("Y"), CloseBracket, CloseBracket, Sp, InMacro, Sp, Op("span"), Open, F.Id("K"),
                        Comma, OpenBrace, F.Id("X"), Comma, F.Id("Y"), Comma, OpenBracket, F.Id("X"), Comma,
                        F.Id("Y"), CloseBracket, CloseBrace, Close, Close),
                    Row(2,
                        Leftrightarrow, Sp, Open, Forall, Open, F.Id("X"), Comma, F.Id("Y"), Colon, F.Id("L"),
                        Close, Comma, SemiSpace, Op("rank"), Open, F.Id("K"), Comma, Op("lieSpan"), Open,
                        F.Id("K"), Comma, F.Id("L"), Comma, OpenBrace, F.Id("X"), Comma, F.Id("Y"), CloseBrace,
                        Close, Close, Sp, Leq, Sp, D(3), Close, Close),
                    Row(1,
                        Land, Sp, Open, D(3), Sp, Neq, Sp, D(0), SemiSpace, Say("in"), SemiSpace, F.Id("K"), Sp,
                        Rightarrow),
                    Row(2,
                        Open, Op("PlaneClosed"), Open, F.Id("K"), Comma, F.Id("L"), Close, Sp, Leftrightarrow,
                        Sp, Forall, Open, F.Id("U"), Colon, Op("Submodule"), Open, F.Id("K"), Comma, F.Id("L"),
                        Close, Close, Comma, SemiSpace, Exists, Open, F.Id("S"), Colon, Op("LieSubalgebra"),
                        Open, F.Id("K"), Comma, F.Id("L"), Close, Close, Comma),
                    Row(3,
                        F.Id("S"), Eq, F.Id("U"), Plus, Op("span"), Open, F.Id("K"), Comma, OpenBrace,
                        OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket, Sp, Mid, Sp, F.Id("X"), Sp,
                        InMacro, Sp, F.Id("U"), Comma, F.Id("Y"), Sp, InMacro, Sp, F.Id("U"), CloseBrace, Close,
                        Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The second condition is the shortest. By exchanging "),
                    M(F.Id("X")),
                    Text(" and "),
                    M(F.Id("Y")),
                    Text(" it also controls the bracket of "),
                    M(F.Id("Y")),
                    Text(" with "),
                    M(OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket),
                    Text(". In the third condition "),
                    M(
                        Op("lieSpan"), Open, F.Id("K"), Comma, F.Id("L"), Comma, OpenBrace, F.Id("X"), Comma,
                        F.Id("Y"), CloseBrace, Close),
                    Text(" is the smallest subalgebra that contains "),
                    M(F.Id("X")),
                    Text(" and "),
                    M(F.Id("Y")),
                    Text(". So the property says that two elements never generate more than three "
                        + "dimensions.")),
                Paragraph(
                    Text("The last condition is a statement about subspaces "),
                    M(F.Id("U")),
                    Text(" of any dimension. Adding the brackets of its elements once is enough to "
                        + "obtain a subalgebra. For this one needs "),
                    M(
                        OpenBracket, F.Id("X"), Comma, OpenBracket, F.Id("Y"), Comma, F.Id("Z"), CloseBracket,
                        CloseBracket),
                    Text(" for three elements of "),
                    M(F.Id("U")),
                    Text(". The second condition says that this expression vanishes modulo the "
                        + "candidate space when two of the three elements agree. It therefore changes "
                        + "sign when two of them are exchanged, and the Jacobi identity says that three "
                        + "times the expression is zero. This is where three has to be invertible."))),
            Theorem("plane-closed-planeclosed-iff-classification",
                "planeClosed_iff_classification", "The list",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace,
                        OpenBracket, Op("Field"), Open, F.Id("K"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieAlgebra"), Open, F.Id("K"), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(0,
                        D(3), Sp, Neq, Sp, D(0), SemiSpace, Say("in"), SemiSpace, F.Id("K"), Sp, Rightarrow, Sp,
                        Open, Op("PlaneClosed"), Open, F.Id("K"), Comma, F.Id("L"), Close, Sp, Leftrightarrow),
                    Row(1,
                        Open, Forall, Open, F.Id("X"), Comma, F.Id("Y"), Comma, F.Id("Z"), Colon, F.Id("L"),
                        Close, Comma, SemiSpace, OpenBracket, F.Id("X"), Comma, OpenBracket, F.Id("Y"), Comma,
                        F.Id("Z"), CloseBracket, CloseBracket, Eq, D(0), Close),
                    Row(1,
                        Lor, Sp, Open, Exists, Open, F.Id("t"), Colon, F.Id("L"), Close, Open, F.Id("V"), Colon,
                        Op("Submodule"), Open, F.Id("K"), Comma, F.Id("L"), Close, Close, Open, F.Id("p"),
                        Comma, F.Id("q"), Colon, F.Id("K"), Close, Comma, SemiSpace, Op("IsQuadraticExtension"),
                        Open, F.Id("t"), Comma, F.Id("V"), Comma, F.Id("p"), Comma, F.Id("q"), Close, Close),
                    Row(1,
                        Lor, Sp, Open, Exists, Open, F.Id("t"), Colon, F.Id("L"), Close, Open, F.Id("V"), Comma,
                        F.Id("Z"), Colon, Op("Submodule"), Open, F.Id("K"), Comma, F.Id("L"), Close, Close,
                        Comma, SemiSpace, Op("IsGradedExtension"), Open, F.Id("t"), Comma, F.Id("V"), Comma,
                        F.Id("Z"), Close, Close),
                    Row(1,
                        Lor, Sp, Open, Exists, Open, Alpha, Comma, Beta, Colon, F.Id("K"), Close, Comma,
                        SemiSpace, Op("IsThreeDimensionalSimple"), Open, F.Id("K"), Comma, F.Id("L"), Comma,
                        Alpha, Comma, Beta, Close, Close, Close)),
                AssessedProvenance.FromRepo(Cantor),
                Paragraph(
                    Text("The conditions "),
                    M(Op("IsQuadraticExtension")),
                    Text(" and "),
                    M(Op("IsGradedExtension")),
                    Text(" are defined in "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/QuadraticDirection"),
                    Text(". In the first kind "),
                    M(F.Id("L")),
                    Text(" is a line "),
                    M(F.Id("K"), F.Id("t")),
                    Text(" plus an abelian ideal on which "),
                    M(F.Id("t")),
                    Text(" acts by a quadratic equation. In the second kind "),
                    M(F.Id("L")),
                    Text(" is "),
                    M(F.Id("K"), F.Id("t")),
                    Text(" plus two spaces on which "),
                    M(F.Id("t")),
                    Text(" acts by one and by two. All algebras of the first three kinds are solvable. "
                        + "The only others have dimension three. If "),
                    M(D(1), Plus, D(1), Eq, D(0)),
                    Text(" in "),
                    M(F.Id("K")),
                    Text(", the list is the same, with zero in place of two.")),
                Paragraph(
                    Text("For the proof, every element "),
                    M(F.Id("X")),
                    Text(" gives a quadratic equation with coefficients "),
                    M(F.Id("p")),
                    Text(" and "),
                    M(F.Id("q")),
                    Text(". If some "),
                    M(F.Id("X")),
                    Text(" has "),
                    M(F.Id("q"), Sp, Neq, Sp, D(0)),
                    Text(", then the shape of "),
                    M(F.Id("L")),
                    Text(" follows from this one element. "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.shapes_of_one_direction"),
                    Text(" Otherwise "),
                    M(F.Id("q"), Eq, D(0)),
                    Text(" for all "),
                    M(F.Id("X")),
                    Text(". Then either all double brackets vanish, or some "),
                    M(F.Id("t")),
                    Text(" satisfies "),
                    M(
                        OpenBracket, F.Id("t"), Comma, OpenBracket, F.Id("t"), Comma, F.Id("v"), CloseBracket,
                        CloseBracket, Eq, OpenBracket, F.Id("t"), Comma, F.Id("v"), CloseBracket),
                    Text(" modulo "),
                    M(F.Id("t")),
                    Text(" for all "),
                    M(F.Id("v")),
                    Text(". In this case "),
                    M(F.Id("L")),
                    Text(" is the sum of the line "),
                    M(F.Id("K"), F.Id("t")),
                    Text(", of elements that "),
                    M(F.Id("t")),
                    Text(" multiplies by one, and of elements that commute with "),
                    M(F.Id("t")),
                    Text(". The brackets between these spaces are found with the Jacobi identity and "
                        + "with the condition on spans.")),
                Paragraph(
                    Text("Three must be invertible. For "),
                    M(D(3), Eq, D(0)),
                    Text(" take the "),
                    M(D(3), Sp, Times, Sp, D(3)),
                    Text(" matrices of trace zero. They contain the multiples of the unit matrix, and "
                        + "the quotient by these is a Lie algebra of dimension seven. In this quotient "),
                    M(
                        OpenBracket, OpenBracket, F.Id("x"), Comma, F.Id("y"), CloseBracket, Comma, F.Id("y"),
                        CloseBracket, Eq, Minus, Op("tr"), Open, F.Id("y"), Caret, Grp(D(2)), Close, F.Id("x"),
                        Plus, Op("tr"), Open, F.Id("x"), F.Id("y"), Close, F.Id("y")),
                    Text(" for all "),
                    M(F.Id("x")),
                    Text(" and "),
                    M(F.Id("y")),
                    Text(". So it is plane-closed, but it is not in the list."))),
            Theorem("plane-closed-planeclosed-iff-of-invariantform",
                "planeClosed_iff_of_invariantForm", "With an invariant form",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("K"), Comma, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace,
                        OpenBracket, Op("Field"), Open, F.Id("K"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace,
                        OpenBracket, Op("LieAlgebra"), Open, F.Id("K"), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(0,
                        D(2), Sp, Neq, Sp, D(0), SemiSpace, Say("in"), SemiSpace, F.Id("K"), Sp, Rightarrow, Sp,
                        D(3), Sp, Neq, Sp, D(0), SemiSpace, Say("in"), SemiSpace, F.Id("K"), Sp, Rightarrow, Sp,
                        Forall, Open, F.Id("B"), Colon, Op("BilinForm"), Open, F.Id("K"), Comma, F.Id("L"),
                        Close, Close, Comma),
                    Row(0,
                        Open, Forall, Open, F.Id("x"), Colon, F.Id("L"), Close, Comma, SemiSpace, Open, Forall,
                        Open, F.Id("y"), Colon, F.Id("L"), Close, Comma, SemiSpace, F.Id("B"), Open, F.Id("x"),
                        Comma, F.Id("y"), Close, Eq, D(0), Close, Sp, Rightarrow, Sp, F.Id("x"), Eq, D(0),
                        Close, Sp, Rightarrow, Sp, Open, Forall, Open, F.Id("x"), Comma, F.Id("y"), Comma,
                        F.Id("z"), Colon, F.Id("L"), Close, Comma, SemiSpace, F.Id("B"), Open, OpenBracket,
                        F.Id("x"), Comma, F.Id("y"), CloseBracket, Comma, F.Id("z"), Close, Eq, Minus,
                        F.Id("B"), Open, F.Id("y"), Comma, OpenBracket, F.Id("x"), Comma, F.Id("z"),
                        CloseBracket, Close, Close, Sp, Rightarrow),
                    Row(1,
                        Open, Op("PlaneClosed"), Open, F.Id("K"), Comma, F.Id("L"), Close, Sp, Leftrightarrow,
                        Sp, Open, Forall, Open, F.Id("X"), Comma, F.Id("Y"), Comma, F.Id("Z"), Colon, F.Id("L"),
                        Close, Comma, SemiSpace, OpenBracket, F.Id("X"), Comma, OpenBracket, F.Id("Y"), Comma,
                        F.Id("Z"), CloseBracket, CloseBracket, Eq, D(0), Close, Sp, Lor, Sp, Exists, Open,
                        Alpha, Comma, Beta, Colon, F.Id("K"), Close, Comma, SemiSpace,
                        Op("IsThreeDimensionalSimple"), Open, F.Id("K"), Comma, F.Id("L"), Comma, Alpha, Comma,
                        Beta, Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("An invariant form is a bilinear form for which the bracket with "),
                    M(F.Id("x")),
                    Text(" is skew. The Killing form of a semisimple Lie algebra is an example. The "
                        + "first hypothesis says that no nonzero vector is orthogonal to everything on "
                        + "the left. Symmetry is not needed, and the dimension is arbitrary.")),
                Paragraph(
                    Text("Such a form rules out the two middle entries of the list, unless all double "
                        + "brackets vanish. Suppose "),
                    M(F.Id("L")),
                    Text(" is the sum of a line "),
                    M(F.Id("K"), F.Id("t")),
                    Text(" and an abelian ideal "),
                    M(F.Id("V")),
                    Text(". For "),
                    M(F.Id("v")),
                    Text(" and "),
                    M(F.Id("w")),
                    Text(" in "),
                    M(F.Id("V")),
                    Text(" the invariance gives "),
                    M(
                        F.Id("B"), Open, OpenBracket, F.Id("t"), Comma, F.Id("v"), CloseBracket, Comma,
                        F.Id("w"), Close, Eq, F.Id("B"), Open, F.Id("t"), Comma, OpenBracket, F.Id("v"), Comma,
                        F.Id("w"), CloseBracket, Close, Eq, D(0)),
                    Text(" and "),
                    M(
                        F.Id("B"), Open, OpenBracket, F.Id("t"), Comma, F.Id("v"), CloseBracket, Comma,
                        F.Id("t"), Close, Eq, Minus, F.Id("B"), Open, F.Id("v"), Comma, OpenBracket, F.Id("t"),
                        Comma, F.Id("t"), CloseBracket, Close, Eq, D(0)),
                    Text(". So "),
                    M(OpenBracket, F.Id("t"), Comma, F.Id("v"), CloseBracket),
                    Text(" is orthogonal to everything and is zero, which means that "),
                    M(F.Id("L")),
                    Text(" is abelian. In the other entry the same computation gives "),
                    M(D(2), F.Id("z"), Eq, OpenBracket, F.Id("t"), Comma, F.Id("z"), CloseBracket, Eq, D(0)),
                    Text(" for all "),
                    M(F.Id("z")),
                    Text(" in "),
                    M(F.Id("Z")),
                    Text(". Because two is invertible, "),
                    M(F.Id("Z")),
                    Text(" is zero, and what remains is of the first kind.")),
                Paragraph(
                    Text("Both two and three have to be invertible. For "),
                    M(D(2), Eq, D(0)),
                    Text(" take the basis "),
                    M(F.Id("t"), Comma, F.Id("u"), Comma, F.Id("v"), Comma, F.Id("z")),
                    Text(" with "),
                    M(OpenBracket, F.Id("t"), Comma, F.Id("u"), CloseBracket, Eq, F.Id("u")),
                    Text(", "),
                    M(OpenBracket, F.Id("t"), Comma, F.Id("v"), CloseBracket, Eq, F.Id("v")),
                    Text(", "),
                    M(OpenBracket, F.Id("u"), Comma, F.Id("v"), CloseBracket, Eq, F.Id("z")),
                    Text(" and "),
                    M(F.Id("z")),
                    Text(" commuting with everything. The symmetric form with "),
                    M(
                        F.Id("B"), Open, F.Id("t"), Comma, F.Id("z"), Close, Eq, F.Id("B"), Open, F.Id("u"),
                        Comma, F.Id("v"), Close, Eq, D(1)),
                    Text(" and with zero on the other pairs of basis vectors is invariant, and no "
                        + "nonzero vector is orthogonal to everything. The algebra is plane-closed, but "),
                    M(
                        OpenBracket, F.Id("t"), Comma, OpenBracket, F.Id("t"), Comma, F.Id("u"), CloseBracket,
                        CloseBracket, Eq, F.Id("u")),
                    Text(" and the dimension is four. For "),
                    M(D(3), Eq, D(0)),
                    Text(" take the algebra of dimension seven from the preceding theorem with the form "),
                    M(
                        F.Id("B"), Open, F.Id("x"), Comma, F.Id("y"), Close, Eq, Op("tr"), Open, F.Id("x"),
                        F.Id("y"), Close),
                    Text(".")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Algebra/PlaneClosedLie/QuadraticDirection")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, Formula formula,
        params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(), Blocks(body),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params DocumentBlock[] body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(body), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(int indentation, params Formula[] parts) =>
        Seq([Amp, .. Enumerable.Repeat(Quad, indentation).SelectMany(step => new[] { step, Sp }), .. parts]);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Say(params string[] words) =>
        Seq(F.Text, Grp([.. words.SelectMany(word => new[] { Sp, F.Id(word) })]), Sp);
}
