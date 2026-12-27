using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.PlaneClosedLie;

internal sealed class CompactFormDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Algebra/PlaneClosedLie/CompactForm.";

    private static readonly LibraryNoteRef Towers =
        LibraryNoteRef.Create("D5/L/LieTheory/towers2008semimodular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a real Lie algebra with an invariant positive definite bilinear form, the span of X, Y "
            + "and [X, Y] is a subalgebra for all X and Y exactly when the algebra is abelian or is the "
            + "algebra su(2) of three-space with the cross product. A single element that does not "
            + "commute with everything is enough to decide this.",
        H("The compact case is abelian or three-dimensional"),
        Blocks(
            Paragraph(
                Text("A real Lie algebra is plane-closed if the span of "),
                M(F.Id("X")),
                Text(", "),
                M(F.Id("Y")),
                Text(" and "),
                M(OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket),
                Text(" is a subalgebra for all "),
                M(F.Id("X")),
                Text(" and "),
                M(F.Id("Y")),
                Text(". This page treats real Lie algebras with an invariant positive definite bilinear "
                    + "form. The Lie algebra of a compact Lie group always has one. The motion of a "
                    + "rigid body gives the basic example. Angular velocities form a three-dimensional "
                    + "space whose bracket is the cross product, and the ordinary inner product is "
                    + "invariant under rotations.")),
            Definition("compact-plane-closed-su2",
                "su2", "The Lie algebra of skew-Hermitian matrices",
                Rows(
                    Row(0,
                        Op("su"), Open, D(2), Close, Eq, OpenBrace, F.Id("A"), Sp, InMacro, Sp, Op("Matrix"),
                        Open, Op("Fin"), Open, D(2), Close, Comma, Op("Fin"), Open, D(2), Close, Comma, Mathbb,
                        Grp(F.Id("C")), Close, Sp, Mid, Sp, F.Id("A"), Caret, Grp(Star), Eq, Minus, F.Id("A"),
                        Sp, Land, Sp, Op("tr"), Open, F.Id("A"), Close, Eq, D(0), CloseBrace)),
                Paragraph(
                    Text("This is a real Lie algebra of dimension three with the bracket "),
                    M(
                        OpenBracket, F.Id("A"), Comma, F.Id("B"), CloseBracket, Eq, F.Id("A"), F.Id("B"), Minus,
                        F.Id("B"), F.Id("A")),
                    Text(". Here "),
                    M(F.Id("A"), Caret, Grp(Star)),
                    Text(" is the conjugate transpose. In a suitable basis its bracket is the cross "
                        + "product."))),
            Theorem("compact-plane-closed-threedimensionalsimple-real",
                "threeDimensionalSimple_real", "Two real algebras of dimension three",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace, OpenBracket,
                        Op("LieAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(1,
                        Open, F.Id("L"), Sp, Sim, Sp, Op("su"), Open, D(2), Close, Sp, Leftrightarrow, Sp,
                        Op("IsThreeDimensionalSimple"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Comma,
                        D(1), Comma, D(1), Close, Close),
                    Row(1,
                        Land, Sp, Open, F.Id("L"), Sp, Sim, Sp, Op("sl"), Open, D(2), Comma, Mathbb,
                        Grp(F.Id("R")), Close, Sp, Leftrightarrow, Sp, Op("IsThreeDimensionalSimple"), Open,
                        Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Comma, Minus, D(1), Comma, Minus, D(1), Close,
                        Close),
                    Row(1,
                        Land, Sp, Forall, Open, Alpha, Comma, Beta, Colon, Mathbb, Grp(F.Id("R")), Close, Comma,
                        SemiSpace, Op("IsThreeDimensionalSimple"), Open, Mathbb, Grp(F.Id("R")), Comma,
                        F.Id("L"), Comma, Alpha, Comma, Beta, Close, Sp, Rightarrow),
                    Row(2,
                        Open, F.Id("L"), Sp, Sim, Sp, Op("su"), Open, D(2), Close, Sp, Leftrightarrow, Sp, D(0),
                        Lt, Alpha, Sp, Land, Sp, D(0), Lt, Beta, Close, Sp, Land, Sp, Open, F.Id("L"), Sp, Sim,
                        Sp, Op("sl"), Open, D(2), Comma, Mathbb, Grp(F.Id("R")), Close, Sp, Leftrightarrow, Sp,
                        Neg, Open, D(0), Lt, Alpha, Sp, Land, Sp, D(0), Lt, Beta, Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The sign "),
                    M(Sim),
                    Text(" means that there is an isomorphism of real Lie algebras. The algebra "),
                    M(Op("sl"), Open, D(2), Comma, Mathbb, Grp(F.Id("R")), Close),
                    Text(" consists of the real "),
                    M(D(2), Sp, Times, Sp, D(2)),
                    Text(" matrices of trace zero. The condition "),
                    M(
                        Op("IsThreeDimensionalSimple"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Comma,
                        Alpha, Comma, Beta, Close),
                    Text(" is defined in "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/Classification"),
                    Text(". It says that "),
                    M(F.Id("L")),
                    Text(" has a basis with "),
                    M(
                        OpenBracket, F.Id("b"), Underscore, Grp(D(0)), Comma, F.Id("b"), Underscore, Grp(D(1)),
                        CloseBracket, Eq, F.Id("b"), Underscore, Grp(D(2))),
                    Text(", "),
                    M(
                        OpenBracket, F.Id("b"), Underscore, Grp(D(1)), Comma, F.Id("b"), Underscore, Grp(D(2)),
                        CloseBracket, Eq, Alpha, Sp, F.Id("b"), Underscore, Grp(D(0))),
                    Text(" and "),
                    M(
                        OpenBracket, F.Id("b"), Underscore, Grp(D(2)), Comma, F.Id("b"), Underscore, Grp(D(0)),
                        CloseBracket, Eq, Beta, Sp, F.Id("b"), Underscore, Grp(D(1))),
                    Text(", where "),
                    M(Alpha),
                    Text(" and "),
                    M(Beta),
                    Text(" are not zero.")),
                Paragraph(
                    Text("Rescaling the basis changes "),
                    M(Alpha),
                    Text(" and "),
                    M(Beta),
                    Text(" by positive factors, so only their signs matter. If both are positive, the "
                        + "relations become those of the cross product. In the other cases a change of "
                        + "the basis leads to "),
                    M(Alpha, Eq, Beta, Eq, Minus, D(1)),
                    Text(". The two algebras are not isomorphic. In "),
                    M(Op("su"), Open, D(2), Close),
                    Text(" a bracket "),
                    M(OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket),
                    Text(" is never a nonzero multiple of "),
                    M(F.Id("Y")),
                    Text(", while "),
                    M(Op("sl"), Open, D(2), Comma, Mathbb, Grp(F.Id("R")), Close),
                    Text(" contains such pairs."))),
            Theorem("compact-plane-closed-strict-planeclosed-iff-su2",
                "strict_planeClosed_iff_su2", "Three independent vectors every time",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace, OpenBracket,
                        Op("LieAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(0,
                        D(2), Sp, Leq, Sp, Op("rank"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Close,
                        Sp, Rightarrow),
                    Row(1,
                        Open, Open, Forall, Open, F.Id("X"), Comma, F.Id("Y"), Colon, F.Id("L"), Close, Comma,
                        SemiSpace, Op("LinearIndependent"), Open, Mathbb, Grp(F.Id("R")), Comma, Open,
                        F.Id("X"), Comma, F.Id("Y"), Close, Close, Sp, Rightarrow, Sp, Op("LinearIndependent"),
                        Open, Mathbb, Grp(F.Id("R")), Comma, Open, F.Id("X"), Comma, F.Id("Y"), Comma,
                        OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket, Close, Close),
                    Row(3,
                        Land, Sp, Exists, Open, F.Id("S"), Colon, Op("LieSubalgebra"), Open, Mathbb,
                        Grp(F.Id("R")), Comma, F.Id("L"), Close, Close, Comma, SemiSpace, F.Id("S"), Eq,
                        Op("span"), Open, Mathbb, Grp(F.Id("R")), Comma, OpenBrace, F.Id("X"), Comma, F.Id("Y"),
                        Comma, OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket, CloseBrace, Close, Close),
                    Row(2, Leftrightarrow, Sp, F.Id("L"), Sp, Sim, Sp, Op("su"), Open, D(2), Close, Close)),
                AssessedProvenance.FromRepo(Towers),
                Paragraph(
                    Text("Here no inner product is assumed. The condition is stronger. For independent "),
                    M(F.Id("X")),
                    Text(" and "),
                    M(F.Id("Y")),
                    Text(" the three vectors are required to be independent. This excludes all solvable "
                        + "algebras and "),
                    M(Op("sl"), Open, D(2), Comma, Mathbb, Grp(F.Id("R")), Close),
                    Text(", which has subalgebras of dimension two.")),
                Paragraph(
                    Text("In dimension zero or one there are no independent pairs and the condition is "
                        + "empty, so the dimension has to be at least two. It may be infinite. The "
                        + "theorem says in particular that the condition forces it to be three.")),
                Paragraph(
                    Text("Over other fields the corresponding condition has been studied for "
                        + "subalgebras generated by two elements. In characteristic three it does not "
                        + "bound the dimension by three."))),
            Theorem("compact-plane-closed-su2-of-one-direction",
                "su2_of_one_direction", "One direction is enough",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace, OpenBracket,
                        Op("LieAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(0,
                        Forall, Open, F.Id("B"), Colon, Op("BilinForm"), Open, Mathbb, Grp(F.Id("R")), Comma,
                        F.Id("L"), Close, Close, Comma, SemiSpace, Open, Forall, Open, F.Id("x"), Colon,
                        F.Id("L"), Close, Comma, SemiSpace, F.Id("x"), Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp,
                        D(0), Lt, F.Id("B"), Open, F.Id("x"), Comma, F.Id("x"), Close, Close, Sp, Rightarrow),
                    Row(0,
                        Open, Forall, Open, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), Colon, F.Id("L"),
                        Close, Comma, SemiSpace, F.Id("B"), Open, OpenBracket, F.Id("x"), Comma, F.Id("y"),
                        CloseBracket, Comma, F.Id("z"), Close, Eq, Minus, F.Id("B"), Open, F.Id("y"), Comma,
                        OpenBracket, F.Id("x"), Comma, F.Id("z"), CloseBracket, Close, Close, Sp, Rightarrow),
                    Row(0,
                        Forall, Open, F.Id("X"), Colon, F.Id("L"), Close, Comma, SemiSpace, Open, Exists, Open,
                        F.Id("Y"), Colon, F.Id("L"), Close, Comma, SemiSpace, OpenBracket, F.Id("X"), Comma,
                        F.Id("Y"), CloseBracket, Sp, Neq, Sp, D(0), Close, Sp, Rightarrow, Sp, Open, Forall,
                        Open, F.Id("Y"), Colon, F.Id("L"), Close, Comma, SemiSpace, OpenBracket, F.Id("X"),
                        Comma, OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket, CloseBracket, Sp,
                        InMacro, Sp, Op("span"), Open, Mathbb, Grp(F.Id("R")), Comma, OpenBrace, F.Id("X"),
                        Comma, F.Id("Y"), Comma, OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket,
                        CloseBrace, Close, Close, Sp, Rightarrow),
                    Row(1, F.Id("L"), Sp, Sim, Sp, Op("su"), Open, D(2), Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The form "),
                    M(F.Id("B")),
                    Text(" is a positive definite bilinear form for which every bracket map is skew. It "
                        + "need not be symmetric. The condition is only required for one element "),
                    M(F.Id("X")),
                    Text(", which must not commute with all of "),
                    M(F.Id("L")),
                    Text(".")),
                Paragraph(
                    Text("By "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.quadratic_mod_self_iff"),
                    Text(" the element "),
                    M(F.Id("X")),
                    Text(" satisfies one quadratic equation. Bracketing with "),
                    M(F.Id("X")),
                    Text(" is skew for "),
                    M(F.Id("B")),
                    Text(", so "),
                    M(
                        OpenBracket, F.Id("X"), Comma, OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket,
                        CloseBracket),
                    Text(" is a negative multiple of "),
                    M(F.Id("Y")),
                    Text(" for all "),
                    M(F.Id("Y")),
                    Text(" orthogonal to "),
                    M(F.Id("X")),
                    Text(". This means "),
                    M(F.Id("p"), Eq, D(0)),
                    Text(" and "),
                    M(F.Id("q"), Lt, D(0)),
                    Text(". The classification of "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/QuadraticDirection.shapes_of_one_direction"),
                    Text(" then leaves two cases. An abelian ideal as complement is impossible, since "
                        + "the form would force "),
                    M(F.Id("X")),
                    Text(" to commute with it. In the remaining case "),
                    M(F.Id("L")),
                    Text(" has dimension three with positive constants."))),
            Theorem("compact-plane-closed-planeclosed-iff-of-posdef",
                "planeClosed_iff_of_posDef", "Abelian or three-dimensional",
                Rows(
                    Row(0,
                        Forall, Open, F.Id("L"), Colon, Op("Type"), Close, Comma, SemiSpace, OpenBracket,
                        Op("LieRing"), Open, F.Id("L"), Close, CloseBracket, Comma, SemiSpace, OpenBracket,
                        Op("LieAlgebra"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Close, CloseBracket,
                        Comma),
                    Row(0,
                        Forall, Open, F.Id("B"), Colon, Op("BilinForm"), Open, Mathbb, Grp(F.Id("R")), Comma,
                        F.Id("L"), Close, Close, Comma, SemiSpace, Open, Forall, Open, F.Id("x"), Colon,
                        F.Id("L"), Close, Comma, SemiSpace, F.Id("x"), Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp,
                        D(0), Lt, F.Id("B"), Open, F.Id("x"), Comma, F.Id("x"), Close, Close, Sp, Rightarrow),
                    Row(0,
                        Open, Forall, Open, F.Id("x"), Comma, F.Id("y"), Comma, F.Id("z"), Colon, F.Id("L"),
                        Close, Comma, SemiSpace, F.Id("B"), Open, OpenBracket, F.Id("x"), Comma, F.Id("y"),
                        CloseBracket, Comma, F.Id("z"), Close, Eq, Minus, F.Id("B"), Open, F.Id("y"), Comma,
                        OpenBracket, F.Id("x"), Comma, F.Id("z"), CloseBracket, Close, Close, Sp, Rightarrow),
                    Row(1,
                        Open, Op("PlaneClosed"), Open, Mathbb, Grp(F.Id("R")), Comma, F.Id("L"), Close, Sp,
                        Leftrightarrow, Sp, Open, Forall, Open, F.Id("X"), Comma, F.Id("Y"), Colon, F.Id("L"),
                        Close, Comma, SemiSpace, OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket, Eq,
                        D(0), Close, Sp, Lor, Sp, F.Id("L"), Sp, Sim, Sp, Op("su"), Open, D(2), Close, Close)),
                AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("In dimension four or more, a Lie algebra with such a form that is not abelian "
                        + "contains two elements whose span with their bracket is not a subalgebra. For "
                        + "example, let "),
                    M(F.Id("L")),
                    Text(" be the sum of "),
                    M(Op("su"), Open, D(2), Close),
                    Text(" and a line "),
                    M(Mathbb, Grp(F.Id("R")), F.Id("c")),
                    Text(" of central elements. Take "),
                    M(F.Id("X"), Eq, F.Id("x"), Plus, F.Id("c")),
                    Text(" and "),
                    M(F.Id("Y"), Eq, F.Id("y")),
                    Text(" with "),
                    M(OpenBracket, F.Id("x"), Comma, F.Id("y"), CloseBracket, Eq, F.Id("z")),
                    Text(", "),
                    M(OpenBracket, F.Id("y"), Comma, F.Id("z"), CloseBracket, Eq, F.Id("x")),
                    Text(" and "),
                    M(OpenBracket, F.Id("z"), Comma, F.Id("x"), CloseBracket, Eq, F.Id("y")),
                    Text(". Then "),
                    M(
                        OpenBracket, F.Id("Y"), Comma, OpenBracket, F.Id("X"), Comma, F.Id("Y"), CloseBracket,
                        CloseBracket, Eq, F.Id("x")),
                    Text(", which is not a combination of "),
                    M(F.Id("x"), Plus, F.Id("c")),
                    Text(", "),
                    M(F.Id("y")),
                    Text(" and "),
                    M(F.Id("z")),
                    Text(".")),
                Paragraph(
                    Text("The form cannot be omitted. The algebra "),
                    M(Op("sl"), Open, D(2), Comma, Mathbb, Grp(F.Id("R")), Close),
                    Text(" is plane-closed, and so are the solvable algebras in the list of "),
                    Ref("D5/S3/Algebra/PlaneClosedLie/Classification.planeClosed_iff_classification"),
                    Text(".")))),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Algebra/PlaneClosedLie/Classification")),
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
}
