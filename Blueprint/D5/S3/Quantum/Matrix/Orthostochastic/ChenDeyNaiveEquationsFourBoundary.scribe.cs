using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Orthostochastic;

internal sealed class ChenDeyNaiveEquationsFourBoundaryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourBoundary.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumBounds/chendey2023orthostochastic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ChenDeyNaiveEquationsFourBoundary",
        H("Every order-four boundary point satisfying the naive equations is orthostochastic"),
        Blocks(
            Paragraph(Text("This proves the entire zero-entry part of the real nonnegative four-dimensional question of Chen and Dey, using the actual predicates of ChenDeyNaiveEquationsFive. The positive interior is not asserted by this Lean module.")),
            Entry("support-one-first-column", "supportOneFirstColumn", "Singleton-column completion",
                SupportOne(),
                "The first column has its unit supported entry in row 1. The two remaining signed rows supplied by the actual row-naive equation, together with the supported row, extend to an orthonormal basis. Column sums force the missing squares."),
            Entry("support-two-first-column", "supportTwoFirstColumn", "Two-entry column compression",
                SupportTwo(),
                "Actual column-naive equations force proportionality of the two supported coordinates. Compress them to a doubly stochastic matrix with an isolated unit row, apply singleton completion, and expand by an explicit orthogonal two-coordinate rotation."),
            Entry("support-three-first-column", "supportThreeFirstColumn", "Three-entry column Gram completion",
                SupportThree(),
                "Use the actual column-naive signs against the first column. The residual symmetric three-by-three Gram matrix has zero diagonal and annihilates a strictly positive vector, hence vanishes. Extend the three actual orthonormal rows to an orthonormal basis; the missing row squares follow from the column sums."),
            Entry("boundary", "boundary", "Entire zero-entry boundary",
                Boundary(),
                "Use row and column permutations to reduce a zero-bearing column to one of three support sizes. A finite kernel-decided support classification handles the relabeling, and the three actual completion lemmas produce a real orthogonal matrix whose entrywise squares are the given matrix."))));

    private static DocumentBlock Entry(string id, string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula SupportOne() =>
        Disp(All("B", Matrix(), Imp(DS(), Imp(Equal(B(D(1), D(0)), D(1)),
            Imp(Call("RowNaive", V("B"), D(2), D(3)), Iso())))));

    private static Formula SupportTwo() =>
        Disp(All("B", Matrix(), Imp(DS(), Imp(Equal(B(D(2), D(0)), D(0)),
            Imp(Equal(B(D(3), D(0)), D(0)), Imp(FirstColumnNaive(),
                Imp(Call("RowNaive", V("B"), D(2), D(3)), Iso())))))));

    private static Formula SupportThree() =>
        Disp(All("B", Matrix(), Imp(DS(), Imp(Equal(B(D(0), D(0)), D(0)),
            Imp(All("i", Fin(), Imp(Ne(V("i"), D(0)), Lt(D(0), B(V("i"), D(0))))),
                Imp(FirstColumnNaive(), Iso()))))));

    private static Formula Boundary() =>
        Disp(All("B", Matrix(), Imp(DS(), Imp(Call("SatisfiesNaive", V("B")),
            Imp(ExistsIn("i", Fin(), ExistsIn("j", Fin(), Equal(B(V("i"), V("j")), D(0)))), Iso())))));

    private static Formula FirstColumnNaive() =>
        All("j", Fin(), Imp(Lt(D(0), V("j")), Call("ColumnNaive", V("B"), D(0), V("j"))));
    private static Formula DS() => Member(V("B"), Call("doublyStochastic", Real(), Fin()));
    private static Formula Iso() => Call("IsOrthostochastic", V("B"));
    private static Formula B(Formula i, Formula j) => new Formula.Apply(V("B"), [i, j]);
    private static Formula V(string value) => F.Id(value);
    private static Formula Fin() => Call("Fin", D(4));
    private static Formula Real() => Seq(Mathbb, Grp(V("R")));
    private static Formula Matrix() => Call("Matrix", Fin(), Fin(), Real());
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(V(name), Colon, Sp, type)), Comma, Sp, body);
    private static Formula ExistsIn(string name, Formula type, Formula body) =>
        Seq(Exists, Sp, Parenthesized(Seq(V(name), Colon, Sp, type)), Comma, Sp, body);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
}
