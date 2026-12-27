using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class CoordinateSpaceOrthocomplementsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FiniteGeometry/CoordinateSpaceOrthocomplements";

    public DocumentDefinition Create()
    {
        Formula d = F.Id("d"), u = F.Id("U"), perp = F.Id("perp"), k = F.Id("k"), one = D(1), two = D(2);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Over a finite division ring the subspaces of the coordinate space with d coordinates have an orthocomplement exactly for d at most one, and for d equal to two with an odd number of scalars.",
            H("Orthocomplements of finite coordinate spaces"),
            Blocks(
                Paragraph(Text("The letter K stands for a finite division ring, with a Boolean equality test and size(K) elements: 1 differs from 0, and every nonzero element has a left inverse. Multiplication need not be commutative. The letters U and W stand for subspaces of the space of vectors with d coordinates in K, where scalars multiply from the left. Subspaces are given by Boolean membership functions.")),
                Paragraph(Text("A map perp on the subspaces is reversing when U ⊆ W implies perp(W) ⊆ perp(U). It is an orthocomplement when it is reversing, satisfies perp(perp(U)) = U, and sends every U to a complement: the intersection of U and perp(U) is zero and their sum is the whole space.")),
                Paragraph(Text("Boolean membership is needed. The library proves in Omega.FiniteGeometry.or_not_of_complement that complements of arbitrary subspaces decide every proposition.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("self-orthogonal-line", "self_orthogonal_line", "An order-reversing bijection sends some line to a subspace that contains it",
                    If(Le(D(3), d), All(perp, If(And(C("reversing", perp), C("reversingInverse", perp)),
                        Some(u, And(C("line", u), Subset(u, C("perp", u))))))),
                    "The statement line(U) says that U consists of the multiples of one nonzero vector, and reversingInverse(perp) that perp has an inverse that is reversing. The map perp need not be its own inverse, and it need not send subspaces to complements.",
                    "This is Omega.FiniteGeometry.exists_self_orthogonal."),
                Law("orthocomplement-iff", "orthocomplement_iff", "The coordinate spaces with an orthocomplement",
                    Same(Some(perp, C("orthocomplement", perp)), Or(Le(d, one), And(Eq(d, two), Some(k, Eq(C("size", F.Id("K")), Plus(Times(two, k), one)))))),
                    "For d ≥ 3 a line inside its own image rules out a complement. For d = 2 the lines have to be exchanged in pairs, and there is one line more than there are scalars.",
                    "The theorem speaks about spaces of vectors with finitely many coordinates. It does not cover spaces of infinite dimension.",
                    "This is Omega.FiniteGeometry.exists_orthocomplement_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Subset(Formula left, Formula right) => Grp(Seq(left, Sp, Subseteq, Sp, right));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
