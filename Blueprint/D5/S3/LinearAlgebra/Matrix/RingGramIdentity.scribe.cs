using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class RingGramIdentityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/RingGramIdentity";

    public DocumentDefinition Create()
    {
        Formula u = F.Id("u");
        Formula v = F.Id("v");
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula ui = At(u, i);
        Formula vi = At(v, i);
        Formula uj = At(u, j);
        Formula vj = At(v, j);
        Formula minor = Minus(Times(ui, vj), Times(uj, vi));
        Formula inner = C("N", Total(i, Times(C("conj", ui), vi)));
        Formula norms = Times(Paren(Total(i, C("N", ui))), Paren(Total(i, C("N", vi))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Lagrange's identity over a commutative ring, with and without conjugation, and a rational Cauchy-Schwarz inequality.",
            H("Lagrange's identity over a commutative ring"),
            Blocks(
                Paragraph(Text("The vectors u and v have the same finite number of entries, which may be zero, and are given as one sequence of pairs. The entries of the first theorem lie in an arbitrary commutative ring: a type with operations, together with a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value. Sums over i < j run over all pairs of positions with the first before the second.")),
                Paragraph(Text("In the other two theorems an entry is a pair a + bi over the ring, with i squared equal to −1. Its conjugate is conj(a + bi) = a − bi and its norm is N(a + bi) = a² + b². The ring of scalars need not be ordered and need not be a field, and −1 may be a square in it.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("ring-lagrange-gram", "ring_lagrange_gram", "Lagrange's identity",
                    All(Vars(u, v), Eq(Minus(Times(Paren(Total(i, Sq(ui))), Paren(Total(i, Sq(vi)))), Sq(Paren(Total(i, Times(ui, vi))))),
                        Total(Lt(i, j), Sq(Paren(minor))))),
                    "The identity holds for every commutative ring (operations and a congruence satisfying the library laws). The left side is the determinant of the two by two matrix of dot products of u and v. Each pair of positions is counted once, so no division by two occurs.",
                    "This is Omega.LagrangeSchur.lagrange_gram."),
                Law("ring-hermitian-lagrange-gram", "ring_hermitian_lagrange_gram", "Lagrange's identity with conjugation",
                    All(Vars(u, v), Eq(Minus(norms, inner), Total(Lt(i, j), C("N", minor)))),
                    "The identity holds for every commutative ring of scalars (operations and a congruence satisfying the library laws), and the equation is between scalars.",
                    "This is Omega.LagrangeSchur.ComplexGram.lagrange_gram_norm."),
                Law("rational-hermitian-cauchy-schwarz", "rational_hermitian_cauchy_schwarz", "The Cauchy–Schwarz inequality for complex rational vectors",
                    All(Vars(u, v), Le(inner, norms)),
                    "Here the scalars are exact finite ratios, ordered by value.",
                    "This is Omega.LagrangeSchur.ComplexGram.rational_cauchy_schwarz_norm."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Paren(Formula inner) => Grp(Seq(Open, inner, Close));
    private static Formula Minus(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Sq(Formula term) => new Formula.Power(term, D(2));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula At(Formula family, Formula index) => new Formula.Subscript(family, index);
    private static Formula Total(Formula index, Formula body) => Seq(Sum, Underscore, Grp(index), Sp, body);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
