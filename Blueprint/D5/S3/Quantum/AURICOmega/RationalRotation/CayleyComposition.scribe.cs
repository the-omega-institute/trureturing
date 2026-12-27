using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalRotation;

internal sealed class CayleyCompositionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalRotation/CayleyComposition";

    public DocumentDefinition Create()
    {
        Formula r = F.Id("R"), s = F.Id("s"), a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), n = F.Id("n"), one = D(1);
        Formula generic = Ne(C("tr", r), Neg(one)), dot = C("dot", a, b), product = Times(C("Cay", a), C("Cay", b));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The rational Cayley transform is a bijection onto the rational rotations of trace different from minus one, two Cayley matrices compose by the rule of Rodrigues exactly when their parameters do not have dot product one, and every rational half-turn is a product of two Cayley matrices.",
            H("Inverse and composition of rational Cayley matrices"),
            Blocks(
                Paragraph(Text("For a rational vector s with three coordinates let X be the matrix with X v = s × v, and let Cay(s) be the matrix (I − X)⁻¹(I + X). A rational matrix R is special orthogonal, written SO(R), when its transpose is a left inverse and its determinant is one. The trace is written tr(R).")),
                Paragraph(Text("The vector inv(R) is (R₃₂ − R₂₃, R₁₃ − R₃₁, R₂₁ − R₁₂) divided by 1 + tr(R). For a rational vector n different from zero, turn(n) is the half-turn 2 n nᵀ/(n·n) − I about the axis n. Equalities of rational matrices and vectors are equalities of values, whatever denominators are used.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("rational-cayley-inverse", "cayley_transform_inverse", "The inverse of the Cayley transform",
                    And(All("RationalVectors", ["s"], Eq(C("inv", C("Cay", s)), s)),
                        All("RationalMatrices", ["R"], If(And(C("SO", r), generic), Eq(C("Cay", C("inv", r)), r))),
                        All("RationalMatrices", ["R"], Same(Some("RationalVectors", ["s"], Eq(C("Cay", s), r)), And(C("SO", r), generic)))),
                    "The Cayley transform is therefore a bijection from the rational vectors onto the rational special orthogonal matrices with trace different from minus one.",
                    "The clauses are Omega.Geometry.Cayley3D.cayleyInverse_cayley, cayley_cayleyInverse and exists_cayley_iff."),
                Law("rational-rodrigues-composition", "rodrigues_composition", "The composition law of Rodrigues",
                    All("RationalVectors", ["a", "b"], And(
                        If(Ne(dot, one), Eq(product, C("Cay", Over(Plus(a, b, C("cross", a, b)), Less(one, dot))))),
                        Same(Some("RationalVectors", ["c"], Eq(C("Cay", c), product)), Ne(dot, one)))),
                    "Here dot(a, b) and cross(a, b) are the dot product and the cross product. When the dot product is one, the product of the two matrices is a rotation of trace minus one and has no Cayley parameter.",
                    "The clauses are Omega.Geometry.Cayley3D.cayley_mul and exists_cayley_mul_iff."),
                Law("rational-half-turn-factorization", "half_turn_factorization", "A half-turn is a product of two Cayley matrices",
                    All("RationalVectors", ["n"], If(Ne(n, D(0)),
                        Eq(Times(C("Cay", n), C("Cay", Over(n, C("dot", n, n)))), C("turn", n)))),
                    "The two parameters have dot product one, so this product is a case that the composition law excludes.",
                    "This is Omega.Geometry.Cayley3D.cayley_mul_sphereInverse."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Some(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
