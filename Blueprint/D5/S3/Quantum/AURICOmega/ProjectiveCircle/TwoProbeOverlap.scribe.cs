using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveCircle;

internal sealed class TwoProbeOverlapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/ProjectiveCircle/TwoProbeOverlap";

    public DocumentDefinition Create()
    {
        Formula p = F.Id("p"), q = F.Id("q"), r = F.Id("r"), s = F.Id("s");
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), d = F.Id("d");
        Formula parallel = Minus(Times(p, s), Times(q, r));
        Formula perpendicular = Plus(Times(p, r), Times(q, s));
        Formula sameFirst = Equal(C("overlap", a, b, p, q), C("overlap", c, d, p, q));
        Formula sameSecond = Equal(C("overlap", a, b, r, s), C("overlap", c, d, r, s));
        return DocumentDefinition.Create(ScribeNode.Create(
            "When squared overlaps with two rational probes determine every rational ray.",
            H("Two probes on the rational projective line"),
            Blocks(
                Paragraph(Text("A ray is a pair of integers, not both zero, up to proportionality. The squared overlap of (p, q) and (r, s) is overlap(p, q, r, s) = (pr + qs) squared / ((p squared + q squared)(r squared + s squared)). Written nonzero(p, q), the pair (p, q) differs from (0, 0). Written sameRay(a, b, c, d), both pairs are nonzero and ad = cb. A fraction with denominator zero has the value undefined, which is equivalent only to itself. Equality between fractions is equality of rational numbers by cross multiplication.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proof.")),
                Law("two-probe-injectivity", "two_probe_injective_iff", "Two probes that determine every ray",
                    All([p, q, r, s], If(And(C("nonzero", p, q), C("nonzero", r, s)),
                        Same(Group(All([a, b, c, d], If(And(C("nonzero", a, b), C("nonzero", c, d), sameFirst, sameSecond),
                                C("sameRay", a, b, c, d)))),
                            And(new Formula.Relation(parallel, FormulaRelationOperator.NotEqual, D(0)),
                                new Formula.Relation(perpendicular, FormulaRelationOperator.NotEqual, D(0)))))),
                    "The Cayley point of a pair (p, q) is (X, Y) with X = (q squared - p squared) / (p squared + q squared) and Y = 2pq / (p squared + q squared), and two pairs have the same Cayley point exactly when they lie on the same ray. Twice an overlap minus one is the dot product of the two Cayley points, so the two readings are linear equations for the Cayley point of the ray. After clearing denominators their determinant is -2(ps - qr)(pr + qs), so they have at most one solution exactly when the probes are neither parallel nor perpendicular.",
                    "This is Omega.Projective.Circle.twoProbeOverlap_injective_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Group(Formula body) => Seq(Open, body, Close);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula All(Formula[] variables, Formula body) =>
        Seq(Forall, Sp, Vars(variables[0], variables[1..]), Comma, Sp, body);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
