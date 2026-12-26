using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision;

internal sealed class WeakTamenessDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/WeakTameness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three linearly independent vectors with nonnegative inner products can satisfy the condition on long "
            + "edges although one of their edges is neither a mirror edge nor a cone edge.",
        H("Weak tameness does not imply tameness"),
        Blocks(
            Paragraph(Text("The bound on the gaps of all iterated edge-sum children is proved for weakly tame "
                    + "tuples, where only the edges of squared length greater than two are restricted. "
                    + "The description of the edges with gap one is proved for tame tuples, where every "
                    + "edge is a mirror edge or a cone edge and all inner products are nonnegative.")),
            Describe.Lean(
                DescribeId.Create("weak-implies-tame"),
                DeclarationHandle.Create(Module + "claim"),
                H("The implication in question"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The assertion states that for three linearly independent vectors in Euclidean "
                        + "three-space with nonnegative inner products the condition on the edges of squared "
                        + "length greater than two already forces each edge to be a mirror edge or a cone edge. "
                        + "The sign condition is part of the assertion because tame tuples satisfy it by "
                        + "definition and weakly tame tuples need not."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weak-does-not-imply-tame"),
                DeclarationHandle.Create(Module + "result"),
                H("Weak tameness is strictly weaker"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Constant("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take the vectors (1,0,0), (0,1,0) and (3/5,3/10,1/10). They are linearly "
                        + "independent and have nonnegative inner products. The squared lengths of their "
                        + "three edges are 2, 13/50 and 43/50, so there is no edge of squared length greater "
                        + "than two and the triple is weakly tame. The difference d = (1,−1,0) of the first "
                        + "two vectors has the inner product 3/10 with the third vector, so the edge is not a "
                        + "mirror edge. It has the inner products 1 and −1 with the first two vectors, so "
                        + "neither the cone of d nor the cone of −d contains the triple, and the edge is not "
                        + "a cone edge."))),
                DescribeRole.Theorem))));

    private static Formula ClaimFormula() => new Formula.Aligned([
        Seq(Constant("claim"), Sp, Iff),
        Given("v", Arrow(Fn("Fin", Num(3)), Fn("EuclideanSpace", Reals, Fn("Fin", Num(3))))),
        Imp(Fn("LinearIndependent", Reals, V), Imp(Par(Nonnegative),
            Imp(Fn("WeaklyTame", V), Fn("Tame", V))))]);

    private static Formula Nonnegative => All("i", All("j", new Formula.Relation(Num(0),
        FormulaRelationOperator.LessThanOrEqual, Seq(Langle, Sp, Vec("i"), Comma, Sp, Vec("j"), Rangle))));

    private static Formula All(string name, Formula body) => new Formula.Bind(
        FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Fn("Fin", Num(3)), body);

    private static Formula Vec(string label) => new Formula.Apply(V, [F.Id(label)]);

    private static Formula Par(Formula content) => Seq(Open, content, Close);

    private static Formula V => F.Id("v");

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Given(string names, Formula type) =>
        Seq(Forall, Sp, F.Id(names), Colon, Sp, type, Comma, Sp);

    private static Formula Arrow(Formula source, Formula target) => new Formula.TypeArrow(source, target);

    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Constant(string name) => Seq(Operatorname, Grp(F.Id(name)));
}
