using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.AxisAffineMaps;

internal sealed class MaximalCommutingFamiliesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/AxisAffineMaps/MaximalCommutingFamilies";

    public DocumentDefinition Create()
    {
        Formula c = F.Id("c"), d = F.Id("d"), family = F.Id("C"), central = C("centralIdempotents", F.Id("K"));
        Formula injective = All(Vars(c, d), Same(Eq(C("fixing", c), C("fixing", d)), Eq(c, d)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Over a ring with finitely many idempotents, sending a point to the idempotent axiswise affine maps that fix it is a bijection onto the located maximal commuting families exactly when these idempotents are central.",
            H("Points and maximal families of commuting idempotent maps"),
            Blocks(
                Paragraph(Text("An axiswise affine map has a multiplier a(i) and a shift b(i) on every axis i and sends the point x to a(i) x(i) + b(i) on this axis. The scalars are the elements of a ring K that need not be commutative. Equality of scalars is a relation that comes with the operations of the ring, and maps and points are equal when they are equal on every axis. A map is idempotent when it equals its composite with itself.")),
                Paragraph(Text("The family fixing(c) consists of the idempotent maps that send the point c to itself. A family of idempotent maps that commute with each other is maximal when it contains every such family that contains it. It is located when, for every axis and every idempotent scalar, some map in the family has this scalar as its multiplier on this axis, or none has. With excluded middle every family is located.")),
                Paragraph(Text("The statement centralIdempotents(K) says that every scalar e with e e = e satisfies e x = x e for all scalars x. There is at least one axis.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("located-maximal-families", "located_maximal_families_iff", "Points correspond to the located maximal families exactly when idempotent scalars are central",
                    If(And(C("finitelyManyIdempotents", F.Id("K")), F.Id("axiswiseChoice")), Same(And(
                        All(c, And(C("maximal", C("fixing", c)), C("located", C("fixing", c)))), injective,
                        All(family, If(And(C("maximal", family), C("located", family)), Some(c, Eq(family, C("fixing", c)))))),
                        central)),
                    "The hypothesis axiswiseChoice says that a point can be chosen from nonempty conditions on its single coordinates. It holds for finitely many axes, and with the axiom of choice for every type of axes. The ring may be infinite as long as it has finitely many idempotents.",
                    "Without the word located the statement for the ring with two elements would give, for every proposition p, that not p or not not p holds; the library proves this in Omega.AxisAffine.weak_excluded_middle_of_points.",
                    "This is Omega.AxisAffine.maximal_commuting_bijOn_iff_of_located."),
                Law("boolean-maximal-families", "boolean_maximal_families_iff", "The case of a finite ring and finitely many axes",
                    If(And(C("finite", F.Id("K")), F.Id("finitelyManyAxes")), Same(And(
                        All(c, C("maximalBoolean", C("fixing", c))), injective,
                        All(family, If(C("maximalBoolean", family), Some(c, Eq(family, C("fixing", c)))))),
                        central)),
                    "The ring and the type of axes are finite with Boolean equality tests, and families are given by Boolean membership functions. The statement maximalBoolean(C) says that the family has such a function and is maximal among the families that have one.",
                    "This is Omega.AxisAffine.maximal_commuting_bijOn_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
