using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Prediction;

internal sealed class ParityToggleAgreementDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/ConceptDynamics/Prediction/ParityToggleAgreement";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An unused input bit pairs correct and incorrect predictions of full parity.",
        H("Half agreement under a parity-reversing toggle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twice-agreement-card"),
                DeclarationHandle.Create(Gid + ".twice_agreement_card"),
                H("A prediction-invariant toggle pairs the two agreement classes"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A be a finite assignment type, T an involution, and P "
                        + "and Q Boolean-valued maps on A. Agreement(A, P, Q) is the set of "
                        + "assignments where the prediction P equals the target Q. If T "
                        + "preserves P and changes Q at each assignment, then T maps each "
                        + "correct prediction to an incorrect one and conversely. The two "
                        + "classes have the same size and partition A.")),
                    Paragraph(Text("For full parity, flipping an unread bit preserves the "
                        + "prediction and changes parity. A four-bit context with a shallow "
                        + "table indexed by its two low bits has such an unread bit. Each "
                        + "table therefore matches exactly eight of the sixteen contexts."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula assignments = V("A"), toggle = V("T"), predict = V("P"), target = V("Q"), x = V("x");
        Formula boolMap = new Formula.TypeArrow(assignments, Operator("Bool"));
        var after = new Formula.Apply(toggle, [x]);
        var stable = All("x", assignments, new Formula.Relation(
            new Formula.Apply(predict, [after]), FormulaRelationOperator.Equal, new Formula.Apply(predict, [x])));
        var flips = All("x", assignments, new Formula.Relation(
            new Formula.Apply(target, [after]), FormulaRelationOperator.NotEqual, new Formula.Apply(target, [x])));
        var agreement = Call("Card", Call("Agreement", assignments, predict, target));
        var count = new Formula.Relation(new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, agreement),
            FormulaRelationOperator.Equal, Call("Card", assignments));
        return All("A", Operator("FiniteType"), All("T", new Formula.TypeArrow(assignments, assignments),
            Implies(Call("Involutive", toggle), All("P", boolMap, All("Q", boolMap,
                Implies(stable, Implies(flips, count)))))));
    }

    private static Formula Operator(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(V(name), [.. args]);
    private static Formula V(string name) => F.Id(name);
}
