using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalSpinor;

internal sealed class SignedGroupDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/RationalSpinor/SignedGroup";

    public DocumentDefinition Create()
    {
        Formula x = F.Id("x"), y = F.Id("y"), z = F.Id("z"), u = F.Id("u"), v = F.Id("v");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Signed rational unit quaternions form a group under the quaternion product, and the operation x ȳ z on them satisfies the heap laws with signs.",
            H("The group of signed rational unit quaternions"),
            Blocks(
                Paragraph(Text("A signed rational unit quaternion is an integer quaternion divided by a positive integer whose square is its squared norm. Equality is equality of the represented quaternions, sign included, so a quaternion and its antipode are different. The product is mul and the conjugate is conj.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proof.")),
                Law("signed-group-and-heap-laws", "signed_group_and_heap_laws", "Group laws and heap laws with signs",
                    And(C("GroupLaws", C("mul"), C("conj")), All(Vars(x, y, z, u, v), And(Eq(C("mul", C("mul", x, C("conj", x)), z), z), Eq(C("mul", C("mul", x, C("conj", z)), z), x), Eq(C("mul", C("mul", C("mul", C("mul", x, C("conj", y)), z), C("conj", u)), v), C("mul", C("mul", x, C("conj", y)), C("mul", C("mul", z, C("conj", u)), v)))))),
                    "The unit of the group is the quaternion one and the inverse is the conjugate. With T(x, y, z) = x ȳ z the three equations are the heap laws.",
                    "This is Omega.PythSpinor.groupOps_laws together with Omega.PythSpinor.heap_laws."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
