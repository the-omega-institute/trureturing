using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HoffmanLondon;

internal sealed class SevenVerticesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The root image determines the starting point of each arm.",
        H("Rooted homomorphisms on seven vertices"),
        Blocks(
            Describe.Lean(DescribeId.Create("hoffman-london-attached-leaf-is-tree"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.attachedLeaf_isTree"),
                H("The attached-leaf tree"), StatementSource.FromAuthor(Disp(Call("IsTree", F.Id("attachedLeaf")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The central vertex reaches every vertex and the six edges meet the connected tree criterion."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("arm-extension"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.arm_succ"),
                H("Extending an arm"), StatementSource.FromAuthor(Disp(ExtendArm())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first edge chooses a neighbor. The remaining chain starts at that neighbor."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-path-seven-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.path_seven_count"),
                H("The seven-vertex path"), StatementSource.FromAuthor(Disp(RootSum(Call("pathGraph", D(7)), ArmCount(D(6), F.Id("v"))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The root lies at an endpoint and the sole arm has six edges."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hoffman-london-attached-leaf-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/HoffmanLondon/SevenVertices.attached_leaf_count"),
                H("The attached-leaf count"), StatementSource.FromAuthor(Disp(RootSum(F.Id("attachedLeaf"), AttachedArms()))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The root is the third vertex of the six-vertex path. Its three arms have lengths two, three and one."))),
                DescribeRole.Theorem)
        )));

    private static readonly Formula V = F.Id("V");
    private static readonly Formula Target = F.Id("H");
    private static readonly Formula Vertex = F.Id("v");

    private static Formula ExtendArm()
    {
        var n = F.Id("n");
        var neighborSet = Call("neighborSet", Target, Vertex);
        return Scope(Binder("V", Seq(F.Id("Type"), Star)), Instance("Finite", V),
            Binder("H", Call("SimpleGraph", V)), Binder("n", F.Id("Nat")), Binder("v", V),
            Instance("Fintype", neighborSet),
            Eq(ArmCount(new Formula.Binary(n, FormulaBinaryOperator.Add, D(1)), Vertex),
                SumOver("w", neighborSet, ArmCount(n, F.Id("w")))));
    }

    private static Formula RootSum(Formula source, Formula summand) =>
        Scope(Binder("V", Seq(F.Id("Type"), Star)), Instance("Fintype", V),
            Binder("H", Call("SimpleGraph", V)),
            Eq(Call("homCount", source, Target), SumOver("v", V, summand)));

    private static Formula AttachedArms() =>
        new Formula.Binary(ArmCount(D(2), Vertex), FormulaBinaryOperator.Multiply,
            new Formula.Binary(ArmCount(D(3), Vertex), FormulaBinaryOperator.Multiply,
                ArmCount(D(1), Vertex)));

    private static Formula SumOver(string variable, Formula domain, Formula body) =>
        Seq(Sum, Underscore, Grp(Seq(F.Id(variable), Colon, Sp, domain)), Sp, body);

    private static Formula ArmCount(Formula length, Formula vertex) =>
        Call("card", Call("Arm", Target, length, vertex));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Scope(params Formula[] items) =>
        Seq(items.SelectMany((item, index) => index == 0 ? new[] { item } : new[] { Sp, item }).ToArray());

    private static Formula Binder(string name, Formula type) =>
        Seq(Open, F.Id(name), Colon, Sp, type, Close);

    private static Formula Instance(string name, Formula type) =>
        Seq(OpenBracket, Call(name, type), CloseBracket);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
