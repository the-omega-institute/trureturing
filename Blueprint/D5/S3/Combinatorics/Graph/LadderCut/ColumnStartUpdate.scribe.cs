using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class ColumnStartUpdateDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/ColumnStartUpdate.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local occupancy and rail losses determine the change in ladder starts after one vertex deletion.",
        H("Updating the number of column starts"),
        Blocks(
            Describe.Lean(DescribeId.Create("ladder-start-count"), DeclarationHandle.Create(Owner + "startCount"),
                H("Executable start count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Filter the occupied column indices to those with no surviving rail across the incoming boundary, then count them."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-lost-boundaries"),
                DeclarationHandle.Create(Owner + "lostBoundaries"),
                H("Lost boundaries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a vertex in column i, test the two cyclic boundary indices prev(i) and i. Keep an index if it had a surviving rail before the deletion and has none afterward. At n = 2 the two indices are distinct and each contributes when lost, even when they refer to the same graph edge."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-occupancy-loss"),
                DeclarationHandle.Create(Owner + "occupancyLoss"),
                H("Occupancy loss"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a surviving vertex, the occupancy loss is one if its column is empty after deletion and zero otherwise."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ladder-start-count-cardinality"),
                DeclarationHandle.Create(Owner + "natCard_columnStart"),
                H("Cardinality of the start subtype"), StatementSource.FromAuthor(Disp(Cardinality())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "A member of the filtered set supplies both proofs required by the subtype. The equivalence in the other direction takes the underlying column index."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ladder-start-count-insert"),
                DeclarationHandle.Create(Owner + "columnStart_insert"),
                H("One surviving vertex is deleted"), StatementSource.FromAuthor(Disp(Update())),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Cyclic successor bijects the joined outgoing boundaries with the occupied columns that have a joined incoming boundary. The remaining occupied columns are the starts. Deletion can remove occupancy only at the chosen column and can remove a joined boundary only at one of its two incident indices. Subtracting the joined-boundary count from the occupied-column count before and after deletion gives the equality, including when the last surviving vertex is deleted."))),
                DescribeRole.Theorem))));

    private static Formula Cardinality()
    {
        var d = F.Id("d");
        return LadderParameters(new Formula.Relation(StartCard(d), FormulaRelationOperator.Equal,
            Call("startCount", F.Id("t"), d)));
    }

    private static Formula Update()
    {
        var d = F.Id("d");
        var v = F.Id("v");
        var surviving = new Formula.Not(new Formula.Relation(v, FormulaRelationOperator.MemberOf, d));
        var after = StartCard(Call("insert", v, d));
        var lost = Call("card", Call("lostBoundaries", F.Id("t"), d, v));
        var equality = new Formula.Relation(Add(after, Call("occupancyLoss", d, v)),
            FormulaRelationOperator.Equal, Add(StartCard(d), lost));
        return LadderParameters(Bind("v", Call("Vertex", F.Id("n")),
            new Formula.Logic(surviving, FormulaLogicOperator.Implies, equality)));
    }

    private static Formula LadderParameters(Formula body)
    {
        var n = F.Id("n");
        var size = new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, n);
        return Bind("n", F.Id("Nat"), new Formula.Logic(size, FormulaLogicOperator.Implies,
            Bind("t", F.Id("Bool"), Bind("d", Call("Finset", Call("Vertex", n)), body))));
    }

    private static Formula StartCard(Formula deletions) =>
        Call("card", Call("ColumnStart", F.Id("t"), deletions));

    private static Formula Add(Formula left, Formula right) => Seq(left, Plus, right);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Bind(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
}
