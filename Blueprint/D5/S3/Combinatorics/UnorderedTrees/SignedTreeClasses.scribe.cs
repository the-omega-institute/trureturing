using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.UnorderedTrees;

internal sealed class SignedTreeClassesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/UnorderedTrees/SignedTreeClasses.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/cho2021enumeration");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounded signed rooted trees admit recursive unordered codes that preserve vertex count.",
        H("Recursive codes of signed rooted trees"), Blocks(
            Entry("code", "toClass", "Recursive code", Code(),
                "A presentation gives each vertex a list of positive and a list of negative "
                + "children. The height bound counts vertices along a root-to-leaf path. "
                + "The code replaces the two lists with multisets of child codes and takes "
                + "their unordered pair, allowing repetitions in each multiset and equal bins.",
                DescribeRole.Definition),
            Entry("moves", "toClass_eq_iff_moves", "Code equality classifies the generating moves", Moves(),
                "A move reorders branches within their sign bins, swaps the bins at the root, "
                + "or acts recursively in a positive child. To act in a negative child, swap "
                + "the root bins, perform the child move, and swap the bins back. Equal codes "
                + "give an alignment of the bins. Match the occurrences in each aligned bin, "
                + "then apply the corresponding child moves and reorder within the bins.",
                DescribeRole.Theorem),
            Entry("classes", "orbitsEquivClasses", "Sized presentations and sized codes", Classes(),
                "The code preserves vertex count. To build a presentation of a code, choose "
                + "an ordering of the two bins and of the multiset occurrences in each bin, "
                + "then recursively realize the child codes. Thus every code of height bound n "
                + "and size n represents a class of n-vertex presentations of the same height bound.",
                DescribeRole.Definition))));

    private static DocumentBlock Entry(
        string id, string declaration, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("signed-tree-classes-" + id),
            DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Code()
    {
        var h = F.Id("h");
        return All("h", Nat, HasType(Call("toClass", h),
            new Formula.TypeArrow(Call("SignedTree", h), Call("TreeClass", h))));
    }

    private static Formula Moves()
    {
        var h = F.Id("h");
        var x = F.Id("x");
        var y = F.Id("y");
        var codes = new Formula.Relation(Call("toClass", h, x), FormulaRelationOperator.Equal,
            Call("toClass", h, y));
        var moves = Call("ReflTransGen", Call("LocalStep", h), x, y);
        var carrier = Call("SignedTree", h);
        return All("h", Nat, All("x", carrier, All("y", carrier,
            new Formula.Logic(codes, FormulaLogicOperator.Iff, moves))));
    }

    private static Formula Classes()
    {
        var n = F.Id("n");
        return All("n", Nat, HasType(Call("orbitsEquivClasses", n),
            Equivalent(Call("Quotient", Call("sizedLocalSetoid", n)), Call("Classes", n))));
    }

    private static Formula Nat => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula HasType(Formula value, Formula type) => Seq(value, Colon, Sp, type);

    private static Formula Equivalent(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equivalent, right);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
