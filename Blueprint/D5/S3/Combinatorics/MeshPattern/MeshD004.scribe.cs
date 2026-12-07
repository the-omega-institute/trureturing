using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class MeshD004Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/MeshD004.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/galehenbekgaokitaevlilizhanseitov2026mesh132");

    public DocumentDefinition Create()
    {
        var n = F.Id("n");
        var p = F.Id("p");
        var image = Call("permutationMap", n, p);
        var statement = All("n", Seq(Mathbb, Grp(F.Id("N"))),
            All("p", Call("Av132", n),
                And(Eq(Call("permutationMap", n, image), p),
                    Eq(Call("a17", Call("val", image)), Call("a3", Call("val", p))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "A size-preserving involution transports the D004 mesh occurrence counts on 132-avoiding permutations.",
            H("An occurrence-preserving involution for D004"),
            Blocks(
                Describe.Lean(DescribeId.Create("d004-mesh-result"), DeclarationHandle.Create(Prefix + "result"),
                    H("The involution transports the two occurrence counts"),
                    StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("The set Av132(n) consists of permutations of 1 through n avoiding 132. Its empty word has size zero. The patterns a3 and a17 have order 12. Their shaded lower-left corners are {(0,0),(0,1)} and {(0,0),(1,1)}, with position before value.")),
                        Paragraph(Text("Split a nonempty permutation at its maximum. The left block lies above the right block in value, since a left entry below a right entry would form a 132 with the maximum. Apply the same split recursively to obtain an ordered binary tree. Conversely, label each root by the largest available rank and use the lower ranks on its right subtree.")),
                        Paragraph(Text("The map reflects the entire left subtree at each node on the right spine. It preserves the number of nodes, and applying it twice restores all subtrees.")),
                        Paragraph(Text("Write A and B for the two counts. For a root pair of a3, the first selected entry must start the left block, since every preceding entry there lies below the root. For a root pair of a17 the first entry must be a left-to-right minimum and a right-to-left maximum in the left block. The count S of these entries receives the right subtree's contribution and one new entry exactly when the left subtree is empty. Internal pairs retain their counts and no increasing pair crosses the two blocks.")),
                        Paragraph(Text("Under full reflection, the sum B+S on a tree equals A on the original tree plus one for a nonempty tree. In the recursive step the nonempty indicator of the original right subtree and its empty indicator sum to one. At a node of the involution, the reflected left subtree contributes this sum B+S, and the recursively transformed right subtree contributes its original A count. This yields the stated equality."))),
                    DescribeRole.Theorem)),
            []));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        Seq(Open, left, Sp, Land, Sp, right, Close);
}
